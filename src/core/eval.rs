//! NbE evaluation, beta/iota/delta reduction, and weak-head normal form.

use super::ir::{
    no_metas, Closure, Core, Env, EvalError, GlobalVals, MetaLookup, Prim, Value, EVAL_DEPTH_LIMIT,
    FUEL_LIMIT,
};
use super::quote::quote_in;
use super::rewrite::{try_match_rule, RewriteHead};
use super::subst::subst_level_value;
use crate::levels::Level;
use crate::meta::{free_levels_value, has_unsolved_meta};
use std::collections::HashMap;
use std::sync::Arc;

/// Shared evaluation environment (globals, metavariable resolver, fuel budget).
pub struct EvalCtx<'a> {
    pub globals: &'a GlobalVals,
    pub metas: MetaLookup<'a>,
    pub fuel: &'a mut u32,
}

impl<'a> EvalCtx<'a> {
    pub fn new(globals: &'a GlobalVals, metas: MetaLookup<'a>, fuel: &'a mut u32) -> Self {
        Self {
            globals,
            metas,
            fuel,
        }
    }

    pub(super) fn spend(&mut self) -> Result<(), EvalError> {
        if *self.fuel == 0 {
            return Err(EvalError {
                msg: "evaluation fuel exhausted (possibly diverging term)".to_string(),
            });
        }
        *self.fuel -= 1;
        Ok(())
    }

    pub fn apply_closure(
        &mut self,
        closure: &Closure,
        arg: Value,
        depth: u32,
    ) -> Result<Value, EvalError> {
        self.spend()?;
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        let env = closure.env.extend_one(arg);
        self.eval_in(&closure.term, &env, depth - 1)
    }

    pub(super) fn eval_in(
        &mut self,
        term: &Core,
        env: &Env,
        depth: u32,
    ) -> Result<Value, EvalError> {
        // Depth is threaded functionally (each nested call gets `depth - 1`),
        // so the cap cannot leak: exceeding it is always a clean error.
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        // Structural recursion over the finite term; every potentially looping
        // step (beta via `apply`, iota below, delta via `whnf`) spends fuel, so
        // `eval` always terminates — with `EvalError`, never host-stack overflow.
        match term {
            Core::Bound(ix) => lookup(env, *ix),
            Core::Global(g, inst) => Ok(Value::Global(*g, inst.clone())),
            Core::Sort(s) => Ok(Value::Sort(*s)),
            Core::Prim(p) => Ok(Value::Prim(*p)),
            Core::Either(a, b) => Ok(Value::Either(
                Arc::new(self.eval_in(a, env, depth - 1)?),
                Arc::new(self.eval_in(b, env, depth - 1)?),
            )),
            Core::Inl(a) => Ok(Value::Inl(Arc::new(self.eval_in(a, env, depth - 1)?))),
            Core::Inr(b) => Ok(Value::Inr(Arc::new(self.eval_in(b, env, depth - 1)?))),
            Core::Quotient(a, r) => Ok(Value::Quotient(
                Arc::new(self.eval_in(a, env, depth - 1)?),
                Arc::new(self.eval_in(r, env, depth - 1)?),
            )),
            Core::QuotMk(a) => Ok(Value::QuotMk(Arc::new(self.eval_in(a, env, depth - 1)?))),
            Core::Pi { name, dom, cod } => {
                let dom_v = self.eval_in(dom, env, depth - 1)?;
                Ok(Value::Pi {
                    name: name.clone(),
                    dom: Arc::new(dom_v),
                    cod: Closure::from_arc(env.clone(), Arc::clone(cod)),
                })
            }
            Core::Sigma { name, dom, cod } => {
                let dom_v = self.eval_in(dom, env, depth - 1)?;
                Ok(Value::Sigma {
                    name: name.clone(),
                    dom: Arc::new(dom_v),
                    cod: Closure::from_arc(env.clone(), Arc::clone(cod)),
                })
            }
            Core::Pair(a, b) => Ok(Value::Pair(
                Arc::new(self.eval_in(a, env, depth - 1)?),
                Arc::new(self.eval_in(b, env, depth - 1)?),
            )),
            Core::Fst(p) => {
                // Iota eagerly: project now when canonical, else stuck-neutral.
                match self.eval_in(p, env, depth - 1)? {
                    Value::Pair(a, _) => Ok(Arc::unwrap_or_clone(a)),
                    v => Ok(Value::Fst(Arc::new(v))),
                }
            }
            Core::Snd(p) => match self.eval_in(p, env, depth - 1)? {
                Value::Pair(_, b) => Ok(Arc::unwrap_or_clone(b)),
                v => Ok(Value::Snd(Arc::new(v))),
            },
            Core::Lam { name, body } => Ok(Value::Lam {
                name: name.clone(),
                body: Closure::from_arc(env.clone(), Arc::clone(body)),
            }),
            Core::App(f, a) => {
                let fv = self.eval_in(f, env, depth - 1)?;
                let av = self.eval_in(a, env, depth - 1)?;
                self.do_apply_lazy(fv, av, depth - 1)
            }
            Core::Let { val, body, .. } => {
                let vv = self.eval_in(val, env, depth - 1)?;
                let env2 = env.extend_one(vv);
                self.eval_in(body, &env2, depth - 1)
            }
            Core::Ann(e, _) => self.eval_in(e, env, depth - 1),
            // Holes resolve immediately if already assigned, otherwise evaluate to
            // metas snapshotting the environment (or the explicit re-quoted spine).
            Core::Hole { id, span, spine } => {
                let sp_v: Vec<Value> = match spine {
                    Some(sp) => {
                        let mut out = Vec::with_capacity(sp.len());
                        for e in sp {
                            out.push(self.eval_in(e, env, depth - 1)?);
                        }
                        out
                    }
                    None => env.to_vec(),
                };
                if let Some(resolved) = (self.metas)(*id, &sp_v) {
                    Ok(resolved)
                } else {
                    Ok(Value::Meta {
                        id: *id,
                        span: *span,
                        spine: sp_v,
                    })
                }
            }
        }
    }

    /// Attempt one reduction step on `fun arg` (beta, one-step delta into lambda,
    /// or eliminator iota including `w_rect`). Returns `Ok(Some(reduct))` only
    /// when a genuine reduction occurred, or `Ok(None)` when the application is
    /// stuck-neutral.
    fn try_do_apply(
        &mut self,
        fun: &Value,
        arg: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        match fun {
            Value::Lam { body, .. } => {
                Ok(Some(self.apply_closure(body, arg.clone(), depth - 1)?))
            }
            // Delta: a global unfolding to a lambda applies too (instantiated).
            Value::Global(g, inst) => match unfold_global(*g, inst, self.globals) {
                Some(Value::Lam { body, .. }) => {
                    Ok(Some(self.apply_closure(&body, arg.clone(), depth - 1)?))
                }
                _ => Ok(None),
            },
            _ => self.elim_redex(fun, arg, depth),
        }
    }

    pub fn do_apply(&mut self, fun: Value, arg: Value, depth: u32) -> Result<Value, EvalError> {
        if let Some(v) = self.try_do_apply(&fun, &arg, depth)? {
            Ok(v)
        } else {
            Ok(Value::App(Arc::new(fun), Arc::new(arg)))
        }
    }

    /// Lazy application for `eval_in`: performs beta-reduction and syntactic
    /// eliminator iota-reduction without eagerly unfolding `Global` definitions,
    /// preserving readable global names in evaluated values until `whnf` needs them.
    fn do_apply_lazy(&mut self, fun: Value, arg: Value, depth: u32) -> Result<Value, EvalError> {
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        if let Value::Lam { body, .. } = &fun {
            return self.apply_closure(body, arg, depth - 1);
        }
        let should_iota = match syntactic_app_head(&fun) {
            (Value::Prim(Prim::SigRect), 4) => matches!(arg, Value::Pair(_, _)),
            (Value::Prim(Prim::EitherRect), 5) => matches!(arg, Value::Inl(_) | Value::Inr(_)),
            (Value::Prim(Prim::UnitRect), 2) => matches!(arg, Value::Prim(Prim::Pt)),
            (Value::Prim(Prim::QuotLift | Prim::QuotInd), 5) => matches!(arg, Value::QuotMk(_)),
            (Value::Prim(Prim::WRect), 4) => {
                matches!(syntactic_app_head(&arg), (Value::Prim(Prim::Sup), 4))
            }
            _ => false,
        };
        if should_iota {
            if let Some(v) = self.elim_redex(&fun, &arg, depth)? {
                return Ok(v);
            }
        }
        Ok(Value::App(Arc::new(fun), Arc::new(arg)))
    }

    /// Detect an eliminator iota redex: `fun` must unfold (fuel-bounded, so a
    /// global-aliased eliminator applied later still counts) to an eliminator-
    /// rooted spine with all-but-one arguments collected, and `arg` must unfold
    /// to a canonical introduction form. Returns the reduct, else `None` (stuck
    /// terms — partial applications, neutrals — are never errors here).
    /// Shapes: `sig_rect A B P f (a, b) ≡ f a b`;
    /// `either_rect A B P f g (inl a) ≡ f a`,
    /// `either_rect A B P f g (inr b) ≡ g b`;
    /// `unit_rect P b () ≡ b`;
    /// `quot_lift A R B f h (quot_mk a) ≡ f a`;
    /// `quot_ind A R P f coh (quot_mk a) ≡ f a`;
    /// `w_rect A B P s (sup A B a f) ≡ s a f (λb. w_rect A B P s (f b))`.
    pub(super) fn elim_redex(
        &mut self,
        fun: &Value,
        arg: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        let mut head = self.whnf_in(fun, depth)?;
        let mut args: Vec<Value> = Vec::new();
        while let Value::App(f, a) = head {
            args.push(Arc::unwrap_or_clone(a));
            head = Arc::unwrap_or_clone(f);
        }
        // Collected innermost-first; reverse to outside-in argument order.
        args.reverse();
        match head {
            Value::Prim(Prim::SigRect) => {
                if args.len() != 4 {
                    return Ok(None);
                }
                let f = args.pop().expect("sig_rect spine has four args");
                match self.whnf_in(arg, depth)? {
                    Value::Pair(a, b) => {
                        self.spend()?;
                        let fa = self.do_apply(f, Arc::unwrap_or_clone(a), depth - 1)?;
                        Ok(Some(self.do_apply(fa, Arc::unwrap_or_clone(b), depth - 1)?))
                    }
                    _ => Ok(None),
                }
            }
            Value::Prim(Prim::EitherRect) => {
                if args.len() != 5 {
                    return Ok(None);
                }
                let g = args.pop().expect("either_rect spine has five args");
                let f = args.pop().expect("either_rect spine has five args");
                match self.whnf_in(arg, depth)? {
                    Value::Inl(a) => {
                        self.spend()?;
                        Ok(Some(self.do_apply(f, Arc::unwrap_or_clone(a), depth - 1)?))
                    }
                    Value::Inr(b) => {
                        self.spend()?;
                        Ok(Some(self.do_apply(g, Arc::unwrap_or_clone(b), depth - 1)?))
                    }
                    _ => Ok(None),
                }
            }
            Value::Prim(Prim::UnitRect) => {
                if args.len() != 2 {
                    return Ok(None);
                }
                let b = args.pop().expect("unit_rect spine has two args");
                match self.whnf_in(arg, depth)? {
                    Value::Prim(Prim::Pt) => {
                        self.spend()?;
                        Ok(Some(b))
                    }
                    _ => Ok(None),
                }
            }
            Value::Prim(Prim::QuotLift) => {
                if args.len() != 5 {
                    return Ok(None);
                }
                let _h = args.pop().expect("quot_lift spine has five args");
                let f = args.pop().expect("quot_lift spine has five args");
                match self.whnf_in(arg, depth)? {
                    Value::QuotMk(a) => {
                        self.spend()?;
                        Ok(Some(self.do_apply(f, Arc::unwrap_or_clone(a), depth - 1)?))
                    }
                    _ => Ok(None),
                }
            }
            Value::Prim(Prim::QuotInd) => {
                if args.len() != 5 {
                    return Ok(None);
                }
                let _coh = args.pop().expect("quot_ind spine has five args");
                let f = args.pop().expect("quot_ind spine has five args");
                match self.whnf_in(arg, depth)? {
                    Value::QuotMk(a) => {
                        self.spend()?;
                        Ok(Some(self.do_apply(f, Arc::unwrap_or_clone(a), depth - 1)?))
                    }
                    _ => Ok(None),
                }
            }
            Value::Prim(Prim::WRect) => {
                if args.len() != 4 {
                    return Ok(None);
                }
                self.w_rect_reduce(&args, arg, depth)
            }
            _ => Ok(None),
        }
    }

    /// Reduce a complete `w_rect A B P s (sup A B a f)` iota redex into
    /// `s a f (λb. w_rect A B P s (f b))`.
    /// Quotes the five IH components one level above their highest free de Bruijn
    /// level and evaluates the IH lambda in a pure mirror environment `[Var(0)..]`,
    /// so W-iota does not depend on any ambient `eval` environment and fires
    /// uniformly across `eval`, `do_apply`, `elim_redex`, and `whnf`.
    fn w_rect_reduce(
        &mut self,
        args: &[Value],
        arg: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        let mut shead = self.whnf_in(arg, depth)?;
        let mut sargs: Vec<Value> = Vec::new();
        while let Value::App(f, a) = shead {
            sargs.push(Arc::unwrap_or_clone(a));
            shead = Arc::unwrap_or_clone(f);
        }
        sargs.reverse();
        if !matches!(shead, Value::Prim(Prim::Sup)) || sargs.len() != 4 {
            return Ok(None);
        }
        let a = sargs[2].clone();
        let f = sargs[3].clone();
        let (w_a, w_b, w_p, w_s) = (
            args[0].clone(),
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
        );
        // Unsolved metas in the components stay stuck (revisited once solved in
        // `whnf_in`, since W-iota now fires inside `do_apply`/`whnf`).
        if has_unsolved_meta(&w_a, self.metas)
            || has_unsolved_meta(&w_b, self.metas)
            || has_unsolved_meta(&w_p, self.metas)
            || has_unsolved_meta(&w_s, self.metas)
            || has_unsolved_meta(&f, self.metas)
        {
            return Ok(None);
        }
        let mut ls = Vec::new();
        for v in [&w_a, &w_b, &w_p, &w_s, &f] {
            free_levels_value(v, &mut ls);
        }
        let level = ls.into_iter().max().map(|l| l + 1).unwrap_or(0);
        let q_a = quote_in(level + 1, &w_a, self, 0)?;
        let q_b = quote_in(level + 1, &w_b, self, 0)?;
        let q_p = quote_in(level + 1, &w_p, self, 0)?;
        let q_s = quote_in(level + 1, &w_s, self, 0)?;
        let q_f = quote_in(level + 1, &f, self, 0)?;
        let ih_core = Core::Lam {
            name: "b".to_string(),
            body: Arc::new(Core::app(
                Core::app(
                    Core::app(Core::app(Core::app(Core::Prim(Prim::WRect), q_a), q_b), q_p),
                    q_s,
                ),
                Core::app(q_f, Core::Bound(0)),
            )),
        };
        let mirror: Env = (0..level).map(Value::Var).collect();
        let ih = self.eval_in(&ih_core, &mirror, depth - 1)?;
        self.spend()?;
        let sa = self.do_apply(w_s, a, depth - 1)?;
        let saf = self.do_apply(sa, f, depth - 1)?;
        Ok(Some(self.do_apply(saf, ih, depth - 1)?))
    }

    pub(super) fn whnf_in(&mut self, value: &Value, depth: u32) -> Result<Value, EvalError> {
        let mut cur = value.clone();
        loop {
            if depth == 0 {
                return Err(EvalError {
                    msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
                });
            }
            self.spend()?;
            match cur {
                Value::Meta { id, span, spine } => {
                    if let Some(resolved) = (self.metas)(id, &spine) {
                        cur = resolved;
                    } else {
                        return Ok(Value::Meta { id, span, spine });
                    }
                }
                Value::App(f, a) => {
                    let head = self.whnf_in(&f, depth - 1)?;
                    match head {
                        Value::Lam { body, .. } => {
                            cur = self.apply_closure(&body, (*a).clone(), depth - 1)?;
                        }
                        Value::Global(g, inst) => match unfold_global(g, &inst, self.globals) {
                            Some(Value::Lam { body, .. }) => {
                                cur = self.apply_closure(&body, (*a).clone(), depth - 1)?;
                            }
                            Some(gv) => {
                                if matches!(&gv, Value::Global(g2, inst2) if *g2 == g && *inst2 == inst)
                                {
                                    return Ok(Value::App(
                                        Arc::new(Value::Global(g, inst.clone())),
                                        a,
                                    ));
                                }
                                cur = self.do_apply(gv, (*a).clone(), depth - 1)?;
                            }
                            None => {
                                return Ok(Value::App(Arc::new(Value::Global(g, inst.clone())), a));
                            }
                        },
                        other => {
                            if let Some(reduced) = self.try_do_apply(&other, &a, depth - 1)? {
                                cur = reduced;
                            } else if let Some(rewritten) =
                                self.try_rewrite_app(&other, &a, depth - 1)?
                            {
                                cur = rewritten;
                            } else {
                                return Ok(Value::App(Arc::new(other), a));
                            }
                        }
                    }
                }
                Value::Global(g, inst) => match unfold_global(g, &inst, self.globals) {
                    Some(gv) => {
                        if matches!(&gv, Value::Global(g2, inst2) if *g2 == g && *inst2 == inst) {
                            return Ok(Value::Global(g, inst));
                        }
                        cur = gv;
                    }
                    _ => return Ok(Value::Global(g, inst)),
                },
                Value::Fst(p) => match self.whnf_in(&p, depth - 1)? {
                    Value::Pair(a, _) => cur = Arc::unwrap_or_clone(a),
                    pw => {
                        let node = Value::Fst(Arc::new(pw));
                        if let Some(rewritten) =
                            self.try_rewrite_proj(RewriteHead::Fst, &node, depth - 1)?
                        {
                            cur = rewritten;
                        } else {
                            return Ok(node);
                        }
                    }
                },
                Value::Snd(p) => match self.whnf_in(&p, depth - 1)? {
                    Value::Pair(_, b) => cur = Arc::unwrap_or_clone(b),
                    pw => {
                        let node = Value::Snd(Arc::new(pw));
                        if let Some(rewritten) =
                            self.try_rewrite_proj(RewriteHead::Snd, &node, depth - 1)?
                        {
                            cur = rewritten;
                        } else {
                            return Ok(node);
                        }
                    }
                },
                _ => return Ok(cur),
            }
        }
    }

    pub fn whnf(&mut self, value: &Value) -> Result<Value, EvalError> {
        self.whnf_in(value, EVAL_DEPTH_LIMIT)
    }

    /// Weak-head normal form without delta-unfolding `Value::Global`:
    /// resolves assigned metavariables, performs head beta-reductions and
    /// canonical pair projection iota, and leaves `Global`-headed spines
    /// folded so conversion can match identical globals before unfolding.
    pub(super) fn whnf_no_delta(
        &mut self,
        value: &Value,
        depth: u32,
    ) -> Result<Value, EvalError> {
        let mut cur = value.clone();
        loop {
            if depth == 0 {
                return Err(EvalError {
                    msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
                });
            }
            self.spend()?;
            match cur {
                Value::Meta { id, span, spine } => {
                    if let Some(resolved) = (self.metas)(id, &spine) {
                        cur = resolved;
                    } else {
                        return Ok(Value::Meta { id, span, spine });
                    }
                }
                Value::App(f, a) => {
                    let head = self.whnf_no_delta(&f, depth - 1)?;
                    match head {
                        Value::Lam { body, .. } => {
                            cur = self.apply_closure(&body, (*a).clone(), depth - 1)?;
                        }
                        other => return Ok(Value::App(Arc::new(other), a)),
                    }
                }
                Value::Fst(p) => match self.whnf_no_delta(&p, depth - 1)? {
                    Value::Pair(a, _) => cur = Arc::unwrap_or_clone(a),
                    pw => return Ok(Value::Fst(Arc::new(pw))),
                },
                Value::Snd(p) => match self.whnf_no_delta(&p, depth - 1)? {
                    Value::Pair(_, b) => cur = Arc::unwrap_or_clone(b),
                    pw => return Ok(Value::Snd(Arc::new(pw))),
                },
                _ => return Ok(cur),
            }
        }
    }

    /// Unfold the outermost `Value::Global(g, inst)` head of an application
    /// spine exactly one delta step, re-applying its arguments lazily (beta +
    /// syntactic iota only, leaving inner globals folded). Returns `Ok(None)`
    /// if the head is not a known unfoldable global.
    pub(super) fn unfold_global_head(
        &mut self,
        value: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth == 0 {
            return Err(EvalError {
                msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                    .to_string(),
            });
        }
        let mut cur = value;
        let mut args: Vec<&Value> = Vec::new();
        while let Value::App(f, a) = cur {
            args.push(a.as_ref());
            cur = f.as_ref();
        }
        let Value::Global(g, inst) = cur else {
            return Ok(None);
        };
        self.spend()?;
        let Some(gv) = unfold_global(*g, inst, self.globals) else {
            return Ok(None);
        };
        if matches!(&gv, Value::Global(g2, inst2) if g2 == g && inst2 == inst) {
            return Ok(None);
        }
        args.reverse();
        let mut acc = gv;
        for a in args {
            acc = self.do_apply_lazy(acc, a.clone(), depth - 1)?;
        }
        Ok(Some(acc))
    }

    /// Consult active proof-gated rewrite rules on a stuck `Value::App(fun, arg)`.
    /// Returns `Ok(Some(reduct))` when a rule matches (re-applying any trailing args).
    fn try_rewrite_app(
        &mut self,
        fun: &Value,
        arg: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        let globals = self.globals;
        if globals.rules.is_empty() {
            return Ok(None);
        }
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        let mut base = fun;
        let mut args: Vec<&Value> = vec![arg];
        while let Value::App(f, a) = base {
            args.push(a.as_ref());
            base = f.as_ref();
        }
        args.reverse();

        match base {
            Value::Prim(p) => {
                let ids = globals.rules.rules_for(RewriteHead::Prim(*p));
                for &id in ids {
                    let rule = &globals.rules.rules()[id];
                    if rule.spine_arity == 0 || rule.spine_arity > args.len() {
                        continue;
                    }
                    let mut prefix = base.clone();
                    for a in &args[..rule.spine_arity] {
                        prefix = Value::App(Arc::new(prefix), Arc::new((*a).clone()));
                    }
                    if let Some(mut reduced) = try_match_rule(rule, &prefix, self, depth)? {
                        for extra in &args[rule.spine_arity..] {
                            reduced = self.do_apply(reduced, (*extra).clone(), depth - 1)?;
                        }
                        return Ok(Some(reduced));
                    }
                }
            }
            Value::Fst(_) | Value::Snd(_) => {
                let proj_head = if matches!(base, Value::Fst(_)) {
                    RewriteHead::Fst
                } else {
                    RewriteHead::Snd
                };
                for &id in globals.rules.rules_for(proj_head) {
                    let rule = &globals.rules.rules()[id];
                    if let Some(mut reduced) = try_match_rule(rule, base, self, depth)? {
                        for extra in &args {
                            reduced = self.do_apply(reduced, (*extra).clone(), depth - 1)?;
                        }
                        return Ok(Some(reduced));
                    }
                }
                for &id in globals.rules.rules_for(RewriteHead::ProjApp) {
                    let rule = &globals.rules.rules()[id];
                    if rule.spine_arity == 0 || rule.spine_arity > args.len() {
                        continue;
                    }
                    let mut prefix = base.clone();
                    for a in &args[..rule.spine_arity] {
                        prefix = Value::App(Arc::new(prefix), Arc::new((*a).clone()));
                    }
                    if let Some(mut reduced) = try_match_rule(rule, &prefix, self, depth)? {
                        for extra in &args[rule.spine_arity..] {
                            reduced = self.do_apply(reduced, (*extra).clone(), depth - 1)?;
                        }
                        return Ok(Some(reduced));
                    }
                }
            }
            _ => {}
        }
        Ok(None)
    }

    /// Consult active proof-gated rewrite rules on a stuck `Value::Fst` or `Value::Snd`.
    fn try_rewrite_proj(
        &mut self,
        head: RewriteHead,
        node: &Value,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        let globals = self.globals;
        if globals.rules.is_empty() {
            return Ok(None);
        }
        if depth == 0 {
            return Err(EvalError {
                msg:
                    "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                        .to_string(),
            });
        }
        for &id in globals.rules.rules_for(head) {
            let rule = &globals.rules.rules()[id];
            if let Some(reduced) = try_match_rule(rule, node, self, depth)? {
                return Ok(Some(reduced));
            }
        }
        Ok(None)
    }
}

impl Closure {
    /// Beta-step with fuel: every closure application consumes one unit, so
    /// diverging terms (e.g. `(\x. x x) (\x. x x)`) exhaust fuel instead of
    /// overflowing the host stack. Nested calls share the budget; each
    /// top-level [`eval_m`]/[`Closure::apply_m`] call starts a fresh one, so one
    /// diverging subterm cannot starve unrelated checking.
    pub fn apply_m(
        &self,
        arg: Value,
        globals: &GlobalVals,
        metas: MetaLookup<'_>,
    ) -> Result<Value, EvalError> {
        let mut fuel = FUEL_LIMIT;
        let mut ctx = EvalCtx::new(globals, metas, &mut fuel);
        ctx.apply_closure(self, arg, EVAL_DEPTH_LIMIT)
    }
}

/// Unfold `Global(g, inst)`: substitute the instance for the scheme variables
/// in the stored value. `None` = unknown/failed global or arity mismatch —
/// evaluation stays stuck (never fails on stuck terms); the checker rejects
/// mismatches with a clean error when inferring the same node.
pub(super) fn unfold_global(g: usize, inst: &[Level], globals: &GlobalVals) -> Option<Value> {
    globals.record_unfold(g);
    let def = globals.get(g)?.as_ref()?;
    if def.levels.len() != inst.len() {
        return None;
    }
    if def.levels.is_empty() {
        return Some(def.value.clone());
    }
    let m: HashMap<u32, Level> = def
        .levels
        .iter()
        .copied()
        .zip(inst.iter().copied())
        .collect();
    Some(subst_level_value(&def.value, &m))
}

fn syntactic_app_head(v: &Value) -> (&Value, usize) {
    let mut cur = v;
    let mut argc = 0usize;
    while let Value::App(f, _) = cur {
        argc += 1;
        cur = f;
    }
    (cur, argc)
}

fn lookup(env: &Env, ix: usize) -> Result<Value, EvalError> {
    env.get_rev(ix).cloned().ok_or_else(|| EvalError {
        msg: format!("stuck de Bruijn index {ix} (env size {})", env.len()),
    })
}

pub fn eval(term: &Core, env: &Env, globals: &GlobalVals) -> Result<Value, EvalError> {
    eval_m(term, env, globals, &no_metas)
}

pub fn eval_m(
    term: &Core,
    env: &Env,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
) -> Result<Value, EvalError> {
    let mut fuel = FUEL_LIMIT;
    let mut ctx = EvalCtx::new(globals, metas, &mut fuel);
    ctx.eval_in(term, env, EVAL_DEPTH_LIMIT)
}

/// Weak-head normal form with fuel. Unfolds `Global`s whose values are known
/// and reduces head beta/iota redexes to full WHNF. Never fails on stuck
/// terms; returns `EvalError` only when fuel or depth runs out.
#[cfg(test)]
pub fn whnf(value: &Value, globals: &GlobalVals, fuel: &mut u32) -> Result<Value, EvalError> {
    whnf_m(value, globals, &no_metas, fuel)
}

pub fn whnf_m(
    value: &Value,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
) -> Result<Value, EvalError> {
    let mut ctx = EvalCtx::new(globals, metas, fuel);
    ctx.whnf(value)
}
