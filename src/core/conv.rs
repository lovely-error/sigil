//! Type-directed NbE conversion, value type synthesis, and PMCT eta.

use super::eval::{eval, EvalCtx};
#[cfg(test)]
use super::ir::no_metas;
use super::ir::{
    Core, EvalError, GlobalVals, MetaLookup, Prim, Value, DEPTH_LIMIT, EVAL_DEPTH_LIMIT,
};
use super::prim::prim_conv_type;
use crate::levels::{Constraint, Level, Rel, Sort};
use crate::meta::{contains_meta, free_levels_value};

/// Shared context for type-directed NbE conversion (`globals`, metavariable
/// lookup, fuel budget, collected universe constraints, and PMCT eta toggle).
pub struct ConvCtx<'a> {
    pub globals: &'a GlobalVals,
    pub metas: MetaLookup<'a>,
    pub fuel: &'a mut u32,
    pub ucs: &'a mut Vec<Constraint>,
    pub allow_pmct: bool,
}

impl<'a> ConvCtx<'a> {
    pub fn new(
        globals: &'a GlobalVals,
        metas: MetaLookup<'a>,
        fuel: &'a mut u32,
        ucs: &'a mut Vec<Constraint>,
        allow_pmct: bool,
    ) -> Self {
        Self {
            globals,
            metas,
            fuel,
            ucs,
            allow_pmct,
        }
    }

    #[cfg(test)]
    pub fn closed(
        globals: &'a GlobalVals,
        fuel: &'a mut u32,
        ucs: &'a mut Vec<Constraint>,
        allow_pmct: bool,
    ) -> Self {
        Self::new(globals, &no_metas, fuel, ucs, allow_pmct)
    }

    fn eval_ctx(&mut self) -> EvalCtx<'_> {
        EvalCtx::new(self.globals, self.metas, self.fuel)
    }

    fn is_pmct_eta_type(
        &mut self,
        ty: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT || contains_meta(ty) {
            return Ok(false);
        }
        let ty = self.eval_ctx().whnf(ty)?;
        if contains_meta(&ty) {
            return Ok(false);
        }
        let Value::Pi {
            dom: pdom,
            cod: outer_cod,
            ..
        } = ty
        else {
            return Ok(false);
        };
        let pdom = self.eval_ctx().whnf(&pdom)?;
        let Value::Pi {
            dom: t_dom,
            cod: pdom_cod,
            ..
        } = pdom
        else {
            return Ok(false);
        };
        let sort = self
            .eval_ctx()
            .apply_closure(&pdom_cod, Value::Var(level), EVAL_DEPTH_LIMIT)?;
        let sort = self.eval_ctx().whnf(&sort)?;
        if !matches!(sort, Value::Sort(Sort::Star)) {
            return Ok(false);
        }
        let body =
            self.eval_ctx()
                .apply_closure(&outer_cod, Value::Var(level), EVAL_DEPTH_LIMIT)?;
        let body = self.eval_ctx().whnf(&body)?;
        let Value::Pi {
            dom,
            cod: inner_cod,
            ..
        } = body
        else {
            return Ok(false);
        };
        let dom = self.eval_ctx().whnf(&dom)?;
        let Value::App(head, arg) = dom else {
            return Ok(false);
        };
        if !matches!(head.as_ref(), Value::Var(i) if *i == level) {
            return Ok(false);
        }
        let result =
            self.eval_ctx()
                .apply_closure(&inner_cod, Value::Var(level + 1), EVAL_DEPTH_LIMIT)?;
        let result = self.eval_ctx().whnf(&result)?;
        let Value::App(head2, arg2) = result else {
            return Ok(false);
        };
        if !matches!(head2.as_ref(), Value::Var(i) if *i == level) {
            return Ok(false);
        }
        for v in [&arg, &arg2] {
            let mut levels = Vec::new();
            free_levels_value(v, &mut levels);
            if levels.iter().any(|l| *l >= level) {
                return Ok(false);
            }
        }
        let mut local_types = var_types.to_vec();
        let mut local_ucs = Vec::new();
        let eq = {
            let mut sub = ConvCtx::new(self.globals, self.metas, self.fuel, &mut local_ucs, false);
            sub.conv_at(level, &arg, &arg2, &t_dom, &mut local_types, depth + 1)?
        };
        if eq {
            self.ucs.extend(local_ucs);
        }
        Ok(eq)
    }

    fn pmct_eta_step(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth > DEPTH_LIMIT || !may_be_pmct(v) {
            return Ok(None);
        }
        match v {
            Value::Fst(p) => {
                if let Some(p2) = self.pmct_eta_step(p, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    return Ok(Some(match pw {
                        Value::Pair(a, _) => *a,
                        other => Value::Fst(Box::new(other)),
                    }));
                }
            }
            Value::Snd(p) => {
                if let Some(p2) = self.pmct_eta_step(p, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    return Ok(Some(match pw {
                        Value::Pair(_, b) => *b,
                        other => Value::Snd(Box::new(other)),
                    }));
                }
            }
            _ => {}
        }
        let mut head = v;
        let mut args: Vec<&Value> = Vec::new();
        while let Value::App(f, a) = head {
            args.push(a.as_ref());
            head = f.as_ref();
        }
        args.reverse();
        let Some(mut pref_ty) = value_type(head, var_types, &mut self.eval_ctx(), depth + 1)?
        else {
            return Ok(None);
        };
        for i in 0..=args.len() {
            if self.is_pmct_eta_type(&pref_ty, level, var_types, depth + 1)? {
                let rest = &args[i..];
                return match rest.len() {
                    0 => Ok(Some(identity_value(2))),
                    1 => Ok(Some(identity_value(1))),
                    _ => {
                        let mut cur = rest[1].clone();
                        for extra in &rest[2..] {
                            cur = self.eval_ctx().do_apply(
                                cur,
                                (*extra).clone(),
                                EVAL_DEPTH_LIMIT,
                            )?;
                        }
                        Ok(Some(cur))
                    }
                };
            }
            if i < args.len() {
                let ft = self.eval_ctx().whnf(&pref_ty)?;
                match ft {
                    Value::Pi { cod, .. } => {
                        pref_ty = self.eval_ctx().apply_closure(
                            &cod,
                            args[i].clone(),
                            EVAL_DEPTH_LIMIT,
                        )?;
                    }
                    _ => break,
                }
            }
        }
        Ok(None)
    }

    fn norm_for_conv(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Value, EvalError> {
        let mut cur = self.eval_ctx().whnf(v)?;
        if !self.allow_pmct {
            return Ok(cur);
        }
        loop {
            if *self.fuel == 0 {
                return Err(EvalError {
                    msg: "evaluation fuel exhausted during conversion".to_string(),
                });
            }
            if let Some(next) = self.pmct_eta_step(&cur, level, var_types, depth)? {
                *self.fuel = self.fuel.saturating_sub(1);
                cur = self.eval_ctx().whnf(&next)?;
            } else {
                break;
            }
        }
        Ok(cur)
    }

    /// Type-directed definitional equality on types (`Γ ⊢ A ≡ B`).
    /// Rolls back any universe constraints pushed during a failed comparison.
    pub fn conv_type(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        var_types: &mut Vec<Option<Value>>,
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT {
            return Ok(false);
        }
        if *self.fuel == 0 {
            return Err(EvalError {
                msg: "evaluation fuel exhausted during conversion".to_string(),
            });
        }
        let ucs_ckpt = self.ucs.len();
        let mut scratch = Vec::new();
        let var_types = ensure_var_types(level, var_types, &mut scratch);
        let wa = self.norm_for_conv(a, level, var_types, depth)?;
        let wb = self.norm_for_conv(b, level, var_types, depth)?;
        let ok = match (&wa, &wb) {
            (Value::Sort(x), Value::Sort(y)) => conv_sort_eq(*x, *y, self.ucs),
            (Value::Prim(p1), Value::Prim(p2)) if p1 == p2 && p1.is_type_head() => true,
            (
                Value::Pi {
                    dom: d1, cod: c1, ..
                },
                Value::Pi {
                    dom: d2, cod: c2, ..
                },
            ) => {
                if !self.conv_type(level, d1, d2, var_types, depth + 1)? {
                    false
                } else {
                    let fresh = Value::Var(level);
                    let v1 = self
                        .eval_ctx()
                        .apply_closure(c1, fresh.clone(), EVAL_DEPTH_LIMIT)?;
                    let v2 = self.eval_ctx().apply_closure(c2, fresh, EVAL_DEPTH_LIMIT)?;
                    var_types.push(Some((**d1).clone()));
                    let r = self.conv_type(level + 1, &v1, &v2, var_types, depth + 1);
                    var_types.pop();
                    r?
                }
            }
            (
                Value::Sigma {
                    dom: d1, cod: c1, ..
                },
                Value::Sigma {
                    dom: d2, cod: c2, ..
                },
            ) => {
                if !self.conv_type(level, d1, d2, var_types, depth + 1)? {
                    false
                } else {
                    let fresh = Value::Var(level);
                    let v1 = self
                        .eval_ctx()
                        .apply_closure(c1, fresh.clone(), EVAL_DEPTH_LIMIT)?;
                    let v2 = self.eval_ctx().apply_closure(c2, fresh, EVAL_DEPTH_LIMIT)?;
                    var_types.push(Some((**d1).clone()));
                    let r = self.conv_type(level + 1, &v1, &v2, var_types, depth + 1);
                    var_types.pop();
                    r?
                }
            }
            (Value::Either(a1, b1), Value::Either(a2, b2)) => {
                self.conv_type(level, a1, a2, var_types, depth + 1)?
                    && self.conv_type(level, b1, b2, var_types, depth + 1)?
            }
            (Value::Quotient(a1, r1), Value::Quotient(a2, r2)) => {
                if !self.conv_type(level, a1, a2, var_types, depth + 1)? {
                    false
                } else if is_neutral_value(r1)
                    && is_neutral_value(r2)
                    && self
                        .conv_neutral(level, r1, r2, var_types, depth + 1)?
                        .is_some()
                {
                    true
                } else if is_callable_value(r1) && is_callable_value(r2) {
                    let x1 = Value::Var(level);
                    let x2 = Value::Var(level + 1);
                    let r1a =
                        self.eval_ctx()
                            .do_apply((**r1).clone(), x1.clone(), EVAL_DEPTH_LIMIT)?;
                    let r1ab = self
                        .eval_ctx()
                        .do_apply(r1a, x2.clone(), EVAL_DEPTH_LIMIT)?;
                    let r2a = self
                        .eval_ctx()
                        .do_apply((**r2).clone(), x1, EVAL_DEPTH_LIMIT)?;
                    let r2ab = self.eval_ctx().do_apply(r2a, x2, EVAL_DEPTH_LIMIT)?;
                    var_types.push(Some((**a1).clone()));
                    var_types.push(Some((**a1).clone()));
                    let r = self.conv_type(level + 2, &r1ab, &r2ab, var_types, depth + 1);
                    var_types.pop();
                    var_types.pop();
                    r?
                } else {
                    false
                }
            }
            (x, y) if is_neutral_value(x) && is_neutral_value(y) => self
                .conv_neutral(level, x, y, var_types, depth + 1)?
                .is_some(),
            _ => false,
        };
        if !ok {
            self.ucs.truncate(ucs_ckpt);
        }
        Ok(ok)
    }

    /// Type-directed definitional equality at a known type (`Γ ⊢ a ≡ b : ty`).
    /// Eta rules (`Unit`, `Sigma`, `Pi`, and small-predicate `PMCT`) fire solely
    /// from `ty` (never via untyped `None => true` fallbacks). Rolls back any
    /// universe constraints pushed during a failed comparison.
    pub fn conv_at(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        ty: &Value,
        var_types: &mut Vec<Option<Value>>,
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT {
            return Ok(false);
        }
        if *self.fuel == 0 {
            return Err(EvalError {
                msg: "evaluation fuel exhausted during conversion".to_string(),
            });
        }
        let ucs_ckpt = self.ucs.len();
        let mut scratch = Vec::new();
        let var_types = ensure_var_types(level, var_types, &mut scratch);
        let wty = self.eval_ctx().whnf(ty)?;
        if matches!(wty, Value::Sort(_)) {
            return self.conv_type(level, a, b, var_types, depth + 1);
        }
        let wa = self.norm_for_conv(a, level, var_types, depth)?;
        let wb = self.norm_for_conv(b, level, var_types, depth)?;
        let ok = match &wty {
            Value::Prim(Prim::Unit) => {
                let a_ok = matches!(wa, Value::Prim(Prim::Pt)) || is_neutral_value(&wa);
                let b_ok = matches!(wb, Value::Prim(Prim::Pt)) || is_neutral_value(&wb);
                a_ok && b_ok
            }
            Value::Pi { dom, cod, .. } => {
                if !is_callable_value(&wa) || !is_callable_value(&wb) {
                    false
                } else if (self.allow_pmct
                    && self.is_pmct_eta_type(&wty, level, var_types, depth + 1)?)
                    || (!matches!(wa, Value::Lam { .. })
                        && !matches!(wb, Value::Lam { .. })
                        && self
                            .conv_neutral(level, &wa, &wb, var_types, depth + 1)?
                            .is_some())
                {
                    true
                } else {
                    let fresh = Value::Var(level);
                    let cod_v =
                        self.eval_ctx()
                            .apply_closure(cod, fresh.clone(), EVAL_DEPTH_LIMIT)?;
                    let va = self
                        .eval_ctx()
                        .do_apply(wa, fresh.clone(), EVAL_DEPTH_LIMIT)?;
                    let vb = self.eval_ctx().do_apply(wb, fresh, EVAL_DEPTH_LIMIT)?;
                    var_types.push(Some((**dom).clone()));
                    let r = self.conv_at(level + 1, &va, &vb, &cod_v, var_types, depth + 1);
                    var_types.pop();
                    r?
                }
            }
            Value::Sigma { dom, cod, .. } => {
                let a_ok = matches!(wa, Value::Pair(_, _)) || is_neutral_value(&wa);
                let b_ok = matches!(wb, Value::Pair(_, _)) || is_neutral_value(&wb);
                if !a_ok || !b_ok {
                    false
                } else if is_neutral_value(&wa)
                    && is_neutral_value(&wb)
                    && self
                        .conv_neutral(level, &wa, &wb, var_types, depth + 1)?
                        .is_some()
                {
                    true
                } else {
                    let fa = match &wa {
                        Value::Pair(x, _) => (**x).clone(),
                        _ => Value::Fst(Box::new(wa.clone())),
                    };
                    let fb = match &wb {
                        Value::Pair(x, _) => (**x).clone(),
                        _ => Value::Fst(Box::new(wb.clone())),
                    };
                    if !self.conv_at(level, &fa, &fb, dom, var_types, depth + 1)? {
                        false
                    } else {
                        let cod_v = self.eval_ctx().apply_closure(cod, fa, EVAL_DEPTH_LIMIT)?;
                        let sa = match &wa {
                            Value::Pair(_, y) => (**y).clone(),
                            _ => Value::Snd(Box::new(wa.clone())),
                        };
                        let sb = match &wb {
                            Value::Pair(_, y) => (**y).clone(),
                            _ => Value::Snd(Box::new(wb.clone())),
                        };
                        self.conv_at(level, &sa, &sb, &cod_v, var_types, depth + 1)?
                    }
                }
            }
            Value::Either(l, r) => match (&wa, &wb) {
                (Value::Inl(a1), Value::Inl(a2)) => {
                    self.conv_at(level, a1, a2, l, var_types, depth + 1)?
                }
                (Value::Inr(b1), Value::Inr(b2)) => {
                    self.conv_at(level, b1, b2, r, var_types, depth + 1)?
                }
                (x, y) if is_neutral_value(x) && is_neutral_value(y) => self
                    .conv_neutral(level, x, y, var_types, depth + 1)?
                    .is_some(),
                _ => false,
            },
            Value::Quotient(dom, _) => match (&wa, &wb) {
                (Value::QuotMk(a1), Value::QuotMk(a2)) => {
                    self.conv_at(level, a1, a2, dom, var_types, depth + 1)?
                }
                (x, y) if is_neutral_value(x) && is_neutral_value(y) => self
                    .conv_neutral(level, x, y, var_types, depth + 1)?
                    .is_some(),
                _ => false,
            },
            _ => {
                if is_neutral_value(&wa) && is_neutral_value(&wb) {
                    self.conv_neutral(level, &wa, &wb, var_types, depth + 1)?
                        .is_some()
                } else {
                    false
                }
            }
        };
        if !ok {
            self.ucs.truncate(ucs_ckpt);
        }
        Ok(ok)
    }

    /// Structural neutral equality that synthesizes the common type (`Γ ⊢ n₁ ≡ n₂ ⇒ T`).
    /// Rolls back any universe constraints pushed on failure.
    pub fn conv_neutral(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        var_types: &mut Vec<Option<Value>>,
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth > DEPTH_LIMIT {
            return Ok(None);
        }
        if *self.fuel == 0 {
            return Err(EvalError {
                msg: "evaluation fuel exhausted during conversion".to_string(),
            });
        }
        let ucs_ckpt = self.ucs.len();
        let mut scratch = Vec::new();
        let var_types = ensure_var_types(level, var_types, &mut scratch);
        let wa = self.norm_for_conv(a, level, var_types, depth)?;
        let wb = self.norm_for_conv(b, level, var_types, depth)?;
        let res: Option<Value> = match (&wa, &wb) {
            (Value::Var(x), Value::Var(y)) if x == y => var_types.get(*x).cloned().flatten(),
            (Value::Global(x, xi), Value::Global(y, yi)) if x == y && xi.len() == yi.len() => {
                let mut ok = true;
                for (l1, l2) in xi.iter().zip(yi.iter()) {
                    match (l1, l2) {
                        (Level::Const(m), Level::Const(n)) => {
                            if m != n {
                                ok = false;
                                break;
                            }
                        }
                        _ if l1 == l2 => {}
                        _ => {
                            self.ucs.push(Constraint::new(*l1, Rel::Le, *l2));
                            self.ucs.push(Constraint::new(*l2, Rel::Le, *l1));
                        }
                    }
                }
                if ok {
                    self.globals.type_of(*x, xi)
                } else {
                    None
                }
            }
            (Value::Prim(p1), Value::Prim(p2)) if p1 == p2 => prim_conv_type(*p1),
            (Value::App(f1, a1), Value::App(f2, a2)) => {
                match self.conv_neutral(level, f1, f2, var_types, depth + 1)? {
                    Some(fty) => match self.eval_ctx().whnf(&fty)? {
                        Value::Pi { dom, cod, .. } => {
                            if self.conv_at(level, a1, a2, &dom, var_types, depth + 1)? {
                                Some(self.eval_ctx().apply_closure(
                                    &cod,
                                    (**a1).clone(),
                                    EVAL_DEPTH_LIMIT,
                                )?)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    None => None,
                }
            }
            (Value::Fst(p1), Value::Fst(p2)) => {
                match self.conv_neutral(level, p1, p2, var_types, depth + 1)? {
                    Some(pty) => match self.eval_ctx().whnf(&pty)? {
                        Value::Sigma { dom, .. } => Some(*dom),
                        _ => None,
                    },
                    None => None,
                }
            }
            (Value::Snd(p1), Value::Snd(p2)) => {
                match self.conv_neutral(level, p1, p2, var_types, depth + 1)? {
                    Some(pty) => match self.eval_ctx().whnf(&pty)? {
                        Value::Sigma { cod, .. } => {
                            let fst1 = Value::Fst(p1.clone());
                            Some(
                                self.eval_ctx()
                                    .apply_closure(&cod, fst1, EVAL_DEPTH_LIMIT)?,
                            )
                        }
                        _ => None,
                    },
                    None => None,
                }
            }
            _ => None,
        };
        if res.is_none() {
            self.ucs.truncate(ucs_ckpt);
        }
        Ok(res)
    }
}

/// Sort equality inside conversion. Identical sorts hold. Distinct concrete
/// levels fail (no constraint can equate them). `*` does NOT lift into
/// `Type` here: conversion is equality (anything involving a level variable
/// records both-direction `<=` — wherever conversion runs, the two sides
/// must denote the same universe — and holds). One-directional cumulativity
/// (`*` fits in any `Type`, levels go up) lives in the checker's subsumption
/// (`require_sort_le` / `expect_conv`'s both-sorts fast path), not here:
/// lifting inside conversion equates small and large motive families, which
/// smuggles large elimination through small proofs (`liftPath`-shaped
/// ascriptions). `*`-motives against level-general primitives still check —
/// those go through subsumption, never this arm.
fn conv_sort_eq(x: Sort, y: Sort, ucs: &mut Vec<Constraint>) -> bool {
    match (x, y) {
        (Sort::Star, Sort::Star) => true,
        (Sort::Star, Sort::Type(_)) => false,
        (Sort::Type(a), Sort::Type(b)) if a == b => true,
        (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => m == n,
        (Sort::Type(a), Sort::Type(b)) => {
            ucs.push(Constraint::new(a, Rel::Le, b));
            ucs.push(Constraint::new(b, Rel::Le, a));
            true
        }
        _ => false,
    }
}

pub fn value_type(
    v: &Value,
    var_types: &[Option<Value>],
    ctx: &mut EvalCtx<'_>,
    depth: u32,
) -> Result<Option<Value>, EvalError> {
    if depth > DEPTH_LIMIT {
        return Ok(None);
    }
    match v {
        Value::Var(i) => Ok(var_types.get(*i).cloned().flatten()),
        Value::Global(g, inst) => Ok(ctx.globals.type_of(*g, inst)),
        Value::Meta { id, spine, .. } => match (ctx.metas)(*id, spine) {
            Some(resolved) => value_type(&resolved, var_types, ctx, depth + 1),
            None => Ok(None),
        },
        Value::Prim(p) => Ok(prim_conv_type(*p)),
        Value::App(f, a) => {
            let Some(ft) = value_type(f, var_types, ctx, depth + 1)? else {
                return Ok(None);
            };
            let ft = ctx.whnf(&ft)?;
            match ft {
                Value::Pi { cod, .. } => Ok(Some(ctx.apply_closure(
                    &cod,
                    (**a).clone(),
                    EVAL_DEPTH_LIMIT,
                )?)),
                _ => Ok(None),
            }
        }
        Value::Fst(p) => {
            let Some(pt) = value_type(p, var_types, ctx, depth + 1)? else {
                return Ok(None);
            };
            let pt = ctx.whnf(&pt)?;
            match pt {
                Value::Sigma { dom, .. } => Ok(Some((*dom).clone())),
                _ => Ok(None),
            }
        }
        Value::Snd(p) => {
            let Some(pt) = value_type(p, var_types, ctx, depth + 1)? else {
                return Ok(None);
            };
            let pt = ctx.whnf(&pt)?;
            match pt {
                Value::Sigma { cod, .. } => {
                    let fst = Value::Fst(Box::new(p.as_ref().clone()));
                    Ok(Some(ctx.apply_closure(&cod, fst, EVAL_DEPTH_LIMIT)?))
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

fn identity_value(arity: usize) -> Value {
    let mut term = Core::Bound(0);
    for _ in 0..arity {
        term = Core::Lam {
            name: "_".to_string(),
            body: Box::new(term),
        };
    }
    eval(&term, &Vec::new(), &GlobalVals::new()).expect("closed identity evaluates")
}

fn may_be_pmct(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_) | Value::Global(_, _) | Value::App(_, _) | Value::Fst(_) | Value::Snd(_)
    )
}

fn is_neutral_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_)
            | Value::Global(_, _)
            | Value::App(_, _)
            | Value::Fst(_)
            | Value::Snd(_)
            | Value::Meta { .. }
    )
}

fn is_prim_const(v: &Value) -> bool {
    matches!(v, Value::Prim(p) if p.is_callable_const())
}

fn is_callable_value(v: &Value) -> bool {
    matches!(v, Value::Lam { .. }) || is_neutral_value(v) || is_prim_const(v)
}

fn ensure_var_types<'a>(
    level: usize,
    var_types: &'a mut Vec<Option<Value>>,
    scratch: &'a mut Vec<Option<Value>>,
) -> &'a mut Vec<Option<Value>> {
    if var_types.len() == level {
        var_types
    } else {
        scratch.clear();
        scratch.extend(var_types.iter().take(level).cloned());
        while scratch.len() < level {
            scratch.push(None);
        }
        scratch
    }
}
