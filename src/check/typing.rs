//! Bidirectional type checking, inference, sort formation, and subsumption.

use super::{whnfed, CheckError, Checker, Ctx, MetaEntry, MetaSolution, UOut};
use crate::core::{
    eval_prim_type, subst_level_value, subst_vars_value, Closure, Core, Env, Prim, Sort, Value,
    FUEL_LIMIT,
};
use crate::levels::{Constraint, Level, Rel};
use crate::lexer::Span;
use crate::meta::{contains_meta, contains_meta_core, used_free_levels_value};
use std::collections::HashMap;
use std::sync::Arc;

impl Checker {
    // -- sorts --------------------------------------------------------------

    /// Sort `s` such that `ty : s` (axioms: `* : Type0`, levels step upward).
    /// Validation runs first: `check_ty` rejects unchecked junk (`let`s with
    /// false bindings, bogus ascriptions) hiding inside canonical type
    /// constructors, which plain evaluation would silently unfold.
    pub(super) fn infer_sort(&mut self, ty: &Core, ctx: &Ctx) -> Result<Sort, CheckError> {
        let ty_v = self.check_ty(ty, ctx)?;
        self.infer_sort_value(&ty_v, ctx)
    }

    /// Validate a type core and return its value. `let` bindings are checked
    /// (annotated against the annotation, unannotated inferred) and
    /// ascriptions verified — evaluation alone would accept false ones, since
    /// it never checks what it unfolds. Canonical constructors (`Pi`,
    /// `Sigma`, `Either`, `Quotient`, `Fst`, `Snd`) recurse
    /// structurally (binders extend the context like lambda checking);
    /// everything else evaluates directly (neutrals re-infer through
    /// `is_type_value` at the caller, so their insides are checked there;
    /// non-types are rejected there too).
    pub(super) fn check_ty(&mut self, ty: &Core, ctx: &Ctx) -> Result<Value, CheckError> {
        match ty {
            Core::Let {
                name,
                ann,
                val,
                body,
            } => {
                let ann_v: Value = match ann {
                    Some(a) if !matches!(a.as_ref(), Core::Hole { .. }) => {
                        let av = self.check_ty(a, ctx)?;
                        self.is_type_value(&av, ctx)?;
                        self.check(val, &av, ctx)?;
                        av
                    }
                    _ => self.infer(val, ctx)?,
                };
                let val_v = self.eval(val, &ctx.values)?;
                let mut ctx2 = ctx.clone();
                ctx2.push_named(name, ann_v, val_v);
                self.check_ty(body, &ctx2)
            }
            Core::Ann(e, t) => {
                let t_v = self.check_ty(t, ctx)?;
                self.is_type_value(&t_v, ctx)?;
                self.check(e, &t_v, ctx)?;
                self.check_ty(e, ctx)
            }
            Core::Pi { name, dom, cod } | Core::Sigma { name, dom, cod } => {
                let dom_v = self.check_ty(dom, ctx)?;
                let mut ctx2 = ctx.clone();
                let fresh_ix = ctx2.len();
                ctx2.push_named(name, dom_v, Value::Var(fresh_ix));
                self.check_ty(cod, &ctx2)?;
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            Core::Either(a, b) => {
                self.check_ty(a, ctx)?;
                self.check_ty(b, ctx)?;
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            Core::Quotient(a, r) => {
                // `a` is a type, whereas `r` is a term of type `a -> a -> Type _`.
                // Check `r` directly on syntax BEFORE `eval`/`quote` can strip
                // inner `Ann` or `Let` annotations.
                let a_v = self.check_ty(a, ctx)?;
                self.is_type_value(&a_v, ctx)?;
                self.check_quot_rel(&a_v, r, ctx)?;
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            Core::Global(g, inst) => {
                // Instantiate the global's retained universe constraints
                // before `whnf` unfolds the alias (without cloning `gtypes`).
                self.instantiate_global_constraints(*g, inst)?;
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            Core::Fst(_) | Core::Snd(_) | Core::App(_, _) => {
                self.infer(ty, ctx)?;
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            Core::Hole { id, span, spine } => {
                if let Some(sp_c) = spine {
                    if !self.metas.contains_key(id) {
                        let sort_ty = Value::Sort(Sort::Type(self.fresh_level()));
                        self.register_restricted_hole(*id, *span, sp_c, sort_ty, ctx)?;
                    } else {
                        self.infer(ty, ctx)?;
                    }
                } else {
                    let existing_ty = self.metas.get(id).and_then(|e| e.ty.clone());
                    match existing_ty {
                        Some(ety) => {
                            let mut fuel = FUEL_LIMIT;
                            if !matches!(self.norm_head(&ety, ctx, &mut fuel)?, Value::Sort(_)) {
                                return Err(CheckError::new(format!(
                                    "hole `_` at {} is used as a type, but has non-sort type {}",
                                    self.hole_loc(*span),
                                    self.fmt_val_in(&ety, ctx),
                                )));
                            }
                        }
                        None => {
                            let sort_ty = Value::Sort(Sort::Type(self.fresh_level()));
                            self.ensure_meta(*id, *span, Some(sort_ty), ctx.len(), ctx)?;
                        }
                    }
                }
                self.eval(ty, &ctx.values).map_err(CheckError::from)
            }
            _ => self.eval(ty, &ctx.values).map_err(CheckError::from),
        }
    }

    /// Synthesize the type of an already-checked, meta-free `Value` directly
    /// without quoting or re-checking arguments. Returns `Ok(None)` when the
    /// value is a metavariable or a non-neutral/check-only form so callers
    /// can fall back to `norm_head` or `quote` + `infer`.
    fn infer_value_type(
        &mut self,
        v: &Value,
        ctx: &Ctx,
    ) -> Result<Option<Value>, CheckError> {
        match v {
            Value::Var(l) => {
                if *l >= ctx.len() {
                    return Err(CheckError::new(format!(
                        "stuck level {l} beyond context {}",
                        ctx.len()
                    )));
                }
                let ty = ctx.types[*l]
                    .clone()
                    .ok_or_else(|| CheckError::new(format!("untyped variable at level {l}")))?;
                Ok(Some(ty))
            }
            Value::Global(g, inst) => {
                self.instantiate_global_constraints(*g, inst)?;
                let scheme = self.gschemes.get(*g).expect("validated above");
                let ty = self
                    .gtypes
                    .get(*g)
                    .and_then(|o| o.as_ref())
                    .ok_or_else(|| CheckError::new(format!("unknown global g{g}")))?;
                if scheme.vars.is_empty() {
                    Ok(Some(ty.clone()))
                } else {
                    let map: HashMap<u32, Level> = scheme
                        .vars
                        .iter()
                        .copied()
                        .zip(inst.iter().copied())
                        .collect();
                    Ok(Some(subst_level_value(ty, &map)))
                }
            }
            Value::Prim(Prim::Void | Prim::Unit) => Ok(Some(Value::Sort(Sort::Star))),
            Value::Prim(Prim::Pt) => Ok(Some(Value::Prim(Prim::Unit))),
            Value::Prim(Prim::W) => Ok(Some(self.w_type()?)),
            Value::Prim(p) => Ok(Some(
                eval_prim_type(*p, &mut || {
                    Core::Sort(Sort::Type(self.levels.fresh_level()))
                })
                .expect("callable primitive constant has a type")?,
            )),
            Value::Fst(p) => {
                let Some(pty) = self.infer_value_type(p, ctx)? else {
                    return Ok(None);
                };
                let mut fuel = FUEL_LIMIT;
                match self.norm_head(&pty, ctx, &mut fuel)? {
                    Value::Sigma { dom, .. } => Ok(Some(Arc::unwrap_or_clone(dom))),
                    _ => Ok(None),
                }
            }
            Value::Snd(p) => {
                let Some(pty) = self.infer_value_type(p, ctx)? else {
                    return Ok(None);
                };
                let mut fuel = FUEL_LIMIT;
                match self.norm_head(&pty, ctx, &mut fuel)? {
                    Value::Sigma { cod, .. } => {
                        let fst_p = match p.as_ref() {
                            Value::Pair(a, _) => (**a).clone(),
                            _ => Value::Fst(p.clone()),
                        };
                        Ok(Some(self.apply_closure(&cod, fst_p)?))
                    }
                    _ => Ok(None),
                }
            }
            Value::App(f, a) => {
                // Direct `W A B` fast path: avoids minting throwaway `W` level variables.
                if let Value::App(head, a_val) = f.as_ref() {
                    if matches!(head.as_ref(), Value::Prim(Prim::W)) {
                        return Ok(Some(Value::Sort(self.infer_w_value_sort(a_val, a, ctx)?)));
                    }
                }
                let Some(fty) = self.infer_value_type(f, ctx)? else {
                    return Ok(None);
                };
                let mut fuel = FUEL_LIMIT;
                match self.norm_head(&fty, ctx, &mut fuel)? {
                    Value::Pi { cod, .. } => {
                        let fresh = Value::Var(ctx.len());
                        let probe_cod = self.apply_closure(&cod, fresh)?;
                        let mut fuel_c = FUEL_LIMIT;
                        let probe_w = self.whnf(&probe_cod, &mut fuel_c)?;
                        if matches!(probe_w, Value::Sort(Sort::Type(_)) | Value::Meta { .. }) {
                            let mut fw = FUEL_LIMIT;
                            if let Value::App(head, a_val) = self.whnf(f, &mut fw)? {
                                let mut hf = FUEL_LIMIT;
                                if matches!(self.whnf(&head, &mut hf)?, Value::Prim(Prim::W)) {
                                    return Ok(Some(Value::Sort(
                                        self.infer_w_value_sort(&a_val, a, ctx)?,
                                    )));
                                }
                            }
                        }
                        Ok(Some(self.apply_closure(&cod, (**a).clone())?))
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn infer_w_value_sort(
        &mut self,
        a_val: &Value,
        b_val: &Value,
        ctx: &Ctx,
    ) -> Result<Sort, CheckError> {
        let sort_a = self.infer_sort_value(a_val, ctx)?;
        let mut ctx2 = ctx.clone();
        let fresh_ix = ctx2.len();
        let fresh_v = Value::Var(fresh_ix);
        ctx2.push(a_val.clone(), fresh_v.clone());
        let b_app = match b_val {
            Value::Lam { body, .. } => self.apply_closure(body, fresh_v)?,
            neutral => Value::App(Arc::new(neutral.clone()), Arc::new(fresh_v)),
        };
        let sort_b = self.infer_sort_value(&b_app, &ctx2)?;
        Ok(self.predicative_max(&sort_a, &sort_b))
    }

    /// Bottom-sort short-circuit for already-checked, meta-free neutrals:
    /// `*` is the unique minimum sort (and no `Sort` inhabits `*`), so when
    /// value-level type synthesis directly yields `*`, no unfolding can
    /// tighten the sort or reveal a `Sort` / non-type.
    fn try_fast_star_sort(&mut self, v: &Value, ctx: &Ctx) -> Result<bool, CheckError> {
        if !matches!(
            v,
            Value::Var(_)
                | Value::Global(_, _)
                | Value::App(_, _)
                | Value::Fst(_)
                | Value::Snd(_)
        ) || (!self.metas.is_empty() && contains_meta(v))
        {
            return Ok(false);
        }
        let ckpt = self.ucheckpoint();
        if let Some(tty) = self.infer_value_type(v, ctx)? {
            let mut fuel = FUEL_LIMIT;
            if matches!(self.norm_head(&tty, ctx, &mut fuel)?, Value::Sort(Sort::Star)) {
                return Ok(true);
            }
        }
        self.urollback(&ckpt);
        Ok(false)
    }

    pub(super) fn infer_sort_value(&mut self, v: &Value, ctx: &Ctx) -> Result<Sort, CheckError> {
        if self.try_fast_star_sort(v, ctx)? {
            return Ok(Sort::Star);
        }
        let mut fuel = FUEL_LIMIT;
        let w = self.norm_head(v, ctx, &mut fuel)?;
        match w {
            // Axioms: `* : Type0`; `Type(n) : Type(n+1)`; `Type(?a)` gets a
            // fresh successor with `?a < ?m` (no symbolic successors).
            Value::Sort(Sort::Star) => Ok(Sort::Type(Level::Const(0))),
            Value::Sort(Sort::Type(Level::Const(n))) => Ok(Sort::Type(Level::Const(
                n.checked_add(1)
                    .ok_or_else(|| CheckError::new("universe level overflow".to_string()))?,
            ))),
            Value::Sort(Sort::Type(Level::Var(a))) => {
                let m = self.fresh_level();
                self.urecord(Constraint::new(Level::Var(a), Rel::Lt, m));
                Ok(Sort::Type(m))
            }
            // `Void : *` and `Unit : *` (canonical small type formers).
            Value::Prim(p) if p.is_type_head() => Ok(Sort::Star),
            Value::Pi { name, dom, cod } => {
                let sdom = self.infer_sort_value(&dom, ctx)?;
                let mut ctx2 = ctx.clone();
                let fresh_ix = ctx2.len();
                let fresh_val = Value::Var(fresh_ix);
                ctx2.push_named(name.as_str(), (*dom).clone(), fresh_val.clone());
                let cod_v = self.apply_closure(&cod, fresh_val)?;
                let scod = self.infer_sort_value(&cod_v, &ctx2)?;
                Ok(self.pi_sort(&sdom, &scod))
            }
            Value::Sigma { name, dom, cod } => {
                let i = self.infer_sort_value(&dom, ctx)?;
                let mut ctx2 = ctx.clone();
                let fresh_ix = ctx2.len();
                let fresh_val = Value::Var(fresh_ix);
                ctx2.push_named(name.as_str(), (*dom).clone(), fresh_val.clone());
                let cod_v = self.apply_closure(&cod, fresh_val)?;
                let j = self.infer_sort_value(&cod_v, &ctx2)?;
                Ok(self.predicative_max(&i, &j))
            }
            Value::Either(a, b) => {
                let i = self.infer_sort_value(&a, ctx)?;
                let j = self.infer_sort_value(&b, ctx)?;
                Ok(self.predicative_max(&i, &j))
            }
            Value::Quotient(a, r) => {
                let i = self.infer_sort_value(&a, ctx)?;
                let j = self.quotient_cod_sort(&r, &a, ctx)?;
                Ok(self.predicative_max(&i, &j))
            }
            Value::Var(_)
            | Value::Global(_, _)
            | Value::App(_, _)
            | Value::Fst(_)
            | Value::Snd(_)
            | Value::Meta { .. } => {
                let tty = if !self.metas.is_empty() && contains_meta(&w) {
                    let mut fuel2 = FUEL_LIMIT;
                    let c = self.quote(ctx.len(), &w, &mut fuel2)?;
                    self.infer(&c, ctx)?
                } else {
                    match self.infer_value_type(&w, ctx)? {
                        Some(t) => t,
                        None => {
                            let mut fuel2 = FUEL_LIMIT;
                            let c = self.quote(ctx.len(), &w, &mut fuel2)?;
                            self.infer(&c, ctx)?
                        }
                    }
                };
                let mut fuel3 = FUEL_LIMIT;
                match self.norm_head(&tty, ctx, &mut fuel3)? {
                    Value::Sort(s) => Ok(s),
                    _ => Err(CheckError::new(format!(
                        "expected a type (in `*` or a `Type` level), got {} : {}",
                        self.fmt_val_in(v, ctx),
                        self.fmt_val_in(&tty, ctx),
                    ))),
                }
            }
            Value::Lam { .. } => Err(CheckError::new(format!(
                "term {} is a function, not a type",
                self.fmt_val_in(v, ctx),
            ))),
            Value::Prim(p) if p.is_callable_const() => Err(CheckError::new(format!(
                "term {} is a function, not a type",
                self.fmt_val_in(v, ctx),
            ))),
            Value::Inl(_)
            | Value::Inr(_)
            | Value::Prim(Prim::Pt)
            | Value::QuotMk(_)
            | Value::Pair(_, _) => Err(CheckError::new(format!(
                "term {} is a value, not a type",
                self.fmt_val_in(v, ctx),
            ))),
            Value::Prim(_) => unreachable!("all Prim variants handled above"),
        }
    }

    pub(super) fn is_type_value(&mut self, v: &Value, ctx: &Ctx) -> Result<Sort, CheckError> {
        if self.try_fast_star_sort(v, ctx)? {
            return Ok(Sort::Star);
        }
        let mut fuel = FUEL_LIMIT;
        if let Ok(Value::Sort(s)) = self.norm_head(v, ctx, &mut fuel) {
            if let Sort::Type(Level::Const(n)) = s {
                n.checked_add(1)
                    .ok_or_else(|| CheckError::new("universe level overflow".to_string()))?;
            }
            return Ok(s);
        }
        self.infer_sort_value(v, ctx)
    }

    pub(super) fn quot_rel_type(&mut self, a_v: &Value) -> Value {
        let sort = self.fresh_sort();
        Value::Pi {
            name: "_".to_string(),
            dom: Arc::new(a_v.clone()),
            cod: Closure::new(
                Env::from(vec![a_v.clone()]),
                Core::Pi {
                    name: "_".to_string(),
                    dom: Box::new(Core::Bound(1)),
                    cod: Arc::new(sort),
                },
            ),
        }
    }

    /// Syntactic check of a quotient relation `R` against `A -> A -> Type _`
    /// before evaluation/quoting can strip `Ann`/`Let`.
    pub(super) fn check_quot_rel(
        &mut self,
        a_v: &Value,
        r_core: &Core,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let rel_ty = self.quot_rel_type(a_v);
        self.check(r_core, &rel_ty, ctx).map_err(|e| {
            CheckError::new(format!(
                "quotient relation must be a binary family on the carrier (R : A -> A -> Type _): {e}"
            ))
        })
    }

    /// Validate a quotient relation and return its codomain level: `R` must
    /// check against `A -> A -> Type _` (lambdas via introduction, neutrals
    /// via inference+conversion), and the level is the sort of `R x y` for
    /// fresh `x y : A`.
    pub(super) fn quotient_cod_sort(
        &mut self,
        r_v: &Value,
        a_v: &Value,
        ctx: &Ctx,
    ) -> Result<Sort, CheckError> {
        // Syntactic `check_quot_rel` in `check_ty` already validated `R` on
        // syntax before evaluation. Only fall back to quote+check when `r_v`
        // contains an unsolved metavariable that may need constraint solving.
        if !self.metas.is_empty() && contains_meta(r_v) {
            let rel_ty = self.quot_rel_type(a_v);
            let mut fq = FUEL_LIMIT;
            let r_c = self.quote(ctx.len(), r_v, &mut fq)?;
            self.check(&r_c, &rel_ty, ctx).map_err(|e| {
                CheckError::new(format!(
                    "quotient relation must be a binary family on the carrier (R : A -> A -> Type _): {e}"
                ))
            })?;
        }
        // Level: sort of `R x y` for fresh `x1, x2 : A`.
        let mut ctx2 = ctx.clone();
        let x1 = Value::Var(ctx2.len());
        ctx2.push(a_v.clone(), x1.clone());
        let x2 = Value::Var(ctx2.len());
        ctx2.push(a_v.clone(), x2.clone());
        let app = Core::app(Core::app(Core::Bound(2), Core::Bound(1)), Core::Bound(0));
        let rxy = self.eval(&app, &Env::from(vec![r_v.clone(), x1, x2]))?;
        self.infer_sort_value(&rxy, &ctx2)
    }

    // -- inference ----------------------------------------------------------

    /// Register a fresh metavariable restricted to the distinct `Core::Bound`
    /// variables listed in `sp_c`, remapping `expected_ty` and binder types
    /// into that compact `origin_ctx`.
    pub(super) fn register_restricted_hole(
        &mut self,
        id: u32,
        span: Span,
        sp_c: &[Core],
        expected_ty: Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let mut orig_lvls = Vec::with_capacity(sp_c.len());
        let mut fwd_map = HashMap::with_capacity(sp_c.len());
        for (pos, arg) in sp_c.iter().enumerate() {
            let Core::Bound(ix) = arg else {
                return Err(CheckError::new(
                    "restricted hole spine must contain only bound variables".to_string(),
                ));
            };
            if *ix >= ctx.len() {
                return Err(CheckError::new(
                    "restricted hole spine index out of scope".to_string(),
                ));
            }
            let orig_lvl = ctx.len() - 1 - *ix;
            if fwd_map.contains_key(&orig_lvl) {
                return Err(CheckError::new(
                    "restricted hole spine contains duplicate variable".to_string(),
                ));
            }
            orig_lvls.push(orig_lvl);
            fwd_map.insert(orig_lvl, Value::Var(pos));
        }

        // Build `clean_map`: map included levels to compact `octx` levels and
        // scrub dead unused closure-env levels to `Pt` so `free_levels_value`
        // inside `solve_meta` never spuriously postpones on them.
        let mut clean_map = fwd_map.clone();
        for l in 0..ctx.len() {
            clean_map.entry(l).or_insert(Value::Prim(Prim::Pt));
        }

        let mut octx = Ctx::default();
        for (pos, &orig_lvl) in orig_lvls.iter().enumerate() {
            let Some(Some(orig_ty)) = ctx.types.get(orig_lvl) else {
                return Err(CheckError::new(
                    "restricted hole spine references untyped binder".to_string(),
                ));
            };
            let mut lvs = Vec::new();
            used_free_levels_value(orig_ty, &mut lvs);
            if lvs.iter().any(|l| !fwd_map.contains_key(l)) {
                return Err(CheckError::new(
                    "restricted hole binder type depends on excluded local".to_string(),
                ));
            }
            let name = ctx.names.get(orig_lvl).map(|s| s.as_str()).unwrap_or("_");
            octx.push_named(name, subst_vars_value(orig_ty, &clean_map), Value::Var(pos));
        }

        let mut exp_lvs = Vec::new();
        used_free_levels_value(&expected_ty, &mut exp_lvs);
        if exp_lvs.iter().any(|l| !fwd_map.contains_key(l)) {
            return Err(CheckError::new(
                "restricted hole expected type depends on excluded local".to_string(),
            ));
        }
        let remapped_ty = subst_vars_value(&expected_ty, &clean_map);

        let mut fuel = FUEL_LIMIT;
        let is_unit = matches!(
            self.norm_head(&remapped_ty, &octx, &mut fuel)?,
            Value::Prim(Prim::Unit)
        );
        let assigned = is_unit.then(|| MetaSolution {
            params: (0..octx.len()).collect(),
            body: Value::Prim(Prim::Pt),
        });
        self.metas.insert(
            id,
            MetaEntry {
                span,
                ty: Some(remapped_ty),
                origin_len: octx.len(),
                origin_ctx: Some(octx),
                assigned,
            },
        );
        Ok(())
    }

    pub(super) fn infer(&mut self, term: &Core, ctx: &Ctx) -> Result<Value, CheckError> {
        match term {
            Core::Bound(ix) => {
                if *ix >= ctx.len() {
                    return Err(CheckError::new(format!("stuck de Bruijn index {ix}")));
                }
                ctx.types[ctx.len() - 1 - ix].clone().ok_or_else(|| {
                    CheckError::new(format!("untyped variable at de Bruijn index {ix}"))
                })
            }
            Core::Global(g, inst) => {
                self.instantiate_global_constraints(*g, inst)?;
                let scheme = self.gschemes.get(*g).expect("validated above");
                let ty = self
                    .gtypes
                    .get(*g)
                    .and_then(|o| o.as_ref())
                    .ok_or_else(|| CheckError::new(format!("unknown global g{g}")))?;
                if scheme.vars.is_empty() {
                    Ok(ty.clone())
                } else {
                    let map: HashMap<u32, Level> = scheme
                        .vars
                        .iter()
                        .copied()
                        .zip(inst.iter().copied())
                        .collect();
                    Ok(subst_level_value(ty, &map))
                }
            }
            Core::Sort(Sort::Star) => Ok(Value::Sort(Sort::Type(Level::Const(0)))), // `* : Type0`
            // Every level has a type one up (axioms live in `infer_sort_value`
            // on values; here on syntax the concrete successor is direct).
            Core::Sort(Sort::Type(Level::Const(n))) => Ok(Value::Sort(Sort::Type(Level::Const(
                n.checked_add(1)
                    .ok_or_else(|| CheckError::new("universe level overflow".to_string()))?,
            )))),
            Core::Sort(Sort::Type(Level::Var(a))) => {
                // `Type(?a)` as a term: fresh successor with `?a < ?m`.
                let m = self.fresh_level();
                self.urecord(Constraint::new(Level::Var(*a), Rel::Lt, m));
                Ok(Value::Sort(Sort::Type(m)))
            }
            Core::Prim(Prim::Void | Prim::Unit) => Ok(Value::Sort(Sort::Star)),
            // `()` infers unambiguously (no parameters, unlike pairs/sums).
            Core::Prim(Prim::Pt) => Ok(Value::Prim(Prim::Unit)),
            Core::Prim(Prim::W) => Ok(self.w_type()?),
            Core::Prim(p) => Ok(eval_prim_type(*p, &mut || {
                Core::Sort(Sort::Type(self.levels.fresh_level()))
            })
            .expect("callable primitive constant has a type")?),
            Core::Either { .. } => {
                // `infer_sort` already validated well-formedness; the
                // Either's type is its (predicative) formation sort.
                let s = self.infer_sort(term, ctx)?;
                Ok(Value::Sort(s))
            }
            Core::Quotient { .. } => {
                // Same: the quotient's type is its (predicative) formation
                // sort (`infer_sort` validated carrier, relation shape, max).
                let s = self.infer_sort(term, ctx)?;
                Ok(Value::Sort(s))
            }
            Core::QuotMk(_) => Err(CheckError::new(format!(
                "cannot infer type of {}: `quot_mk` needs a known quotient type — \
                 annotate it (e.g. `(quot_mk a : Q)`)",
                self.fmt_core_in(term, ctx),
            ))),
            Core::Inl(_) | Core::Inr(_) => Err(CheckError::new(format!(
                "cannot infer type of {}: `inl`/`inr` need a known sum type — \
                 annotate it (e.g. `(inl a : S)` or `let X : S = inl a in ...`)",
                self.fmt_core_in(term, ctx),
            ))),
            Core::Pi { .. } => {
                // `infer_sort` already validated well-formedness; the Pi's
                // type is the sort it computed.
                let s = self.infer_sort(term, ctx)?;
                Ok(Value::Sort(s))
            }
            Core::Sigma { .. } => {
                // Same: the Sigma's type is its (predicative) formation sort.
                let s = self.infer_sort(term, ctx)?;
                Ok(Value::Sort(s))
            }
            Core::Pair(_, _) => Err(CheckError::new(format!(
                "cannot infer type of {}: `(a, b)` is a pair value only \
                 (use `and` for product types) — annotate it \
                 (e.g. `((a, b) : S)` or `let X : S = (a, b) in ...`)",
                self.fmt_core_in(term, ctx),
            ))),
            Core::Fst(p) => self.infer_fst(p, ctx),
            Core::Snd(p) => self.infer_snd(p, ctx),
            Core::Lam { .. } => Err(CheckError::new(format!(
                "cannot infer type of {} (lambda needs an annotation)",
                self.fmt_core_in(term, ctx),
            ))),
            Core::Hole { id, span, spine } => {
                // Re-encounter (e.g. quote-then-infer of a type containing an
                // elaborated hole): resolve the same unknown, instantiating its
                // recorded type along the occurrence spine (or current context
                // values when bare). First contact in infer position has no
                // expected type to synthesize from — annotate it.
                let entry = self.metas.get(id).cloned();
                let Some(e) = entry else {
                    return Err(CheckError::new(format!(
                        "cannot infer type of `_` (at {}) — annotate it (the elaborator can only fill holes against a known expected type)",
                        self.hole_loc(*span),
                    )));
                };
                let Some(ty) = e.ty else {
                    return Err(CheckError::new(format!(
                        "cannot infer type of `_` (at {}) — annotate it (the elaborator can only fill holes against a known expected type)",
                        self.hole_loc(*span),
                    )));
                };
                match spine {
                    Some(sp_c) => {
                        let Some(octx) = e.origin_ctx else {
                            if !sp_c.is_empty() {
                                return Err(CheckError::new(format!(
                                    "hole `_` at {} cannot validate spine without creation context",
                                    self.hole_loc(*span),
                                )));
                            }
                            return Ok(ty);
                        };
                        if sp_c.len() < octx.len() {
                            return Err(CheckError::new(format!(
                                "hole `_` at {} spine length mismatch (expected {}, got {})",
                                self.hole_loc(*span),
                                octx.len(),
                                sp_c.len(),
                            )));
                        }
                        let mut map = HashMap::new();
                        for (j, arg_c) in sp_c.iter().take(octx.len()).enumerate() {
                            let Some(orig_ty_j) = octx.types.get(j).and_then(|o| o.as_ref()) else {
                                return Err(CheckError::new(format!(
                                    "hole `_` at {} missing binder type at position {j}",
                                    self.hole_loc(*span),
                                )));
                            };
                            let expected_j = subst_vars_value(orig_ty_j, &map);
                            self.check(arg_c, &expected_j, ctx)?;
                            let v = self.eval(arg_c, &ctx.values)?;
                            if let Some(orig_v) = octx.values.get(j) {
                                if !matches!(orig_v, Value::Var(k) if *k == j) {
                                    let expected_v = subst_vars_value(orig_v, &map);
                                    if self.unify_inner(
                                        &v,
                                        &expected_v,
                                        Some(&expected_j),
                                        ctx,
                                        ctx.len(),
                                    )? == UOut::Mismatch
                                    {
                                        return Err(CheckError::new(format!(
                                            "hole `_` at {} spine argument {j} does not match let-bound definition",
                                            self.hole_loc(*span),
                                        )));
                                    }
                                }
                            }
                            map.insert(j, v);
                        }
                        Ok(subst_vars_value(&ty, &map))
                    }
                    None => {
                        let o_len = e
                            .origin_ctx
                            .as_ref()
                            .map(|c| c.len())
                            .unwrap_or(e.origin_len);
                        if o_len <= ctx.values.len() {
                            let mut map = HashMap::new();
                            for (j, v) in ctx.values.truncate_to(o_len).to_vec().into_iter().enumerate() {
                                if !matches!(v, Value::Var(k) if k == j) {
                                    map.insert(j, v);
                                }
                            }
                            Ok(subst_vars_value(&ty, &map))
                        } else {
                            Ok(ty)
                        }
                    }
                }
            }
            Core::App(f, a) => {
                let fty = self.infer(f, ctx)?;
                let mut fuel = FUEL_LIMIT;
                let w = self.norm_head(&fty, ctx, &mut fuel)?;
                match w {
                    Value::Pi { dom, cod, .. } => {
                        // Full `W A B` spine: `W A` always lands in `Type(?m)` (never `*`),
                        // so only probe when `f`'s codomain is `Sort::Type(_)` or a `Meta`,
                        // avoiding unfolding `*`-valued families on every application.
                        let fresh = Value::Var(ctx.len());
                        let probe_cod = self.apply_closure(&cod, fresh)?;
                        let mut fuel_c = FUEL_LIMIT;
                        let probe_w = self.whnf(&probe_cod, &mut fuel_c)?;
                        if matches!(probe_w, Value::Sort(Sort::Type(_)) | Value::Meta { .. }) {
                            if let Some(ty) = self.infer_w_app(f, a, ctx)? {
                                return Ok(ty);
                            }
                        }
                        self.check(a, &dom, ctx)?;
                        let av = self.eval(a, &ctx.values)?;
                        let cod_v = self.apply_closure(&cod, av)?;
                        // Keep global aliases in the codomain folded (`apply_closure`
                        // already beta/iota-reduces); downstream head checks run `whnf`.
                        Ok(cod_v)
                    }
                    _ => Err(CheckError::new(format!(
                        "head {} has non-function type {} (in application {})",
                        self.fmt_core_in(f, ctx),
                        self.fmt_val_in(&fty, ctx),
                        self.fmt_core_in(term, ctx),
                    ))),
                }
            }
            Core::Let {
                name,
                ann,
                val,
                body,
            } => {
                let mut ctx2 = ctx.clone();
                // `let x : A = v in b`: check `A`, check `v` against it.
                // `let x = v in b` / `let x : _ = v in b`: infer `v`'s type.
                let ann_v: Value = match ann {
                    Some(a) if !matches!(a.as_ref(), Core::Hole { .. }) => {
                        let av = self.check_ty(a, ctx)?;
                        self.is_type_value(&av, ctx)?;
                        self.check(val, &av, ctx)?;
                        av
                    }
                    _ => self.infer(val, ctx)?,
                };
                let val_v = self.eval(val, &ctx.values)?;
                ctx2.push_named(name, ann_v, val_v);
                self.infer_under(body, &ctx2)
            }
            Core::Ann(e, t) => {
                let t_v = self.check_ty(t, ctx)?;
                self.is_type_value(&t_v, ctx)?;
                self.check(e, &t_v, ctx)?;
                Ok(t_v)
            }
        }
    }

    /// `infer` for a term that lives under an already-extended `ctx`.
    pub(super) fn infer_under(&mut self, term: &Core, ctx: &Ctx) -> Result<Value, CheckError> {
        // Same as `infer` but the context is already extended. Since `infer`
        // takes `ctx` explicitly, this is just an alias for clarity.
        self.infer(term, ctx)
    }

    /// Validate a term that is not needed for the result type of a
    /// projection. Check-only introductions are accepted when their payloads
    /// are inferable: a pair can be typed at a constant Sigma, an injection
    /// at a sum with `Void` on the other side, and `quot_mk` at a trivial
    /// quotient. Lambdas still need an annotation (no domain to infer).
    pub(super) fn check_inferable(&mut self, t: &Core, ctx: &Ctx) -> Result<(), CheckError> {
        match t {
            Core::Pair(a, b) => {
                self.check_inferable(a, ctx)?;
                self.check_inferable(b, ctx)
            }
            Core::Inl(a) | Core::Inr(a) | Core::QuotMk(a) => self.check_inferable(a, ctx),
            _ => {
                self.infer(t, ctx)?;
                Ok(())
            }
        }
    }

    /// Type of `fst p`: the Sigma's domain. Two cases:
    /// (i) `p` is syntactically a pair (avoids the ambiguity error);
    /// (ii) `p`'s type unfolds to a Sigma (ordinary term-level).
    /// Deliberately NO case for sort-typed `p`: pairs are values only, so
    /// projecting a type is always an error.
    pub(super) fn infer_fst(&mut self, p: &Core, ctx: &Ctx) -> Result<Value, CheckError> {
        if let Core::Pair(a, b) = p {
            let ty = self.infer(a, ctx)?;
            self.check_inferable(b, ctx)?;
            return Ok(ty);
        }
        let pty = self.infer(p, ctx)?;
        let mut fuel = FUEL_LIMIT;
        match self.norm_head(&pty, ctx, &mut fuel)? {
            Value::Sigma { dom, .. } => Ok((*dom).clone()),
            _ => Err(CheckError::new(format!(
                "fst expects a pair value; {} has type {}",
                self.fmt_core_in(p, ctx),
                self.fmt_val_in(&pty, ctx),
            ))),
        }
    }

    /// Type of `snd p`: the Sigma's codomain with `fst p` substituted.
    /// Same two cases (and same deliberate omission) as `infer_fst`.
    pub(super) fn infer_snd(&mut self, p: &Core, ctx: &Ctx) -> Result<Value, CheckError> {
        if let Core::Pair(a, b) = p {
            let ty = self.infer(b, ctx)?;
            self.check_inferable(a, ctx)?;
            return Ok(ty);
        }
        let pty = self.infer(p, ctx)?;
        let mut fuel = FUEL_LIMIT;
        match self.norm_head(&pty, ctx, &mut fuel)? {
            Value::Sigma { cod, .. } => {
                let fst_v = self.eval(&Core::Fst(Box::new(p.clone())), &ctx.values)?;
                self.apply_closure(&cod, fst_v).map_err(CheckError::from)
            }
            _ => Err(CheckError::new(format!(
                "snd expects a pair value; {} has type {}",
                self.fmt_core_in(p, ctx),
                self.fmt_val_in(&pty, ctx),
            ))),
        }
    }

    /// Result type of a complete `W A B` application: `Type(max(sort(A),
    /// sort(B fresh)))` via `predicative_max` (computed when the actuals are
    /// concrete, floating only under genuine ambiguity). Returns `None` for
    /// non-`W` spines (including partial `W A`, which elaborates generically).
    /// `A` was already validated by the inner application; `B` is checked
    /// here against `(A -> Type(?b))` so its actual codomain bounds `?b`.
    pub(super) fn infer_w_app(
        &mut self,
        f: &Core,
        b_core: &Core,
        ctx: &Ctx,
    ) -> Result<Option<Value>, CheckError> {
        let fv = self.eval(f, &ctx.values)?;
        let mut fuel = FUEL_LIMIT;
        let hw = self.whnf(&fv, &mut fuel)?;
        // Exactly one collected argument (`A`); head must be bare `W`
        // (possibly global-aliased — unfolded above).
        let a_val = match hw {
            Value::App(head, a) => {
                let mut hf = FUEL_LIMIT;
                match self.whnf(&head, &mut hf)? {
                    Value::Prim(Prim::W) => Arc::unwrap_or_clone(a),
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let sort_a = self.infer_sort_value(&a_val, ctx)?;
        let lb = self.fresh_level();
        let pi_b = Value::Pi {
            name: "_".to_string(),
            dom: Arc::new(a_val.clone()),
            cod: Closure::new(ctx.values.clone(), Core::Sort(Sort::Type(lb))),
        };
        self.check(b_core, &pi_b, ctx)?;
        // `B`'s actual codomain level at a fresh point (closure-apply for
        // lambdas, stuck application otherwise — both sort-fine).
        let b_val = self.eval(b_core, &ctx.values)?;
        let mut ctx2 = ctx.clone();
        let fresh_ix = ctx2.len();
        let fresh = Value::Var(fresh_ix);
        ctx2.push(a_val, fresh.clone());
        let b_app = match b_val {
            Value::Lam { body, .. } => self.apply_closure(&body, fresh)?,
            neutral => Value::App(Arc::new(neutral), Arc::new(fresh)),
        };
        let sort_b = self.infer_sort_value(&b_app, &ctx2)?;
        Ok(Some(Value::Sort(self.predicative_max(&sort_a, &sort_b))))
    }

    // -- checking -----------------------------------------------------------

    pub(super) fn check(
        &mut self,
        val: &Core,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        // Ascriptions verify like inference does: the annotation must be a
        // type, the value must check against it, and it must agree with the
        // ambient expectation. (Stripping the annotation unchecked accepts
        // false claims like `(() : Void)`.)
        if let Core::Ann(e, t) = val {
            let t_v = self.check_ty(t, ctx)?;
            self.is_type_value(&t_v, ctx)?;
            self.check(e, &t_v, ctx)?;
            return self.expect_conv(&t_v, expected, ctx, val);
        }
        // Holes elaborate against the expected type (synthesis or deferral).
        // Quoted holes with an explicit occurrence spine already have a
        // recorded type; check them via `infer` + `expect_conv` without
        // mutating their entry. Fresh restricted-scope holes (e.g. speculative
        // forced dot-pattern inference) register against the given spine.
        if let Core::Hole { id, span, spine } = val {
            if let Some(sp_c) = spine {
                if !self.metas.contains_key(id) {
                    return self.register_restricted_hole(*id, *span, sp_c, expected.clone(), ctx);
                }
                let inferred = self.infer(val, ctx)?;
                return self.expect_conv(&inferred, expected, ctx, val);
            }
            return self.check_hole(*id, *span, expected, ctx);
        }
        // Lets in value position: check items, then tail (never just unfold).
        if let Core::Let {
            name,
            ann,
            val: v,
            body,
        } = val
        {
            return self.check_let(name, ann, v, body, Some(expected), ctx);
        }
        // Lambdas against Pi (introduce a fresh var).
        if let Core::Lam { name, body } = val {
            let mut fuel = FUEL_LIMIT;
            let w = self.norm_head(expected, ctx, &mut fuel)?;
            match w {
                Value::Pi {
                    name: pi_name,
                    dom,
                    cod,
                } => {
                    let mut ctx2 = ctx.clone();
                    let fresh_ix = ctx2.len();
                    let fresh = Value::Var(fresh_ix);
                    let binder = if name != "_" && !name.is_empty() {
                        name.as_str()
                    } else {
                        pi_name.as_str()
                    };
                    ctx2.push_named(binder, (*dom).clone(), fresh.clone());
                    let cod_v = self.apply_closure(&cod, fresh)?;
                    // `body` is under one binder; check it in ctx2.
                    return self.check(body, &cod_v, &ctx2);
                }
                _ => {
                    return Err(CheckError::new(format!(
                        "lambda {} does not fit non-function type {}",
                        self.fmt_core_in(val, ctx),
                        self.fmt_val_in(expected, ctx),
                    )));
                }
            }
        }
        // Pairs against Sigma only (values only — use `and` for types).
        if let Core::Pair(a, b) = val {
            return self.check_pair(a, b, expected, ctx);
        }
        // Injections against sums (payload against the matching side).
        if let Core::Inl(a) = val {
            return self.check_inject(a, true, expected, ctx);
        }
        if let Core::Inr(b) = val {
            return self.check_inject(b, false, expected, ctx);
        }
        // Quotient introduction against a known quotient (payload against
        // the carrier; the relation is irrelevant here, like the other side).
        if let Core::QuotMk(a) = val {
            return self.check_quot_mk(a, expected, ctx);
        }
        match val {
            Core::App(_, _)
            | Core::Bound(_)
            | Core::Global(_, _)
            | Core::Fst(_)
            | Core::Snd(_)
            | Core::Prim(Prim::EitherRect | Prim::Pt) => {
                let inferred = self.infer(val, ctx)?;
                let ckpt = self.ucheckpoint();
                match self.expect_conv(&inferred, expected, ctx, val) {
                    Ok(()) => return Ok(()),
                    Err(e) => {
                        let mut fuel_inf = FUEL_LIMIT;
                        let inferred_is_sort = matches!(
                            self.norm_head(&inferred, ctx, &mut fuel_inf)?,
                            Value::Sort(_)
                        );
                        let mut fuel_exp = FUEL_LIMIT;
                        match self.norm_head(expected, ctx, &mut fuel_exp)? {
                            Value::Sort(s)
                                if !contains_meta(&inferred)
                                    && (!inferred_is_sort || !contains_meta_core(val)) =>
                            {
                                self.urollback(&ckpt);
                                let actual = self.infer_sort(val, ctx)?;
                                return self.require_sort_le(&actual, &s).map_err(|_| {
                                    CheckError::new(format!(
                                        "{} : {}, but expected a type in {} (large type in small universe)",
                                        self.fmt_core_in(val, ctx),
                                        actual,
                                        s,
                                    ))
                                });
                            }
                            _ => {}
                        }
                        return Err(e);
                    }
                }
            }
            _ => {}
        }
        let mut fuel = FUEL_LIMIT;
        let exp = self.norm_head(expected, ctx, &mut fuel)?;
        match &exp {
            Value::Sort(s) => {
                let actual = self.infer_sort(val, ctx)?;
                self.require_sort_le(&actual, s).map_err(|_| {
                    CheckError::new(format!(
                        "{} : {}, but expected a type in {} (large type in small universe)",
                        self.fmt_core_in(val, ctx),
                        actual,
                        s,
                    ))
                })
            }
            _ => {
                let inferred = self.infer(val, ctx).map_err(|e| {
                    CheckError::new(format!(
                        "{} :! {} ({e})",
                        self.fmt_core_in(val, ctx),
                        self.fmt_val_in(expected, ctx),
                    ))
                })?;
                self.expect_conv(&inferred, expected, ctx, val)
            }
        }
    }

    pub(super) fn expect_conv(
        &mut self,
        inferred: &Value,
        expected: &Value,
        ctx: &Ctx,
        val: &Core,
    ) -> Result<(), CheckError> {
        let zi = self
            .zonk_value(inferred)
            .unwrap_or_else(|_| inferred.clone());
        let ze = self
            .zonk_value(expected)
            .unwrap_or_else(|_| expected.clone());
        let (inferred, expected) = (&zi, &ze);
        if let (Value::Sort(a), Value::Sort(b)) = (whnfed(inferred, self), whnfed(expected, self)) {
            if self.require_sort_le(&a, &b).is_ok() {
                return Ok(());
            }
        }
        let ucons_snapshot = self.ucons.len();
        match self.subsumes(inferred, expected, ctx) {
            Ok(true) => return Ok(()),
            Ok(false) => self.ucons.truncate(ucons_snapshot),
            Err(e) => return Err(e),
        }
        let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
        self.unify(inferred, expected, Some(&sort_ty), ctx, val)
    }

    pub(super) fn subsumes(
        &mut self,
        inferred: &Value,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<bool, CheckError> {
        let mut fuel = FUEL_LIMIT;
        let wi = self.norm_head(inferred, ctx, &mut fuel)?;
        let mut fuel2 = FUEL_LIMIT;
        let we = self.norm_head(expected, ctx, &mut fuel2)?;
        match (wi, we) {
            (Value::Sort(a), Value::Sort(b)) => Ok(self.require_sort_le(&a, &b).is_ok()),
            (
                Value::Pi {
                    name: n1,
                    dom: d1,
                    cod: c1,
                },
                Value::Pi {
                    name: n2,
                    dom: d2,
                    cod: c2,
                },
            ) => {
                if !self.subsumes(&d2, &d1, ctx)? {
                    return Ok(false);
                }
                let mut ctx2 = ctx.clone();
                let fresh_ix = ctx2.len();
                let fresh = Value::Var(fresh_ix);
                let binder = if n2 != "_" && !n2.is_empty() {
                    n2.as_str()
                } else {
                    n1.as_str()
                };
                // Bind `fresh` at the subtype `d2` (the caller's argument type),
                // NOT the supertype `d1`, so codomain conversion cannot assume
                // small-predicate PMCT eta on a large-domain argument.
                ctx2.push_named(binder, (*d2).clone(), fresh.clone());
                let v1 = self.apply_closure(&c1, fresh.clone())?;
                let v2 = self.apply_closure(&c2, fresh)?;
                self.subsumes(&v1, &v2, &ctx2)
            }
            (wi, we) => {
                if contains_meta(&wi) || contains_meta(&we) {
                    return Ok(false);
                }
                let mut fuel3 = FUEL_LIMIT;
                let mut var_types = ctx.conv_types(ctx.len());
                match self.conv_type(ctx.len(), &wi, &we, &mut var_types, &mut fuel3) {
                    Ok(b) => Ok(b),
                    Err(e) => Err(CheckError::from(e)),
                }
            }
        }
    }

    pub(super) fn check_pair(
        &mut self,
        a: &Core,
        b: &Core,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let mut fuel = FUEL_LIMIT;
        let exp = self.norm_head(expected, ctx, &mut fuel)?;
        match &exp {
            Value::Sigma { dom, cod, .. } => {
                let (dom, cod) = (dom.clone(), cod.clone());
                self.check(a, &dom, ctx)?;
                let av = self.eval(a, &ctx.values)?;
                let tail = self.apply_closure(&cod, av)?;
                self.check(b, &tail, ctx)
            }
            _ => {
                let pair = Core::Pair(Box::new(a.clone()), Box::new(b.clone()));
                match self.infer(&pair, ctx) {
                    Err(e) => Err(e),
                    Ok(_) => Err(CheckError::new(format!(
                        "({}, {}) :! {} (pair fits Sigma only)",
                        self.fmt_core_in(a, ctx),
                        self.fmt_core_in(b, ctx),
                        self.fmt_val_in(expected, ctx),
                    ))),
                }
            }
        }
    }

    pub(super) fn check_inject(
        &mut self,
        payload: &Core,
        is_left: bool,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let mut fuel = FUEL_LIMIT;
        let exp = self.norm_head(expected, ctx, &mut fuel)?;
        match &exp {
            Value::Either(l, r) => {
                let side = if is_left { l } else { r };
                self.check(payload, side, ctx)
            }
            _ => {
                let inj = if is_left {
                    Core::Inl(Box::new(payload.clone()))
                } else {
                    Core::Inr(Box::new(payload.clone()))
                };
                let inferred = self.infer(&inj, ctx).map_err(|e| {
                    CheckError::new(format!(
                        "{} :! {} ({e})",
                        self.fmt_core_in(&inj, ctx),
                        self.fmt_val_in(expected, ctx),
                    ))
                })?;
                self.expect_conv(&inferred, expected, ctx, &inj)
            }
        }
    }

    pub(super) fn check_quot_mk(
        &mut self,
        payload: &Core,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let mut fuel = FUEL_LIMIT;
        let exp = self.norm_head(expected, ctx, &mut fuel)?;
        match &exp {
            Value::Quotient(dom, _) => self.check(payload, dom, ctx),
            _ => {
                let qmk = Core::QuotMk(Box::new(payload.clone()));
                let inferred = self.infer(&qmk, ctx).map_err(|e| {
                    CheckError::new(format!(
                        "{} :! {} ({e})",
                        self.fmt_core_in(&qmk, ctx),
                        self.fmt_val_in(expected, ctx),
                    ))
                })?;
                self.expect_conv(&inferred, expected, ctx, &qmk)
            }
        }
    }

    pub(super) fn check_let(
        &mut self,
        name: &str,
        ann: &Option<Box<Core>>,
        val: &Core,
        body: &Core,
        expected: Option<&Value>,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let ann_v: Value = match ann {
            Some(a) if !matches!(a.as_ref(), Core::Hole { .. }) => {
                let av = self.check_ty(a, ctx)?;
                self.is_type_value(&av, ctx)?;
                self.check(val, &av, ctx)?;
                av
            }
            _ => self.infer(val, ctx)?,
        };
        let val_v = self.eval(val, &ctx.values)?;
        let mut ctx2 = ctx.clone();
        ctx2.push_named(name, ann_v, val_v);
        match expected {
            Some(exp) => self.check(body, exp, &ctx2),
            None => {
                self.infer(body, &ctx2)?;
                Ok(())
            }
        }
    }
}
