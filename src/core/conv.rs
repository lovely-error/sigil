//! Type-directed NbE conversion, value type synthesis, and PMCT eta.

use super::eval::{eval, EvalCtx};
#[cfg(test)]
use super::ir::no_metas;
use super::ir::{
    Core, Env, EvalError, GlobalVals, MetaLookup, Prim, Value, DEPTH_LIMIT, EVAL_DEPTH_LIMIT,
};
use super::prim::prim_conv_type;
use super::rewrite::{
    eval_rule_rhs, try_match_rule_capture, RewriteHead, RewriteRule, RuleMatchCapture,
    SortFamilyGuard, WildEqGuard,
};
use super::subst::subst_level_core;
use crate::levels::{Constraint, Level, Rel, Sort};
use crate::meta::{contains_meta, free_levels_value};
use std::sync::Arc;

/// Maximum nesting depth for recursive endpoint checks inside `is_pmct_eta_type`.
/// Sequential PMCT transport chains do not decrement this budget.
pub const PMCT_NESTING_LIMIT: u8 = 8;

/// Maximum nesting depth for runtime guard verification inside guarded rewrite rules.
pub const RW_GUARD_NESTING_LIMIT: u8 = 8;

/// O(1) structural/pointer equality on `Arc`-shared `Value`s.
/// Returns `false` for `Meta` so unsolved holes always route through unification.
fn val_shallow_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Var(x), Value::Var(y)) => x == y,
        (Value::Sort(x), Value::Sort(y)) => x == y,
        (Value::Prim(x), Value::Prim(y)) => x == y,
        (Value::Global(g1, i1), Value::Global(g2, i2)) => g1 == g2 && i1 == i2,
        (Value::App(f1, a1), Value::App(f2, a2))
        | (Value::Pair(f1, a1), Value::Pair(f2, a2))
        | (Value::Either(f1, a1), Value::Either(f2, a2))
        | (Value::Quotient(f1, a1), Value::Quotient(f2, a2)) => {
            Arc::ptr_eq(f1, f2) && Arc::ptr_eq(a1, a2)
        }
        (Value::Inl(a1), Value::Inl(a2))
        | (Value::Inr(a1), Value::Inr(a2))
        | (Value::Fst(a1), Value::Fst(a2))
        | (Value::Snd(a1), Value::Snd(a2))
        | (Value::QuotMk(a1), Value::QuotMk(a2)) => Arc::ptr_eq(a1, a2),
        (
            Value::Pi {
                dom: d1, cod: c1, ..
            },
            Value::Pi {
                dom: d2, cod: c2, ..
            },
        )
        | (
            Value::Sigma {
                dom: d1, cod: c1, ..
            },
            Value::Sigma {
                dom: d2, cod: c2, ..
            },
        ) => Arc::ptr_eq(d1, d2) && c1.ptr_eq(c2),
        (Value::Lam { body: b1, .. }, Value::Lam { body: b2, .. }) => b1.ptr_eq(b2),
        _ => false,
    }
}

fn is_type_head_shape(v: &Value) -> bool {
    match v {
        Value::Sort(_)
        | Value::Pi { .. }
        | Value::Sigma { .. }
        | Value::Either(_, _)
        | Value::Quotient(_, _)
        | Value::Var(_)
        | Value::Global(_, _)
        | Value::App(_, _)
        | Value::Fst(_)
        | Value::Snd(_) => true,
        Value::Prim(p) => p.is_type_head(),
        _ => false,
    }
}

/// Outcome of the delta-lazy global-head conversion pre-pass.
enum DeltaEq {
    Equal,
    /// Neither side took a delta step — caller normalizes the original `&Value`s
    /// directly without extra cloning.
    Unchanged,
    /// At least one delta step fired; caller continues normalizing these values.
    Reduced(Value, Value),
}

fn is_delta_lazy_candidate(v: &Value) -> bool {
    let mut cur = v;
    let mut applied = false;
    while let Value::App(f, _) = cur {
        applied = true;
        cur = f.as_ref();
    }
    match cur {
        Value::Global(_, _) | Value::Meta { .. } => true,
        Value::Lam { .. } => applied,
        _ => false,
    }
}

fn split_global_spine(v: &Value) -> Option<(usize, &[Level], Vec<&Value>)> {
    let mut cur = v;
    let mut args: Vec<&Value> = Vec::new();
    while let Value::App(f, a) = cur {
        args.push(a.as_ref());
        cur = f.as_ref();
    }
    match cur {
        Value::Global(g, inst) => {
            args.reverse();
            Some((*g, inst.as_slice(), args))
        }
        _ => None,
    }
}

/// Shared context for type-directed NbE conversion (`globals`, metavariable
/// lookup, fuel budget, collected universe constraints, PMCT eta budget, and
/// guarded-rewrite verification budget).
pub struct ConvCtx<'a> {
    pub globals: &'a GlobalVals,
    pub metas: MetaLookup<'a>,
    pub fuel: &'a mut u32,
    pub ucs: &'a mut Vec<Constraint>,
    pub pmct_budget: u8,
    pub rw_budget: u8,
}

impl<'a> ConvCtx<'a> {
    pub fn new(
        globals: &'a GlobalVals,
        metas: MetaLookup<'a>,
        fuel: &'a mut u32,
        ucs: &'a mut Vec<Constraint>,
        allow_pmct: bool,
    ) -> Self {
        Self::with_budgets(
            globals,
            metas,
            fuel,
            ucs,
            if allow_pmct { PMCT_NESTING_LIMIT } else { 0 },
            RW_GUARD_NESTING_LIMIT,
        )
    }

    fn with_budgets(
        globals: &'a GlobalVals,
        metas: MetaLookup<'a>,
        fuel: &'a mut u32,
        ucs: &'a mut Vec<Constraint>,
        pmct_budget: u8,
        rw_budget: u8,
    ) -> Self {
        Self {
            globals,
            metas,
            fuel,
            ucs,
            pmct_budget,
            rw_budget,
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

    pub fn is_pmct_eta_type(
        &mut self,
        ty: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT || self.pmct_budget == 0 || contains_meta(ty) {
            return Ok(false);
        }
        let wty = self.eval_ctx().whnf(ty)?;
        if contains_meta(&wty) || (!matches!(wty, Value::Pi { .. }) && !may_be_pmct(&wty)) {
            return Ok(false);
        }
        let mut local_ucs = Vec::new();
        let eq = {
            let mut sub = ConvCtx::with_budgets(
                self.globals,
                self.metas,
                self.fuel,
                &mut local_ucs,
                self.pmct_budget - 1,
                self.rw_budget,
            );
            sub.is_pmct_eta_type_inner(&wty, level, var_types, depth)?
        };
        if eq {
            self.ucs.extend(local_ucs);
        }
        Ok(eq)
    }

    fn is_pmct_eta_type_inner(
        &mut self,
        wty: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        let ty = if may_be_pmct(wty) {
            self.norm_for_conv(wty, level, var_types, depth + 1)?
        } else {
            wty.clone()
        };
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
        let pdom_w = self.eval_ctx().whnf(&pdom)?;
        let pdom = if may_be_pmct(&pdom_w) {
            self.norm_for_conv(&pdom_w, level, var_types, depth + 1)?
        } else {
            pdom_w
        };
        let Value::Pi {
            name: pdom_name,
            dom: t_dom,
            cod: pdom_cod,
        } = pdom
        else {
            return Ok(false);
        };
        let sort_raw =
            self.eval_ctx()
                .apply_closure(&pdom_cod, Value::Var(level), EVAL_DEPTH_LIMIT)?;
        let sort_w = self.eval_ctx().whnf(&sort_raw)?;
        let sort = if !matches!(sort_w, Value::Sort(Sort::Star)) && may_be_pmct(&sort_w) {
            let vt = extend_var_types(var_types, level, &[(*t_dom).clone()]);
            self.norm_for_conv(&sort_w, level + 1, &vt, depth + 1)?
        } else {
            sort_w
        };
        if !matches!(sort, Value::Sort(Sort::Star)) {
            return Ok(false);
        }
        let body_raw =
            self.eval_ctx()
                .apply_closure(&outer_cod, Value::Var(level), EVAL_DEPTH_LIMIT)?;
        let body_w = self.eval_ctx().whnf(&body_raw)?;
        let body = if !matches!(body_w, Value::Pi { .. }) && may_be_pmct(&body_w) {
            let pdom_ty = Value::Pi {
                name: pdom_name.clone(),
                dom: t_dom.clone(),
                cod: pdom_cod.clone(),
            };
            let vt = extend_var_types(var_types, level, &[pdom_ty]);
            self.norm_for_conv(&body_w, level + 1, &vt, depth + 1)?
        } else {
            body_w
        };
        let Value::Pi {
            dom,
            cod: inner_cod,
            ..
        } = body
        else {
            return Ok(false);
        };
        let dom_w = self.eval_ctx().whnf(&dom)?;
        let dom = if !matches!(&dom_w, Value::App(h, _) if matches!(h.as_ref(), Value::Var(i) if *i == level))
            && may_be_pmct(&dom_w)
        {
            let pdom_ty = Value::Pi {
                name: pdom_name.clone(),
                dom: t_dom.clone(),
                cod: pdom_cod.clone(),
            };
            let vt = extend_var_types(var_types, level, &[pdom_ty]);
            self.norm_for_conv(&dom_w, level + 1, &vt, depth + 1)?
        } else {
            dom_w
        };
        let Value::App(head, arg) = dom else {
            return Ok(false);
        };
        if !matches!(head.as_ref(), Value::Var(i) if *i == level) {
            return Ok(false);
        }
        let result_raw =
            self.eval_ctx()
                .apply_closure(&inner_cod, Value::Var(level + 1), EVAL_DEPTH_LIMIT)?;
        let result_w = self.eval_ctx().whnf(&result_raw)?;
        let result = if !matches!(&result_w, Value::App(h, _) if matches!(h.as_ref(), Value::Var(i) if *i == level))
            && may_be_pmct(&result_w)
        {
            let pdom_ty = Value::Pi {
                name: pdom_name,
                dom: t_dom.clone(),
                cod: pdom_cod,
            };
            let dom_ty = Value::App(head, arg.clone());
            let vt = extend_var_types(var_types, level, &[pdom_ty, dom_ty]);
            self.norm_for_conv(&result_w, level + 2, &vt, depth + 1)?
        } else {
            result_w
        };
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
        let mut local_types = extend_var_types(var_types, level, &[]);
        self.conv_at(level, &arg, &arg2, &t_dom, &mut local_types, depth + 1)
    }

    /// Synthesize the type of a neutral value, normalizing intermediate `Pi`/`Sigma`
    /// type heads via `norm_for_conv` so PMCT-reduced type families expose their shape.
    pub fn value_type_norm(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth > DEPTH_LIMIT {
            return Ok(None);
        }
        match v {
            Value::Var(i) => Ok(var_types.get(*i).cloned().flatten()),
            Value::Global(g, inst) => Ok(self.globals.type_of(*g, inst)),
            Value::Meta { id, spine, .. } => match (self.metas)(*id, spine) {
                Some(resolved) => self.value_type_norm(&resolved, level, var_types, depth + 1),
                None => Ok(None),
            },
            Value::Prim(p) => Ok(prim_conv_type(*p)),
            Value::App(f, a) => {
                let Some(ft) = self.value_type_norm(f, level, var_types, depth + 1)? else {
                    return Ok(None);
                };
                let ft = self.norm_for_conv(&ft, level, var_types, depth + 1)?;
                match ft {
                    Value::Pi { cod, .. } => Ok(Some(self.eval_ctx().apply_closure(
                        &cod,
                        (**a).clone(),
                        EVAL_DEPTH_LIMIT,
                    )?)),
                    _ => Ok(None),
                }
            }
            Value::Fst(p) => {
                let Some(pt) = self.value_type_norm(p, level, var_types, depth + 1)? else {
                    return Ok(None);
                };
                let pt = self.norm_for_conv(&pt, level, var_types, depth + 1)?;
                match pt {
                    Value::Sigma { dom, .. } => Ok(Some((*dom).clone())),
                    _ => Ok(None),
                }
            }
            Value::Snd(p) => {
                let Some(pt) = self.value_type_norm(p, level, var_types, depth + 1)? else {
                    return Ok(None);
                };
                let pt = self.norm_for_conv(&pt, level, var_types, depth + 1)?;
                match pt {
                    Value::Sigma { cod, .. } => {
                        let fst = Value::Fst(Arc::new(p.as_ref().clone()));
                        Ok(Some(self.eval_ctx().apply_closure(
                            &cod,
                            fst,
                            EVAL_DEPTH_LIMIT,
                        )?))
                    }
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn pmct_eta_step(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth > DEPTH_LIMIT || self.pmct_budget == 0 || !may_be_pmct(v) {
            return Ok(None);
        }
        let ucs_ckpt = self.ucs.len();
        let mut head = v;
        let mut args: Vec<&Value> = Vec::new();
        while let Value::App(f, a) = head {
            args.push(a.as_ref());
            head = f.as_ref();
        }
        args.reverse();

        // Step A: Prefix PMCT eta along the application spine.
        if let Some(mut pref_ty) = self.value_type_norm(head, level, var_types, depth + 1)? {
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
                    let ft = self.norm_for_conv(&pref_ty, level, var_types, depth + 1)?;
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
        }

        // Step B: Projection head (bare `fst p` / `snd p` and applied `(fst p) a...`).
        match head {
            Value::Fst(p) => {
                let pw0 = self.eval_ctx().whnf(p)?;
                if let Some(p2) = self.pmct_eta_step(&pw0, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    let mut cur = match pw {
                        Value::Pair(a, _) => Arc::unwrap_or_clone(a),
                        other => Value::Fst(Arc::new(other)),
                    };
                    for extra in &args {
                        cur = self
                            .eval_ctx()
                            .do_apply(cur, (*extra).clone(), EVAL_DEPTH_LIMIT)?;
                    }
                    return Ok(Some(cur));
                }
            }
            Value::Snd(p) => {
                let pw0 = self.eval_ctx().whnf(p)?;
                if let Some(p2) = self.pmct_eta_step(&pw0, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    let mut cur = match pw {
                        Value::Pair(_, b) => Arc::unwrap_or_clone(b),
                        other => Value::Snd(Arc::new(other)),
                    };
                    for extra in &args {
                        cur = self
                            .eval_ctx()
                            .do_apply(cur, (*extra).clone(), EVAL_DEPTH_LIMIT)?;
                    }
                    return Ok(Some(cur));
                }
            }
            _ => {}
        }

        // Step C: Eliminator scrutinee normalization (only when the scrutinee
        // itself reduces by a PMCT eta step).
        if let Value::Prim(p) = head {
            if let Some(scrut_idx) = elim_scrutinee_index(*p) {
                if args.len() > scrut_idx {
                    let scrut_whnf = self.eval_ctx().whnf(args[scrut_idx])?;
                    if let Some(new_scrut) =
                        self.pmct_eta_step(&scrut_whnf, level, var_types, depth + 1)?
                    {
                        let mut cur = Value::Prim(*p);
                        for a in &args[..scrut_idx] {
                            cur = Value::App(Arc::new(cur), Arc::new((*a).clone()));
                        }
                        cur = self.eval_ctx().do_apply(cur, new_scrut, EVAL_DEPTH_LIMIT)?;
                        for extra in &args[scrut_idx + 1..] {
                            cur = self.eval_ctx().do_apply(
                                cur,
                                (*extra).clone(),
                                EVAL_DEPTH_LIMIT,
                            )?;
                        }
                        return Ok(Some(cur));
                    }
                }
            }
        }

        self.ucs.truncate(ucs_ckpt);
        Ok(None)
    }

    /// Verify that a runtime `Value` denotes a type whose sort is `<= max_sort`
    /// (`Sort::Star` or concrete `Sort::Type(Const(n))`), failing closed on
    /// unknown neutrals, non-types, metavariables, or higher sorts, without
    /// pushing any universe constraints.
    fn is_sort_le(
        &mut self,
        v: &Value,
        max_sort: Sort,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT || contains_meta(v) {
            return Ok(false);
        }
        let sort_le = |actual: Sort, bound: Sort| -> bool {
            match (actual, bound) {
                (Sort::Star, _) => true,
                (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => m <= n,
                _ => false,
            }
        };
        let w = self.norm_for_conv(v, level, var_types, depth + 1)?;
        if contains_meta(&w) {
            return Ok(false);
        }
        match w {
            Value::Sort(Sort::Star) => Ok(sort_le(Sort::Type(Level::Const(0)), max_sort)),
            Value::Sort(Sort::Type(Level::Const(n))) => Ok(n
                .checked_add(1)
                .is_some_and(|m| sort_le(Sort::Type(Level::Const(m)), max_sort))),
            Value::Sort(Sort::Type(Level::Var(_))) => Ok(false),
            Value::Prim(p) if p.is_type_head() => Ok(true),
            Value::Pi { dom, cod, .. } => {
                // Impredicative into `*`: if codomain is in `*`, domain can be at any sort.
                let fresh = Value::Var(level);
                let cod_v = self
                    .eval_ctx()
                    .apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?;
                let vt = extend_var_types(var_types, level, &[(*dom).clone()]);
                if self.is_sort_le(&cod_v, Sort::Star, level + 1, &vt, depth + 1)? {
                    return Ok(true);
                }
                if matches!(max_sort, Sort::Star) {
                    return Ok(false);
                }
                Ok(
                    self.is_sort_le(&dom, max_sort, level, var_types, depth + 1)?
                        && self.is_sort_le(&cod_v, max_sort, level + 1, &vt, depth + 1)?,
                )
            }
            Value::Sigma { dom, cod, .. } => {
                if !self.is_sort_le(&dom, max_sort, level, var_types, depth + 1)? {
                    return Ok(false);
                }
                let fresh = Value::Var(level);
                let cod_v = self
                    .eval_ctx()
                    .apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?;
                let vt = extend_var_types(var_types, level, &[(*dom).clone()]);
                self.is_sort_le(&cod_v, max_sort, level + 1, &vt, depth + 1)
            }
            Value::Either(a, b) => Ok(
                self.is_sort_le(&a, max_sort, level, var_types, depth + 1)?
                    && self.is_sort_le(&b, max_sort, level, var_types, depth + 1)?,
            ),
            Value::Quotient(a, r) => {
                if !self.is_sort_le(&a, max_sort, level, var_types, depth + 1)? {
                    return Ok(false);
                }
                let x1 = Value::Var(level);
                let x2 = Value::Var(level + 1);
                let r1 = self
                    .eval_ctx()
                    .do_apply((*r).clone(), x1, EVAL_DEPTH_LIMIT)?;
                let r12 = self.eval_ctx().do_apply(r1, x2, EVAL_DEPTH_LIMIT)?;
                let vt = extend_var_types(var_types, level, &[(*a).clone(), (*a).clone()]);
                self.is_sort_le(&r12, max_sort, level + 2, &vt, depth + 1)
            }
            Value::App(ref f, ref b) if matches!(f.as_ref(), Value::App(h, _) if matches!(h.as_ref(), Value::Prim(Prim::W))) => {
                let Value::App(_, a) = f.as_ref() else {
                    unreachable!()
                };
                if !self.is_sort_le(a, max_sort, level, var_types, depth + 1)? {
                    return Ok(false);
                }
                let fresh = Value::Var(level);
                let ba = self
                    .eval_ctx()
                    .do_apply((**b).clone(), fresh, EVAL_DEPTH_LIMIT)?;
                let vt = extend_var_types(var_types, level, &[(**a).clone()]);
                self.is_sort_le(&ba, max_sort, level + 1, &vt, depth + 1)
            }
            Value::Var(_)
            | Value::Global(_, _)
            | Value::App(_, _)
            | Value::Fst(_)
            | Value::Snd(_) => {
                let Some(ty) = self.value_type_norm(&w, level, var_types, depth + 1)? else {
                    return Ok(false);
                };
                let wty = self.norm_for_conv(&ty, level, var_types, depth + 1)?;
                match wty {
                    Value::Sort(s) => Ok(sort_le(s, max_sort)),
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    fn check_sort_family_guard(
        &mut self,
        guard: &SortFamilyGuard,
        cap: &RuleMatchCapture,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        let mut cur_val = cap.bindings[guard.var].clone();
        let mut eval_env: Env = cap.bindings.iter().cloned().collect();
        let mut cur_lvl = level.max(cap.next_sentinel);
        let mut vt = extend_var_types(var_types, cur_lvl, &[]);

        for dom_core in &guard.doms {
            let dom_inst = if cap.level_map.is_empty() {
                dom_core.clone()
            } else {
                subst_level_core(dom_core, &cap.level_map)
            };
            let dom_v = self
                .eval_ctx()
                .eval_in(&dom_inst, &eval_env, EVAL_DEPTH_LIMIT)?;
            let fresh = Value::Var(cur_lvl);
            cur_val = self
                .eval_ctx()
                .do_apply(cur_val, fresh.clone(), EVAL_DEPTH_LIMIT)?;
            eval_env.push(fresh);
            vt.push(Some(dom_v));
            cur_lvl += 1;
        }

        let mut local_ucs = Vec::new();
        let ok = {
            let mut sub = ConvCtx::with_budgets(
                self.globals,
                self.metas,
                self.fuel,
                &mut local_ucs,
                self.pmct_budget,
                self.rw_budget - 1,
            );
            sub.is_sort_le(&cur_val, guard.max_sort, cur_lvl, &vt, depth + 1)?
        };
        Ok(ok && local_ucs.is_empty())
    }

    fn check_wild_eq_guard(
        &mut self,
        guard: &WildEqGuard,
        matched_val: &Value,
        cap_sentinels: &[usize],
        cap: &RuleMatchCapture,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<bool, EvalError> {
        if cap_sentinels.len() != guard.allowed_local_tys.len() {
            return Ok(false);
        }
        let check_level = level.max(cap.next_sentinel);
        let mut check_vt = extend_var_types(var_types, check_level, &[]);
        let mut eval_env: Env = cap.bindings.iter().cloned().collect();

        for (&s_lvl, ty_core) in cap_sentinels.iter().zip(&guard.allowed_local_tys) {
            if s_lvl >= check_level {
                return Ok(false);
            }
            let ty_inst = if cap.level_map.is_empty() {
                ty_core.clone()
            } else {
                subst_level_core(ty_core, &cap.level_map)
            };
            let ty_v = self
                .eval_ctx()
                .eval_in(&ty_inst, &eval_env, EVAL_DEPTH_LIMIT)?;
            check_vt[s_lvl] = Some(ty_v);
            eval_env.push(Value::Var(s_lvl));
        }

        let orig_inst = if cap.level_map.is_empty() {
            guard.orig.clone()
        } else {
            subst_level_core(&guard.orig, &cap.level_map)
        };
        let orig_ty_inst = if cap.level_map.is_empty() {
            guard.orig_ty.clone()
        } else {
            subst_level_core(&guard.orig_ty, &cap.level_map)
        };
        let orig_val = self
            .eval_ctx()
            .eval_in(&orig_inst, &eval_env, EVAL_DEPTH_LIMIT)?;
        let orig_ty = self
            .eval_ctx()
            .eval_in(&orig_ty_inst, &eval_env, EVAL_DEPTH_LIMIT)?;

        let mut local_ucs = Vec::new();
        let eq = {
            let mut sub = ConvCtx::with_budgets(
                self.globals,
                self.metas,
                self.fuel,
                &mut local_ucs,
                self.pmct_budget,
                self.rw_budget - 1,
            );
            sub.conv_at(
                check_level,
                matched_val,
                &orig_val,
                &orig_ty,
                &mut check_vt,
                depth + 1,
            )?
        };
        Ok(eq && local_ucs.is_empty())
    }

    fn try_fire_guarded_rule(
        &mut self,
        rule: &RewriteRule,
        target_root: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if rule.is_unconditional() || self.rw_budget == 0 {
            return Ok(None);
        }
        let Some(cap) = try_match_rule_capture(
            rule,
            target_root,
            level,
            &mut self.eval_ctx(),
            EVAL_DEPTH_LIMIT,
        )?
        else {
            return Ok(None);
        };
        if cap.wild_captures.len() != rule.wild_guards.len() {
            return Ok(None);
        }
        for guard in &rule.sort_guards {
            if !self.check_sort_family_guard(guard, &cap, level, var_types, depth)? {
                return Ok(None);
            }
        }
        for (guard, (matched_val, cap_sentinels)) in
            rule.wild_guards.iter().zip(&cap.wild_captures)
        {
            if !self.check_wild_eq_guard(
                guard,
                matched_val,
                cap_sentinels,
                &cap,
                level,
                var_types,
                depth,
            )? {
                return Ok(None);
            }
        }
        let rhs = eval_rule_rhs(rule, &cap, &mut self.eval_ctx(), EVAL_DEPTH_LIMIT)?;
        Ok(Some(rhs))
    }

    /// Attempt one guarded rewrite step on a stuck neutral (root spine,
    /// projection head, or eliminator scrutinee), checking all targeted
    /// `SortFamilyGuard`s and `WildEqGuard`s against `var_types`.
    fn guarded_rewrite_step(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Option<Value>, EvalError> {
        if depth > DEPTH_LIMIT
            || self.rw_budget == 0
            || !self.globals.rules.has_guarded()
            || !may_be_pmct(v)
        {
            return Ok(None);
        }
        let globals = self.globals;
        let mut head = v;
        let mut args: Vec<&Value> = Vec::new();
        while let Value::App(f, a) = head {
            args.push(a.as_ref());
            head = f.as_ref();
        }
        args.reverse();

        // Step A: Root spine match against guarded rules.
        match head {
            Value::Prim(p) if !args.is_empty() => {
                for &id in globals.rules.rules_for(RewriteHead::Prim(*p)) {
                    let rule = &globals.rules.rules()[id];
                    if rule.is_unconditional()
                        || rule.spine_arity == 0
                        || rule.spine_arity > args.len()
                    {
                        continue;
                    }
                    let mut prefix = head.clone();
                    for a in &args[..rule.spine_arity] {
                        prefix = Value::App(Arc::new(prefix), Arc::new((*a).clone()));
                    }
                    if let Some(mut reduced) =
                        self.try_fire_guarded_rule(rule, &prefix, level, var_types, depth)?
                    {
                        for extra in &args[rule.spine_arity..] {
                            reduced = self.eval_ctx().do_apply(
                                reduced,
                                (*extra).clone(),
                                EVAL_DEPTH_LIMIT,
                            )?;
                        }
                        return Ok(Some(reduced));
                    }
                }
            }
            Value::Fst(_) | Value::Snd(_) => {
                let proj_head = if matches!(head, Value::Fst(_)) {
                    RewriteHead::Fst
                } else {
                    RewriteHead::Snd
                };
                for &id in globals.rules.rules_for(proj_head) {
                    let rule = &globals.rules.rules()[id];
                    if rule.is_unconditional() {
                        continue;
                    }
                    if let Some(mut reduced) =
                        self.try_fire_guarded_rule(rule, head, level, var_types, depth)?
                    {
                        for extra in &args {
                            reduced = self.eval_ctx().do_apply(
                                reduced,
                                (*extra).clone(),
                                EVAL_DEPTH_LIMIT,
                            )?;
                        }
                        return Ok(Some(reduced));
                    }
                }
                if !args.is_empty() {
                    for &id in globals.rules.rules_for(RewriteHead::ProjApp) {
                        let rule = &globals.rules.rules()[id];
                        if rule.is_unconditional()
                            || rule.spine_arity == 0
                            || rule.spine_arity > args.len()
                        {
                            continue;
                        }
                        let mut prefix = head.clone();
                        for a in &args[..rule.spine_arity] {
                            prefix = Value::App(Arc::new(prefix), Arc::new((*a).clone()));
                        }
                        if let Some(mut reduced) =
                            self.try_fire_guarded_rule(rule, &prefix, level, var_types, depth)?
                        {
                            for extra in &args[rule.spine_arity..] {
                                reduced = self.eval_ctx().do_apply(
                                    reduced,
                                    (*extra).clone(),
                                    EVAL_DEPTH_LIMIT,
                                )?;
                            }
                            return Ok(Some(reduced));
                        }
                    }
                }
            }
            _ => {}
        }

        // Step B: Projection head normalization (bare `fst p`/`snd p` and applied `(fst p) a...`).
        match head {
            Value::Fst(p) => {
                let pw0 = self.eval_ctx().whnf(p)?;
                if let Some(p2) = self.guarded_rewrite_step(&pw0, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    let mut cur = match pw {
                        Value::Pair(a, _) => Arc::unwrap_or_clone(a),
                        other => Value::Fst(Arc::new(other)),
                    };
                    for extra in &args {
                        cur = self
                            .eval_ctx()
                            .do_apply(cur, (*extra).clone(), EVAL_DEPTH_LIMIT)?;
                    }
                    return Ok(Some(cur));
                }
            }
            Value::Snd(p) => {
                let pw0 = self.eval_ctx().whnf(p)?;
                if let Some(p2) = self.guarded_rewrite_step(&pw0, level, var_types, depth + 1)? {
                    let pw = self.eval_ctx().whnf(&p2)?;
                    let mut cur = match pw {
                        Value::Pair(_, b) => Arc::unwrap_or_clone(b),
                        other => Value::Snd(Arc::new(other)),
                    };
                    for extra in &args {
                        cur = self
                            .eval_ctx()
                            .do_apply(cur, (*extra).clone(), EVAL_DEPTH_LIMIT)?;
                    }
                    return Ok(Some(cur));
                }
            }
            _ => {}
        }

        // Step C: Eliminator scrutinee normalization.
        if let Value::Prim(p) = head {
            if let Some(scrut_idx) = elim_scrutinee_index(*p) {
                if args.len() > scrut_idx {
                    let scrut_whnf = self.eval_ctx().whnf(args[scrut_idx])?;
                    if let Some(new_scrut) =
                        self.guarded_rewrite_step(&scrut_whnf, level, var_types, depth + 1)?
                    {
                        let mut cur = Value::Prim(*p);
                        for a in &args[..scrut_idx] {
                            cur = Value::App(Arc::new(cur), Arc::new((*a).clone()));
                        }
                        cur = self.eval_ctx().do_apply(cur, new_scrut, EVAL_DEPTH_LIMIT)?;
                        for extra in &args[scrut_idx + 1..] {
                            cur = self.eval_ctx().do_apply(
                                cur,
                                (*extra).clone(),
                                EVAL_DEPTH_LIMIT,
                            )?;
                        }
                        return Ok(Some(cur));
                    }
                }
            }
        }

        Ok(None)
    }

    /// Normalize a value to WHNF followed by type-directed PMCT eta and guarded
    /// rewrite steps (including projection heads and eliminator scrutinees)
    /// while fuel and budgets allow.
    pub fn norm_for_conv(
        &mut self,
        v: &Value,
        level: usize,
        var_types: &[Option<Value>],
        depth: u32,
    ) -> Result<Value, EvalError> {
        let mut cur = self.eval_ctx().whnf(v)?;
        let can_rw = self.rw_budget > 0 && self.globals.rules.has_guarded();
        if (self.pmct_budget == 0 && !can_rw) || !may_be_pmct(&cur) {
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
                if !may_be_pmct(&cur) {
                    break;
                }
                continue;
            }
            if can_rw {
                if let Some(next) = self.guarded_rewrite_step(&cur, level, var_types, depth)? {
                    *self.fuel = self.fuel.saturating_sub(1);
                    cur = self.eval_ctx().whnf(&next)?;
                    if !may_be_pmct(&cur) {
                        break;
                    }
                    continue;
                }
            }
            break;
        }
        Ok(cur)
    }

    /// Compare two spines headed by the same global `g` at `g`'s recorded type
    /// without unfolding `g`. Caller rolls back `self.ucs` on `Ok(false)`.
    #[allow(clippy::too_many_arguments)]
    fn match_same_global_spine(
        &mut self,
        level: usize,
        g: usize,
        inst1: &[Level],
        args1: &[&Value],
        inst2: &[Level],
        args2: &[&Value],
        var_types: &mut Vec<Option<Value>>,
        depth: u32,
    ) -> Result<bool, EvalError> {
        if depth > DEPTH_LIMIT || inst1.len() != inst2.len() || args1.len() != args2.len() {
            return Ok(false);
        }
        let Some(def) = self.globals.get(g).and_then(|o| o.as_ref()) else {
            return Ok(false);
        };
        if def.levels.len() != inst1.len() {
            return Ok(false);
        }
        // Only equate universe instance positions that actually occur in `def.value`;
        // phantom internal scheme variables cannot affect `unfold_global` and equating
        // them would flood `self.ucs` with redundant edges.
        for &k in &def.value_level_ixs {
            let l1 = inst1[k];
            let l2 = inst2[k];
            match (l1, l2) {
                (Level::Const(m), Level::Const(n)) => {
                    if m != n {
                        return Ok(false);
                    }
                }
                _ if l1 == l2 => {}
                _ => {
                    self.ucs.push(Constraint::new(l1, Rel::Le, l2));
                    self.ucs.push(Constraint::new(l2, Rel::Le, l1));
                }
            }
        }
        let Some(mut cur_ty) = self.globals.type_of(g, inst1) else {
            return Ok(false);
        };
        for (a1, a2) in args1.iter().zip(args2.iter()) {
            let wty = self.norm_for_conv(&cur_ty, level, var_types, depth + 1)?;
            match wty {
                Value::Pi { dom, cod, .. } => {
                    if !self.conv_at(level, a1, a2, &dom, var_types, depth + 1)? {
                        return Ok(false);
                    }
                    cur_ty = self
                        .eval_ctx()
                        .apply_closure(&cod, (*a1).clone(), EVAL_DEPTH_LIMIT)?;
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Height-ordered delta-lazy equality pre-pass for `conv_type` and `conv_at`
    /// (bypassed for `Unit`, `Void`, and PMCT-eta `Pi` types so eta irrelevance
    /// never equates irrelevant subterms or records spurious level constraints).
    ///
    /// Globals in Sigil are strictly acyclic in definition index order, so
    /// `g1 > g2` implies `g2` can never unfold into `g1`: we unfold only the
    /// higher-index global one step at a time, and when both sides share a
    /// global head we try argument congruence before unfolding.
    fn try_delta_lazy_eq(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        var_types: &mut Vec<Option<Value>>,
        depth: u32,
    ) -> Result<DeltaEq, EvalError> {
        if depth > DEPTH_LIMIT {
            return Ok(DeltaEq::Unchanged);
        }
        // Zero-clone fast paths on borrowed `&Value`s.
        if matches!(
            a,
            Value::Var(_) | Value::Global(_, _) | Value::App(_, _) | Value::Fst(_) | Value::Snd(_)
        ) && val_shallow_eq(a, b)
        {
            return Ok(DeltaEq::Equal);
        }
        if matches!(a, Value::Var(_)) && matches!(b, Value::Var(_)) {
            return Ok(DeltaEq::Unchanged);
        }
        match (a, b) {
            (Value::Fst(p1), Value::Fst(p2)) | (Value::Snd(p1), Value::Snd(p2))
                if split_global_spine(p1).is_some() && split_global_spine(p2).is_some() =>
            {
                let ucs_ckpt = self.ucs.len();
                if matches!(
                    self.try_delta_lazy_eq(level, p1, p2, var_types, depth + 1)?,
                    DeltaEq::Equal
                ) {
                    return Ok(DeltaEq::Equal);
                }
                self.ucs.truncate(ucs_ckpt);
                return Ok(DeltaEq::Unchanged);
            }
            _ => {}
        }
        if !(is_delta_lazy_candidate(a) && is_delta_lazy_candidate(b)) {
            return Ok(DeltaEq::Unchanged);
        }
        // Zero-clone direct same-global spine check before any `whnf_no_delta` cloning.
        if let (Some((g1, inst1, args1)), Some((g2, inst2, args2))) =
            (split_global_spine(a), split_global_spine(b))
        {
            if g1 == g2 && args1.len() == args2.len() {
                let ucs_ckpt = self.ucs.len();
                if self.match_same_global_spine(
                    level, g1, inst1, &args1, inst2, &args2, var_types, depth + 1,
                )? {
                    return Ok(DeltaEq::Equal);
                }
                self.ucs.truncate(ucs_ckpt);
            }
        }

        let mut cur_a = self.eval_ctx().whnf_no_delta(a, EVAL_DEPTH_LIMIT)?;
        let mut cur_b = self.eval_ctx().whnf_no_delta(b, EVAL_DEPTH_LIMIT)?;
        let mut stepped = false;
        let finish = |stepped: bool, ca: Value, cb: Value| {
            if stepped {
                DeltaEq::Reduced(ca, cb)
            } else {
                DeltaEq::Unchanged
            }
        };
        loop {
            if *self.fuel == 0 {
                return Err(EvalError {
                    msg: "evaluation fuel exhausted during conversion".to_string(),
                });
            }
            if let (Value::Var(x), Value::Var(y)) = (&cur_a, &cur_b) {
                if x == y {
                    return Ok(DeltaEq::Equal);
                }
                return Ok(finish(stepped, cur_a, cur_b));
            }
            match (&cur_a, &cur_b) {
                (Value::Fst(p1), Value::Fst(p2)) | (Value::Snd(p1), Value::Snd(p2))
                    if split_global_spine(p1).is_some() && split_global_spine(p2).is_some() =>
                {
                    let ucs_ckpt = self.ucs.len();
                    if matches!(
                        self.try_delta_lazy_eq(level, p1, p2, var_types, depth + 1)?,
                        DeltaEq::Equal
                    ) {
                        return Ok(DeltaEq::Equal);
                    }
                    self.ucs.truncate(ucs_ckpt);
                    return Ok(finish(stepped, cur_a, cur_b));
                }
                _ => {}
            }
            let head_pair = match (split_global_spine(&cur_a), split_global_spine(&cur_b)) {
                (Some((g1, inst1, args1)), Some((g2, inst2, args2))) => {
                    if g1 == g2 && args1.len() == args2.len() {
                        if !stepped {
                            // Already checked directly on `(a, b)` when both were direct global spines;
                            // if either side beta-reduced in `whnf_no_delta`, check now.
                            let direct_both =
                                split_global_spine(a).is_some() && split_global_spine(b).is_some();
                            if direct_both {
                                Some((g1, g2, true))
                            } else {
                                let ucs_ckpt = self.ucs.len();
                                let matched = self.match_same_global_spine(
                                    level, g1, inst1, &args1, inst2, &args2, var_types, depth + 1,
                                )?;
                                if matched {
                                    return Ok(DeltaEq::Equal);
                                }
                                self.ucs.truncate(ucs_ckpt);
                                Some((g1, g2, true))
                            }
                        } else {
                            let ucs_ckpt = self.ucs.len();
                            let matched = self.match_same_global_spine(
                                level, g1, inst1, &args1, inst2, &args2, var_types, depth + 1,
                            )?;
                            if matched {
                                return Ok(DeltaEq::Equal);
                            }
                            self.ucs.truncate(ucs_ckpt);
                            Some((g1, g2, true))
                        }
                    } else {
                        Some((g1, g2, false))
                    }
                }
                _ => None,
            };
            let Some((g1, g2, same_arity_mismatch)) = head_pair else {
                return Ok(finish(stepped, cur_a, cur_b));
            };
            if same_arity_mismatch || g1 == g2 {
                let next_a = self
                    .eval_ctx()
                    .unfold_global_head(&cur_a, EVAL_DEPTH_LIMIT)?;
                let next_b = self
                    .eval_ctx()
                    .unfold_global_head(&cur_b, EVAL_DEPTH_LIMIT)?;
                match (next_a, next_b) {
                    (Some(na), Some(nb)) => {
                        cur_a = self.eval_ctx().whnf_no_delta(&na, EVAL_DEPTH_LIMIT)?;
                        cur_b = self.eval_ctx().whnf_no_delta(&nb, EVAL_DEPTH_LIMIT)?;
                        stepped = true;
                    }
                    _ => return Ok(finish(stepped, cur_a, cur_b)),
                }
            } else if g1 > g2 {
                match self
                    .eval_ctx()
                    .unfold_global_head(&cur_a, EVAL_DEPTH_LIMIT)?
                {
                    Some(na) => {
                        cur_a = self.eval_ctx().whnf_no_delta(&na, EVAL_DEPTH_LIMIT)?;
                        stepped = true;
                    }
                    None => return Ok(finish(stepped, cur_a, cur_b)),
                }
            } else {
                match self
                    .eval_ctx()
                    .unfold_global_head(&cur_b, EVAL_DEPTH_LIMIT)?
                {
                    Some(nb) => {
                        cur_b = self.eval_ctx().whnf_no_delta(&nb, EVAL_DEPTH_LIMIT)?;
                        stepped = true;
                    }
                    None => return Ok(finish(stepped, cur_a, cur_b)),
                }
            }
        }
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
        if is_type_head_shape(a) && val_shallow_eq(a, b) {
            return Ok(true);
        }
        let mut scratch = Vec::new();
        let var_types = ensure_var_types(level, var_types, &mut scratch);
        let (wa, wb) = match self.try_delta_lazy_eq(level, a, b, var_types, depth)? {
            DeltaEq::Equal => return Ok(true),
            DeltaEq::Unchanged => (
                self.norm_for_conv(a, level, var_types, depth)?,
                self.norm_for_conv(b, level, var_types, depth)?,
            ),
            DeltaEq::Reduced(ca, cb) => (
                self.norm_for_conv(&ca, level, var_types, depth)?,
                self.norm_for_conv(&cb, level, var_types, depth)?,
            ),
        };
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
    /// Eta/irrelevance rules (`Unit`, `Void`, `Sigma`, `Pi`, and small-predicate
    /// `PMCT`) fire solely from `ty` (never via untyped `None => true`
    /// fallbacks). Rolls back any universe constraints pushed during a failed
    /// comparison.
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
        let wty = self.norm_for_conv(ty, level, var_types, depth)?;
        if matches!(wty, Value::Sort(_)) {
            return self.conv_type(level, a, b, var_types, depth + 1);
        }
        let is_pmct_pi = matches!(wty, Value::Pi { .. })
            && self.pmct_budget > 0
            && self.is_pmct_eta_type(&wty, level, var_types, depth + 1)?;
        let (wa, wb) = if matches!(wty, Value::Prim(Prim::Unit | Prim::Void)) || is_pmct_pi {
            (
                self.norm_for_conv(a, level, var_types, depth)?,
                self.norm_for_conv(b, level, var_types, depth)?,
            )
        } else {
            match self.try_delta_lazy_eq(level, a, b, var_types, depth)? {
                DeltaEq::Equal => return Ok(true),
                DeltaEq::Unchanged => (
                    self.norm_for_conv(a, level, var_types, depth)?,
                    self.norm_for_conv(b, level, var_types, depth)?,
                ),
                DeltaEq::Reduced(ca, cb) => (
                    self.norm_for_conv(&ca, level, var_types, depth)?,
                    self.norm_for_conv(&cb, level, var_types, depth)?,
                ),
            }
        };
        let ok = match &wty {
            Value::Prim(Prim::Unit) => {
                let a_ok = matches!(wa, Value::Prim(Prim::Pt)) || is_neutral_value(&wa);
                let b_ok = matches!(wb, Value::Prim(Prim::Pt)) || is_neutral_value(&wb);
                a_ok && b_ok
            }
            Value::Prim(Prim::Void) => is_neutral_value(&wa) && is_neutral_value(&wb),
            Value::Pi { dom, cod, .. } => {
                if !is_callable_value(&wa) || !is_callable_value(&wb) {
                    false
                } else if is_pmct_pi
                    || val_shallow_eq(&wa, &wb)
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
                } else if val_shallow_eq(&wa, &wb)
                    || (is_neutral_value(&wa)
                        && is_neutral_value(&wb)
                        && self
                            .conv_neutral(level, &wa, &wb, var_types, depth + 1)?
                            .is_some())
                {
                    true
                } else {
                    let fa = match &wa {
                        Value::Pair(x, _) => (**x).clone(),
                        _ => Value::Fst(Arc::new(wa.clone())),
                    };
                    let fb = match &wb {
                        Value::Pair(x, _) => (**x).clone(),
                        _ => Value::Fst(Arc::new(wb.clone())),
                    };
                    if !self.conv_at(level, &fa, &fb, dom, var_types, depth + 1)? {
                        false
                    } else {
                        let cod_v = self.eval_ctx().apply_closure(cod, fa, EVAL_DEPTH_LIMIT)?;
                        let sa = match &wa {
                            Value::Pair(_, y) => (**y).clone(),
                            _ => Value::Snd(Arc::new(wa.clone())),
                        };
                        let sb = match &wb {
                            Value::Pair(_, y) => (**y).clone(),
                            _ => Value::Snd(Arc::new(wb.clone())),
                        };
                        self.conv_at(level, &sa, &sb, &cod_v, var_types, depth + 1)?
                    }
                }
            }
            Value::Either(l, r) => match (&wa, &wb) {
                (Value::Inl(a1), Value::Inl(a2)) => {
                    Arc::ptr_eq(a1, a2) || self.conv_at(level, a1, a2, l, var_types, depth + 1)?
                }
                (Value::Inr(b1), Value::Inr(b2)) => {
                    Arc::ptr_eq(b1, b2) || self.conv_at(level, b1, b2, r, var_types, depth + 1)?
                }
                (x, y) if is_neutral_value(x) && is_neutral_value(y) => {
                    val_shallow_eq(x, y)
                        || self
                            .conv_neutral(level, x, y, var_types, depth + 1)?
                            .is_some()
                }
                _ => false,
            },
            Value::Quotient(dom, _) => match (&wa, &wb) {
                (Value::QuotMk(a1), Value::QuotMk(a2)) => {
                    Arc::ptr_eq(a1, a2)
                        || self.conv_at(level, a1, a2, dom, var_types, depth + 1)?
                }
                (x, y) if is_neutral_value(x) && is_neutral_value(y) => {
                    val_shallow_eq(x, y)
                        || self
                            .conv_neutral(level, x, y, var_types, depth + 1)?
                            .is_some()
                }
                _ => false,
            },
            _ => {
                if is_neutral_value(&wa) && is_neutral_value(&wb) {
                    val_shallow_eq(&wa, &wb)
                        || self
                            .conv_neutral(level, &wa, &wb, var_types, depth + 1)?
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
                    Some(fty) => match self.norm_for_conv(&fty, level, var_types, depth + 1)? {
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
                    Some(pty) => match self.norm_for_conv(&pty, level, var_types, depth + 1)? {
                        Value::Sigma { dom, .. } => Some(Arc::unwrap_or_clone(dom)),
                        _ => None,
                    },
                    None => None,
                }
            }
            (Value::Snd(p1), Value::Snd(p2)) => {
                match self.conv_neutral(level, p1, p2, var_types, depth + 1)? {
                    Some(pty) => match self.norm_for_conv(&pty, level, var_types, depth + 1)? {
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
                    let fst = Value::Fst(Arc::new(p.as_ref().clone()));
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
            body: Arc::new(term),
        };
    }
    eval(&term, &Env::new(), &GlobalVals::new()).expect("closed identity evaluates")
}

fn elim_scrutinee_index(p: Prim) -> Option<usize> {
    match p {
        Prim::SigRect => Some(4),
        Prim::EitherRect => Some(5),
        Prim::UnitRect => Some(2),
        Prim::QuotLift | Prim::QuotInd => Some(5),
        Prim::WRect => Some(4),
        _ => None,
    }
}

fn may_be_pmct(v: &Value) -> bool {
    match v {
        Value::Var(_) | Value::Global(_, _) | Value::Fst(_) | Value::Snd(_) => true,
        Value::App(f, _) => {
            let mut head = f.as_ref();
            while let Value::App(inner, _) = head {
                head = inner.as_ref();
            }
            !matches!(head, Value::Prim(Prim::W | Prim::Sup) | Value::Meta { .. })
        }
        _ => false,
    }
}

fn extend_var_types(
    var_types: &[Option<Value>],
    level: usize,
    extra: &[Value],
) -> Vec<Option<Value>> {
    let mut out = Vec::with_capacity(level + extra.len());
    out.extend(var_types.iter().take(level).cloned());
    while out.len() < level {
        out.push(None);
    }
    for v in extra {
        out.push(Some(v.clone()));
    }
    out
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
