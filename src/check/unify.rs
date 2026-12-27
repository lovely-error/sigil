//! Elaboration holes, Miller-pattern unification, postponed equations, and
//! hole diagnostics.

use super::{
    instantiate_meta_sol, is_type_head, CheckError, Checker, Ctx, HoleContextEntry, HoleReport,
    HoleSnapshot, MetaEntry, MetaSolution, SolvedHoleReport, UOut,
};
use crate::core::{
    pretty_value_display, subst_vars_value, Closure, Core, Prim, Sort, Value, FUEL_LIMIT,
};
use crate::levels::Level;
use crate::lexer::Span;
use crate::meta::{contains_meta, free_levels_value, occurs_meta};
use std::collections::HashMap;

impl Checker {
    /// Resolve surface hole `id` to its metavariable, creating the entry on
    /// first contact. Re-encounters shrink `origin_len` (sound solution
    /// scope) and unify differing recorded types (one unknown, one type).
    pub(super) fn ensure_meta(
        &mut self,
        id: u32,
        span: Span,
        ty: Option<Value>,
        origin_len: usize,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let mut newly_typed: Option<(Value, MetaSolution)> = None;
        match self.metas.get_mut(&id) {
            Some(e) => {
                e.origin_len = e.origin_len.min(origin_len);
                match (&e.ty, &ty) {
                    (Some(_), Some(_)) => {
                        // Merge below.
                    }
                    (None, Some(new)) => {
                        e.ty = Some(new.clone());
                        e.origin_ctx = Some(ctx.clone());
                        if let Some(solved) = &e.assigned {
                            newly_typed = Some((new.clone(), solved.clone()));
                        } else {
                            return Ok(());
                        }
                    }
                    _ => return Ok(()),
                }
            }
            None => {
                let origin_ctx = Some(ctx.clone());
                self.metas.insert(
                    id,
                    MetaEntry {
                        span,
                        ty,
                        origin_ctx,
                        origin_len,
                        assigned: None,
                    },
                );
                return Ok(());
            }
        }
        if let Some((new, solved)) = newly_typed {
            if occurs_meta(id, &new) {
                return Err(CheckError::new(
                    "hole `_` used at inconsistent types".to_string(),
                ));
            }
            let ctx_spine: Vec<Value> = (0..ctx.len()).map(Value::Var).collect();
            let inst = instantiate_meta_sol(&solved, &ctx_spine).ok_or_else(|| {
                CheckError::new("hole solution cannot be re-checked in current context".to_string())
            })?;
            let z = self.zonk_value(&inst)?;
            let mut fuel_q = FUEL_LIMIT;
            let core = self
                .quote(ctx.len(), &z, &mut fuel_q)
                .map_err(|e| CheckError::new(format!("hole solution cannot be re-checked: {e}")))?;
            return self
                .check(&core, &new, ctx)
                .map_err(|_| CheckError::new("hole `_` used at inconsistent types".to_string()));
        }
        // Re-encounter with a second known type: the two must agree (one
        // unknown term, one type — differing demands are a real error).
        let old = self
            .metas
            .get(&id)
            .expect("just ensured")
            .ty
            .clone()
            .expect("merge needs both types");
        let new = ty.expect("merge needs both types");
        let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
        match self.unify_inner(&old, &new, Some(&sort_ty), ctx, ctx.len())? {
            UOut::Mismatch => Err(CheckError::new(
                "hole `_` used at inconsistent types".to_string(),
            )),
            _ => Ok(()),
        }
    }

    pub(super) fn unify(
        &mut self,
        a: &Value,
        b: &Value,
        ty: Option<&Value>,
        ctx: &Ctx,
        val: &Core,
    ) -> Result<(), CheckError> {
        match self.unify_inner(a, b, ty, ctx, ctx.len())? {
            UOut::Mismatch => {
                let (sa, sb) = self.fmt_mismatch(a, b, ctx);
                Err(CheckError::new(format!(
                    "{} : {} :! {}",
                    self.fmt_core_in(val, ctx),
                    sa,
                    sb,
                )))
            }
            _ => Ok(()),
        }
    }

    /// Normalize and zonk a value until it is no longer an assigned `Meta` at head.
    pub(super) fn zonk_whnf(&self, v: &Value, fuel: &mut u32) -> Result<Value, CheckError> {
        let mut cur = self.zonk_value(v)?;
        loop {
            cur = self.whnf(&cur, fuel)?;
            let z = self.zonk_value(&cur)?;
            if matches!(&z, Value::Meta { id, .. } if self.metas.get(id).is_some_and(|e| e.assigned.is_some()))
            {
                cur = z;
                continue;
            }
            return self.whnf(&z, fuel).map_err(CheckError::from);
        }
    }

    /// Normalize and zonk a value through WHNF and PMCT eta steps until it is
    /// no longer an assigned `Meta` at head.
    pub(super) fn zonk_norm_head(
        &mut self,
        v: &Value,
        ctx: &Ctx,
        level: usize,
        fuel: &mut u32,
    ) -> Result<Value, CheckError> {
        let mut cur = self.zonk_whnf(v, fuel)?;
        loop {
            if !matches!(
                cur,
                Value::Var(_)
                    | Value::Global(_, _)
                    | Value::App(_, _)
                    | Value::Fst(_)
                    | Value::Snd(_)
            ) {
                return Ok(cur);
            }
            let next = self.norm_head_at(&cur, ctx, level, fuel)?;
            let z = self.zonk_whnf(&next, fuel)?;
            if matches!(&next, Value::Meta { id, .. } if self.metas.get(id).is_some_and(|e| e.assigned.is_some()))
            {
                cur = z;
                continue;
            }
            return Ok(z);
        }
    }

    /// One type-directed unification step between elaborated values.
    pub(super) fn unify_inner(
        &mut self,
        a: &Value,
        b: &Value,
        ty: Option<&Value>,
        ctx: &Ctx,
        level: usize,
    ) -> Result<UOut, CheckError> {
        let ucons_ckpt = self.ucons.len();
        let res = self.unify_inner_body(a, b, ty, ctx, level);
        if matches!(res, Ok(UOut::Mismatch)) {
            self.ucons.truncate(ucons_ckpt);
        }
        res
    }

    fn unify_inner_body(
        &mut self,
        a: &Value,
        b: &Value,
        ty: Option<&Value>,
        ctx: &Ctx,
        level: usize,
    ) -> Result<UOut, CheckError> {
        let mut fuel = FUEL_LIMIT;
        let wa = self.zonk_norm_head(a, ctx, level, &mut fuel)?;
        let wb = self.zonk_norm_head(b, ctx, level, &mut fuel)?;
        let wty_opt = match ty {
            Some(t) => Some(self.zonk_norm_head(t, ctx, level, &mut fuel)?),
            None => None,
        };
        // Flex cases (at least one side a stuck unknown after zonk+whnf).
        match (&wa, &wb) {
            (Value::Meta { id, span, spine }, other) if !matches!(other, Value::Meta { .. }) => {
                return self.solve_meta(*id, *span, spine, other, wty_opt.as_ref(), ctx);
            }
            (other, Value::Meta { id, span, spine }) if !matches!(other, Value::Meta { .. }) => {
                return self.solve_meta(*id, *span, spine, other, wty_opt.as_ref(), ctx);
            }
            (
                Value::Meta {
                    id: i1, spine: s1, ..
                },
                Value::Meta {
                    id: i2, spine: s2, ..
                },
            ) => {
                // Same unknown: equal only if every occurrence position below
                // `origin_len` agrees type-directed across both spines;
                // otherwise postpone until solved.
                if i1 == i2 {
                    let (origin, octx) = self
                        .metas
                        .get(i1)
                        .map(|e| (e.origin_len, e.origin_ctx.clone()))
                        .unwrap_or((0, None));
                    let prefix = origin.min(s1.len());
                    if s1.len() == s2.len() && origin <= s1.len() {
                        let ucons_snapshot = self.ucons.len();
                        let mut all_eq = true;
                        for j in 0..prefix {
                            let x = &s1[j];
                            let y = &s2[j];
                            if contains_meta(x) || contains_meta(y) {
                                all_eq = false;
                                break;
                            }
                            let ty_j_opt = octx
                                .as_ref()
                                .and_then(|oc| oc.types.get(j).and_then(|o| o.clone()))
                                .map(|t| {
                                    if j == 0 {
                                        t
                                    } else {
                                        let mut map = HashMap::new();
                                        for (k, v) in s1[..j].iter().enumerate() {
                                            map.insert(k, v.clone());
                                        }
                                        subst_vars_value(&t, &map)
                                    }
                                });
                            let Some(ty_j) = ty_j_opt else {
                                all_eq = false;
                                break;
                            };
                            let ty_j = self.zonk_value(&ty_j)?;
                            if contains_meta(&ty_j) {
                                all_eq = false;
                                break;
                            }
                            let mut fuel_s = FUEL_LIMIT;
                            let mut var_types = ctx.conv_types(level);
                            if !self.conv_at(level, x, y, &ty_j, &mut var_types, &mut fuel_s)? {
                                all_eq = false;
                                break;
                            }
                        }
                        if all_eq {
                            return Ok(UOut::Eq);
                        }
                        self.ucons.truncate(ucons_snapshot);
                    }
                }
                self.postpone(ctx, wa, wb, wty_opt);
                return Ok(UOut::Defer);
            }
            _ => {}
        }
        // Rigid pairs: decompose structurally if unknowns hide inside; otherwise
        // type-directed conversion decides.
        if contains_meta(&wa) || contains_meta(&wb) {
            return self.unify_rigid(&wa, &wb, wty_opt.as_ref(), ctx, level);
        }
        let mut fuel2 = FUEL_LIMIT;
        let mut var_types = ctx.conv_types(level);
        match wty_opt {
            Some(ref wty) if matches!(wty, Value::Sort(_)) => {
                match self.conv_type(level, &wa, &wb, &mut var_types, &mut fuel2) {
                    Ok(true) => Ok(UOut::Eq),
                    Ok(false) => Ok(UOut::Mismatch),
                    Err(e) => Err(CheckError::from(e)),
                }
            }
            Some(wty) if contains_meta(&wty) => {
                self.postpone(ctx, wa, wb, Some(wty));
                Ok(UOut::Defer)
            }
            Some(ref wty) => match self.conv_at(level, &wa, &wb, wty, &mut var_types, &mut fuel2) {
                Ok(true) => Ok(UOut::Eq),
                Ok(false) => Ok(UOut::Mismatch),
                Err(e) => Err(CheckError::from(e)),
            },
            None => {
                if is_type_head(&wa) || is_type_head(&wb) {
                    return match self.conv_type(level, &wa, &wb, &mut var_types, &mut fuel2) {
                        Ok(true) => Ok(UOut::Eq),
                        Ok(false) => Ok(UOut::Mismatch),
                        Err(e) => Err(CheckError::from(e)),
                    };
                }
                if matches!((&wa, &wb), (Value::Prim(Prim::Pt), Value::Prim(Prim::Pt)))
                    || matches!((&wa, &wb), (Value::Var(x), Value::Var(y)) if x == y)
                    || matches!((&wa, &wb), (Value::Prim(p1), Value::Prim(p2)) if p1 == p2)
                {
                    return Ok(UOut::Eq);
                }
                let ta = self.synth_value_type(&wa, ctx, level)?;
                let tb = self.synth_value_type(&wb, ctx, level)?;
                match (ta, tb) {
                    (Some(t1), Some(t2)) => {
                        let zt1 = self.zonk_value(&t1)?;
                        let zt2 = self.zonk_value(&t2)?;
                        if contains_meta(&zt1) || contains_meta(&zt2) {
                            self.postpone(ctx, wa, wb, None);
                            return Ok(UOut::Defer);
                        }
                        if !self
                            .conv_type(level, &zt1, &zt2, &mut var_types, &mut fuel2)
                            .map_err(CheckError::from)?
                        {
                            return Ok(UOut::Mismatch);
                        }
                        match self.conv_at(level, &wa, &wb, &zt1, &mut var_types, &mut fuel2) {
                            Ok(true) => Ok(UOut::Eq),
                            Ok(false) => Ok(UOut::Mismatch),
                            Err(e) => Err(CheckError::from(e)),
                        }
                    }
                    _ => match self.conv_neutral(level, &wa, &wb, &mut var_types, &mut fuel2) {
                        Ok(Some(_)) => Ok(UOut::Eq),
                        Ok(None) => Ok(UOut::Mismatch),
                        Err(e) => Err(CheckError::from(e)),
                    },
                }
            }
        }
    }

    /// Rigid-vs-rigid unification with unknowns nested inside.
    pub(super) fn unify_rigid(
        &mut self,
        a: &Value,
        b: &Value,
        ty: Option<&Value>,
        ctx: &Ctx,
        level: usize,
    ) -> Result<UOut, CheckError> {
        let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
        match (a, b) {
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
                let p_ckpt = self.postponed.len();
                match self.unify_inner(d1.as_ref(), d2.as_ref(), Some(&sort_ty), ctx, level)? {
                    UOut::Mismatch => Ok(UOut::Mismatch),
                    UOut::Defer => {
                        self.postponed.truncate(p_ckpt);
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                    UOut::Eq => {
                        let mut ctx2 = ctx.clone();
                        while ctx2.len() < level {
                            let lv = ctx2.len();
                            ctx2.push_untyped(Value::Var(lv));
                        }
                        let fresh = Value::Var(level);
                        let zd1 = self.zonk_value(d1)?;
                        let binder = if n1 != "_" && !n1.is_empty() {
                            n1.as_str()
                        } else {
                            n2.as_str()
                        };
                        ctx2.push_named(binder, zd1, fresh.clone());
                        let v1 = self.apply_closure(c1, fresh.clone())?;
                        let v2 = self.apply_closure(c2, fresh)?;
                        self.unify_inner(&v1, &v2, Some(&sort_ty), &ctx2, level + 1)
                    }
                }
            }
            (
                Value::Sigma {
                    name: n1,
                    dom: d1,
                    cod: c1,
                },
                Value::Sigma {
                    name: n2,
                    dom: d2,
                    cod: c2,
                },
            ) => {
                let p_ckpt = self.postponed.len();
                match self.unify_inner(d1.as_ref(), d2.as_ref(), Some(&sort_ty), ctx, level)? {
                    UOut::Mismatch => Ok(UOut::Mismatch),
                    UOut::Defer => {
                        self.postponed.truncate(p_ckpt);
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                    UOut::Eq => {
                        let mut ctx2 = ctx.clone();
                        while ctx2.len() < level {
                            let lv = ctx2.len();
                            ctx2.push_untyped(Value::Var(lv));
                        }
                        let fresh = Value::Var(level);
                        let zd1 = self.zonk_value(d1)?;
                        let binder = if n1 != "_" && !n1.is_empty() {
                            n1.as_str()
                        } else {
                            n2.as_str()
                        };
                        ctx2.push_named(binder, zd1, fresh.clone());
                        let v1 = self.apply_closure(c1, fresh.clone())?;
                        let v2 = self.apply_closure(c2, fresh)?;
                        self.unify_inner(&v1, &v2, Some(&sort_ty), &ctx2, level + 1)
                    }
                }
            }
            (Value::Either(a1, b1), Value::Either(a2, b2)) => {
                let p_ckpt = self.postponed.len();
                match self.unify_inner(a1.as_ref(), a2.as_ref(), Some(&sort_ty), ctx, level)? {
                    UOut::Mismatch => Ok(UOut::Mismatch),
                    UOut::Defer => {
                        self.postponed.truncate(p_ckpt);
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                    UOut::Eq => {
                        self.unify_inner(b1.as_ref(), b2.as_ref(), Some(&sort_ty), ctx, level)
                    }
                }
            }
            (Value::Quotient(a1, r1), Value::Quotient(a2, r2)) => {
                let p_ckpt = self.postponed.len();
                match self.unify_inner(a1.as_ref(), a2.as_ref(), Some(&sort_ty), ctx, level)? {
                    UOut::Mismatch => Ok(UOut::Mismatch),
                    UOut::Defer => {
                        self.postponed.truncate(p_ckpt);
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                    UOut::Eq => {
                        let za1 = self.zonk_value(a1)?;
                        let rel_ty = Value::Pi {
                            name: "_".to_string(),
                            dom: std::sync::Arc::new(za1.clone()),
                            cod: Closure::new(
                                crate::core::Env::from(vec![za1]),
                                Core::Pi {
                                    name: "_".to_string(),
                                    dom: Box::new(Core::Bound(1)),
                                    cod: std::sync::Arc::new(Core::Sort(Sort::Type(Level::Const(0)))),
                                },
                            ),
                        };
                        self.unify_inner(r1.as_ref(), r2.as_ref(), Some(&rel_ty), ctx, level)
                    }
                }
            }
            (Value::App(f1, a1), Value::App(f2, a2)) => {
                let p_ckpt = self.postponed.len();
                match self.unify_inner(f1.as_ref(), f2.as_ref(), None, ctx, level)? {
                    UOut::Mismatch => Ok(UOut::Mismatch),
                    UOut::Defer => {
                        self.postponed.truncate(p_ckpt);
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                    UOut::Eq => {
                        let zf1 = self.zonk_value(f1)?;
                        if let Some(fty) = self.synth_value_type(&zf1, ctx, level)? {
                            let mut fuel_f = FUEL_LIMIT;
                            if let Value::Pi { dom, .. } =
                                self.zonk_norm_head(&fty, ctx, level, &mut fuel_f)?
                            {
                                return self.unify_inner(
                                    a1.as_ref(),
                                    a2.as_ref(),
                                    Some(&dom),
                                    ctx,
                                    level,
                                );
                            }
                        }
                        self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                        Ok(UOut::Defer)
                    }
                }
            }
            (Value::Pair(a1, b1), Value::Pair(a2, b2)) => {
                if let Some(Value::Sigma { dom, cod, .. }) = ty {
                    let p_ckpt = self.postponed.len();
                    match self.unify_inner(
                        a1.as_ref(),
                        a2.as_ref(),
                        Some(dom.as_ref()),
                        ctx,
                        level,
                    )? {
                        UOut::Mismatch => Ok(UOut::Mismatch),
                        UOut::Defer => {
                            self.postponed.truncate(p_ckpt);
                            self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                            Ok(UOut::Defer)
                        }
                        UOut::Eq => {
                            let za1 = self.zonk_value(a1)?;
                            let cod_v = self.apply_closure(cod, za1)?;
                            self.unify_inner(b1.as_ref(), b2.as_ref(), Some(&cod_v), ctx, level)
                        }
                    }
                } else {
                    self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                    Ok(UOut::Defer)
                }
            }
            (Value::Inl(a1), Value::Inl(a2)) => {
                if let Some(Value::Either(l, _)) = ty {
                    self.unify_inner(a1.as_ref(), a2.as_ref(), Some(l.as_ref()), ctx, level)
                } else {
                    self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                    Ok(UOut::Defer)
                }
            }
            (Value::Inr(b1), Value::Inr(b2)) => {
                if let Some(Value::Either(_, r)) = ty {
                    self.unify_inner(b1.as_ref(), b2.as_ref(), Some(r.as_ref()), ctx, level)
                } else {
                    self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                    Ok(UOut::Defer)
                }
            }
            (Value::QuotMk(a1), Value::QuotMk(a2)) => {
                if let Some(Value::Quotient(dom, _)) = ty {
                    self.unify_inner(a1.as_ref(), a2.as_ref(), Some(dom.as_ref()), ctx, level)
                } else {
                    self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                    Ok(UOut::Defer)
                }
            }
            (Value::Fst(p1), Value::Fst(p2)) | (Value::Snd(p1), Value::Snd(p2)) => {
                self.unify_inner(p1.as_ref(), p2.as_ref(), None, ctx, level)
            }
            (Value::Lam { name: l1, body: b1 }, Value::Lam { name: l2, body: b2 }) => {
                if let Some(Value::Pi { name: pn, dom, cod }) = ty {
                    let mut ctx2 = ctx.clone();
                    while ctx2.len() < level {
                        let lv = ctx2.len();
                        ctx2.push_untyped(Value::Var(lv));
                    }
                    let fresh = Value::Var(level);
                    let zdom = self.zonk_value(dom)?;
                    let binder = if l1 != "_" && !l1.is_empty() {
                        l1.as_str()
                    } else if l2 != "_" && !l2.is_empty() {
                        l2.as_str()
                    } else {
                        pn.as_str()
                    };
                    ctx2.push_named(binder, zdom, fresh.clone());
                    let v1 = self.apply_closure(b1, fresh.clone())?;
                    let v2 = self.apply_closure(b2, fresh.clone())?;
                    let cod_v = self.apply_closure(cod, fresh)?;
                    return self.unify_inner(&v1, &v2, Some(&cod_v), &ctx2, level + 1);
                }
                self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                Ok(UOut::Defer)
            }
            // `Pt` vs a neutral: Unit-eta only fires when the comparison type
            // is `Unit` and the neutral is meta-free.
            (Value::Prim(Prim::Pt), other) | (other, Value::Prim(Prim::Pt)) => {
                if matches!(ty, Some(Value::Prim(Prim::Unit)))
                    && !contains_meta(other)
                    && matches!(
                        other,
                        Value::Var(_)
                            | Value::Global(_, _)
                            | Value::App(_, _)
                            | Value::Fst(_)
                            | Value::Snd(_)
                    )
                {
                    return Ok(UOut::Eq);
                }
                self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                Ok(UOut::Defer)
            }
            _ => {
                self.postpone(ctx, a.clone(), b.clone(), ty.cloned());
                Ok(UOut::Defer)
            }
        }
    }

    /// Record a deferred equation alongside its checking context and optional
    /// comparison type.
    pub(super) fn postpone(&mut self, ctx: &Ctx, a: Value, b: Value, ty: Option<Value>) {
        self.postponed.push((ctx.clone(), a, b, ty));
    }

    /// Attempt `?id[spine] := rhs` (Miller pattern fragment).
    pub(super) fn solve_meta(
        &mut self,
        id: u32,
        span: Span,
        spine: &[Value],
        rhs: &Value,
        eq_ty: Option<&Value>,
        ctx: &Ctx,
    ) -> Result<UOut, CheckError> {
        self.ensure_meta(id, span, None, ctx.len(), ctx)?;
        let mut seen = Vec::new();
        for e in spine {
            match e {
                Value::Var(l) if !seen.contains(l) => seen.push(*l),
                _ => {
                    let (a, b) = (
                        self.zonk_value(&Value::Meta {
                            id,
                            span,
                            spine: spine.to_vec(),
                        })?,
                        self.zonk_value(rhs)?,
                    );
                    self.postpone(ctx, a, b, eq_ty.cloned());
                    return Ok(UOut::Defer);
                }
            }
        }
        let zrhs = self.zonk_value(rhs)?;
        if occurs_meta(id, &zrhs) {
            return Ok(UOut::Mismatch);
        }
        // Scope check: every free level in `zrhs` must appear in `spine` at
        // an index below `origin_len`.
        let (origin, ty_opt, octx_opt) = match self.metas.get(&id) {
            Some(e) => (e.origin_len, e.ty.clone(), e.origin_ctx.clone()),
            None => (0, None, None),
        };
        let mut levels = Vec::new();
        free_levels_value(&zrhs, &mut levels);
        for &l in &levels {
            let valid = seen
                .iter()
                .position(|&p| p == l)
                .is_some_and(|pos| pos < origin);
            if !valid {
                return Ok(UOut::Mismatch);
            }
        }
        if let Some(ty) = ty_opt {
            let zty = self.zonk_value(&ty)?;
            if occurs_meta(id, &zty) {
                return Ok(UOut::Mismatch);
            }
            let Some(octx) = octx_opt else {
                let a = self.zonk_value(&Value::Meta {
                    id,
                    span,
                    spine: spine.to_vec(),
                })?;
                self.postpone(ctx, a, zrhs, eq_ty.cloned());
                return Ok(UOut::Defer);
            };
            let mut tlevels = Vec::new();
            free_levels_value(&zty, &mut tlevels);
            if tlevels.iter().any(|l| *l >= octx.len()) {
                let a = self.zonk_value(&Value::Meta {
                    id,
                    span,
                    spine: spine.to_vec(),
                })?;
                self.postpone(ctx, a, zrhs, eq_ty.cloned());
                return Ok(UOut::Defer);
            }
            // Invert the Miller pattern `seen` back into the hole's creation
            // context `octx` so the candidate solution is typechecked against
            // `zty` under the hole's own binder types (blocking subsumption
            // / context-mismatch smuggling like `lower : Type0 -> *`).
            let mut inv_map = HashMap::new();
            for &l in &levels {
                let pos = seen
                    .iter()
                    .position(|&p| p == l)
                    .expect("scope-checked above");
                if pos >= octx.len()
                    || !matches!(octx.values.get(pos), Some(Value::Var(k)) if *k == pos)
                {
                    let a = self.zonk_value(&Value::Meta {
                        id,
                        span,
                        spine: spine.to_vec(),
                    })?;
                    self.postpone(ctx, a, zrhs, eq_ty.cloned());
                    return Ok(UOut::Defer);
                }
                inv_map.insert(l, Value::Var(pos));
            }
            // If any binder referenced by the candidate solution still has an
            // unsolved metavariable in its `octx` type, defer instead of failing
            // prematurely during `self.check`.
            for pos_val in inv_map.values() {
                if let Value::Var(pos) = *pos_val {
                    if let Some(Some(bty)) = octx.types.get(pos) {
                        let zbty = self.zonk_value(bty)?;
                        if contains_meta(&zbty) {
                            let a = self.zonk_value(&Value::Meta {
                                id,
                                span,
                                spine: spine.to_vec(),
                            })?;
                            self.postpone(ctx, a, zrhs, eq_ty.cloned());
                            return Ok(UOut::Defer);
                        }
                    }
                }
            }
            let remapped = subst_vars_value(&zrhs, &inv_map);
            let ckpt = self.ucheckpoint();
            let mut fuel_q = FUEL_LIMIT;
            match self.quote(octx.len(), &remapped, &mut fuel_q) {
                Ok(core) => {
                    if self.check(&core, &zty, &octx).is_err() {
                        self.urollback(&ckpt);
                        return Ok(UOut::Mismatch);
                    }
                }
                Err(_) => {
                    self.urollback(&ckpt);
                    return Ok(UOut::Mismatch);
                }
            }
        }
        self.assign_meta(
            id,
            MetaSolution {
                params: seen,
                body: zrhs,
            },
        );
        Ok(UOut::Eq)
    }

    pub(super) fn assign_meta(&mut self, id: u32, sol: MetaSolution) {
        if let Some(e) = self.metas.get_mut(&id) {
            debug_assert!(e.assigned.is_none(), "reassignment of hole {id}");
            e.assigned = Some(sol);
        }
    }

    /// Fresh level above everything a value mentions (for decomposition
    /// variables and quoting in messages).
    pub(super) fn above(&self, a: &Value, b: &Value) -> usize {
        let mut ls = Vec::new();
        free_levels_value(a, &mut ls);
        free_levels_value(b, &mut ls);
        ls.into_iter().max().map(|l| l + 1).unwrap_or(0)
    }

    /// Re-run postponed equations until no assignment lands.
    /// Every `UOut::Defer` from `unify_inner` already pushes its remaining
    /// deferred constraint(s) into `self.postponed`; new constraints pushed
    /// during `solve_meta`'s type check stay in `self.postponed` too and are
    /// never discarded.
    pub(super) fn drain_postponed(&mut self) -> Result<(), CheckError> {
        loop {
            let before = self.assigned_count();
            let mut failed: Option<CheckError> = None;
            let queue = std::mem::take(&mut self.postponed);
            for (pctx, a, b, ty) in queue {
                let level = pctx.len().max(self.above(&a, &b));
                match self.unify_inner(&a, &b, ty.as_ref(), &pctx, level) {
                    Ok(UOut::Eq) | Ok(UOut::Defer) => {}
                    Ok(UOut::Mismatch) => {
                        let lv = pctx.len().max(self.above(&a, &b));
                        let (sa, sb) = self.fmt_mismatch_at(&a, &b, &pctx, lv);
                        failed = Some(CheckError::new(format!(
                            "deferred equation failed: {sa} :! {sb}",
                        )));
                        self.postpone(&pctx, a, b, ty);
                        break;
                    }
                    Err(e) => {
                        failed = Some(e);
                        break;
                    }
                }
            }
            if let Some(e) = failed {
                return Err(e);
            }
            if self.assigned_count() == before {
                return Ok(());
            }
        }
    }

    /// Reject any deferred unification equations that remain unresolved even
    /// after draining (safety gate so no postponed constraint can vanish).
    pub(super) fn unresolved_postponed(&self) -> Result<(), CheckError> {
        if self.postponed.is_empty() {
            return Ok(());
        }
        let (pctx, a, b, _) = &self.postponed[0];
        let lv = pctx.len().max(self.above(a, b));
        let (sa, sb) = self.fmt_mismatch_at(a, b, pctx, lv);
        Err(CheckError::new(format!(
            "unresolved deferred equation ({} remaining): {sa} :! {sb}",
            self.postponed.len(),
        )))
    }

    /// Build structured reports (and zonked context snapshots) for all currently
    /// unassigned holes in id order, before per-definition rollback clears `metas`.
    pub(super) fn collect_hole_reports_and_snapshots(
        &self,
    ) -> (Vec<HoleReport>, Vec<HoleSnapshot>) {
        let mut ids: Vec<u32> = self
            .metas
            .iter()
            .filter_map(|(&id, m)| if m.assigned.is_none() { Some(id) } else { None })
            .collect();
        ids.sort_unstable();
        let mut reports = Vec::with_capacity(ids.len());
        let mut snapshots = Vec::with_capacity(ids.len());
        for id in ids {
            let e = self.metas.get(&id).expect("listed");
            let mut ctx_names: Vec<String> = Vec::new();
            let mut context: Vec<HoleContextEntry> = Vec::new();
            let mut z_ctx = Ctx::default();
            if let Some(ref origin_ctx) = e.origin_ctx {
                z_ctx.values = origin_ctx.values.clone();
                for i in 0..origin_ctx.len() {
                    let raw = origin_ctx.names.get(i).map(|s| s.as_str()).unwrap_or("");
                    let disp = if raw.is_empty() || raw == "_" {
                        "_".to_string()
                    } else if !ctx_names.iter().any(|n| n == raw) {
                        raw.to_string()
                    } else {
                        let mut k = 1u32;
                        loop {
                            let cand = format!("{raw}{k}");
                            if !ctx_names.iter().any(|n| n == &cand) {
                                break cand;
                            }
                            k += 1;
                        }
                    };
                    z_ctx.names.push(disp.clone());
                    if let Some(Some(ty_v)) = origin_ctx.types.get(i) {
                        let zty = self.zonk_value(ty_v).unwrap_or_else(|_| ty_v.clone());
                        let mut ls = Vec::new();
                        free_levels_value(&zty, &mut ls);
                        let lv = i.max(ls.into_iter().max().map(|l| l + 1).unwrap_or(0));
                        let ty_s = pretty_value_display(
                            &zty,
                            lv,
                            &ctx_names,
                            &self.gvals,
                            &self.gnames,
                            false,
                        );
                        let ty_norm = pretty_value_display(
                            &zty,
                            lv,
                            &ctx_names,
                            &self.gvals,
                            &self.gnames,
                            true,
                        );
                        context.push(HoleContextEntry {
                            name: disp.clone(),
                            ty: ty_s,
                            ty_norm,
                        });
                        z_ctx.types.push(Some(zty));
                    } else {
                        z_ctx.types.push(None);
                    }
                    ctx_names.push(disp);
                }
            }
            let z_expected_val =
                e.ty.as_ref()
                    .map(|t| self.zonk_value(t).unwrap_or_else(|_| t.clone()));
            let (expected_ty, expected_ty_norm) = match &z_expected_val {
                Some(zt) => {
                    let mut ls = Vec::new();
                    free_levels_value(zt, &mut ls);
                    let lv = ctx_names
                        .len()
                        .max(ls.into_iter().max().map(|l| l + 1).unwrap_or(0));
                    (
                        pretty_value_display(zt, lv, &ctx_names, &self.gvals, &self.gnames, false),
                        pretty_value_display(zt, lv, &ctx_names, &self.gvals, &self.gnames, true),
                    )
                }
                None => ("(type unknown)".to_string(), "(type unknown)".to_string()),
            };
            reports.push(HoleReport {
                id,
                span: e.span,
                context,
                expected_ty,
                expected_ty_norm,
            });
            snapshots.push(HoleSnapshot {
                ty: z_expected_val,
                origin_ctx: z_ctx,
            });
        }
        (reports, snapshots)
    }

    pub(super) fn collect_hole_reports(&self) -> Vec<HoleReport> {
        self.collect_hole_reports_and_snapshots().0
    }

    /// Build structured reports for all solved surface holes in id order,
    /// keeping the first entry per surface span.
    pub(super) fn collect_solved_hole_reports(&self) -> Vec<SolvedHoleReport> {
        let mut ids: Vec<u32> = self
            .metas
            .iter()
            .filter_map(|(&id, m)| if m.assigned.is_some() { Some(id) } else { None })
            .collect();
        ids.sort_unstable();

        let mut seen_spans: Vec<(usize, usize)> = Vec::new();
        let mut reports = Vec::new();
        for id in ids {
            let e = self.metas.get(&id).expect("listed");
            let sp_key = (e.span.start, e.span.end);
            if seen_spans.contains(&sp_key) {
                continue;
            }
            seen_spans.push(sp_key);

            let mut ctx_names: Vec<String> = Vec::new();
            if let Some(ref origin_ctx) = e.origin_ctx {
                for i in 0..origin_ctx.len() {
                    let raw = origin_ctx.names.get(i).map(|s| s.as_str()).unwrap_or("");
                    let disp = if raw.is_empty() || raw == "_" {
                        "_".to_string()
                    } else if !ctx_names.iter().any(|n| n == raw) {
                        raw.to_string()
                    } else {
                        let mut k = 1u32;
                        loop {
                            let cand = format!("{raw}{k}");
                            if !ctx_names.iter().any(|n| n == &cand) {
                                break cand;
                            }
                            k += 1;
                        }
                    };
                    ctx_names.push(disp);
                }
            }

            let sol = e.assigned.as_ref().expect("filtered assigned");
            let id_spine: Vec<Value> = sol.params.iter().map(|&p| Value::Var(p)).collect();
            let sol_val = instantiate_meta_sol(sol, &id_spine).unwrap_or_else(|| sol.body.clone());
            let z_sol = self.zonk_value(&sol_val).unwrap_or(sol_val);
            let mut ls_sol = Vec::new();
            free_levels_value(&z_sol, &mut ls_sol);
            let lv_sol = ctx_names
                .len()
                .max(ls_sol.into_iter().max().map(|l| l + 1).unwrap_or(0));
            let solution =
                pretty_value_display(&z_sol, lv_sol, &ctx_names, &self.gvals, &self.gnames, false);
            let solution_norm =
                pretty_value_display(&z_sol, lv_sol, &ctx_names, &self.gvals, &self.gnames, true);

            let (ty, ty_norm) = match &e.ty {
                Some(t) => {
                    let zt = self.zonk_value(t).unwrap_or_else(|_| t.clone());
                    let mut ls = Vec::new();
                    free_levels_value(&zt, &mut ls);
                    let lv = ctx_names
                        .len()
                        .max(ls.into_iter().max().map(|l| l + 1).unwrap_or(0));
                    (
                        pretty_value_display(&zt, lv, &ctx_names, &self.gvals, &self.gnames, false),
                        pretty_value_display(&zt, lv, &ctx_names, &self.gvals, &self.gnames, true),
                    )
                }
                None => ("(type unknown)".to_string(), "(type unknown)".to_string()),
            };

            reports.push(SolvedHoleReport {
                id,
                span: e.span,
                ty,
                ty_norm,
                solution,
                solution_norm,
            });
        }
        reports
    }

    /// Report every unassigned hole (id order) with its location and
    /// expected type. Called after draining: anything listed here is
    /// genuinely undetermined, and the definition fails.
    pub(super) fn unsolved_holes(&self) -> Result<(), CheckError> {
        let reports = self.collect_hole_reports();
        if reports.is_empty() {
            return Ok(());
        }
        let mut parts = Vec::new();
        for r in reports {
            let e = self.metas.get(&r.id).expect("listed");
            parts.push(format!(
                "hole `_` at {}: expected {}",
                self.hole_loc(e.span),
                r.expected_ty
            ));
        }
        Err(CheckError::new(format!(
            "unsolved hole(s): {}",
            parts.join("; ")
        )))
    }

    pub(super) fn assigned_count(&self) -> usize {
        self.metas.values().filter(|m| m.assigned.is_some()).count()
    }

    /// Elaborate a `_` hole against a known expected type: fill it when the
    /// type determines the term (`()` inhabits `Unit`), otherwise record an
    /// unsolved metavariable and succeed.
    pub(super) fn check_hole(
        &mut self,
        id: u32,
        span: Span,
        expected: &Value,
        ctx: &Ctx,
    ) -> Result<(), CheckError> {
        let assigned = self.metas.get(&id).is_some_and(|e| e.assigned.is_some());
        if assigned {
            return self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx);
        }
        let mut fuel = FUEL_LIMIT;
        let exp = self.norm_head(expected, ctx, &mut fuel)?;
        match &exp {
            Value::Prim(Prim::Unit) => {
                self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx)?;
                let params: Vec<usize> = (0..ctx.len()).collect();
                self.assign_meta(
                    id,
                    MetaSolution {
                        params,
                        body: Value::Prim(Prim::Pt),
                    },
                );
                Ok(())
            }
            _ => {
                self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx)?;
                Ok(())
            }
        }
    }
}
