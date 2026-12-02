//! Elaboration holes, Miller-pattern unification, postponed equations, and
//! hole diagnostics.

use std::collections::HashMap;
use crate::core::{
    pretty_core, pretty_value, subst_vars_value, Closure, Core, Prim, Sort, Value, FUEL_LIMIT,
};
use crate::levels::Level;
use crate::lexer::Span;
use crate::meta::{contains_meta, free_levels_value, occurs_meta};
use super::{
    CheckError, Checker, Ctx, MetaEntry, MetaSolution, UOut, instantiate_meta_sol, is_type_head,
};

impl Checker {
    /// Resolve surface hole `id` to its metavariable, creating the entry on
    /// first contact. Re-encounters shrink `origin_len` (sound solution
    /// scope) and unify differing recorded types (one unknown, one type).
    pub(super) fn ensure_meta(&mut self, id: u32, span: Span, ty: Option<Value>, origin_len: usize, ctx: &Ctx) -> Result<(), CheckError> {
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
                    MetaEntry { span, ty, origin_ctx, origin_len, assigned: None },
                );
                return Ok(());
            }
        }
        if let Some((new, solved)) = newly_typed {
            if occurs_meta(id, &new) {
                return Err(CheckError::new("hole `_` used at inconsistent types".to_string()));
            }
            let ctx_spine: Vec<Value> = (0..ctx.len()).map(Value::Var).collect();
            let inst = instantiate_meta_sol(&solved, &ctx_spine)
                .ok_or_else(|| CheckError::new("hole solution cannot be re-checked in current context".to_string()))?;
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
            UOut::Mismatch => Err(CheckError::new("hole `_` used at inconsistent types".to_string())),
            _ => Ok(()),
        }
    }

    pub(super) fn unify(&mut self, a: &Value, b: &Value, ty: Option<&Value>, ctx: &Ctx, val: &Core) -> Result<(), CheckError> {
        match self.unify_inner(a, b, ty, ctx, ctx.len())? {
            UOut::Mismatch => {
                let za = self.zonk_value(a)?;
                let zb = self.zonk_value(b)?;
                Err(CheckError::new(format!(
                    "{} : {} :! {}",
                    pretty_core(val, &self.gnames),
                    pretty_value(&za, ctx.len(), &self.gvals, &self.gnames),
                    pretty_value(&zb, ctx.len(), &self.gvals, &self.gnames),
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
            if matches!(&z, Value::Meta { id, .. } if self.metas.get(id).is_some_and(|e| e.assigned.is_some())) {
                cur = z;
                continue;
            }
            return self.whnf(&z, fuel).map_err(CheckError::from);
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
        let mut fuel = FUEL_LIMIT;
        let wa = self.zonk_whnf(a, &mut fuel)?;
        let wb = self.zonk_whnf(b, &mut fuel)?;
        let wty_opt = match ty {
            Some(t) => Some(self.zonk_whnf(t, &mut fuel)?),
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
            (Value::Meta { id: i1, spine: s1, .. }, Value::Meta { id: i2, spine: s2, .. }) => {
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
            Some(ref wty) => {
                match self.conv_at(level, &wa, &wb, wty, &mut var_types, &mut fuel2) {
                    Ok(true) => Ok(UOut::Eq),
                    Ok(false) => Ok(UOut::Mismatch),
                    Err(e) => Err(CheckError::from(e)),
                }
            }
            None => {
                if is_type_head(&wa) || is_type_head(&wb) {
                    return match self.conv_type(level, &wa, &wb, &mut var_types, &mut fuel2) {
                        Ok(true) => Ok(UOut::Eq),
                        Ok(false) => Ok(UOut::Mismatch),
                        Err(e) => Err(CheckError::from(e)),
                    };
                }
                if matches!((&wa, &wb), (Value::Prim(Prim::Pt), Value::Prim(Prim::Pt))) {
                    return Ok(UOut::Eq);
                }
                let syn = match self.synth_value_type(&wa, ctx, level)? {
                    Some(t) => Some(t),
                    None => self.synth_value_type(&wb, ctx, level)?,
                };
                match syn {
                    Some(t) => {
                        let zt = self.zonk_value(&t)?;
                        if contains_meta(&zt) {
                            self.postpone(ctx, wa, wb, Some(zt));
                            return Ok(UOut::Defer);
                        }
                        match self.conv_at(level, &wa, &wb, &zt, &mut var_types, &mut fuel2) {
                            Ok(true) => Ok(UOut::Eq),
                            Ok(false) => Ok(UOut::Mismatch),
                            Err(e) => Err(CheckError::from(e)),
                        }
                    }
                    None => {
                        match self.conv_neutral(level, &wa, &wb, &mut var_types, &mut fuel2) {
                            Ok(Some(_)) => Ok(UOut::Eq),
                            Ok(None) => Ok(UOut::Mismatch),
                            Err(e) => Err(CheckError::from(e)),
                        }
                    }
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
            (Value::Pi { dom: d1, cod: c1, .. }, Value::Pi { dom: d2, cod: c2, .. }) => {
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
                        ctx2.push(zd1, fresh.clone());
                        let v1 = self.apply_closure(c1, fresh.clone())?;
                        let v2 = self.apply_closure(c2, fresh)?;
                        self.unify_inner(&v1, &v2, Some(&sort_ty), &ctx2, level + 1)
                    }
                }
            }
            (Value::Sigma { dom: d1, cod: c1, .. }, Value::Sigma { dom: d2, cod: c2, .. }) => {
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
                        ctx2.push(zd1, fresh.clone());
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
                    UOut::Eq => self.unify_inner(b1.as_ref(), b2.as_ref(), Some(&sort_ty), ctx, level),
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
                            dom: Box::new(za1.clone()),
                            cod: Closure::new(
                                vec![za1],
                                Core::Pi {
                                    name: "_".to_string(),
                                    dom: Box::new(Core::Bound(1)),
                                    cod: Box::new(Core::Sort(Sort::Type(Level::Const(0)))),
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
                            if let Value::Pi { dom, .. } = self.zonk_whnf(&fty, &mut fuel_f)? {
                                return self.unify_inner(a1.as_ref(), a2.as_ref(), Some(&dom), ctx, level);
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
                    match self.unify_inner(a1.as_ref(), a2.as_ref(), Some(dom.as_ref()), ctx, level)? {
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
            (Value::Lam { body: b1, .. }, Value::Lam { body: b2, .. }) => {
                if let Some(Value::Pi { dom, cod, .. }) = ty {
                    let mut ctx2 = ctx.clone();
                    while ctx2.len() < level {
                        let lv = ctx2.len();
                        ctx2.push_untyped(Value::Var(lv));
                    }
                    let fresh = Value::Var(level);
                    let zdom = self.zonk_value(dom)?;
                    ctx2.push(zdom, fresh.clone());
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
            let valid = seen.iter().position(|&p| p == l).is_some_and(|pos| pos < origin);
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
                let a = self.zonk_value(&Value::Meta { id, span, spine: spine.to_vec() })?;
                self.postpone(ctx, a, zrhs, eq_ty.cloned());
                return Ok(UOut::Defer);
            };
            let mut tlevels = Vec::new();
            free_levels_value(&zty, &mut tlevels);
            if tlevels.iter().any(|l| *l >= octx.len()) {
                let a = self.zonk_value(&Value::Meta { id, span, spine: spine.to_vec() })?;
                self.postpone(ctx, a, zrhs, eq_ty.cloned());
                return Ok(UOut::Defer);
            }
            // Invert the Miller pattern `seen` back into the hole's creation
            // context `octx` so the candidate solution is typechecked against
            // `zty` under the hole's own binder types (blocking subsumption
            // / context-mismatch smuggling like `lower : Type0 -> *`).
            let mut inv_map = HashMap::new();
            for &l in &levels {
                let pos = seen.iter().position(|&p| p == l).expect("scope-checked above");
                if pos >= octx.len()
                    || !matches!(octx.values.get(pos), Some(Value::Var(k)) if *k == pos)
                {
                    let a = self.zonk_value(&Value::Meta { id, span, spine: spine.to_vec() })?;
                    self.postpone(ctx, a, zrhs, eq_ty.cloned());
                    return Ok(UOut::Defer);
                }
                inv_map.insert(l, Value::Var(pos));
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
        self.assign_meta(id, MetaSolution { params: seen, body: zrhs });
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
                        let za = self.zonk_value(&a)?;
                        let zb = self.zonk_value(&b)?;
                        let lv = pctx.len().max(self.above(&za, &zb));
                        failed = Some(CheckError::new(format!(
                            "deferred equation failed: {} :! {}",
                            pretty_value(&za, lv, &self.gvals, &self.gnames),
                            pretty_value(&zb, lv, &self.gvals, &self.gnames),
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
        let za = self.zonk_value(a).unwrap_or_else(|_| a.clone());
        let zb = self.zonk_value(b).unwrap_or_else(|_| b.clone());
        let lv = pctx.len().max(self.above(&za, &zb));
        Err(CheckError::new(format!(
            "unresolved deferred equation ({} remaining): {} :! {}",
            self.postponed.len(),
            pretty_value(&za, lv, &self.gvals, &self.gnames),
            pretty_value(&zb, lv, &self.gvals, &self.gnames),
        )))
    }

    /// Report every unassigned hole (id order) with its location and
    /// expected type. Called after draining: anything listed here is
    /// genuinely undetermined, and the definition fails.
    pub(super) fn unsolved_holes(&self) -> Result<(), CheckError> {
        let mut ids: Vec<u32> = self
            .metas
            .iter()
            .filter_map(|(&id, m)| if m.assigned.is_none() { Some(id) } else { None })
            .collect();
        ids.sort_unstable();
        if ids.is_empty() {
            return Ok(());
        }
        let mut parts = Vec::new();
        for id in ids {
            let e = self.metas.get(&id).expect("listed");
            let ty_s = match &e.ty {
                Some(t) => {
                    let zt = self.zonk_value(t).unwrap_or_else(|_| t.clone());
                    let mut ls = Vec::new();
                    free_levels_value(&zt, &mut ls);
                    let lv = ls.into_iter().max().map(|l| l + 1).unwrap_or(0);
                    pretty_value(&zt, lv, &self.gvals, &self.gnames)
                }
                None => "(type unknown)".to_string(),
            };
            parts.push(format!("hole `_` at {}: expected {}", self.hole_loc(e.span), ty_s));
        }
        Err(CheckError::new(format!("unsolved hole(s): {}", parts.join("; "))))
    }

    pub(super) fn assigned_count(&self) -> usize {
        self.metas.values().filter(|m| m.assigned.is_some()).count()
    }

    /// Elaborate a `_` hole against a known expected type: fill it when the
    /// type determines the term (functions eta-expand, `()` inhabits `Unit`),
    /// otherwise record an unsolved metavariable and succeed.
    pub(super) fn check_hole(&mut self, id: u32, span: Span, expected: &Value, ctx: &Ctx) -> Result<(), CheckError> {
        let assigned = self.metas.get(&id).is_some_and(|e| e.assigned.is_some());
        if assigned {
            return self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx);
        }
        let mut fuel = FUEL_LIMIT;
        let exp = self.whnf(expected, &mut fuel)?;
        match &exp {
            Value::Pi { dom, cod, .. } => {
                let mut ctx2 = ctx.clone();
                let fresh = Value::Var(ctx2.len());
                ctx2.push((**dom).clone(), fresh.clone());
                let cod_v = self.apply_closure(cod, fresh)?;
                let inner = self.fresh_hole();
                let inner_core = Core::Hole { id: inner, span, spine: None };
                self.ensure_meta(inner, span, Some(cod_v.clone()), ctx2.len(), &ctx2)?;
                self.check(&inner_core, &cod_v, &ctx2)?;
                let lam = Value::Lam {
                    name: "_".to_string(),
                    body: Closure::new(ctx.values.clone(), inner_core),
                };
                self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx)?;
                let params: Vec<usize> = (0..ctx.len()).collect();
                self.assign_meta(id, MetaSolution { params, body: lam });
                Ok(())
            }
            Value::Prim(Prim::Unit) => {
                self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx)?;
                let params: Vec<usize> = (0..ctx.len()).collect();
                self.assign_meta(id, MetaSolution { params, body: Value::Prim(Prim::Pt) });
                Ok(())
            }
            _ => {
                self.ensure_meta(id, span, Some(expected.clone()), ctx.len(), ctx)?;
                Ok(())
            }
        }
    }
}