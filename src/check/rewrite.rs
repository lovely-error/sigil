//! Proof-gated rewrite rule admission pipeline (`rewrite <name>;`).
//!
//! Gates (in order):
//! 0. Proof & universe-scheme gate (closed checked def, empty retained constraints
//!    on level variables surviving in the normalized equation).
//! 1. Structural Leibniz equality extraction `∀x̄. (P : T -> *) -> P l -> P r`,
//!    redundancy check (`l ≡ r`), and full βδιR-normalization via typed quoting.
//! 2. Direction validation, non-circular static pattern-forcing & CPO orientation
//!    (`l ~> r`, then `r ~> l`): non-variable neutral head, pattern hygiene,
//!    strict linearity + binder exhaustiveness, non-wildcard level-var binding,
//!    CPO decrease, and non-circular type determination (without `base_ctx`
//!    assumptions) emitting targeted `SortFamilyGuard` / `WildEqGuard` runtime
//!    guards only where needed.
//! 3. Confluence: ι-critical-pair joinability for every eliminator scrutinee
//!    variable in LHS (rejecting reducible applied-variable or wildcard
//!    scrutinees), plus rule-vs-rule critical-pair joinability (including
//!    proper self-overlaps).
//! 4. Commit into `GlobalVals.rules` (keeping the theorem valid on any rejection).

use std::collections::HashMap;
use std::sync::Arc;

use super::{Checker, Ctx, MetaEntry, RewriteEntry, UOut};
use crate::core::{
    apply_pat_subst, apply_pat_subst_shifted, classify_lhs_head, core_to_pat, eval, eval_prim_type,
    has_free_local, is_unary_miller_var, level_vars_constraint, level_vars_core,
    level_vars_pat_non_wild, no_metas, prim_conv_type, quote_typed_m, subst_level_core,
    subst_vars_value, unify_pats, unify_pats_nested, validate_direction_pat, Closure, ConvCtx, Core,
    DirectionReject, Env, EtaBind, EvalCtx, GlobalVals, Pat, PatUnify, Prim, RewriteReject,
    RewriteRule, Sort, SortFamilyGuard, Value, WildEqGuard, EVAL_DEPTH_LIMIT, FUEL_LIMIT,
};
use crate::levels::{check_satisfiable, Constraint, Level, Rel};
use crate::lexer::Span;
use crate::meta::{contains_meta, used_free_levels_value};

impl Checker {
    /// Check a top-level `rewrite <name>;` directive.
    /// A rejected theorem remains completely valid in `gnames`/`gtypes`/`gvals`.
    pub(super) fn check_rewrite(&mut self, name: String, _name_span: Span, span: Span) {
        let outcome = self.admit_rewrite(&name);
        self.rewrites.push(RewriteEntry {
            name,
            span,
            outcome,
        });
    }

    fn admit_rewrite(&mut self, name: &str) -> Result<usize, RewriteReject> {
        // Gate 0: Proof & universe-scheme gate.
        let Some(ix) = self.gnames.iter().position(|n| n == name) else {
            return Err(RewriteReject::UnknownGlobal);
        };
        if self.failed.get(ix).copied().unwrap_or(true) {
            return Err(RewriteReject::FailedGlobal);
        }
        let Some(ty_v) = self.gtypes[ix].clone() else {
            return Err(RewriteReject::FailedGlobal);
        };
        let scheme = self.gschemes[ix].clone();

        // Gate 1: Extract `∀x̄. (P : T -> *) -> P l -> P r`.
        let extracted = self.extract_leibniz_equation(&ty_v)?;
        let arity = extracted.var_types.len();

        // Redundancy check: if `l ≡ r` already holds under current conversion, reject.
        {
            let mut fuel = FUEL_LIMIT;
            let mut local_ucs = Vec::new();
            let mut vt: Vec<Option<Value>> =
                extracted.var_types.iter().cloned().map(Some).collect();
            let mut conv = ConvCtx::new(&self.gvals, &no_metas, &mut fuel, &mut local_ucs, true);
            let already_eq = conv
                .conv_at(
                    arity,
                    &extracted.lhs,
                    &extracted.rhs,
                    &extracted.eq_ty,
                    &mut vt,
                    0,
                )
                .map_err(RewriteReject::EvalError)?;
            if already_eq && local_ucs.is_empty() {
                return Err(RewriteReject::AlreadyConvertible);
            }
        }

        // Full βδιR-normalization via typed quoting (unfolds all transparent globals
        // and applies both unconditional and guarded active rewrite rules).
        let mut fuel_q = FUEL_LIMIT;
        let vt_all: Vec<Option<Value>> = extracted.var_types.iter().cloned().map(Some).collect();
        let lhs_norm = quote_typed_m(
            arity,
            &extracted.lhs,
            &vt_all,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
            false,
        )
        .map_err(RewriteReject::EvalError)?;
        let rhs_norm = quote_typed_m(
            arity,
            &extracted.rhs,
            &vt_all,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
            false,
        )
        .map_err(RewriteReject::EvalError)?;
        let eq_ty_norm = quote_typed_m(
            arity,
            &extracted.eq_ty,
            &vt_all,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
            false,
        )
        .map_err(RewriteReject::EvalError)?;
        let mut var_types_norm = Vec::with_capacity(arity);
        for (k, vt) in extracted.var_types.iter().enumerate() {
            let vt_c = quote_typed_m(
                k,
                vt,
                &vt_all[..k],
                &self.gvals,
                &no_metas,
                &mut fuel_q,
                0,
                false,
            )
            .map_err(RewriteReject::EvalError)?;
            var_types_norm.push(vt_c);
        }

        // Check universe constraints only against level variables surviving in the
        // *normalized* equation (proof-body-only constraints were already verified
        // satisfiable at `finalize_decl` and do not constrain rule instantiation).
        let mut ty_lvs = Vec::new();
        level_vars_core(&lhs_norm, &mut ty_lvs);
        level_vars_core(&rhs_norm, &mut ty_lvs);
        level_vars_core(&eq_ty_norm, &mut ty_lvs);
        for vt in &var_types_norm {
            level_vars_core(vt, &mut ty_lvs);
        }
        if !ty_lvs.is_empty() {
            let mut con_lvs = Vec::new();
            for c in &scheme.constraints {
                level_vars_constraint(c, &mut con_lvs);
            }
            if ty_lvs.iter().any(|u| con_lvs.contains(u)) {
                return Err(RewriteReject::ConstrainedUniverseScheme);
            }
        }

        // Gate 2: Orientation, non-circular static pattern forcing, forced
        // dot-pattern inference, & CPO termination (`l ~> r`, then `r ~> l`).
        let (head, spine_arity, lhs_pat, rhs_core, sort_guards, wild_guards) =
            match self.orient_direction(
                &lhs_norm,
                &rhs_norm,
                &eq_ty_norm,
                &var_types_norm,
                arity,
                &ty_lvs,
            ) {
                Ok(ok) => (
                    ok.head,
                    ok.spine_arity,
                    ok.lhs_pat,
                    rhs_norm.clone(),
                    ok.sort_guards,
                    ok.wild_guards,
                ),
                Err(fwd) => {
                    match self.orient_direction(
                        &rhs_norm,
                        &lhs_norm,
                        &eq_ty_norm,
                        &var_types_norm,
                        arity,
                        &ty_lvs,
                    ) {
                        Ok(ok) => (
                            ok.head,
                            ok.spine_arity,
                            ok.lhs_pat,
                            lhs_norm.clone(),
                            ok.sort_guards,
                            ok.wild_guards,
                        ),
                        Err(rev) => return Err(RewriteReject::Unorientable { fwd, rev }),
                    }
                }
            };

        let candidate = RewriteRule {
            id: self.gvals.rules.len(),
            proof_global: ix,
            proof_name: name.to_string(),
            level_vars: ty_lvs,
            arity,
            var_types: var_types_norm,
            eq_ty: eq_ty_norm,
            head,
            spine_arity,
            lhs: lhs_pat,
            rhs: rhs_core,
            sort_guards,
            wild_guards,
        };

        // Gate 3: Confluence (ι-critical pairs + rule-vs-rule critical pairs).
        let mut spec_globals = self.gvals.clone();
        spec_globals.rules.push(candidate.clone());

        check_iota_critical_pairs(&candidate, &self.gvals, &spec_globals)?;
        check_rule_critical_pairs(&candidate, &self.gvals, &spec_globals)?;

        // Gate 4: Commit.
        let rule_id = self.gvals.rules.push(candidate);
        Ok(rule_id)
    }

    /// Validate one orientation `lhs_core ~> rhs_core`:
    /// 1. Check head admissibility, redex freedom, binder exhaustiveness,
    ///    and (if non-linear) infer forced dot-patterns (`Pat::Wild`).
    /// 2. Run the non-circular static pattern-forcing check (without assuming
    ///    `var_types_norm` in `base_ctx`) on EVERY candidate pattern, emitting
    ///    targeted `SortFamilyGuard`s and `WildEqGuard`s only where needed.
    /// 3. Verify non-wildcard level-var binding and CPO decrease.
    fn orient_direction(
        &mut self,
        lhs_core: &Core,
        rhs_core: &Core,
        eq_ty_norm: &Core,
        var_types_norm: &[Core],
        arity: usize,
        ty_lvs: &[u32],
    ) -> Result<OrientedRule, DirectionReject> {
        let base_pat = core_to_pat(lhs_core, arity, true)?;
        if classify_lhs_head(&base_pat).is_none() {
            return Err(DirectionReject::InvalidHead);
        }

        let mut occs: Vec<VarOcc> = Vec::new();
        let mut path_buf = Vec::new();
        let mut scrutinee_paths: Vec<Vec<PathStep>> = Vec::new();
        collect_var_occs(&base_pat, &mut path_buf, 3, &mut occs, &mut scrutinee_paths);

        let mut by_var: Vec<Vec<usize>> = vec![Vec::new(); arity];
        for (idx, occ) in occs.iter().enumerate() {
            by_var[occ.var].push(idx);
        }
        let mut first_nonlin = 0usize;
        let mut found_nonlin = false;
        for (v, list) in by_var.iter().enumerate() {
            if list.is_empty() {
                return Err(DirectionReject::UnusedBinder(v));
            }
            if list.len() > 1 && !found_nonlin {
                first_nonlin = v;
                found_nonlin = true;
            }
        }

        if !found_nonlin {
            let (head, spine_arity, lhs_pat, _rhs_pat) =
                validate_direction_pat(base_pat, lhs_core, rhs_core, arity, ty_lvs)?;
            let (final_pat, sort_guards, wild_guards) = self
                .verify_forced_pattern_and_guards(
                    &lhs_pat,
                    lhs_core,
                    rhs_core,
                    eq_ty_norm,
                    var_types_norm,
                    arity,
                    ty_lvs,
                )
                .map_err(|err| err.into_direction_reject(first_nonlin))?;
            return Ok(OrientedRule {
                head,
                spine_arity,
                lhs_pat: final_pat,
                sort_guards,
                wild_guards,
            });
        }

        // Non-linear LHS: choose primary occurrences, coarsen App-heads, and
        // iteratively refine `Pat::Wild` candidates under non-circular forcing.
        let mut primary_of: Vec<Vec<PathStep>> = vec![Vec::new(); arity];
        let mut wild_paths: Vec<Vec<PathStep>> = Vec::new();
        for (v, list) in by_var.iter().enumerate() {
            let best_idx = *list
                .iter()
                .max_by_key(|&&idx| (occs[idx].priority, usize::MAX - idx))
                .expect("non-empty list");
            primary_of[v] = occs[best_idx].path.clone();
            for &idx in list {
                if idx != best_idx {
                    wild_paths.push(occs[idx].path.clone());
                }
            }
        }

        // Pre-coarsen `App`-head wild paths (`?B x` -> `.(B x)`, `?f a` -> `.(f a)`)
        // to fixed point so holes never sit in `infer`-head position.
        loop {
            let mut lifted = false;
            let snapshot = wild_paths.clone();
            for wp in &snapshot {
                if wp.last() == Some(&PathStep::AppF) && wp.len() > 1 {
                    let parent = wp[..wp.len() - 1].to_vec();
                    if !scrutinee_paths.contains(&parent)
                        && !primary_of.iter().any(|p| p.starts_with(&parent))
                    {
                        wild_paths.retain(|p| !p.starts_with(&parent));
                        wild_paths.push(parent);
                        lifted = true;
                        break;
                    }
                }
            }
            if !lifted {
                break;
            }
        }

        let mut rotated_vars: Vec<Vec<Vec<PathStep>>> = vec![Vec::new(); arity];
        let mut last_reject = DirectionReject::NonLinearVar(first_nonlin);

        for _attempt in 0..8 {
            let candidate_pat = build_wild_pat(&base_pat, &mut Vec::new(), &wild_paths, 0);
            match self.verify_forced_pattern_and_guards(
                &candidate_pat,
                lhs_core,
                rhs_core,
                eq_ty_norm,
                var_types_norm,
                arity,
                ty_lvs,
            ) {
                Ok((final_pat, sort_guards, wild_guards)) => {
                    let (head, spine_arity, _lhs_pat, _rhs_pat) =
                        validate_direction_pat(candidate_pat, lhs_core, rhs_core, arity, ty_lvs)?;
                    return Ok(OrientedRule {
                        head,
                        spine_arity,
                        lhs_pat: final_pat,
                        sort_guards,
                        wild_guards,
                    });
                }
                Err(ferr) => {
                    let unsolved_paths = match &ferr {
                        ForceVerifyErr::UnsolvedWilds(paths) => paths.clone(),
                        _ => Vec::new(),
                    };
                    last_reject = ferr.into_direction_reject(first_nonlin);

                    let mut progressed = false;
                    if !unsolved_paths.is_empty() {
                        for up in &unsolved_paths {
                            if let Some(anc) = find_coarsenable_ancestor(
                                &base_pat,
                                up,
                                &primary_of,
                                &scrutinee_paths,
                                &wild_paths,
                            ) {
                                wild_paths.retain(|wp| !wp.starts_with(&anc));
                                wild_paths.push(anc);
                                progressed = true;
                                break;
                            }
                        }
                        if !progressed {
                            for up in &unsolved_paths {
                                if let Some(Pat::Var(v)) = pat_at_path(&base_pat, up) {
                                    let old_primary = primary_of[*v].clone();
                                    if !scrutinee_paths.contains(&old_primary)
                                        && !rotated_vars[*v].contains(up)
                                    {
                                        rotated_vars[*v].push(old_primary.clone());
                                        wild_paths.retain(|wp| wp != up);
                                        if !wild_paths.contains(&old_primary) {
                                            wild_paths.push(old_primary);
                                        }
                                        primary_of[*v] = up.clone();
                                        progressed = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if !progressed {
                        break;
                    }
                }
            }
        }

        Err(last_reject)
    }

    /// Non-circular static type-determination pass over `candidate_pat`.
    ///
    /// Unlike checking in `base_ctx`, theorem variables `0..arity` begin with
    /// fresh unknown type metavariables `?T0 .. ?T{n-1}` (never initialized from
    /// `var_types_norm`). Every `Pat::Var(k)`'s forced type and every `Pat::Wild`
    /// hole must therefore be determined purely by the rigid primitive/constructor
    /// structure of `candidate_pat`.
    #[allow(clippy::too_many_arguments)]
    fn verify_forced_pattern_and_guards(
        &mut self,
        candidate_pat: &Pat,
        lhs_core: &Core,
        rhs_core: &Core,
        eq_ty_norm: &Core,
        var_types_norm: &[Core],
        arity: usize,
        ty_lvs: &[u32],
    ) -> Result<(Pat, Vec<SortFamilyGuard>, Vec<WildEqGuard>), ForceVerifyErr> {
        let ckpt = self.ucheckpoint();
        let force_level_start = self.levels.next_id();
        let res = self.verify_forced_pattern_inner(
            candidate_pat,
            lhs_core,
            rhs_core,
            eq_ty_norm,
            var_types_norm,
            arity,
            ty_lvs,
            &ckpt,
            force_level_start,
        );
        self.urollback(&ckpt);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_forced_pattern_inner(
        &mut self,
        candidate_pat: &Pat,
        lhs_core: &Core,
        rhs_core: &Core,
        eq_ty_norm: &Core,
        var_types_norm: &[Core],
        arity: usize,
        ty_lvs: &[u32],
        ckpt: &super::Checkpoint,
        force_level_start: u32,
    ) -> Result<(Pat, Vec<SortFamilyGuard>, Vec<WildEqGuard>), ForceVerifyErr> {
        let mut fctx = ForceCtx {
            arity,
            local_ctx: Ctx::default(),
            ty_metas: Vec::with_capacity(arity),
            forced_tys: vec![None; arity],
            wild_by_path: HashMap::new(),
            wilds: Vec::new(),
        };

        // Initialize theorem binders `0..arity` with fresh unknown type metas `?Tk`.
        for k in 0..arity {
            let tid = self.hole_supply;
            self.hole_supply += 1;
            let ty_sort = Value::Sort(Sort::Type(self.fresh_level()));
            self.metas.insert(
                tid,
                MetaEntry {
                    span: Span::empty(0),
                    ty: Some(ty_sort),
                    origin_ctx: Some(fctx.local_ctx.clone()),
                    origin_len: k,
                    assigned: None,
                },
            );
            let spine: Vec<Value> = (0..k).map(Value::Var).collect();
            let meta_ty = Value::Meta {
                id: tid,
                span: Span::empty(0),
                spine,
            };
            fctx.ty_metas.push(tid);
            fctx.local_ctx
                .push_named(format!("x{k}"), meta_ty, Value::Var(k));
        }

        // Pre-assign hole ids to every `Pat::Wild` in deterministic preorder
        // matching `match_pat_node`.
        collect_wild_slots(
            candidate_pat,
            0,
            &mut Vec::new(),
            &mut self.hole_supply,
            &mut fctx.wild_by_path,
            &mut fctx.wilds,
        );

        // Run bidirectional non-circular pattern forcing on `candidate_pat`.
        let mut path_buf = Vec::new();
        if let Err(e) = self.force_infer_pat(candidate_pat, &mut path_buf, &mut fctx) {
            return Err(match e {
                ForceStepErr::UnforcedVar(v) => ForceVerifyErr::UnforcedVar(v),
                ForceStepErr::Other => ForceVerifyErr::Failed,
            });
        }
        if self.drain_postponed().is_err() {
            return Err(ForceVerifyErr::Failed);
        }

        let no_new_ty_lv_constraints = !self.ucons[ckpt.ucons..].iter().any(|c| {
            let mut clvs = Vec::new();
            level_vars_constraint(c, &mut clvs);
            clvs.iter().any(|u| ty_lvs.contains(u))
        });
        let constraints_ok = no_new_ty_lv_constraints && check_satisfiable(&self.ucons).is_ok();
        let postponed_ok = self.postponed.len() == ckpt.postponed;

        // 1. Check every `Pat::Wild` hole solved to `orig`, and build its `WildEqGuard`.
        let mut unsolved_paths: Vec<Vec<PathStep>> = Vec::new();
        let mut wild_guards: Vec<WildEqGuard> = Vec::with_capacity(fctx.wilds.len());

        // Pre-evaluate theorem context `thm_ctx` for `orig` conversion & `SortFamilyGuard` checks.
        let mut thm_ctx = Ctx::default();
        let mut thm_env = Env::new();
        let mut thm_tys = Vec::with_capacity(arity);
        for (k, vt_core) in var_types_norm.iter().enumerate().take(arity) {
            let Ok(vt_v) = eval(vt_core, &thm_env, &self.gvals) else {
                return Err(ForceVerifyErr::Failed);
            };
            thm_ctx.push_named(format!("x{k}"), vt_v.clone(), Value::Var(k));
            thm_env.push(Value::Var(k));
            thm_tys.push(vt_v);
        }

        for w in &fctx.wilds {
            let Some(entry) = self.metas.get(&w.id).cloned() else {
                unsolved_paths.push(w.path.clone());
                continue;
            };
            if entry.assigned.is_none() {
                unsolved_paths.push(w.path.clone());
                continue;
            }
            let (Some(octx), Some(raw_ty)) = (entry.origin_ctx.as_ref(), entry.ty.as_ref()) else {
                unsolved_paths.push(w.path.clone());
                continue;
            };
            let Ok(ty_v) = self.zonk_value(raw_ty) else {
                unsolved_paths.push(w.path.clone());
                continue;
            };
            let sol_meta = Value::Meta {
                id: w.id,
                span: entry.span,
                spine: octx.values.to_vec(),
            };
            let Ok(sol_val) = self.zonk_value(&sol_meta) else {
                unsolved_paths.push(w.path.clone());
                continue;
            };
            if contains_meta(&sol_val) || contains_meta(&ty_v) {
                unsolved_paths.push(w.path.clone());
                continue;
            }

            let orig_core = remap_orig_to_octx(&w.orig, arity, w.bdepth, &w.allowed_locals);
            let Ok(orig_val) = eval(&orig_core, &octx.values, &self.gvals) else {
                unsolved_paths.push(w.path.clone());
                continue;
            };

            let mut vt: Vec<Option<Value>> = Vec::with_capacity(octx.len());
            let mut allowed_local_tys_c: Vec<Core> = Vec::with_capacity(w.allowed_locals.len());
            let mut vt_ok = true;
            for (idx, t_opt) in octx.types.iter().take(octx.len()).enumerate() {
                let zt = match t_opt {
                    Some(t) => match self.zonk_value(t) {
                        Ok(zt) if !contains_meta(&zt) => zt,
                        _ => {
                            vt_ok = false;
                            break;
                        }
                    },
                    None => {
                        vt_ok = false;
                        break;
                    }
                };
                if idx >= arity {
                    let mut fq = FUEL_LIMIT;
                    let Ok(ty_c) = self.quote(idx, &zt, &mut fq) else {
                        vt_ok = false;
                        break;
                    };
                    allowed_local_tys_c.push(erase_fresh_levels_for_conv_ty(&ty_c, force_level_start));
                }
                vt.push(Some(zt));
            }
            if !vt_ok {
                unsolved_paths.push(w.path.clone());
                continue;
            }

            let mut fuel = FUEL_LIMIT;
            let mut local_ucs = Vec::new();
            let mut conv = ConvCtx::new(&self.gvals, &no_metas, &mut fuel, &mut local_ucs, true);
            let eq = conv
                .conv_at(octx.len(), &sol_val, &orig_val, &ty_v, &mut vt, 0)
                .unwrap_or(false);
            if !eq || !local_ucs.is_empty() {
                unsolved_paths.push(w.path.clone());
                continue;
            }

            // Build `WildEqGuard::orig_ty`, replacing fresh internal forcing levels
            // with `Type0` (matching `prim_conv_type`, since `conv_at` delegates any
            // `Sort(_)` to `conv_type` regardless of level).
            let mut fw = FUEL_LIMIT;
            let ty_w = self.whnf(&ty_v, &mut fw).unwrap_or_else(|_| ty_v.clone());
            let orig_ty_c = if matches!(ty_w, Value::Sort(_)) {
                Core::Sort(Sort::Type(Level::Const(0)))
            } else {
                let mut fq = FUEL_LIMIT;
                let Ok(c) = self.quote(octx.len(), &ty_v, &mut fq) else {
                    unsolved_paths.push(w.path.clone());
                    continue;
                };
                erase_fresh_levels_for_conv_ty(&c, force_level_start)
            };

            wild_guards.push(WildEqGuard {
                allowed_local_tys: allowed_local_tys_c,
                orig: orig_core,
                orig_ty: orig_ty_c,
                eta_binds: Vec::new(),
            });
        }

        if !unsolved_paths.is_empty() {
            return Err(ForceVerifyErr::UnsolvedWilds(unsolved_paths));
        }
        if !postponed_ok || !constraints_ok {
            return Err(ForceVerifyErr::Failed);
        }

        // Precompute level vars appearing outside `var_types_norm[k]` so truly
        // unconstrained polymorphic binder levels `(A : Type)` stay unconditional.
        let mut shared_lvs = Vec::new();
        level_vars_core(lhs_core, &mut shared_lvs);
        level_vars_core(rhs_core, &mut shared_lvs);
        level_vars_core(eq_ty_norm, &mut shared_lvs);
        let mut vt_lv_counts: HashMap<u32, usize> = HashMap::new();
        for vt in var_types_norm {
            let mut lvs = Vec::new();
            level_vars_core(vt, &mut lvs);
            for u in lvs {
                *vt_lv_counts.entry(u).or_insert(0) += 1;
            }
        }

        // 2. Verify every `Pat::Var(k)`'s forced type implies `var_types_norm[k]`
        //    (either statically with no universal upper-bound, or via a targeted `SortFamilyGuard`).
        let mut sort_guards: Vec<SortFamilyGuard> = Vec::new();
        for k in 0..arity {
            let Some(raw_ft) = fctx.forced_tys[k].as_ref() else {
                return Err(ForceVerifyErr::UnforcedVar(k));
            };
            let Ok(ft) = self.zonk_value(raw_ft) else {
                return Err(ForceVerifyErr::UnforcedVar(k));
            };
            if contains_meta(&ft) {
                return Err(ForceVerifyErr::UnforcedVar(k));
            }
            let mut flvs = Vec::new();
            used_free_levels_value(&ft, &mut flvs);
            if flvs.iter().any(|&l| l >= arity) {
                return Err(ForceVerifyErr::UnforcedVar(k));
            }

            let thm_ty = &thm_tys[k];
            let uc_snap = self.ucons.len();
            let sub_ok = self.subsumes(&ft, thm_ty, &thm_ctx).unwrap_or(false);
            let new_cs: Vec<Constraint> = self.ucons[uc_snap..].to_vec();
            self.ucons.truncate(uc_snap);

            let static_ok = sub_ok
                && new_cs.iter().all(|c| {
                    // Only allow `?l_run <= ?u` where `?u` is a completely private,
                    // unconstrained scheme variable unique to `var_types_norm[k]`.
                    matches!(
                        (c.lhs, c.rel, c.rhs),
                        (Level::Var(l), Rel::Le, Level::Var(u))
                            if l >= force_level_start
                                && ty_lvs.contains(&u)
                                && !shared_lvs.contains(&u)
                                && vt_lv_counts.get(&u).copied().unwrap_or(0) == 1
                    )
                });
            if static_ok {
                continue;
            }

            if let Some(guard) = self.extract_sort_family_guard(
                k,
                &ft,
                thm_ty,
                &thm_ctx,
                arity,
                force_level_start,
            ) {
                sort_guards.push(guard);
                continue;
            }

            return Err(ForceVerifyErr::UnforcedVar(k));
        }

        // 3. Lift non-variable patterns at type-directed irrelevance/eta types
        //    (`Void`, `PMCT`-eta `Pi`, and compound non-`()` `Unit` terms) into
        //    guarded `Pat::Wild` + `WildEqGuard` slots so single rules preserve
        //    conversion congruence, and reject stuck PMCT-eta redexes in LHS.
        let mut irrel_sites: Vec<IrrelSite> = Vec::new();
        let mut irrel_ctx = thm_ctx.clone();
        self.collect_irrel_sites_root(candidate_pat, &mut irrel_ctx, arity, &mut irrel_sites)?;

        if irrel_sites.is_empty() {
            return Ok((candidate_pat.clone(), sort_guards, wild_guards));
        }

        let mut guard_by_path: HashMap<Vec<PathStep>, WildEqGuard> = HashMap::new();
        for (w, g) in fctx.wilds.iter().zip(wild_guards) {
            guard_by_path.insert(w.path.clone(), g);
        }

        let mut final_pat = candidate_pat.clone();
        for site in irrel_sites {
            let Some(sub_pat) = pat_at_path(&final_pat, &site.path).cloned() else {
                return Err(ForceVerifyErr::Failed);
            };
            let mut sub_vars = Vec::new();
            collect_non_wild_vars(&sub_pat, &mut sub_vars);

            let mut eta_binds: Vec<(usize, EtaBind)> = Vec::with_capacity(sub_vars.len());
            for k in sub_vars {
                let mut fw = FUEL_LIMIT;
                let k_ty_w = self
                    .whnf(&thm_tys[k], &mut fw)
                    .map_err(|_| ForceVerifyErr::Failed)?;
                if matches!(k_ty_w, Value::Prim(Prim::Unit)) {
                    eta_binds.push((k, EtaBind::UnitPt));
                    continue;
                }
                if site.bdepth == 0 {
                    let mut fuel_c = FUEL_LIMIT;
                    let mut local_ucs = Vec::new();
                    let mut vt: Vec<Option<Value>> = thm_tys.iter().cloned().map(Some).collect();
                    let mut conv = ConvCtx::new(
                        &self.gvals,
                        &no_metas,
                        &mut fuel_c,
                        &mut local_ucs,
                        true,
                    );
                    let same_ty = conv
                        .conv_type(arity, &thm_tys[k], &site.expected_ty, &mut vt, 0)
                        .unwrap_or(false);
                    if same_ty && local_ucs.is_empty() {
                        eta_binds.push((k, EtaBind::MatchedVal));
                        continue;
                    }
                }
                return Err(ForceVerifyErr::UnforcedVar(k));
            }

            let allowed_locals: Vec<usize> = (0..site.bdepth).collect();
            let mut allowed_local_tys_c: Vec<Core> = Vec::with_capacity(site.bdepth);
            for (j, lty) in site.local_tys.iter().enumerate() {
                let mut fq = FUEL_LIMIT;
                let Ok(ty_c) = self.quote(arity + j, lty, &mut fq) else {
                    return Err(ForceVerifyErr::Failed);
                };
                allowed_local_tys_c.push(erase_fresh_levels_for_conv_ty(&ty_c, force_level_start));
            }
            let orig_core = sub_pat.to_core(arity, site.bdepth);
            let mut fq = FUEL_LIMIT;
            let Ok(orig_ty_raw) = self.quote(arity + site.bdepth, &site.expected_ty, &mut fq)
            else {
                return Err(ForceVerifyErr::Failed);
            };
            let orig_ty_c = erase_fresh_levels_for_conv_ty(&orig_ty_raw, force_level_start);

            guard_by_path.insert(
                site.path.clone(),
                WildEqGuard {
                    allowed_local_tys: allowed_local_tys_c,
                    orig: orig_core,
                    orig_ty: orig_ty_c,
                    eta_binds,
                },
            );
            let lifted = Pat::Wild {
                allowed_locals,
                orig: Box::new(sub_pat),
            };
            final_pat = replace_pat_at(&final_pat, &site.path, &lifted);
        }

        // Verify lifting did not hide any scheme level variable needed by RHS.
        if !ty_lvs.is_empty() {
            let mut lhs_lvs = Vec::new();
            let mut rhs_lvs = Vec::new();
            level_vars_pat_non_wild(&final_pat, &mut lhs_lvs);
            level_vars_core(rhs_core, &mut rhs_lvs);
            for &u in &rhs_lvs {
                if ty_lvs.contains(&u) && !lhs_lvs.contains(&u) {
                    return Err(ForceVerifyErr::UnboundLevelVar(u));
                }
            }
        }

        // Collect all active `WildEqGuard`s in exact `match_pat_node` preorder.
        let mut ordered_wild_guards = Vec::new();
        collect_wild_guards_preorder(
            &final_pat,
            &mut Vec::new(),
            &mut guard_by_path,
            &mut ordered_wild_guards,
        )?;

        Ok((final_pat, sort_guards, ordered_wild_guards))
    }

    fn is_pmct_eta_in_ctx(&self, ty: &Value, ctx: &Ctx) -> Result<bool, ForceVerifyErr> {
        let mut fuel = FUEL_LIMIT;
        let mut local_ucs = Vec::new();
        let vt = ctx.conv_types(ctx.len());
        let mut conv = ConvCtx::new(&self.gvals, &no_metas, &mut fuel, &mut local_ucs, true);
        let is_pmct = conv
            .is_pmct_eta_type(ty, ctx.len(), &vt, 0)
            .map_err(|_| ForceVerifyErr::Failed)?;
        Ok(is_pmct && local_ucs.is_empty())
    }

    fn collect_irrel_sites_root(
        &mut self,
        root: &Pat,
        ctx: &mut Ctx,
        arity: usize,
        out: &mut Vec<IrrelSite>,
    ) -> Result<(), ForceVerifyErr> {
        let mut path = Vec::new();
        self.collect_irrel_sites_infer(root, &mut path, ctx, arity, out)?;
        Ok(())
    }

    fn collect_irrel_sites_check(
        &mut self,
        pat: &Pat,
        expected: &Value,
        path: &mut Vec<PathStep>,
        ctx: &mut Ctx,
        arity: usize,
        out: &mut Vec<IrrelSite>,
    ) -> Result<(), ForceVerifyErr> {
        if matches!(pat, Pat::Var(_) | Pat::Wild { .. }) {
            return Ok(());
        }
        let mut fw = FUEL_LIMIT;
        let w = self
            .norm_head(expected, ctx, &mut fw)
            .map_err(|_| ForceVerifyErr::Failed)?;

        if !path.is_empty() {
            let needs_lift = match &w {
                Value::Prim(Prim::Void) => true,
                Value::Prim(Prim::Unit) => !matches!(pat, Pat::Prim(Prim::Pt)),
                Value::Pi { .. } => {
                    !matches!(pat, Pat::Lam(b) if is_unary_miller_var(b).is_some())
                        && self.is_pmct_eta_in_ctx(&w, ctx)?
                }
                _ => false,
            };
            if needs_lift {
                let bdepth = ctx.len().saturating_sub(arity);
                let mut local_tys = Vec::with_capacity(bdepth);
                for idx in arity..ctx.len() {
                    let Some(lt) = ctx.types[idx].clone() else {
                        return Err(ForceVerifyErr::Failed);
                    };
                    local_tys.push(lt);
                }
                out.push(IrrelSite {
                    path: path.clone(),
                    expected_ty: w,
                    bdepth,
                    local_tys,
                });
                return Ok(());
            }
        }

        match pat {
            Pat::Lam(body) => {
                if is_unary_miller_var(body).is_some() {
                    return Ok(());
                }
                let Value::Pi { dom, cod, .. } = w else {
                    return Err(ForceVerifyErr::Failed);
                };
                let lvl = ctx.len();
                let fresh = Value::Var(lvl);
                let cod_v = self
                    .apply_closure(&cod, fresh.clone())
                    .map_err(|_| ForceVerifyErr::Failed)?;
                ctx.push_named("_", (*dom).clone(), fresh);
                path.push(PathStep::Lam);
                let res = self.collect_irrel_sites_check(body, &cod_v, path, ctx, arity, out);
                path.pop();
                pop_ctx(ctx);
                res
            }
            Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
                let is_pi = matches!(pat, Pat::Pi { .. });
                let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
                path.push(if is_pi {
                    PathStep::PiDom
                } else {
                    PathStep::SigmaDom
                });
                self.collect_irrel_sites_check(dom, &sort_ty, path, ctx, arity, out)?;
                path.pop();
                let bdepth = ctx.len().saturating_sub(arity);
                let dom_v = eval(&dom.to_core(arity, bdepth), &ctx.values, &self.gvals)
                    .map_err(|_| ForceVerifyErr::Failed)?;
                let lvl = ctx.len();
                ctx.push_named("_", dom_v, Value::Var(lvl));
                path.push(if is_pi {
                    PathStep::PiCod
                } else {
                    PathStep::SigmaCod
                });
                let res = if is_unary_miller_var(cod).is_some() {
                    Ok(())
                } else {
                    self.collect_irrel_sites_check(cod, &sort_ty, path, ctx, arity, out)
                };
                path.pop();
                pop_ctx(ctx);
                res
            }
            Pat::Either(a, b) => {
                let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
                path.push(PathStep::EitherL);
                self.collect_irrel_sites_check(a, &sort_ty, path, ctx, arity, out)?;
                path.pop();
                path.push(PathStep::EitherR);
                self.collect_irrel_sites_check(b, &sort_ty, path, ctx, arity, out)?;
                path.pop();
                Ok(())
            }
            Pat::Quotient(a, r) => {
                let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
                path.push(PathStep::QuotDom);
                self.collect_irrel_sites_check(a, &sort_ty, path, ctx, arity, out)?;
                path.pop();
                let bdepth = ctx.len().saturating_sub(arity);
                let a_v = eval(&a.to_core(arity, bdepth), &ctx.values, &self.gvals)
                    .map_err(|_| ForceVerifyErr::Failed)?;
                let rel_ty = Value::Pi {
                    name: "_".to_string(),
                    dom: Arc::new(a_v.clone()),
                    cod: Closure::new(
                        Env::from(vec![a_v]),
                        Core::Pi {
                            name: "_".to_string(),
                            dom: Box::new(Core::Bound(1)),
                            cod: Arc::new(Core::Sort(Sort::Type(Level::Const(0)))),
                        },
                    ),
                };
                path.push(PathStep::QuotRel);
                self.collect_irrel_sites_check(r, &rel_ty, path, ctx, arity, out)?;
                path.pop();
                Ok(())
            }
            Pat::Pair(a, b) => {
                let Value::Sigma { dom, cod, .. } = w else {
                    return Err(ForceVerifyErr::Failed);
                };
                path.push(PathStep::PairL);
                self.collect_irrel_sites_check(a, &dom, path, ctx, arity, out)?;
                path.pop();
                let bdepth = ctx.len().saturating_sub(arity);
                let a_v = eval(&a.to_core(arity, bdepth), &ctx.values, &self.gvals)
                    .map_err(|_| ForceVerifyErr::Failed)?;
                let cod_v = self
                    .apply_closure(&cod, a_v)
                    .map_err(|_| ForceVerifyErr::Failed)?;
                path.push(PathStep::PairR);
                self.collect_irrel_sites_check(b, &cod_v, path, ctx, arity, out)?;
                path.pop();
                Ok(())
            }
            Pat::Inl(a) => {
                let Value::Either(l, _) = w else {
                    return Err(ForceVerifyErr::Failed);
                };
                path.push(PathStep::Inl);
                let res = self.collect_irrel_sites_check(a, &l, path, ctx, arity, out);
                path.pop();
                res
            }
            Pat::Inr(b) => {
                let Value::Either(_, r) = w else {
                    return Err(ForceVerifyErr::Failed);
                };
                path.push(PathStep::Inr);
                let res = self.collect_irrel_sites_check(b, &r, path, ctx, arity, out);
                path.pop();
                res
            }
            Pat::QuotMk(a) => {
                let Value::Quotient(dom, _) = w else {
                    return Err(ForceVerifyErr::Failed);
                };
                path.push(PathStep::QuotMk);
                let res = self.collect_irrel_sites_check(a, &dom, path, ctx, arity, out);
                path.pop();
                res
            }
            Pat::App(_, _) | Pat::Fst(_) | Pat::Snd(_) => {
                self.collect_irrel_sites_infer(pat, path, ctx, arity, out)?;
                Ok(())
            }
            Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => Ok(()),
        }
    }

    fn collect_irrel_sites_infer(
        &mut self,
        pat: &Pat,
        path: &mut Vec<PathStep>,
        ctx: &mut Ctx,
        arity: usize,
        out: &mut Vec<IrrelSite>,
    ) -> Result<Value, ForceVerifyErr> {
        match pat {
            Pat::Var(k) => ctx
                .types
                .get(*k)
                .and_then(|o| o.clone())
                .ok_or(ForceVerifyErr::Failed),
            Pat::Local(ix) => {
                let len = ctx.len();
                if *ix >= len {
                    return Err(ForceVerifyErr::Failed);
                }
                ctx.types[len - 1 - *ix]
                    .clone()
                    .ok_or(ForceVerifyErr::Failed)
            }
            Pat::Sort(_) => Ok(Value::Sort(Sort::Type(Level::Const(0)))),
            Pat::Prim(Prim::Void | Prim::Unit) => Ok(Value::Sort(Sort::Star)),
            Pat::Prim(Prim::Pt) => Ok(Value::Prim(Prim::Unit)),
            Pat::Prim(p) => prim_conv_type(*p).ok_or(ForceVerifyErr::Failed),
            Pat::Fst(p) => {
                path.push(PathStep::Fst);
                let pty = self.collect_irrel_sites_infer(p, path, ctx, arity, out)?;
                path.pop();
                let mut fw = FUEL_LIMIT;
                match self
                    .norm_head(&pty, ctx, &mut fw)
                    .map_err(|_| ForceVerifyErr::Failed)?
                {
                    Value::Sigma { dom, .. } => Ok(Arc::unwrap_or_clone(dom)),
                    _ => Err(ForceVerifyErr::Failed),
                }
            }
            Pat::Snd(p) => {
                path.push(PathStep::Snd);
                let pty = self.collect_irrel_sites_infer(p, path, ctx, arity, out)?;
                path.pop();
                let mut fw = FUEL_LIMIT;
                match self
                    .norm_head(&pty, ctx, &mut fw)
                    .map_err(|_| ForceVerifyErr::Failed)?
                {
                    Value::Sigma { cod, .. } => {
                        let bdepth = ctx.len().saturating_sub(arity);
                        let pv = eval(&p.to_core(arity, bdepth), &ctx.values, &self.gvals)
                            .map_err(|_| ForceVerifyErr::Failed)?;
                        let fst_v = match pv {
                            Value::Pair(a, _) => Arc::unwrap_or_clone(a),
                            other => Value::Fst(Arc::new(other)),
                        };
                        self.apply_closure(&cod, fst_v)
                            .map_err(|_| ForceVerifyErr::Failed)
                    }
                    _ => Err(ForceVerifyErr::Failed),
                }
            }
            Pat::App(_, _) => {
                let (base, args) = pat.flatten_app();
                let n = args.len();
                for _ in 0..n {
                    path.push(PathStep::AppF);
                }
                let mut cur_ty = self.collect_irrel_sites_infer(base, path, ctx, arity, out)?;
                for arg in args {
                    path.pop(); // pop one AppF
                    let mut fw = FUEL_LIMIT;
                    let wty = self
                        .norm_head(&cur_ty, ctx, &mut fw)
                        .map_err(|_| ForceVerifyErr::Failed)?;
                    // Applying a PMCT-eta-typed term in a non-irrelevant LHS position
                    // is a stuck PMCT-eta redex (convertible to its payload `x`).
                    if self.is_pmct_eta_in_ctx(&wty, ctx)? {
                        return Err(ForceVerifyErr::ContainsRedex);
                    }
                    let Value::Pi { dom, cod, .. } = wty else {
                        return Err(ForceVerifyErr::Failed);
                    };
                    path.push(PathStep::AppA);
                    self.collect_irrel_sites_check(arg, &dom, path, ctx, arity, out)?;
                    path.pop();
                    let bdepth = ctx.len().saturating_sub(arity);
                    let arg_v = eval(&arg.to_core(arity, bdepth), &ctx.values, &self.gvals)
                        .map_err(|_| ForceVerifyErr::Failed)?;
                    cur_ty = self
                        .apply_closure(&cod, arg_v)
                        .map_err(|_| ForceVerifyErr::Failed)?;
                }
                Ok(cur_ty)
            }
            Pat::Pi { .. } | Pat::Sigma { .. } | Pat::Either(_, _) | Pat::Quotient(_, _) => {
                let s = Value::Sort(Sort::Type(Level::Const(0)));
                self.collect_irrel_sites_check(pat, &s, path, ctx, arity, out)?;
                Ok(s)
            }
            Pat::Wild { orig, .. } => {
                let bdepth = ctx.len().saturating_sub(arity);
                let orig_c = orig.to_core(arity, bdepth);
                self.infer(&orig_c, ctx).map_err(|_| ForceVerifyErr::Failed)
            }
            Pat::Lam(_) | Pat::Pair(_, _) | Pat::Inl(_) | Pat::Inr(_) | Pat::QuotMk(_) => {
                Err(ForceVerifyErr::Failed)
            }
        }
    }

    /// Check whether `forced_ty` and `thm_ty` differ solely by narrowing a
    /// polymorphic `Type(?l)` family codomain to a concrete smaller sort
    /// (`Sort::Star` or `Sort::Type(Const(n))`), e.g. `Type(?l) -> *` or
    /// `(x : A) -> Type(?l) -> (x : A) -> *`.
    fn extract_sort_family_guard(
        &mut self,
        var: usize,
        forced_ty: &Value,
        thm_ty: &Value,
        thm_ctx: &Ctx,
        arity: usize,
        force_level_start: u32,
    ) -> Option<SortFamilyGuard> {
        let mut cur_ft = forced_ty.clone();
        let mut cur_thm = thm_ty.clone();
        let mut cur_ctx = thm_ctx.clone();
        let mut doms: Vec<Core> = Vec::new();

        loop {
            let mut f1 = FUEL_LIMIT;
            let w_ft = self.norm_head(&cur_ft, &cur_ctx, &mut f1).ok()?;
            let mut f2 = FUEL_LIMIT;
            let w_thm = self.norm_head(&cur_thm, &cur_ctx, &mut f2).ok()?;
            match (w_ft, w_thm) {
                (Value::Sort(Sort::Type(_)), Value::Sort(max_sort))
                    if matches!(max_sort, Sort::Star | Sort::Type(Level::Const(_))) =>
                {
                    return Some(SortFamilyGuard {
                        var,
                        doms,
                        max_sort,
                    });
                }
                (
                    Value::Pi {
                        dom: d_ft,
                        cod: c_ft,
                        ..
                    },
                    Value::Pi {
                        name: n_thm,
                        dom: d_thm,
                        cod: c_thm,
                    },
                ) => {
                    // Contravariant domain check: `d_thm <: d_ft` with zero new constraints.
                    let uc_snap = self.ucons.len();
                    let dom_ok = self.subsumes(&d_thm, &d_ft, &cur_ctx).unwrap_or(false)
                        && self.ucons.len() == uc_snap;
                    self.ucons.truncate(uc_snap);
                    if !dom_ok {
                        return None;
                    }
                    let lvl = arity + doms.len();
                    let mut fq = FUEL_LIMIT;
                    let dom_c = self.quote(lvl, &d_thm, &mut fq).ok()?;
                    if core_has_fresh_level(&dom_c, force_level_start) {
                        return None;
                    }
                    doms.push(dom_c);
                    let fresh = Value::Var(lvl);
                    cur_ctx.push_named(n_thm, (*d_thm).clone(), fresh.clone());
                    cur_ft = self.apply_closure(&c_ft, fresh.clone()).ok()?;
                    cur_thm = self.apply_closure(&c_thm, fresh).ok()?;
                }
                _ => return None,
            }
        }
    }

    fn bind_forced_var(
        &mut self,
        k: usize,
        expected: &Value,
        fctx: &mut ForceCtx,
    ) -> Result<(), ForceStepErr> {
        if fctx.forced_tys[k].is_some() {
            return Err(ForceStepErr::Other);
        }
        fctx.forced_tys[k] = Some(expected.clone());
        let tid = fctx.ty_metas[k];
        let octx_k = self
            .metas
            .get(&tid)
            .and_then(|e| e.origin_ctx.clone())
            .ok_or(ForceStepErr::Other)?;
        let meta_val = Value::Meta {
            id: tid,
            span: Span::empty(0),
            spine: (0..k).map(Value::Var).collect(),
        };
        let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
        if contains_meta(expected) {
            self.postpone(&octx_k, meta_val, expected.clone(), Some(sort_ty));
            return Ok(());
        }
        let mut used = Vec::new();
        used_free_levels_value(expected, &mut used);
        if used.iter().any(|&l| l >= k) {
            return Err(ForceStepErr::UnforcedVar(k));
        }
        let mut scrub = HashMap::new();
        for l in k..fctx.local_ctx.len() {
            scrub.insert(l, Value::Prim(Prim::Pt));
        }
        let clean_expected = subst_vars_value(expected, &scrub);
        match self.unify_inner(&meta_val, &clean_expected, Some(&sort_ty), &octx_k, k) {
            Ok(UOut::Eq) | Ok(UOut::Defer) => Ok(()),
            _ => Err(ForceStepErr::UnforcedVar(k)),
        }
    }

    fn force_eval_pat(
        &self,
        pat: &Pat,
        path: &mut Vec<PathStep>,
        fctx: &ForceCtx,
    ) -> Result<Value, ForceStepErr> {
        let bdepth = fctx.local_ctx.len().saturating_sub(fctx.arity);
        let core = pat_to_forced_core(pat, fctx.arity, bdepth, path, fctx)?;
        let env_len = fctx.local_ctx.values.len();
        let mut used = vec![false; env_len];
        mark_used_env_levels(&core, 0, env_len, &mut used);
        let scrubbed_env: Env = fctx
            .local_ctx
            .values
            .to_vec()
            .into_iter()
            .enumerate()
            .map(|(l, v)| if used[l] { v } else { Value::Prim(Prim::Pt) })
            .collect();
        self.eval(&core, &scrubbed_env)
            .map_err(|_| ForceStepErr::Other)
    }

    fn force_check_pat(
        &mut self,
        pat: &Pat,
        expected: &Value,
        path: &mut Vec<PathStep>,
        fctx: &mut ForceCtx,
    ) -> Result<(), ForceStepErr> {
        match pat {
            Pat::Var(k) => self.bind_forced_var(*k, expected, fctx),
            Pat::Wild { allowed_locals, .. } => {
                let Some(&slot_idx) = fctx.wild_by_path.get(path) else {
                    return Err(ForceStepErr::Other);
                };
                let id = fctx.wilds[slot_idx].id;
                let bdepth = fctx.wilds[slot_idx].bdepth;
                let mut sp_c = Vec::with_capacity(fctx.arity + allowed_locals.len());
                for v in 0..fctx.arity {
                    sp_c.push(Core::Bound(bdepth + (fctx.arity - 1 - v)));
                }
                for &d in allowed_locals {
                    sp_c.push(Core::Bound(bdepth - 1 - d));
                }
                self.register_restricted_hole(
                    id,
                    Span::empty(0),
                    &sp_c,
                    expected.clone(),
                    &fctx.local_ctx,
                )
                .map_err(|_| ForceStepErr::Other)
            }
            Pat::Lam(body) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Pi {
                    ref dom, ref cod, ..
                } = w
                else {
                    return Err(ForceStepErr::Other);
                };
                if let Some(k) = is_unary_miller_var(body) {
                    return self.bind_forced_var(k, &w, fctx);
                }
                let lvl = fctx.local_ctx.len();
                let fresh = Value::Var(lvl);
                let cod_v = self
                    .apply_closure(cod, fresh.clone())
                    .map_err(|_| ForceStepErr::Other)?;
                fctx.local_ctx.push_named("_", (**dom).clone(), fresh);
                path.push(PathStep::Lam);
                let res = self.force_check_pat(body, &cod_v, path, fctx);
                path.pop();
                pop_ctx(&mut fctx.local_ctx);
                res
            }
            Pat::Pi { dom, cod } => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Sort(exp_sort) = w else {
                    return Err(ForceStepErr::Other);
                };
                // Impredicative Pi: domain can live at any `Type(?ld)`.
                let dom_exp = Value::Sort(Sort::Type(self.fresh_level()));
                path.push(PathStep::PiDom);
                self.force_check_pat(dom, &dom_exp, path, fctx)?;
                let dom_v = self.force_eval_pat(dom, path, fctx)?;
                path.pop();

                let cod_sort = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                let lvl = fctx.local_ctx.len();
                let fresh = Value::Var(lvl);
                fctx.local_ctx.push_named("_", dom_v.clone(), fresh);
                path.push(PathStep::PiCod);
                let res = if let Some(k) = is_unary_miller_var(cod) {
                    let k_ty = Value::Pi {
                        name: "_".to_string(),
                        dom: Arc::new(dom_v),
                        cod: Closure::new(Env::new(), Core::Sort(cod_sort)),
                    };
                    self.bind_forced_var(k, &k_ty, fctx)
                } else {
                    self.force_check_pat(cod, &Value::Sort(cod_sort), path, fctx)
                };
                path.pop();
                pop_ctx(&mut fctx.local_ctx);
                res
            }
            Pat::Sigma { dom, cod } => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Sort(exp_sort) = w else {
                    return Err(ForceStepErr::Other);
                };
                let dom_sort = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                path.push(PathStep::SigmaDom);
                self.force_check_pat(dom, &Value::Sort(dom_sort), path, fctx)?;
                let dom_v = self.force_eval_pat(dom, path, fctx)?;
                path.pop();

                let cod_sort = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                let lvl = fctx.local_ctx.len();
                let fresh = Value::Var(lvl);
                fctx.local_ctx.push_named("_", dom_v.clone(), fresh);
                path.push(PathStep::SigmaCod);
                let res = if let Some(k) = is_unary_miller_var(cod) {
                    let k_ty = Value::Pi {
                        name: "_".to_string(),
                        dom: Arc::new(dom_v),
                        cod: Closure::new(Env::new(), Core::Sort(cod_sort)),
                    };
                    self.bind_forced_var(k, &k_ty, fctx)
                } else {
                    self.force_check_pat(cod, &Value::Sort(cod_sort), path, fctx)
                };
                path.pop();
                pop_ctx(&mut fctx.local_ctx);
                res
            }
            Pat::Either(a, b) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Sort(exp_sort) = w else {
                    return Err(ForceStepErr::Other);
                };
                let s_a = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                let s_b = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                path.push(PathStep::EitherL);
                self.force_check_pat(a, &Value::Sort(s_a), path, fctx)?;
                path.pop();
                path.push(PathStep::EitherR);
                self.force_check_pat(b, &Value::Sort(s_b), path, fctx)?;
                path.pop();
                Ok(())
            }
            Pat::Quotient(a, r) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Sort(exp_sort) = w else {
                    return Err(ForceStepErr::Other);
                };
                let s_a = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                let s_r = match exp_sort {
                    Sort::Star => Sort::Star,
                    Sort::Type(_) => Sort::Type(self.fresh_level()),
                };
                path.push(PathStep::QuotDom);
                self.force_check_pat(a, &Value::Sort(s_a), path, fctx)?;
                let a_v = self.force_eval_pat(a, path, fctx)?;
                path.pop();
                let rel_ty = Value::Pi {
                    name: "_".to_string(),
                    dom: Arc::new(a_v.clone()),
                    cod: Closure::new(
                        Env::from(vec![a_v]),
                        Core::Pi {
                            name: "_".to_string(),
                            dom: Box::new(Core::Bound(1)),
                            cod: Arc::new(Core::Sort(s_r)),
                        },
                    ),
                };
                path.push(PathStep::QuotRel);
                self.force_check_pat(r, &rel_ty, path, fctx)?;
                path.pop();
                Ok(())
            }
            Pat::Pair(a, b) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Sigma { dom, cod, .. } = w else {
                    return Err(ForceStepErr::Other);
                };
                path.push(PathStep::PairL);
                self.force_check_pat(a, &dom, path, fctx)?;
                let a_v = self.force_eval_pat(a, path, fctx)?;
                path.pop();
                let cod_v = self
                    .apply_closure(&cod, a_v)
                    .map_err(|_| ForceStepErr::Other)?;
                path.push(PathStep::PairR);
                self.force_check_pat(b, &cod_v, path, fctx)?;
                path.pop();
                Ok(())
            }
            Pat::Inl(a) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Either(l, _) = w else {
                    return Err(ForceStepErr::Other);
                };
                path.push(PathStep::Inl);
                let res = self.force_check_pat(a, &l, path, fctx);
                path.pop();
                res
            }
            Pat::Inr(b) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Either(_, r) = w else {
                    return Err(ForceStepErr::Other);
                };
                path.push(PathStep::Inr);
                let res = self.force_check_pat(b, &r, path, fctx);
                path.pop();
                res
            }
            Pat::QuotMk(a) => {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                let Value::Quotient(dom, _) = w else {
                    return Err(ForceStepErr::Other);
                };
                path.push(PathStep::QuotMk);
                let res = self.force_check_pat(a, &dom, path, fctx);
                path.pop();
                res
            }
            // Complete `W A B` checked against `*`: predicatively forces `A : *` and `B : A -> *`.
            Pat::App(f, b_pat)
                if matches!(
                    f.as_ref(),
                    Pat::App(h, _) if matches!(h.as_ref(), Pat::Prim(Prim::W))
                ) =>
            {
                let mut fuel = FUEL_LIMIT;
                let w = self
                    .zonk_norm_head(expected, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?;
                if matches!(w, Value::Sort(Sort::Star)) {
                    let Pat::App(_, a_pat) = f.as_ref() else {
                        unreachable!()
                    };
                    path.push(PathStep::AppF);
                    path.push(PathStep::AppA);
                    self.force_check_pat(a_pat, &Value::Sort(Sort::Star), path, fctx)?;
                    let a_v = self.force_eval_pat(a_pat, path, fctx)?;
                    path.pop();
                    path.pop();
                    let b_exp = Value::Pi {
                        name: "_".to_string(),
                        dom: Arc::new(a_v),
                        cod: Closure::new(Env::new(), Core::Sort(Sort::Star)),
                    };
                    path.push(PathStep::AppA);
                    self.force_check_pat(b_pat, &b_exp, path, fctx)?;
                    path.pop();
                    return Ok(());
                }
                let inferred = self.force_infer_pat(pat, path, fctx)?;
                self.expect_conv(&inferred, expected, &fctx.local_ctx, &Core::Prim(Prim::Pt))
                    .map_err(|_| ForceStepErr::Other)
            }
            Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) | Pat::App(_, _) | Pat::Fst(_) | Pat::Snd(_) => {
                let inferred = self.force_infer_pat(pat, path, fctx)?;
                self.expect_conv(&inferred, expected, &fctx.local_ctx, &Core::Prim(Prim::Pt))
                    .map_err(|_| ForceStepErr::Other)
            }
        }
    }

    fn force_infer_pat(
        &mut self,
        pat: &Pat,
        path: &mut Vec<PathStep>,
        fctx: &mut ForceCtx,
    ) -> Result<Value, ForceStepErr> {
        match pat {
            Pat::Var(k) => fctx.forced_tys[*k]
                .clone()
                .ok_or(ForceStepErr::UnforcedVar(*k)),
            Pat::Local(ix) => {
                let len = fctx.local_ctx.len();
                if *ix >= len {
                    return Err(ForceStepErr::Other);
                }
                fctx.local_ctx.types[len - 1 - *ix]
                    .clone()
                    .ok_or(ForceStepErr::Other)
            }
            Pat::Sort(Sort::Star) => Ok(Value::Sort(Sort::Type(Level::Const(0)))),
            Pat::Sort(Sort::Type(Level::Const(n))) => Ok(Value::Sort(Sort::Type(Level::Const(
                n.checked_add(1).ok_or(ForceStepErr::Other)?,
            )))),
            Pat::Sort(Sort::Type(Level::Var(a))) => {
                let m = self.fresh_level();
                self.urecord(Constraint::new(Level::Var(*a), Rel::Lt, m));
                Ok(Value::Sort(Sort::Type(m)))
            }
            Pat::Prim(Prim::Void | Prim::Unit) => Ok(Value::Sort(Sort::Star)),
            Pat::Prim(Prim::Pt) => Ok(Value::Prim(Prim::Unit)),
            Pat::Prim(Prim::W) => self.w_type().map_err(|_| ForceStepErr::Other),
            Pat::Prim(p) => eval_prim_type(*p, &mut || {
                Core::Sort(Sort::Type(self.levels.fresh_level()))
            })
            .expect("callable primitive has a type")
            .map_err(|_| ForceStepErr::Other),
            Pat::Fst(p) => {
                path.push(PathStep::Fst);
                let pty = self.force_infer_pat(p, path, fctx)?;
                path.pop();
                let mut fuel = FUEL_LIMIT;
                match self
                    .zonk_norm_head(&pty, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?
                {
                    Value::Sigma { dom, .. } => Ok((*dom).clone()),
                    _ => Err(ForceStepErr::Other),
                }
            }
            Pat::Snd(p) => {
                path.push(PathStep::Snd);
                let pty = self.force_infer_pat(p, path, fctx)?;
                let pv = self.force_eval_pat(p, path, fctx)?;
                path.pop();
                let mut fuel = FUEL_LIMIT;
                match self
                    .zonk_norm_head(&pty, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?
                {
                    Value::Sigma { cod, .. } => self
                        .apply_closure(&cod, Value::Fst(Arc::new(pv)))
                        .map_err(|_| ForceStepErr::Other),
                    _ => Err(ForceStepErr::Other),
                }
            }
            Pat::App(f, a) => {
                path.push(PathStep::AppF);
                let fty = self.force_infer_pat(f, path, fctx)?;
                path.pop();
                let mut fuel = FUEL_LIMIT;
                let Value::Pi { dom, cod, .. } = self
                    .zonk_norm_head(&fty, &fctx.local_ctx, fctx.local_ctx.len(), &mut fuel)
                    .map_err(|_| ForceStepErr::Other)?
                else {
                    return Err(ForceStepErr::Other);
                };
                path.push(PathStep::AppA);
                self.force_check_pat(a, &dom, path, fctx)?;
                let a_v = self.force_eval_pat(a, path, fctx)?;
                path.pop();
                self.apply_closure(&cod, a_v).map_err(|_| ForceStepErr::Other)
            }
            Pat::Pi { .. } | Pat::Sigma { .. } | Pat::Either(_, _) | Pat::Quotient(_, _) => {
                let s = Value::Sort(Sort::Type(self.fresh_level()));
                self.force_check_pat(pat, &s, path, fctx)?;
                Ok(s)
            }
            Pat::Wild { .. }
            | Pat::Lam(_)
            | Pat::Pair(_, _)
            | Pat::Inl(_)
            | Pat::Inr(_)
            | Pat::QuotMk(_) => Err(ForceStepErr::Other),
        }
    }

    /// Peel leading `Pi` binders from a closed theorem type and recognize
    /// structural Leibniz equality `(P : T -> *) -> P l -> P r`.
    fn extract_leibniz_equation(&self, ty: &Value) -> Result<ExtractedEq, RewriteReject> {
        let mut fuel = FUEL_LIMIT;
        let mut ectx = EvalCtx::new(&self.gvals, &no_metas, &mut fuel);
        let mut var_types = Vec::new();
        let mut cur = ectx.whnf(ty).map_err(RewriteReject::EvalError)?;

        loop {
            let level = var_types.len();
            if let Some((eq_ty, lhs, rhs)) = try_match_leibniz(&cur, level, &mut ectx)? {
                return Ok(ExtractedEq {
                    var_types,
                    eq_ty,
                    lhs,
                    rhs,
                });
            }
            match cur {
                Value::Pi { dom, cod, .. } => {
                    var_types.push(std::sync::Arc::unwrap_or_clone(dom));
                    let next = ectx
                        .apply_closure(&cod, Value::Var(level), EVAL_DEPTH_LIMIT)
                        .map_err(RewriteReject::EvalError)?;
                    cur = ectx.whnf(&next).map_err(RewriteReject::EvalError)?;
                }
                _ => return Err(RewriteReject::NotLeibnizEquality),
            }
        }
    }
}

struct ExtractedEq {
    var_types: Vec<Value>,
    eq_ty: Value,
    lhs: Value,
    rhs: Value,
}

/// Recognize `(P : T -> *) -> P l -> P r` at de Bruijn level `level` (matching
/// `ConvCtx::is_pmct_eta_type`, without requiring `l ≡ r`).
fn try_match_leibniz(
    ty: &Value,
    level: usize,
    ectx: &mut EvalCtx<'_>,
) -> Result<Option<(Value, Value, Value)>, RewriteReject> {
    let Value::Pi {
        dom: pdom,
        cod: outer_cod,
        ..
    } = ty
    else {
        return Ok(None);
    };
    let pdom = ectx.whnf(pdom).map_err(RewriteReject::EvalError)?;
    let Value::Pi {
        dom: t_dom,
        cod: pdom_cod,
        ..
    } = pdom
    else {
        return Ok(None);
    };
    let sort = ectx
        .apply_closure(&pdom_cod, Value::Var(level), EVAL_DEPTH_LIMIT)
        .map_err(RewriteReject::EvalError)?;
    let sort = ectx.whnf(&sort).map_err(RewriteReject::EvalError)?;
    if !matches!(sort, Value::Sort(Sort::Star)) {
        return Ok(None);
    }

    let body = ectx
        .apply_closure(outer_cod, Value::Var(level), EVAL_DEPTH_LIMIT)
        .map_err(RewriteReject::EvalError)?;
    let body = ectx.whnf(&body).map_err(RewriteReject::EvalError)?;
    let Value::Pi {
        dom,
        cod: inner_cod,
        ..
    } = body
    else {
        return Ok(None);
    };
    let dom = ectx.whnf(&dom).map_err(RewriteReject::EvalError)?;
    let Value::App(head1, lhs) = dom else {
        return Ok(None);
    };
    if !matches!(head1.as_ref(), Value::Var(i) if *i == level) {
        return Ok(None);
    }

    let result = ectx
        .apply_closure(&inner_cod, Value::Var(level + 1), EVAL_DEPTH_LIMIT)
        .map_err(RewriteReject::EvalError)?;
    let result = ectx.whnf(&result).map_err(RewriteReject::EvalError)?;
    let Value::App(head2, rhs) = result else {
        return Ok(None);
    };
    if !matches!(head2.as_ref(), Value::Var(i) if *i == level) {
        return Ok(None);
    }

    // `P` (`level`) and `h` (`level + 1`) must not escape into `T`, `lhs`, or `rhs`.
    // Use `used_free_levels_value` so inline Leibniz goals `(P : T -> *) -> P l -> P r`
    // whose closures merely carry unused `P` in `Closure.env` are still recognized.
    for v in [t_dom.as_ref(), lhs.as_ref(), rhs.as_ref()] {
        let mut ls = Vec::new();
        used_free_levels_value(v, &mut ls);
        if ls.iter().any(|&l| l >= level) {
            return Ok(None);
        }
    }

    Ok(Some((
        std::sync::Arc::unwrap_or_clone(t_dom),
        std::sync::Arc::unwrap_or_clone(lhs),
        std::sync::Arc::unwrap_or_clone(rhs),
    )))
}

// ---------------------------------------------------------------------------
// Gate 3A: ι-critical-pair joinability
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IotaKind {
    Either,
    Pair,
    Unit,
    Quot,
    W,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct IotaSite {
    var: usize,
    kind: IotaKind,
}

/// Collect every eliminator subterm in `pat` whose scrutinee is a `Pat::Var(v)`,
/// rejecting reducible non-variable scrutinees (applied pattern variables `Var(v) ...`
/// or `Pat::Wild`) whose β/ι critical pairs cannot be enumerated statically.
fn collect_iota_sites(pat: &Pat, out: &mut Vec<IotaSite>) -> Result<(), RewriteReject> {
    let mut check_scrut = |scrut: &Pat, kind: IotaKind| -> Result<(), RewriteReject> {
        match scrut {
            Pat::Var(v) => {
                let site = IotaSite { var: *v, kind };
                if !out.contains(&site) {
                    out.push(site);
                }
                Ok(())
            }
            Pat::Wild { .. } => Err(RewriteReject::NonJoinableIotaCp {
                scrutinee_var: 0,
                ctor: "<wild scrutinee>",
            }),
            Pat::App(_, _) => {
                let (base, args) = scrut.flatten_app();
                match base {
                    Pat::Var(v) => {
                        return Err(RewriteReject::NonJoinableIotaCp {
                            scrutinee_var: *v,
                            ctor: "<applied variable scrutinee>",
                        });
                    }
                    Pat::Wild { .. } => {
                        return Err(RewriteReject::NonJoinableIotaCp {
                            scrutinee_var: 0,
                            ctor: "<applied wild scrutinee>",
                        });
                    }
                    Pat::Fst(_) | Pat::Snd(_) => {
                        return Err(RewriteReject::NonJoinableIotaCp {
                            scrutinee_var: 0,
                            ctor: "<applied projection scrutinee>",
                        });
                    }
                    Pat::Prim(Prim::QuotSound) if args.len() >= 7 => {
                        return Err(RewriteReject::NonJoinableIotaCp {
                            scrutinee_var: 0,
                            ctor: "<quot_sound scrutinee>",
                        });
                    }
                    _ => {}
                }
                Ok(())
            }
            _ => Ok(()),
        }
    };
    match pat {
        Pat::Fst(p) | Pat::Snd(p) => {
            check_scrut(p, IotaKind::Pair)?;
            collect_iota_sites(p, out)?;
        }
        Pat::App(_, _) => {
            let (base, args) = pat.flatten_app();
            if let Pat::Prim(pr) = base {
                match pr {
                    Prim::EitherRect if args.len() >= 6 => check_scrut(args[5], IotaKind::Either)?,
                    Prim::SigRect if args.len() >= 5 => check_scrut(args[4], IotaKind::Pair)?,
                    Prim::UnitRect if args.len() >= 3 => check_scrut(args[2], IotaKind::Unit)?,
                    Prim::QuotLift | Prim::QuotInd if args.len() >= 6 => {
                        check_scrut(args[5], IotaKind::Quot)?
                    }
                    Prim::WRect if args.len() >= 5 => check_scrut(args[4], IotaKind::W)?,
                    _ => {}
                }
            }
            collect_iota_sites(base, out)?;
            for a in args {
                collect_iota_sites(a, out)?;
            }
        }
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            collect_iota_sites(dom, out)?;
            collect_iota_sites(cod, out)?;
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) => {
            collect_iota_sites(a, out)?;
            collect_iota_sites(b, out)?;
        }
        Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            collect_iota_sites(a, out)?;
        }
        Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
    }
    Ok(())
}

fn check_iota_critical_pairs(
    rule: &RewriteRule,
    pre_globals: &GlobalVals,
    spec_globals: &GlobalVals,
) -> Result<(), RewriteReject> {
    let mut sites = Vec::new();
    collect_iota_sites(&rule.lhs, &mut sites)?;
    if sites.is_empty() {
        return check_quot_sound_pmct_critical_pairs(rule, pre_globals, spec_globals);
    }

    let lhs_core = rule.lhs.to_core(rule.arity, 0);

    for site in sites {
        let v = site.var;
        // Evaluate prefix telescope `0..v` and the scrutinee's type `ty_v`.
        let mut prefix_env: Env = (0..v).map(Value::Var).collect();
        let mut prefix_types: Vec<Option<Value>> = Vec::with_capacity(v);
        for k in 0..v {
            let tk = eval(&rule.var_types[k], &prefix_env.truncate_to(k), pre_globals)
                .map_err(RewriteReject::EvalError)?;
            prefix_types.push(Some(tk));
        }
        let ty_v_raw =
            eval(&rule.var_types[v], &prefix_env, pre_globals).map_err(RewriteReject::EvalError)?;
        let mut fuel_w = FUEL_LIMIT;
        let ty_v = EvalCtx::new(pre_globals, &no_metas, &mut fuel_w)
            .whnf(&ty_v_raw)
            .map_err(RewriteReject::EvalError)?;

        // Build constructor instantiations `(ctor_label, fresh_var_types, ctor_val)` for `v`.
        let branches: Vec<(&'static str, Vec<Value>, Value)> = match site.kind {
            IotaKind::Either => {
                let Value::Either(a_ty, b_ty) = ty_v else {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "inl/inr",
                    });
                };
                vec![
                    (
                        "inl",
                        vec![std::sync::Arc::unwrap_or_clone(a_ty)],
                        Value::Inl(std::sync::Arc::new(Value::Var(v))),
                    ),
                    (
                        "inr",
                        vec![std::sync::Arc::unwrap_or_clone(b_ty)],
                        Value::Inr(std::sync::Arc::new(Value::Var(v))),
                    ),
                ]
            }
            IotaKind::Unit => {
                vec![("()", vec![], Value::Prim(Prim::Pt))]
            }
            IotaKind::Pair => {
                let Value::Sigma {
                    dom: a_ty,
                    cod: b_cod,
                    ..
                } = ty_v
                else {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "(a, b)",
                    });
                };
                let b_ty = b_cod
                    .apply_m(Value::Var(v), pre_globals, &no_metas)
                    .map_err(RewriteReject::EvalError)?;
                vec![(
                    "(a, b)",
                    vec![std::sync::Arc::unwrap_or_clone(a_ty), b_ty],
                    Value::Pair(
                        std::sync::Arc::new(Value::Var(v)),
                        std::sync::Arc::new(Value::Var(v + 1)),
                    ),
                )]
            }
            IotaKind::Quot => {
                let Value::Quotient(a_ty, _) = ty_v else {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "quot_mk",
                    });
                };
                vec![(
                    "quot_mk",
                    vec![std::sync::Arc::unwrap_or_clone(a_ty)],
                    Value::QuotMk(std::sync::Arc::new(Value::Var(v))),
                )]
            }
            IotaKind::W => {
                // `ty_v` must be `W A B` (`App(App(Prim(W), A), B)`).
                let Value::App(wf, b_ty) = ty_v.clone() else {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "sup",
                    });
                };
                let Value::App(wh, a_ty) = wf.as_ref().clone() else {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "sup",
                    });
                };
                if !matches!(*wh, Value::Prim(Prim::W)) {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: v,
                        ctor: "sup",
                    });
                }
                let mut fuel_b = FUEL_LIMIT;
                let ba_ty = EvalCtx::new(pre_globals, &no_metas, &mut fuel_b)
                    .do_apply((*b_ty).clone(), Value::Var(v), EVAL_DEPTH_LIMIT)
                    .map_err(RewriteReject::EvalError)?;
                // `f : B a -> W A B` (constant codomain `ty_v` at index 1 once arg is pushed).
                let f_ty = Value::Pi {
                    name: "_".to_string(),
                    dom: std::sync::Arc::new(ba_ty),
                    cod: Closure::new(Env::from(vec![ty_v.clone()]), Core::Bound(1)),
                };
                let sup_val = Value::App(
                    std::sync::Arc::new(Value::App(
                        std::sync::Arc::new(Value::App(
                            std::sync::Arc::new(Value::App(
                                std::sync::Arc::new(Value::Prim(Prim::Sup)),
                                a_ty,
                            )),
                            b_ty,
                        )),
                        std::sync::Arc::new(Value::Var(v)),
                    )),
                    std::sync::Arc::new(Value::Var(v + 1)),
                );
                vec![(
                    "sup",
                    vec![std::sync::Arc::unwrap_or_clone(a_ty_from_sup(&sup_val)), f_ty],
                    sup_val,
                )]
            }
        };

        for (ctor_label, fresh_tys, ctor_val) in branches {
            let mut env = prefix_env.clone();
            let mut cp_var_types = prefix_types.clone();
            env.push(ctor_val);
            for ft in fresh_tys {
                cp_var_types.push(Some(ft));
            }
            // Populate trailing telescope variables `v+1 .. arity` with updated levels.
            for k in (v + 1)..rule.arity {
                let next_lvl = cp_var_types.len();
                let tk = eval(&rule.var_types[k], &env.truncate_to(k), pre_globals)
                    .map_err(RewriteReject::EvalError)?;
                cp_var_types.push(Some(tk));
                env.push(Value::Var(next_lvl));
            }
            let cp_level = cp_var_types.len();

            let eq_ty_inst =
                eval(&rule.eq_ty, &env, pre_globals).map_err(RewriteReject::EvalError)?;
            // Branch 1: rewrite rule fires at root.
            let branch1 = eval(&rule.rhs, &env, spec_globals).map_err(RewriteReject::EvalError)?;
            // Branch 2: ι-reduction fires first under pre_globals (without `rule` preempting).
            let branch2 = eval(&lhs_core, &env, pre_globals).map_err(RewriteReject::EvalError)?;

            let mut fuel = FUEL_LIMIT;
            let mut local_ucs = Vec::new();
            let mut conv = ConvCtx::new(spec_globals, &no_metas, &mut fuel, &mut local_ucs, true);
            let joined = conv
                .conv_at(
                    cp_level,
                    &branch1,
                    &branch2,
                    &eq_ty_inst,
                    &mut cp_var_types,
                    0,
                )
                .map_err(RewriteReject::EvalError)?;
            if !joined || !local_ucs.is_empty() {
                return Err(RewriteReject::NonJoinableIotaCp {
                    scrutinee_var: v,
                    ctor: ctor_label,
                });
            }
        }
        let _ = &mut prefix_env;
    }

    check_quot_sound_pmct_critical_pairs(rule, pre_globals, spec_globals)?;
    Ok(())
}

struct QuotSoundSite<'a> {
    a_pat: &'a Pat,
    b_pat: &'a Pat,
    qs_path: Vec<PathStep>,
    replacement: Pat,
}

fn collect_quot_sound_sites<'a>(
    pat: &'a Pat,
    path: &mut Vec<PathStep>,
    out: &mut Vec<QuotSoundSite<'a>>,
) {
    match pat {
        Pat::App(_, _) => {
            let (base, args) = pat.flatten_app();
            let n = args.len();
            if matches!(base, Pat::Prim(Prim::QuotSound)) && n >= 5 {
                let mut qs_path = path.clone();
                let replacement = if n == 5 {
                    Pat::Lam(Box::new(Pat::Lam(Box::new(Pat::Local(0)))))
                } else if n == 6 {
                    Pat::Lam(Box::new(Pat::Local(0)))
                } else {
                    for _ in 0..(n - 7) {
                        qs_path.push(PathStep::AppF);
                    }
                    args[6].clone()
                };
                out.push(QuotSoundSite {
                    a_pat: args[2],
                    b_pat: args[3],
                    qs_path,
                    replacement,
                });
            }
            let base_depth = path.len();
            for _ in 0..n {
                path.push(PathStep::AppF);
            }
            collect_quot_sound_sites(base, path, out);
            for a in args {
                path.pop();
                path.push(PathStep::AppA);
                collect_quot_sound_sites(a, path, out);
                path.pop();
            }
            debug_assert_eq!(path.len(), base_depth);
        }
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            collect_quot_sound_sites(dom, path, out);
            path.pop();
            path.push(PathStep::PiCod);
            collect_quot_sound_sites(cod, path, out);
            path.pop();
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            collect_quot_sound_sites(dom, path, out);
            path.pop();
            path.push(PathStep::SigmaCod);
            collect_quot_sound_sites(cod, path, out);
            path.pop();
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            collect_quot_sound_sites(a, path, out);
            path.pop();
            path.push(PathStep::PairR);
            collect_quot_sound_sites(b, path, out);
            path.pop();
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            collect_quot_sound_sites(a, path, out);
            path.pop();
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            collect_quot_sound_sites(a, path, out);
            path.pop();
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            collect_quot_sound_sites(a, path, out);
            path.pop();
            path.push(PathStep::EitherR);
            collect_quot_sound_sites(b, path, out);
            path.pop();
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            collect_quot_sound_sites(a, path, out);
            path.pop();
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            collect_quot_sound_sites(a, path, out);
            path.pop();
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            collect_quot_sound_sites(a, path, out);
            path.pop();
            path.push(PathStep::QuotRel);
            collect_quot_sound_sites(r, path, out);
            path.pop();
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            collect_quot_sound_sites(a, path, out);
            path.pop();
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            collect_quot_sound_sites(b, path, out);
            path.pop();
        }
        Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
    }
}

/// Gate 3A PMCT-η critical-pair check for `quot_sound A R a b h ...` subterms:
/// whenever `a` and `b` can become convertible at runtime, `quot_sound` collapses
/// via `pmct_eta_step` (`\P x. x` / `\x. x` / `x`), which must join with `rule.rhs`.
fn check_quot_sound_pmct_critical_pairs(
    rule: &RewriteRule,
    pre_globals: &GlobalVals,
    spec_globals: &GlobalVals,
) -> Result<(), RewriteReject> {
    let mut path = Vec::new();
    let mut qs_sites = Vec::new();
    collect_quot_sound_sites(&rule.lhs, &mut path, &mut qs_sites);

    for site in qs_sites {
        match (site.a_pat, site.b_pat) {
            (Pat::Var(va), Pat::Var(vb)) if va != vb => {
                let (lo, hi) = ((*va).min(*vb), (*va).max(*vb));
                let mut env = Env::new();
                let mut cp_var_types: Vec<Option<Value>> =
                    Vec::with_capacity(rule.arity.saturating_sub(1));
                for k in 0..rule.arity {
                    if k == hi {
                        env.push(Value::Var(lo));
                    } else {
                        let next_lvl = cp_var_types.len();
                        let tk = eval(&rule.var_types[k], &env.truncate_to(k), pre_globals)
                            .map_err(RewriteReject::EvalError)?;
                        cp_var_types.push(Some(tk));
                        env.push(Value::Var(next_lvl));
                    }
                }
                let cp_level = cp_var_types.len();
                let eq_ty_inst =
                    eval(&rule.eq_ty, &env, pre_globals).map_err(RewriteReject::EvalError)?;
                let branch1 =
                    eval(&rule.rhs, &env, spec_globals).map_err(RewriteReject::EvalError)?;
                let reduced_lhs_pat =
                    replace_pat_at(&rule.lhs, &site.qs_path, &site.replacement);
                let reduced_lhs_core = reduced_lhs_pat.to_core(rule.arity, 0);
                let branch2 =
                    eval(&reduced_lhs_core, &env, pre_globals).map_err(RewriteReject::EvalError)?;

                let mut fuel = FUEL_LIMIT;
                let mut local_ucs = Vec::new();
                let mut conv =
                    ConvCtx::new(spec_globals, &no_metas, &mut fuel, &mut local_ucs, true);
                let joined = conv
                    .conv_at(
                        cp_level,
                        &branch1,
                        &branch2,
                        &eq_ty_inst,
                        &mut cp_var_types,
                        0,
                    )
                    .map_err(RewriteReject::EvalError)?;
                if !joined || !local_ucs.is_empty() {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: hi,
                        ctor: "quot_sound pmct",
                    });
                }
            }
            (a_pat, b_pat) => {
                if !matches!(unify_pats(a_pat, b_pat, rule.arity), PatUnify::NoOverlap) {
                    return Err(RewriteReject::NonJoinableIotaCp {
                        scrutinee_var: 0,
                        ctor: "<quot_sound pmct>",
                    });
                }
            }
        }
    }

    Ok(())
}

/// Extract `A` from `sup A B a f` (`App(App(App(App(Prim(Sup), A), B), a), f)`).
fn a_ty_from_sup(sup_val: &Value) -> std::sync::Arc<Value> {
    if let Value::App(f3, _) = sup_val {
        if let Value::App(f2, _) = f3.as_ref() {
            if let Value::App(f1, _) = f2.as_ref() {
                if let Value::App(_, a_ty) = f1.as_ref() {
                    return a_ty.clone();
                }
            }
        }
    }
    unreachable!("sup_val constructed with 4 args")
}

// ---------------------------------------------------------------------------
// Gate 3B: Rule-vs-rule critical-pair joinability (including proper self-overlaps)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum PathStep {
    PiDom,
    PiCod,
    SigmaDom,
    SigmaCod,
    PairL,
    PairR,
    Fst,
    Snd,
    EitherL,
    EitherR,
    Inl,
    Inr,
    QuotDom,
    QuotRel,
    QuotMk,
    Lam,
    AppF,
    AppA,
}

/// Collect every non-`Var` subterm of `pat` together with its path from the root.
fn collect_non_var_subterms<'a>(
    pat: &'a Pat,
    path: &mut Vec<PathStep>,
    out: &mut Vec<(Vec<PathStep>, &'a Pat)>,
) {
    if matches!(pat, Pat::Var(_) | Pat::Wild { .. }) || is_unary_miller_var(pat).is_some() {
        return;
    }
    out.push((path.clone(), pat));
    match pat {
        Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            collect_non_var_subterms(dom, path, out);
            path.pop();
            path.push(PathStep::PiCod);
            collect_non_var_subterms(cod, path, out);
            path.pop();
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            collect_non_var_subterms(dom, path, out);
            path.pop();
            path.push(PathStep::SigmaCod);
            collect_non_var_subterms(cod, path, out);
            path.pop();
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            collect_non_var_subterms(a, path, out);
            path.pop();
            path.push(PathStep::PairR);
            collect_non_var_subterms(b, path, out);
            path.pop();
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            collect_non_var_subterms(a, path, out);
            path.pop();
            path.push(PathStep::EitherR);
            collect_non_var_subterms(b, path, out);
            path.pop();
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            collect_non_var_subterms(a, path, out);
            path.pop();
            path.push(PathStep::QuotRel);
            collect_non_var_subterms(r, path, out);
            path.pop();
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            collect_non_var_subterms(b, path, out);
            path.pop();
        }
        Pat::App(f, a) => {
            path.push(PathStep::AppF);
            collect_non_var_subterms(f, path, out);
            path.pop();
            path.push(PathStep::AppA);
            collect_non_var_subterms(a, path, out);
            path.pop();
        }
    }
}

fn replace_pat_at(pat: &Pat, path: &[PathStep], replacement: &Pat) -> Pat {
    let Some((&first, rest)) = path.split_first() else {
        return replacement.clone();
    };
    match (first, pat) {
        (PathStep::PiDom, Pat::Pi { dom, cod }) => Pat::Pi {
            dom: Box::new(replace_pat_at(dom, rest, replacement)),
            cod: cod.clone(),
        },
        (PathStep::PiCod, Pat::Pi { dom, cod }) => Pat::Pi {
            dom: dom.clone(),
            cod: Box::new(replace_pat_at(cod, rest, replacement)),
        },
        (PathStep::SigmaDom, Pat::Sigma { dom, cod }) => Pat::Sigma {
            dom: Box::new(replace_pat_at(dom, rest, replacement)),
            cod: cod.clone(),
        },
        (PathStep::SigmaCod, Pat::Sigma { dom, cod }) => Pat::Sigma {
            dom: dom.clone(),
            cod: Box::new(replace_pat_at(cod, rest, replacement)),
        },
        (PathStep::PairL, Pat::Pair(a, b)) => {
            Pat::Pair(Box::new(replace_pat_at(a, rest, replacement)), b.clone())
        }
        (PathStep::PairR, Pat::Pair(a, b)) => {
            Pat::Pair(a.clone(), Box::new(replace_pat_at(b, rest, replacement)))
        }
        (PathStep::Fst, Pat::Fst(a)) => Pat::Fst(Box::new(replace_pat_at(a, rest, replacement))),
        (PathStep::Snd, Pat::Snd(a)) => Pat::Snd(Box::new(replace_pat_at(a, rest, replacement))),
        (PathStep::EitherL, Pat::Either(a, b)) => {
            Pat::Either(Box::new(replace_pat_at(a, rest, replacement)), b.clone())
        }
        (PathStep::EitherR, Pat::Either(a, b)) => {
            Pat::Either(a.clone(), Box::new(replace_pat_at(b, rest, replacement)))
        }
        (PathStep::Inl, Pat::Inl(a)) => Pat::Inl(Box::new(replace_pat_at(a, rest, replacement))),
        (PathStep::Inr, Pat::Inr(a)) => Pat::Inr(Box::new(replace_pat_at(a, rest, replacement))),
        (PathStep::QuotDom, Pat::Quotient(a, r)) => {
            Pat::Quotient(Box::new(replace_pat_at(a, rest, replacement)), r.clone())
        }
        (PathStep::QuotRel, Pat::Quotient(a, r)) => {
            Pat::Quotient(a.clone(), Box::new(replace_pat_at(r, rest, replacement)))
        }
        (PathStep::QuotMk, Pat::QuotMk(a)) => {
            Pat::QuotMk(Box::new(replace_pat_at(a, rest, replacement)))
        }
        (PathStep::Lam, Pat::Lam(b)) => Pat::Lam(Box::new(replace_pat_at(b, rest, replacement))),
        (PathStep::AppF, Pat::App(f, a)) => {
            Pat::App(Box::new(replace_pat_at(f, rest, replacement)), a.clone())
        }
        (PathStep::AppA, Pat::App(f, a)) => {
            Pat::App(f.clone(), Box::new(replace_pat_at(a, rest, replacement)))
        }
        _ => unreachable!("path came from pat"),
    }
}

fn check_rule_critical_pairs(
    candidate: &RewriteRule,
    pre_globals: &GlobalVals,
    spec_globals: &GlobalVals,
) -> Result<(), RewriteReject> {
    // Check overlaps in both directions with every existing rule, plus proper self-overlaps.
    for existing in pre_globals.rules.rules() {
        check_pair_overlaps(
            candidate,
            existing,
            false,
            &existing.proof_name,
            spec_globals,
        )?;
        check_pair_overlaps(
            existing,
            candidate,
            false,
            &existing.proof_name,
            spec_globals,
        )?;
    }
    check_pair_overlaps(
        candidate,
        candidate,
        true,
        &candidate.proof_name,
        spec_globals,
    )?;
    Ok(())
}

/// Check every overlap of `inner.lhs` inside `outer.lhs`.
/// When `proper_only` is true (self-overlap), skips the root position.
fn check_pair_overlaps(
    inner: &RewriteRule,
    outer: &RewriteRule,
    proper_only: bool,
    other_name: &str,
    spec_globals: &GlobalVals,
) -> Result<(), RewriteReject> {
    let a1 = inner.arity;
    let a2 = outer.arity;
    let total_vars = a1 + a2;

    let outer_lhs_shifted = outer.lhs.shift_vars(a1);
    let inner_rhs_pat =
        core_to_pat(&inner.rhs, a1, false).map_err(|_| RewriteReject::NonJoinableRuleCp {
            other_rule: other_name.to_string(),
        })?;

    let mut path_buf = Vec::new();
    let mut subterms = Vec::new();
    collect_non_var_subterms(&outer_lhs_shifted, &mut path_buf, &mut subterms);

    for (path, sub) in subterms {
        if proper_only && path.is_empty() {
            continue;
        }
        let outer_bdepth = path
            .iter()
            .filter(|s| matches!(s, PathStep::Lam | PathStep::PiCod | PathStep::SigmaCod))
            .count();
        match unify_pats_nested(&inner.lhs, sub, total_vars, a1, outer_bdepth) {
            PatUnify::NoOverlap => continue,
            PatUnify::Ambiguous => {
                return Err(RewriteReject::NonJoinableRuleCp {
                    other_rule: other_name.to_string(),
                });
            }
            PatUnify::Unified(mgu) => {
                // Assign each unassigned MGU variable a fresh CP level `0..cp_level`.
                let mut lvl_of: HashMap<usize, usize> = HashMap::new();
                let mut free_vars: Vec<usize> = Vec::new();
                for (v, slot) in mgu.iter().enumerate().take(total_vars) {
                    if slot.is_none() {
                        lvl_of.insert(v, free_vars.len());
                        free_vars.push(v);
                    }
                }
                let cp_level = free_vars.len();

                // Evaluate every local-free variable `0..total_vars` into a `Value`
                // over `Var(0..cp_level)`. Outer vars (`>= a1`) are local-free; inner
                // vars (`< a1`) bound to enclosing `outer` locals stay `None` and are
                // only substituted syntactically inside `outer`'s binders for `branch2`.
                let free_env: Env = (0..cp_level).map(Value::Var).collect();
                let mut var_vals: Vec<Option<Value>> = Vec::with_capacity(total_vars);
                for v in 0..total_vars {
                    if let Some(&lvl) = lvl_of.get(&v) {
                        var_vals.push(Some(Value::Var(lvl)));
                    } else {
                        let resolved = apply_pat_subst_shifted(&Pat::Var(v), &mgu, 0);
                        if has_free_local(&resolved, 0) {
                            if v >= a1 {
                                return Err(RewriteReject::NonJoinableRuleCp {
                                    other_rule: other_name.to_string(),
                                });
                            }
                            var_vals.push(None);
                        } else {
                            let remapped = remap_pat_vars(&resolved, &lvl_of);
                            let core = remapped.to_core(cp_level, 0);
                            let val = eval(&core, &free_env, spec_globals)
                                .map_err(RewriteReject::EvalError)?;
                            var_vals.push(Some(val));
                        }
                    }
                }

                // Build `cp_var_types` for each free variable from its originating telescope.
                let mut cp_var_types: Vec<Option<Value>> = Vec::with_capacity(cp_level);
                for &v in &free_vars {
                    let ty_v = if v < a1 {
                        let mut prefix = Vec::with_capacity(v);
                        for u in 0..v {
                            let Some(val) = var_vals[u].clone() else {
                                return Err(RewriteReject::NonJoinableRuleCp {
                                    other_rule: other_name.to_string(),
                                });
                            };
                            prefix.push(val);
                        }
                        eval(&inner.var_types[v], &Env::from(prefix), spec_globals)
                            .map_err(RewriteReject::EvalError)?
                    } else {
                        let k = v - a1;
                        let prefix: Vec<Value> = var_vals[a1..(a1 + k)]
                            .iter()
                            .map(|o| o.clone().expect("outer vars are local-free"))
                            .collect();
                        eval(&outer.var_types[k], &Env::from(prefix), spec_globals)
                            .map_err(RewriteReject::EvalError)?
                    };
                    cp_var_types.push(Some(ty_v));
                }

                let outer_env: Env = Env::from(
                    var_vals[a1..total_vars]
                        .iter()
                        .map(|o| o.clone().expect("outer vars are local-free"))
                        .collect::<Vec<_>>(),
                );
                let eq_ty_inst = eval(&outer.eq_ty, &outer_env, spec_globals)
                    .map_err(RewriteReject::EvalError)?;

                // Branch 1: outer rule fires at root.
                let branch1 =
                    eval(&outer.rhs, &outer_env, spec_globals).map_err(RewriteReject::EvalError)?;

                // Branch 2: inner rule fires at `path` inside `outer.lhs`.
                // Shift enclosing `outer` locals inside `inner_rhs_pat` past any
                // internal binders of `inner_rhs_pat` before splicing under `path`.
                let inner_rhs_inst = apply_pat_subst_shifted(&inner_rhs_pat, &mgu, 0);
                let outer_lhs_inst = apply_pat_subst(&outer_lhs_shifted, &mgu);
                let branch2_pat = replace_pat_at(&outer_lhs_inst, &path, &inner_rhs_inst);
                let remapped = remap_pat_vars(&branch2_pat, &lvl_of);
                let branch2_core = remapped.to_core(cp_level, 0);
                let branch2 = eval(&branch2_core, &free_env, spec_globals)
                    .map_err(RewriteReject::EvalError)?;

                let mut fuel = FUEL_LIMIT;
                let mut local_ucs = Vec::new();
                let mut conv =
                    ConvCtx::new(spec_globals, &no_metas, &mut fuel, &mut local_ucs, true);
                let joined = conv
                    .conv_at(
                        cp_level,
                        &branch1,
                        &branch2,
                        &eq_ty_inst,
                        &mut cp_var_types,
                        0,
                    )
                    .map_err(RewriteReject::EvalError)?;
                if !joined || !local_ucs.is_empty() {
                    return Err(RewriteReject::NonJoinableRuleCp {
                        other_rule: other_name.to_string(),
                    });
                }
            }
        }
    }

    Ok(())
}

fn remap_pat_vars(p: &Pat, lvl_of: &HashMap<usize, usize>) -> Pat {
    match p {
        Pat::Var(v) => Pat::Var(*lvl_of.get(v).expect("resolved pat has only free vars")),
        Pat::Wild {
            allowed_locals,
            orig,
        } => Pat::Wild {
            allowed_locals: allowed_locals.clone(),
            orig: Box::new(remap_pat_vars(orig, lvl_of)),
        },
        Pat::Local(ix) => Pat::Local(*ix),
        Pat::Sort(s) => Pat::Sort(*s),
        Pat::Prim(pr) => Pat::Prim(*pr),
        Pat::Pi { dom, cod } => Pat::Pi {
            dom: Box::new(remap_pat_vars(dom, lvl_of)),
            cod: Box::new(remap_pat_vars(cod, lvl_of)),
        },
        Pat::Sigma { dom, cod } => Pat::Sigma {
            dom: Box::new(remap_pat_vars(dom, lvl_of)),
            cod: Box::new(remap_pat_vars(cod, lvl_of)),
        },
        Pat::Pair(a, b) => Pat::Pair(
            Box::new(remap_pat_vars(a, lvl_of)),
            Box::new(remap_pat_vars(b, lvl_of)),
        ),
        Pat::Fst(a) => Pat::Fst(Box::new(remap_pat_vars(a, lvl_of))),
        Pat::Snd(a) => Pat::Snd(Box::new(remap_pat_vars(a, lvl_of))),
        Pat::Either(a, b) => Pat::Either(
            Box::new(remap_pat_vars(a, lvl_of)),
            Box::new(remap_pat_vars(b, lvl_of)),
        ),
        Pat::Inl(a) => Pat::Inl(Box::new(remap_pat_vars(a, lvl_of))),
        Pat::Inr(b) => Pat::Inr(Box::new(remap_pat_vars(b, lvl_of))),
        Pat::Quotient(a, r) => Pat::Quotient(
            Box::new(remap_pat_vars(a, lvl_of)),
            Box::new(remap_pat_vars(r, lvl_of)),
        ),
        Pat::QuotMk(a) => Pat::QuotMk(Box::new(remap_pat_vars(a, lvl_of))),
        Pat::Lam(b) => Pat::Lam(Box::new(remap_pat_vars(b, lvl_of))),
        Pat::App(f, a) => Pat::App(
            Box::new(remap_pat_vars(f, lvl_of)),
            Box::new(remap_pat_vars(a, lvl_of)),
        ),
    }
}

// ---------------------------------------------------------------------------
// Gate 2 helpers: non-circular static pattern forcing & dot-pattern inference
// ---------------------------------------------------------------------------

struct OrientedRule {
    head: crate::core::RewriteHead,
    spine_arity: usize,
    lhs_pat: Pat,
    sort_guards: Vec<SortFamilyGuard>,
    wild_guards: Vec<WildEqGuard>,
}

struct ForceCtx {
    arity: usize,
    local_ctx: Ctx,
    ty_metas: Vec<u32>,
    forced_tys: Vec<Option<Value>>,
    wild_by_path: HashMap<Vec<PathStep>, usize>,
    wilds: Vec<ForcedWildSlot>,
}

struct ForcedWildSlot {
    id: u32,
    orig: Pat,
    bdepth: usize,
    allowed_locals: Vec<usize>,
    path: Vec<PathStep>,
}

enum ForceStepErr {
    UnforcedVar(usize),
    Other,
}

struct IrrelSite {
    path: Vec<PathStep>,
    expected_ty: Value,
    bdepth: usize,
    local_tys: Vec<Value>,
}

fn collect_non_wild_vars(pat: &Pat, out: &mut Vec<usize>) {
    match pat {
        Pat::Var(v) => {
            if !out.contains(v) {
                out.push(*v);
            }
        }
        Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            collect_non_wild_vars(dom, out);
            collect_non_wild_vars(cod, out);
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            collect_non_wild_vars(a, out);
            collect_non_wild_vars(b, out);
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            collect_non_wild_vars(a, out);
        }
    }
}

fn collect_wild_guards_preorder(
    pat: &Pat,
    path: &mut Vec<PathStep>,
    by_path: &mut HashMap<Vec<PathStep>, WildEqGuard>,
    out: &mut Vec<WildEqGuard>,
) -> Result<(), ForceVerifyErr> {
    match pat {
        Pat::Wild { .. } => {
            let guard = by_path.remove(path).ok_or(ForceVerifyErr::Failed)?;
            out.push(guard);
            Ok(())
        }
        Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => Ok(()),
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            collect_wild_guards_preorder(dom, path, by_path, out)?;
            path.pop();
            path.push(PathStep::PiCod);
            collect_wild_guards_preorder(cod, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            collect_wild_guards_preorder(dom, path, by_path, out)?;
            path.pop();
            path.push(PathStep::SigmaCod);
            collect_wild_guards_preorder(cod, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            path.push(PathStep::PairR);
            collect_wild_guards_preorder(b, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            path.push(PathStep::EitherR);
            collect_wild_guards_preorder(b, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            path.push(PathStep::QuotRel);
            collect_wild_guards_preorder(r, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            collect_wild_guards_preorder(b, path, by_path, out)?;
            path.pop();
            Ok(())
        }
        Pat::App(f, a) => {
            path.push(PathStep::AppF);
            collect_wild_guards_preorder(f, path, by_path, out)?;
            path.pop();
            path.push(PathStep::AppA);
            collect_wild_guards_preorder(a, path, by_path, out)?;
            path.pop();
            Ok(())
        }
    }
}

enum ForceVerifyErr {
    UnforcedVar(usize),
    UnsolvedWilds(Vec<Vec<PathStep>>),
    UnboundLevelVar(u32),
    ContainsRedex,
    Failed,
}

impl ForceVerifyErr {
    fn into_direction_reject(self, fallback_nonlin: usize) -> DirectionReject {
        match self {
            ForceVerifyErr::UnforcedVar(v) => DirectionReject::UnforcedBinderType(v),
            ForceVerifyErr::UnboundLevelVar(u) => DirectionReject::UnboundLevelVar(u),
            ForceVerifyErr::ContainsRedex => DirectionReject::ContainsRedex,
            ForceVerifyErr::UnsolvedWilds(_) | ForceVerifyErr::Failed => {
                DirectionReject::NonLinearVar(fallback_nonlin)
            }
        }
    }
}

fn pop_ctx(ctx: &mut Ctx) {
    ctx.names.pop();
    ctx.types.pop();
    ctx.values = ctx.values.truncate_to(ctx.types.len());
}

fn core_has_fresh_level(core: &Core, force_level_start: u32) -> bool {
    let mut lvs = Vec::new();
    level_vars_core(core, &mut lvs);
    lvs.iter().any(|&u| u >= force_level_start)
}

fn erase_fresh_levels_for_conv_ty(core: &Core, force_level_start: u32) -> Core {
    let mut lvs = Vec::new();
    level_vars_core(core, &mut lvs);
    let map: HashMap<u32, Level> = lvs
        .into_iter()
        .filter(|&u| u >= force_level_start)
        .map(|u| (u, Level::Const(0)))
        .collect();
    if map.is_empty() {
        core.clone()
    } else {
        subst_level_core(core, &map)
    }
}

fn mark_used_env_levels(core: &Core, inner: usize, env_len: usize, used: &mut [bool]) {
    match core {
        Core::Bound(ix) => {
            if *ix >= inner {
                let rev = *ix - inner;
                if rev < env_len {
                    used[env_len - 1 - rev] = true;
                }
            }
        }
        Core::Hole {
            spine: Some(sp), ..
        } => {
            for e in sp {
                mark_used_env_levels(e, inner, env_len, used);
            }
        }
        Core::Hole { spine: None, .. } => {
            for u in used.iter_mut() {
                *u = true;
            }
        }
        Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => {}
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            mark_used_env_levels(dom, inner, env_len, used);
            mark_used_env_levels(cod, inner + 1, env_len, used);
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => {
            mark_used_env_levels(a, inner, env_len, used);
            mark_used_env_levels(b, inner, env_len, used);
        }
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            mark_used_env_levels(a, inner, env_len, used);
        }
        Core::Lam { body, .. } => mark_used_env_levels(body, inner + 1, env_len, used),
        Core::Let { ann, val, body, .. } => {
            if let Some(a) = ann {
                mark_used_env_levels(a, inner, env_len, used);
            }
            mark_used_env_levels(val, inner, env_len, used);
            mark_used_env_levels(body, inner + 1, env_len, used);
        }
    }
}

/// Collect `Pat::Wild` slots in exact preorder matching `match_pat_node`.
fn collect_wild_slots(
    pat: &Pat,
    bdepth: usize,
    path: &mut Vec<PathStep>,
    hole_supply: &mut u32,
    by_path: &mut HashMap<Vec<PathStep>, usize>,
    out: &mut Vec<ForcedWildSlot>,
) {
    match pat {
        Pat::Wild {
            allowed_locals,
            orig,
        } => {
            let id = *hole_supply;
            *hole_supply += 1;
            let idx = out.len();
            by_path.insert(path.clone(), idx);
            out.push(ForcedWildSlot {
                id,
                orig: (**orig).clone(),
                bdepth,
                allowed_locals: allowed_locals.clone(),
                path: path.clone(),
            });
        }
        Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            collect_wild_slots(dom, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::PiCod);
            collect_wild_slots(cod, bdepth + 1, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            collect_wild_slots(dom, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::SigmaCod);
            collect_wild_slots(cod, bdepth + 1, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::PairR);
            collect_wild_slots(b, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::EitherR);
            collect_wild_slots(b, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::QuotRel);
            collect_wild_slots(r, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            collect_wild_slots(b, bdepth + 1, path, hole_supply, by_path, out);
            path.pop();
        }
        Pat::App(f, a) => {
            path.push(PathStep::AppF);
            collect_wild_slots(f, bdepth, path, hole_supply, by_path, out);
            path.pop();
            path.push(PathStep::AppA);
            collect_wild_slots(a, bdepth, path, hole_supply, by_path, out);
            path.pop();
        }
    }
}

fn pat_to_forced_core(
    pat: &Pat,
    arity: usize,
    bdepth: usize,
    path: &mut Vec<PathStep>,
    fctx: &ForceCtx,
) -> Result<Core, ForceStepErr> {
    match pat {
        Pat::Wild { allowed_locals, .. } => {
            let Some(&slot_idx) = fctx.wild_by_path.get(path) else {
                return Err(ForceStepErr::Other);
            };
            let id = fctx.wilds[slot_idx].id;
            let mut spine = Vec::with_capacity(arity + allowed_locals.len());
            for v in 0..arity {
                spine.push(Core::Bound(bdepth + (arity - 1 - v)));
            }
            for &d in allowed_locals {
                spine.push(Core::Bound(bdepth - 1 - d));
            }
            Ok(Core::Hole {
                id,
                span: Span::empty(0),
                spine: Some(spine),
            })
        }
        Pat::Var(v) => Ok(Core::Bound(bdepth + (arity - 1 - *v))),
        Pat::Local(ix) => Ok(Core::Bound(*ix)),
        Pat::Sort(s) => Ok(Core::Sort(*s)),
        Pat::Prim(p) => Ok(Core::Prim(*p)),
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            let d = pat_to_forced_core(dom, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::PiCod);
            let c = pat_to_forced_core(cod, arity, bdepth + 1, path, fctx)?;
            path.pop();
            Ok(Core::Pi {
                name: "_".to_string(),
                dom: Box::new(d),
                cod: Arc::new(c),
            })
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            let d = pat_to_forced_core(dom, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::SigmaCod);
            let c = pat_to_forced_core(cod, arity, bdepth + 1, path, fctx)?;
            path.pop();
            Ok(Core::Sigma {
                name: "_".to_string(),
                dom: Box::new(d),
                cod: Arc::new(c),
            })
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::PairR);
            let cb = pat_to_forced_core(b, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Pair(Box::new(ca), Box::new(cb)))
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Fst(Box::new(ca)))
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Snd(Box::new(ca)))
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::EitherR);
            let cb = pat_to_forced_core(b, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Either(Box::new(ca), Box::new(cb)))
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Inl(Box::new(ca)))
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Inr(Box::new(ca)))
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::QuotRel);
            let cr = pat_to_forced_core(r, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::Quotient(Box::new(ca), Box::new(cr)))
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::QuotMk(Box::new(ca)))
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            let cb = pat_to_forced_core(b, arity, bdepth + 1, path, fctx)?;
            path.pop();
            Ok(Core::Lam {
                name: "_".to_string(),
                body: Arc::new(cb),
            })
        }
        Pat::App(f, a) => {
            path.push(PathStep::AppF);
            let cf = pat_to_forced_core(f, arity, bdepth, path, fctx)?;
            path.pop();
            path.push(PathStep::AppA);
            let ca = pat_to_forced_core(a, arity, bdepth, path, fctx)?;
            path.pop();
            Ok(Core::App(Box::new(cf), Box::new(ca)))
        }
    }
}

struct VarOcc {
    var: usize,
    path: Vec<PathStep>,
    priority: u8,
}

fn collect_var_occs(
    pat: &Pat,
    path: &mut Vec<PathStep>,
    priority: u8,
    out: &mut Vec<VarOcc>,
    scrutinee_paths: &mut Vec<Vec<PathStep>>,
) {
    let at_root = path.is_empty();
    match pat {
        Pat::Var(v) => {
            out.push(VarOcc {
                var: *v,
                path: path.clone(),
                priority,
            });
        }
        Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Fst(a) | Pat::Snd(a) => {
            path.push(if matches!(pat, Pat::Fst(_)) {
                PathStep::Fst
            } else {
                PathStep::Snd
            });
            if matches!(a.as_ref(), Pat::Var(_)) {
                scrutinee_paths.push(path.clone());
            }
            let child_prio = if at_root || matches!(a.as_ref(), Pat::Var(_)) {
                4
            } else {
                priority
            };
            collect_var_occs(a, path, child_prio, out, scrutinee_paths);
            path.pop();
        }
        Pat::App(_, _) => {
            let (base, args) = pat.flatten_app();
            let base_prio = if at_root {
                3
            } else if matches!(base, Pat::Local(_)) {
                2
            } else {
                priority
            };
            let scrut_idx = match base {
                Pat::Prim(Prim::EitherRect) if args.len() >= 6 => Some(5),
                Pat::Prim(Prim::SigRect) if args.len() >= 5 => Some(4),
                Pat::Prim(Prim::UnitRect) if args.len() >= 3 => Some(2),
                Pat::Prim(Prim::QuotLift) | Pat::Prim(Prim::QuotInd) if args.len() >= 6 => Some(5),
                Pat::Prim(Prim::WRect) if args.len() >= 5 => Some(4),
                _ => None,
            };
            let type_arg_end = match base {
                Pat::Prim(Prim::EitherRect)
                | Pat::Prim(Prim::QuotLift)
                | Pat::Prim(Prim::QuotInd)
                | Pat::Prim(Prim::WRect)
                | Pat::Prim(Prim::Sup)
                | Pat::Prim(Prim::W) => 2,
                Pat::Prim(Prim::SigRect) | Pat::Prim(Prim::QuotSound) | Pat::Prim(Prim::Absurd) => {
                    1
                }
                _ => 0,
            };

            let depth_start = path.len();
            // Build per-arg step paths: args[i] sits under `(args.len() - 1 - i)` `AppF` steps and one `AppA`.
            for (i, arg) in args.iter().enumerate() {
                let f_steps = args.len() - 1 - i;
                for _ in 0..f_steps {
                    path.push(PathStep::AppF);
                }
                path.push(PathStep::AppA);
                let is_scrut = scrut_idx == Some(i);
                if is_scrut && matches!(arg, Pat::Var(_)) {
                    scrutinee_paths.push(path.clone());
                }
                let arg_prio = if is_scrut {
                    4
                } else if (at_root && matches!(base, Pat::Prim(_))) || matches!(base, Pat::Local(_))
                {
                    3
                } else if i < type_arg_end {
                    1
                } else {
                    priority.min(2)
                };
                collect_var_occs(arg, path, arg_prio, out, scrutinee_paths);
                path.truncate(depth_start);
            }
            for _ in 0..args.len() {
                path.push(PathStep::AppF);
            }
            collect_var_occs(base, path, base_prio, out, scrutinee_paths);
            path.truncate(depth_start);
        }
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            collect_var_occs(dom, path, 1, out, scrutinee_paths);
            path.pop();
            path.push(PathStep::PiCod);
            collect_var_occs(cod, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            collect_var_occs(dom, path, 1, out, scrutinee_paths);
            path.pop();
            path.push(PathStep::SigmaCod);
            collect_var_occs(cod, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            collect_var_occs(a, path, priority.min(2), out, scrutinee_paths);
            path.pop();
            path.push(PathStep::PairR);
            collect_var_occs(b, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            collect_var_occs(a, path, 1, out, scrutinee_paths);
            path.pop();
            path.push(PathStep::EitherR);
            collect_var_occs(b, path, 1, out, scrutinee_paths);
            path.pop();
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            collect_var_occs(a, path, 1, out, scrutinee_paths);
            path.pop();
            path.push(PathStep::QuotRel);
            collect_var_occs(r, path, 1, out, scrutinee_paths);
            path.pop();
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            collect_var_occs(a, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            collect_var_occs(a, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            collect_var_occs(a, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            collect_var_occs(b, path, priority.min(2), out, scrutinee_paths);
            path.pop();
        }
    }
}

fn collect_local_depths(pat: &Pat, bdepth: usize) -> Vec<usize> {
    let mut out = Vec::new();
    collect_local_depths_in(pat, bdepth, 0, &mut out);
    out.sort_unstable();
    out.dedup();
    out
}

fn collect_local_depths_in(pat: &Pat, bdepth: usize, inner: usize, out: &mut Vec<usize>) {
    match pat {
        Pat::Local(ix) => {
            if *ix >= inner {
                let outer = *ix - inner;
                if outer < bdepth {
                    out.push(bdepth - 1 - outer);
                }
            }
        }
        Pat::Wild { orig, .. } => collect_local_depths_in(orig, bdepth, inner, out),
        Pat::Var(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            collect_local_depths_in(dom, bdepth, inner, out);
            collect_local_depths_in(cod, bdepth, inner + 1, out);
        }
        Pat::Lam(b) => collect_local_depths_in(b, bdepth, inner + 1, out),
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            collect_local_depths_in(a, bdepth, inner, out);
            collect_local_depths_in(b, bdepth, inner, out);
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) => {
            collect_local_depths_in(a, bdepth, inner, out);
        }
    }
}

fn build_wild_pat(
    pat: &Pat,
    path: &mut Vec<PathStep>,
    wild_paths: &[Vec<PathStep>],
    bdepth: usize,
) -> Pat {
    if wild_paths.iter().any(|wp| wp == path) {
        return Pat::Wild {
            allowed_locals: collect_local_depths(pat, bdepth),
            orig: Box::new(pat.clone()),
        };
    }
    match pat {
        Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => pat.clone(),
        Pat::Pi { dom, cod } => {
            path.push(PathStep::PiDom);
            let d = build_wild_pat(dom, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::PiCod);
            let c = build_wild_pat(cod, path, wild_paths, bdepth + 1);
            path.pop();
            Pat::Pi {
                dom: Box::new(d),
                cod: Box::new(c),
            }
        }
        Pat::Sigma { dom, cod } => {
            path.push(PathStep::SigmaDom);
            let d = build_wild_pat(dom, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::SigmaCod);
            let c = build_wild_pat(cod, path, wild_paths, bdepth + 1);
            path.pop();
            Pat::Sigma {
                dom: Box::new(d),
                cod: Box::new(c),
            }
        }
        Pat::Pair(a, b) => {
            path.push(PathStep::PairL);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::PairR);
            let pb = build_wild_pat(b, path, wild_paths, bdepth);
            path.pop();
            Pat::Pair(Box::new(pa), Box::new(pb))
        }
        Pat::Fst(a) => {
            path.push(PathStep::Fst);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::Fst(Box::new(pa))
        }
        Pat::Snd(a) => {
            path.push(PathStep::Snd);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::Snd(Box::new(pa))
        }
        Pat::Either(a, b) => {
            path.push(PathStep::EitherL);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::EitherR);
            let pb = build_wild_pat(b, path, wild_paths, bdepth);
            path.pop();
            Pat::Either(Box::new(pa), Box::new(pb))
        }
        Pat::Inl(a) => {
            path.push(PathStep::Inl);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::Inl(Box::new(pa))
        }
        Pat::Inr(a) => {
            path.push(PathStep::Inr);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::Inr(Box::new(pa))
        }
        Pat::Quotient(a, r) => {
            path.push(PathStep::QuotDom);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::QuotRel);
            let pr = build_wild_pat(r, path, wild_paths, bdepth);
            path.pop();
            Pat::Quotient(Box::new(pa), Box::new(pr))
        }
        Pat::QuotMk(a) => {
            path.push(PathStep::QuotMk);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::QuotMk(Box::new(pa))
        }
        Pat::Lam(b) => {
            path.push(PathStep::Lam);
            let pb = build_wild_pat(b, path, wild_paths, bdepth + 1);
            path.pop();
            Pat::Lam(Box::new(pb))
        }
        Pat::App(f, a) => {
            path.push(PathStep::AppF);
            let pf = build_wild_pat(f, path, wild_paths, bdepth);
            path.pop();
            path.push(PathStep::AppA);
            let pa = build_wild_pat(a, path, wild_paths, bdepth);
            path.pop();
            Pat::App(Box::new(pf), Box::new(pa))
        }
    }
}

fn remap_orig_to_octx(pat: &Pat, arity: usize, bdepth: usize, allowed_locals: &[usize]) -> Core {
    remap_orig_in(pat, arity, bdepth, 0, allowed_locals)
}

fn remap_orig_in(
    pat: &Pat,
    arity: usize,
    bdepth: usize,
    inner: usize,
    allowed_locals: &[usize],
) -> Core {
    let octx_len = arity + allowed_locals.len();
    match pat {
        Pat::Var(v) => Core::Bound(inner + (octx_len - 1 - *v)),
        Pat::Local(ix) => {
            if *ix < inner {
                Core::Bound(*ix)
            } else {
                let outer = *ix - inner;
                let depth = bdepth - 1 - outer;
                let pos = allowed_locals
                    .iter()
                    .position(|&d| d == depth)
                    .expect("orig local depth must be in allowed_locals");
                Core::Bound(inner + (octx_len - 1 - (arity + pos)))
            }
        }
        Pat::Wild { orig, .. } => remap_orig_in(orig, arity, bdepth, inner, allowed_locals),
        Pat::Sort(s) => Core::Sort(*s),
        Pat::Prim(p) => Core::Prim(*p),
        Pat::Pi { dom, cod } => Core::Pi {
            name: "_".to_string(),
            dom: Box::new(remap_orig_in(dom, arity, bdepth, inner, allowed_locals)),
            cod: std::sync::Arc::new(remap_orig_in(cod, arity, bdepth, inner + 1, allowed_locals)),
        },
        Pat::Sigma { dom, cod } => Core::Sigma {
            name: "_".to_string(),
            dom: Box::new(remap_orig_in(dom, arity, bdepth, inner, allowed_locals)),
            cod: std::sync::Arc::new(remap_orig_in(cod, arity, bdepth, inner + 1, allowed_locals)),
        },
        Pat::Pair(a, b) => Core::Pair(
            Box::new(remap_orig_in(a, arity, bdepth, inner, allowed_locals)),
            Box::new(remap_orig_in(b, arity, bdepth, inner, allowed_locals)),
        ),
        Pat::Fst(a) => Core::Fst(Box::new(remap_orig_in(
            a,
            arity,
            bdepth,
            inner,
            allowed_locals,
        ))),
        Pat::Snd(a) => Core::Snd(Box::new(remap_orig_in(
            a,
            arity,
            bdepth,
            inner,
            allowed_locals,
        ))),
        Pat::Either(a, b) => Core::Either(
            Box::new(remap_orig_in(a, arity, bdepth, inner, allowed_locals)),
            Box::new(remap_orig_in(b, arity, bdepth, inner, allowed_locals)),
        ),
        Pat::Inl(a) => Core::Inl(Box::new(remap_orig_in(
            a,
            arity,
            bdepth,
            inner,
            allowed_locals,
        ))),
        Pat::Inr(a) => Core::Inr(Box::new(remap_orig_in(
            a,
            arity,
            bdepth,
            inner,
            allowed_locals,
        ))),
        Pat::Quotient(a, r) => Core::Quotient(
            Box::new(remap_orig_in(a, arity, bdepth, inner, allowed_locals)),
            Box::new(remap_orig_in(r, arity, bdepth, inner, allowed_locals)),
        ),
        Pat::QuotMk(a) => Core::QuotMk(Box::new(remap_orig_in(
            a,
            arity,
            bdepth,
            inner,
            allowed_locals,
        ))),
        Pat::Lam(b) => Core::Lam {
            name: "_".to_string(),
            body: std::sync::Arc::new(remap_orig_in(b, arity, bdepth, inner + 1, allowed_locals)),
        },
        Pat::App(f, a) => Core::App(
            Box::new(remap_orig_in(f, arity, bdepth, inner, allowed_locals)),
            Box::new(remap_orig_in(a, arity, bdepth, inner, allowed_locals)),
        ),
    }
}

fn pat_at_path<'a>(pat: &'a Pat, path: &[PathStep]) -> Option<&'a Pat> {
    let mut cur = pat;
    for step in path {
        cur = match (step, cur) {
            (PathStep::PiDom, Pat::Pi { dom, .. }) => dom,
            (PathStep::PiCod, Pat::Pi { cod, .. }) => cod,
            (PathStep::SigmaDom, Pat::Sigma { dom, .. }) => dom,
            (PathStep::SigmaCod, Pat::Sigma { cod, .. }) => cod,
            (PathStep::PairL, Pat::Pair(a, _)) => a,
            (PathStep::PairR, Pat::Pair(_, b)) => b,
            (PathStep::Fst, Pat::Fst(a)) => a,
            (PathStep::Snd, Pat::Snd(a)) => a,
            (PathStep::EitherL, Pat::Either(a, _)) => a,
            (PathStep::EitherR, Pat::Either(_, b)) => b,
            (PathStep::Inl, Pat::Inl(a)) => a,
            (PathStep::Inr, Pat::Inr(a)) => a,
            (PathStep::QuotDom, Pat::Quotient(a, _)) => a,
            (PathStep::QuotRel, Pat::Quotient(_, r)) => r,
            (PathStep::QuotMk, Pat::QuotMk(a)) => a,
            (PathStep::Lam, Pat::Lam(b)) => b,
            (PathStep::AppF, Pat::App(f, _)) => f,
            (PathStep::AppA, Pat::App(_, a)) => a,
            _ => return None,
        };
    }
    Some(cur)
}

fn is_coarsenable_node(pat: &Pat) -> bool {
    matches!(pat, Pat::App(_, _))
}

fn find_coarsenable_ancestor(
    base_pat: &Pat,
    path: &[PathStep],
    primary_of: &[Vec<PathStep>],
    scrutinee_paths: &[Vec<PathStep>],
    wild_paths: &[Vec<PathStep>],
) -> Option<Vec<PathStep>> {
    // Walk ancestors from parent up toward root (never coarsen root itself).
    for len in (1..path.len()).rev() {
        let anc = path[..len].to_vec();
        if wild_paths.contains(&anc) || scrutinee_paths.contains(&anc) {
            continue;
        }
        if primary_of.iter().any(|p| p.starts_with(&anc)) {
            continue;
        }
        if let Some(node) = pat_at_path(base_pat, &anc) {
            if is_coarsenable_node(node) {
                return Some(anc);
            }
        }
    }
    None
}

#[cfg(test)]
mod iota_gate_tests {
    use super::*;

    fn mk_app(head: Pat, args: Vec<Pat>) -> Pat {
        args.into_iter()
            .fold(head, |f, a| Pat::App(Box::new(f), Box::new(a)))
    }

    #[test]
    fn collect_iota_sites_rejects_applied_projection_and_quot_sound_scrutinees() {
        // `either_rect Unit Unit P f g (fst p x)` — applied `Fst` scrutinee rejected.
        let fst_app = mk_app(
            Pat::Prim(Prim::EitherRect),
            vec![
                Pat::Prim(Prim::Unit),
                Pat::Prim(Prim::Unit),
                Pat::Var(0),
                Pat::Var(1),
                Pat::Var(2),
                Pat::App(
                    Box::new(Pat::Fst(Box::new(Pat::Var(3)))),
                    Box::new(Pat::Var(4)),
                ),
            ],
        );
        assert!(matches!(
            collect_iota_sites(&fst_app, &mut Vec::new()),
            Err(RewriteReject::NonJoinableIotaCp {
                ctor: "<applied projection scrutinee>",
                ..
            })
        ));

        // `fst (snd p x)` — applied `Snd` scrutinee rejected.
        let snd_app = Pat::Fst(Box::new(Pat::App(
            Box::new(Pat::Snd(Box::new(Pat::Var(0)))),
            Box::new(Pat::Var(1)),
        )));
        assert!(matches!(
            collect_iota_sites(&snd_app, &mut Vec::new()),
            Err(RewriteReject::NonJoinableIotaCp {
                ctor: "<applied projection scrutinee>",
                ..
            })
        ));

        // `either_rect Unit Unit P f g (quot_sound A R a b h Q x)` — `quot_sound` scrutinee rejected.
        let qs_scrut = mk_app(
            Pat::Prim(Prim::QuotSound),
            vec![
                Pat::Var(3),
                Pat::Var(4),
                Pat::Var(5),
                Pat::Var(6),
                Pat::Var(7),
                Pat::Var(8),
                Pat::Var(9),
            ],
        );
        let qs_elim = mk_app(
            Pat::Prim(Prim::EitherRect),
            vec![
                Pat::Prim(Prim::Unit),
                Pat::Prim(Prim::Unit),
                Pat::Var(0),
                Pat::Var(1),
                Pat::Var(2),
                qs_scrut,
            ],
        );
        assert!(matches!(
            collect_iota_sites(&qs_elim, &mut Vec::new()),
            Err(RewriteReject::NonJoinableIotaCp {
                ctor: "<quot_sound scrutinee>",
                ..
            })
        ));
    }
}
