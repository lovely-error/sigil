//! Proof-gated rewrite rule admission pipeline (`rewrite <name>;`).
//!
//! Gates (in order):
//! 0. Proof & universe-scheme gate (closed checked def, empty retained constraints).
//! 1. Structural Leibniz equality extraction `∀x̄. (P : T -> *) -> P l -> P r`,
//!    redundancy check (`l ≡ r`), and full βδιR-normalization via quoting.
//! 2. Direction validation & LPO orientation (`l ~> r`, then `r ~> l`):
//!    non-variable neutral head, pattern hygiene, strict linearity + binder
//!    exhaustiveness, level-var binding, higher-order arity guard, LPO decrease.
//! 3. Confluence: ι-critical-pair joinability for every eliminator scrutinee
//!    variable in LHS, plus rule-vs-rule critical-pair joinability (including
//!    proper self-overlaps).
//! 4. Commit into `GlobalVals.rules` (keeping the theorem valid on any rejection).

use std::collections::HashMap;

use super::{Checker, RewriteEntry};
use crate::core::{
    apply_pat_subst, core_to_pat, eval, level_vars_constraint, level_vars_core, no_metas, quote_m,
    unify_pats, validate_direction, Closure, ConvCtx, Core, Env, EvalCtx, GlobalVals, Pat,
    PatUnify, Prim, RewriteReject, RewriteRule, Sort, Value, EVAL_DEPTH_LIMIT, FUEL_LIMIT,
};
use crate::lexer::Span;
use crate::meta::free_levels_value;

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

        // Full βδιR-normalization via quoting (unfolds all transparent globals).
        let mut fuel_q = FUEL_LIMIT;
        let lhs_norm = quote_m(
            arity,
            &extracted.lhs,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
        )
        .map_err(RewriteReject::EvalError)?;
        let rhs_norm = quote_m(
            arity,
            &extracted.rhs,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
        )
        .map_err(RewriteReject::EvalError)?;
        let eq_ty_norm = quote_m(
            arity,
            &extracted.eq_ty,
            &self.gvals,
            &no_metas,
            &mut fuel_q,
            0,
        )
        .map_err(RewriteReject::EvalError)?;
        let mut var_types_norm = Vec::with_capacity(arity);
        for (k, vt) in extracted.var_types.iter().enumerate() {
            let vt_c = quote_m(k, vt, &self.gvals, &no_metas, &mut fuel_q, 0)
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

        // Gate 2: Orientation & termination (`l ~> r`, then `r ~> l`).
        let (head, spine_arity, lhs_pat, rhs_core) =
            match validate_direction(&lhs_norm, &rhs_norm, arity, &ty_lvs) {
                Ok((head, spine_arity, lhs_pat, _rhs_pat)) => {
                    (head, spine_arity, lhs_pat, rhs_norm.clone())
                }
                Err(fwd) => match validate_direction(&rhs_norm, &lhs_norm, arity, &ty_lvs) {
                    Ok((head, spine_arity, lhs_pat, _rhs_pat)) => {
                        (head, spine_arity, lhs_pat, lhs_norm.clone())
                    }
                    Err(rev) => return Err(RewriteReject::Unorientable { fwd, rev }),
                },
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
                    var_types.push(*dom);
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
    for v in [t_dom.as_ref(), lhs.as_ref(), rhs.as_ref()] {
        let mut ls = Vec::new();
        free_levels_value(v, &mut ls);
        if ls.iter().any(|&l| l >= level) {
            return Ok(None);
        }
    }

    Ok(Some((*t_dom, *lhs, *rhs)))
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

/// Collect every eliminator subterm in `pat` whose scrutinee is a `Pat::Var(v)`.
fn collect_iota_sites(pat: &Pat, out: &mut Vec<IotaSite>) {
    let mut push = |var: usize, kind: IotaKind| {
        let site = IotaSite { var, kind };
        if !out.contains(&site) {
            out.push(site);
        }
    };
    match pat {
        Pat::Fst(p) | Pat::Snd(p) => {
            if let Pat::Var(v) = p.as_ref() {
                push(*v, IotaKind::Pair);
            }
            collect_iota_sites(p, out);
        }
        Pat::App(_, _) => {
            let (base, args) = pat.flatten_app();
            if let Pat::Prim(pr) = base {
                match pr {
                    Prim::EitherRect if args.len() >= 6 => {
                        if let Pat::Var(v) = args[5] {
                            push(*v, IotaKind::Either);
                        }
                    }
                    Prim::SigRect if args.len() >= 5 => {
                        if let Pat::Var(v) = args[4] {
                            push(*v, IotaKind::Pair);
                        }
                    }
                    Prim::UnitRect if args.len() >= 3 => {
                        if let Pat::Var(v) = args[2] {
                            push(*v, IotaKind::Unit);
                        }
                    }
                    Prim::QuotLift | Prim::QuotInd if args.len() >= 6 => {
                        if let Pat::Var(v) = args[5] {
                            push(*v, IotaKind::Quot);
                        }
                    }
                    Prim::WRect if args.len() >= 5 => {
                        if let Pat::Var(v) = args[4] {
                            push(*v, IotaKind::W);
                        }
                    }
                    _ => {}
                }
            }
            collect_iota_sites(base, out);
            for a in args {
                collect_iota_sites(a, out);
            }
        }
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            collect_iota_sites(dom, out);
            collect_iota_sites(cod, out);
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) => {
            collect_iota_sites(a, out);
            collect_iota_sites(b, out);
        }
        Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            collect_iota_sites(a, out);
        }
        Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
    }
}

fn check_iota_critical_pairs(
    rule: &RewriteRule,
    pre_globals: &GlobalVals,
    spec_globals: &GlobalVals,
) -> Result<(), RewriteReject> {
    let mut sites = Vec::new();
    collect_iota_sites(&rule.lhs, &mut sites);
    if sites.is_empty() {
        return Ok(());
    }

    let lhs_core = rule.lhs.to_core(rule.arity, 0);

    for site in sites {
        let v = site.var;
        // Evaluate prefix telescope `0..v` and the scrutinee's type `ty_v`.
        let mut prefix_env: Env = (0..v).map(Value::Var).collect();
        let mut prefix_types: Vec<Option<Value>> = Vec::with_capacity(v);
        for k in 0..v {
            let tk = eval(&rule.var_types[k], &prefix_env[..k].to_vec(), pre_globals)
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
                    ("inl", vec![*a_ty], Value::Inl(Box::new(Value::Var(v)))),
                    ("inr", vec![*b_ty], Value::Inr(Box::new(Value::Var(v)))),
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
                    vec![*a_ty, b_ty],
                    Value::Pair(Box::new(Value::Var(v)), Box::new(Value::Var(v + 1))),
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
                    vec![*a_ty],
                    Value::QuotMk(Box::new(Value::Var(v))),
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
                let Value::App(wh, a_ty) = *wf else {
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
                    dom: Box::new(ba_ty),
                    cod: Closure::new(vec![ty_v.clone()], Core::Bound(1)),
                };
                let sup_val = Value::App(
                    Box::new(Value::App(
                        Box::new(Value::App(
                            Box::new(Value::App(Box::new(Value::Prim(Prim::Sup)), a_ty)),
                            b_ty,
                        )),
                        Box::new(Value::Var(v)),
                    )),
                    Box::new(Value::Var(v + 1)),
                );
                vec![("sup", vec![*a_ty_from_sup(&sup_val), f_ty], sup_val)]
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
                let tk = eval(&rule.var_types[k], &env[..k].to_vec(), pre_globals)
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

    Ok(())
}

/// Extract `A` from `sup A B a f` (`App(App(App(App(Prim(Sup), A), B), a), f)`).
fn a_ty_from_sup(sup_val: &Value) -> Box<Value> {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
    if matches!(pat, Pat::Var(_)) {
        return;
    }
    out.push((path.clone(), pat));
    match pat {
        Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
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
        match unify_pats(&inner.lhs, sub, total_vars) {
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

                // Evaluate every variable `0..total_vars` into a `Value` over `Var(0..cp_level)`.
                let free_env: Env = (0..cp_level).map(Value::Var).collect();
                let mut var_vals: Vec<Value> = Vec::with_capacity(total_vars);
                for v in 0..total_vars {
                    if let Some(&lvl) = lvl_of.get(&v) {
                        var_vals.push(Value::Var(lvl));
                    } else {
                        let resolved = apply_pat_subst(&Pat::Var(v), &mgu);
                        let remapped = remap_pat_vars(&resolved, &lvl_of);
                        let core = remapped.to_core(cp_level, 0);
                        let val = eval(&core, &free_env, spec_globals)
                            .map_err(RewriteReject::EvalError)?;
                        var_vals.push(val);
                    }
                }

                // Build `cp_var_types` for each free variable from its originating telescope.
                let mut cp_var_types: Vec<Option<Value>> = Vec::with_capacity(cp_level);
                for &v in &free_vars {
                    let ty_v = if v < a1 {
                        eval(&inner.var_types[v], &var_vals[..v].to_vec(), spec_globals)
                            .map_err(RewriteReject::EvalError)?
                    } else {
                        let k = v - a1;
                        eval(
                            &outer.var_types[k],
                            &var_vals[a1..(a1 + k)].to_vec(),
                            spec_globals,
                        )
                        .map_err(RewriteReject::EvalError)?
                    };
                    cp_var_types.push(Some(ty_v));
                }

                let outer_env: Env = var_vals[a1..total_vars].to_vec();
                let eq_ty_inst = eval(&outer.eq_ty, &outer_env, spec_globals)
                    .map_err(RewriteReject::EvalError)?;

                // Branch 1: outer rule fires at root.
                let branch1 =
                    eval(&outer.rhs, &outer_env, spec_globals).map_err(RewriteReject::EvalError)?;

                // Branch 2: inner rule fires at `path` inside `outer.lhs`.
                let replaced = replace_pat_at(&outer_lhs_shifted, &path, &inner_rhs_pat);
                let instantiated = apply_pat_subst(&replaced, &mgu);
                let remapped = remap_pat_vars(&instantiated, &lvl_of);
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
