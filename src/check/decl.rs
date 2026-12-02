//! Top-level declaration checking, telescope desugaring, codomain inference,
//! and shared finalization/rollback.

use std::collections::HashMap;
use crate::core::{
    pretty_value, level_vars_constraint, level_vars_value,
    Core, Env, GlobalDef, Sort, Value, FUEL_LIMIT,
};
use crate::lexer::Span;
use crate::meta::contains_meta;
use crate::parser::{SDecl, SExpr, SItem};
use super::{Checker, Checkpoint, Ctx, Decl, Scheme};
use super::scope::{display_name, fresh_wild};

struct DeclCommit {
    name: String,
    ty_core: Core,
    val_core: Core,
    fail_val: Core,
    pre_ty_v: Option<Value>,
    val_eval_err_prefix: &'static str,
}

impl Checker {
    /// Check a whole program. Continues past failures (poisoning later refs).
    pub fn check_program(&mut self, items: Vec<SItem>) {
        // Duplicate top-level def names are rejected up front (all later dups fail).
        let mut seen: HashMap<String, usize> = HashMap::new();
        let mut dup_count: HashMap<String, usize> = HashMap::new();
        let mut def_idx = 0usize;
        for item in &items {
            if let SItem::Def(d) = item {
                seen.entry(d.name.clone()).or_insert(def_idx);
                *dup_count.entry(d.name.clone()).or_insert(0) += 1;
                def_idx += 1;
            }
        }
        for item in items {
            match item {
                SItem::Rewrite { name, name_span, span } => {
                    self.check_rewrite(name, name_span, span);
                }
                SItem::Def(d) => {
                    if dup_count.get(&d.name).copied().unwrap_or(0) > 1 {
                        // Only the first occurrence is checked; the rest fail.
                        let first = *seen.get(&d.name).expect("seen");
                        let this_index = self.gnames.len();
                        if self.gnames.iter().any(|n| n == &d.name) && first < this_index + 1 {
                            // This is a repeat occurrence: record failure without checking.
                            let dup_name = d.name.clone();
                            self.push_failed(
                                d.name,
                                Core::Sort(Sort::Star),
                                Core::Sort(Sort::Star),
                                format!("duplicate definition '{dup_name}' (first at decl {first})"),
                            );
                            continue;
                        }
                    }
                    // Reserved names that would clash with syntax.
                    if matches!(d.name.as_str(), "Type" | "def" | "rewrite" | "let" | "in" | "fun")
                    {
                        self.push_failed(
                            d.name,
                            Core::Sort(Sort::Star),
                            Core::Sort(Sort::Star),
                            "reserved name (clashes with a keyword)".to_string(),
                        );
                        continue;
                    }
                    self.check_decl(d);
                }
            }
        }
    }

    pub(super) fn push_failed(&mut self, name: String, ty: Core, val: Core, msg: String) {
        self.gnames.push(name.clone());
        self.gtypes.push(None);
        self.gvals.push(None);
        self.gschemes.push(Scheme::default());
        self.failed.push(true);
        self.decls.push(Decl { name, ty, val, ok: false, error: Some(msg) });
    }

    /// Desugar `def f (x:A) (y:B) : R = b` to the plain form: Pi telescope
    /// for the annotation, nested lambdas for the value. Scoping then treats
    /// both identically (same binders, shadowing, `_` handling) — the only
    /// new surface is the telescope itself.
    pub(super) fn desugar_telescope(
        &self,
        params: Vec<(String, SExpr)>,
        ret: SExpr,
        body: SExpr,
    ) -> (SExpr, SExpr) {
        let mut ty = ret;
        let mut lam_params: Vec<(String, Span)> = Vec::new();
        let mut lam_span = body.span();
        for (pname, pty) in params.into_iter().rev() {
            let span = Span::new(pty.span().start, ty.span().end);
            lam_span = Span::new(pty.span().start, lam_span.end);
            lam_params.push((pname.clone(), pty.span()));
            ty = SExpr::Pi {
                param: pname,
                param_span: pty.span(),
                dom: Box::new(pty),
                cod: Box::new(ty),
                span,
            };
        }
        lam_params.reverse();
        let val = SExpr::Lam { params: lam_params, body: Box::new(body), span: lam_span };
        (ty, val)
    }

    pub(super) fn check_decl(&mut self, d: SDecl) {
        // Metavariables and postponed equations are strictly per-definition
        // (no meta may escape a checked def); clear them before checkpointing
        // so `Checkpoint` clones only this def's entries.
        self.metas.clear();
        self.postponed.clear();
        // Universe checkpoint: anything recorded while checking this def is
        // rolled back on failure (a failed comparison must leave no trace).
        let ckpt = self.ucheckpoint();
        if d.params.is_empty() {
            let ty = d.ret.expect("parser guarantees an annotation without a telescope");
            return self.check_decl_plain(d.name, ty, d.body, ckpt);
        }
        match d.ret {
            // Pure sugar: a Pi telescope plus nested lambdas is exactly the
            // plain form (same Core after scoping, same checking).
            Some(ret) => {
                let (ty_s, val_s) = self.desugar_telescope(d.params, ret, d.body);
                self.check_decl_plain(d.name, ty_s, val_s, ckpt)
            }
            // Codomain inference: the telescope elaborates below; the body
            // must be a type (formation-checked) and the recorded type closes
            // the telescope over it.
            None => self.check_decl_infer(d.name, d.params, d.body, ckpt),
        }
    }

    /// Shared commit pipeline for both plain and codomain-inferred declarations:
    /// drain postponed equations, reject unsolved holes / unresolved equations,
    /// cycle-check universe constraints, evaluate & zonk type/value, assert no
    /// metavariable leaks, generalize universe scheme, and record the global.
    /// Rolls back and records a failed decl on any error.
    fn finalize_decl(&mut self, commit: DeclCommit, ckpt: &Checkpoint) {
        let DeclCommit {
            name,
            ty_core,
            val_core,
            fail_val,
            pre_ty_v,
            val_eval_err_prefix,
        } = commit;
        let res: Result<(Value, Value), String> = (|| {
            self.drain_postponed().map_err(|e| format!("{e}"))?;
            self.unsolved_holes().map_err(|e| format!("{e}"))?;
            self.unresolved_postponed().map_err(|e| format!("{e}"))?;
            self.ucheck()
                .map_err(|e| format!("universe inconsistency: {e}"))?;
            let empty: Env = Vec::new();
            let ty_v = match pre_ty_v {
                Some(v) => v,
                None => self
                    .eval(&ty_core, &empty)
                    .map_err(|e| format!("internal error (re-evaluating annotation): {e}"))?,
            };
            let val_v = self
                .eval(&val_core, &empty)
                .map_err(|e| format!("{val_eval_err_prefix}: {e}"))?;
            let ty_v = self
                .zonk_value(&ty_v)
                .map_err(|e| format!("internal error (zonk type): {e}"))?;
            let val_v = self
                .zonk_value(&val_v)
                .map_err(|e| format!("internal error (zonk value): {e}"))?;
            if contains_meta(&ty_v) || contains_meta(&val_v) {
                return Err(
                    "internal error (unsolved metavariable leaked into recorded globals — please report)"
                        .to_string(),
                );
            }
            Ok((ty_v, val_v))
        })();

        match res {
            Ok((ty_v, val_v)) => {
                let mut vars: Vec<u32> = Vec::new();
                level_vars_value(&ty_v, &mut vars);
                level_vars_value(&val_v, &mut vars);
                // Every variable the retained constraints mention must be
                // quantified too: otherwise instantiation re-records the raw
                // id and one use's bounds leak into the next (spurious
                // universe inconsistencies across definitions).
                let retained = self.ucons[ckpt.ucons..].to_vec();
                for c in &retained {
                    level_vars_constraint(c, &mut vars);
                }
                let scheme = Scheme { vars, constraints: retained };
                self.gnames.push(name.clone());
                self.gtypes.push(Some(ty_v.clone()));
                self.gvals.push(Some(GlobalDef {
                    value: val_v,
                    ty: ty_v,
                    levels: scheme.vars.clone(),
                }));
                self.gschemes.push(scheme);
                self.failed.push(false);
                self.decls.push(Decl { name, ty: ty_core, val: val_core, ok: true, error: None });
            }
            Err(msg) => {
                self.urollback(ckpt);
                self.push_failed(name, ty_core, fail_val, msg);
            }
        }
    }

    pub(super) fn check_decl_plain(&mut self, name: String, ty: SExpr, val: SExpr, ckpt: Checkpoint) {
        let gmap = self.globals_map();
        let mut locals = Vec::new();
        // Scope the annotation.
        let ty_core = match self.scope_in(&mut locals, &gmap, &ty) {
            Ok(c) => c,
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, Core::Sort(Sort::Star), Core::Sort(Sort::Star), format!("in type: {e}"));
                return;
            }
        };
        // Scope the value (lets are non-recursive; `Option<ann>` preserved).
        let val_core = match self.scope_in(&mut locals, &gmap, &val) {
            Ok(c) => c,
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, ty_core, Core::Sort(Sort::Star), format!("in value: {e}"));
                return;
            }
        };

        // The annotation must be a type-in-a-sort, or a sort itself. A bare `_`
        // annotation instead infers the value's type (like an unannotated `let`).
        let ctx = Ctx::default();
        let ty_val = match &ty_core {
            Core::Hole { .. } => match self.infer(&val_core, &ctx) {
                Ok(v) => v,
                Err(e) => {
                    self.urollback(&ckpt);
                    self.push_failed(name, ty_core, val_core, format!("in annotation inference: {e}"));
                    return;
                }
            },
            _ => match self.check_ty(&ty_core, &ctx) {
                Ok(v) => v,
                Err(e) => {
                    self.urollback(&ckpt);
                    self.push_failed(name, ty_core, val_core, format!("in annotation evaluation: {e}"));
                    return;
                }
            },
        };
        if let Err(e) = self.is_type_value(&ty_val, &ctx) {
            self.urollback(&ckpt);
            self.push_failed(name, ty_core, val_core, format!("bad type annotation (not a type): {e}"));
            return;
        }
        // The value must check against the annotation.
        if let Err(e) = self.check(&val_core, &ty_val, &ctx) {
            self.urollback(&ckpt);
            self.push_failed(name, ty_core, val_core, format!("{e}"));
            return;
        }
        // A `_` annotation was already inferred above (re-evaluating the hole
        // core would mint an entry-less metavariable).
        let pre_ty_v = if matches!(ty_core, Core::Hole { .. }) {
            Some(ty_val)
        } else {
            None
        };
        let fail_val = val_core.clone();
        self.finalize_decl(
            DeclCommit {
                name,
                ty_core,
                val_core,
                fail_val,
                pre_ty_v,
                val_eval_err_prefix: "internal error (re-evaluating value)",
            },
            &ckpt,
        );
    }

    /// Codomain inference (`def f (x:A) ... := b`, no return type): elaborate
    /// the telescope like Pi domains (each checked as a type), scope the
    /// body under it, then INFER the body's type and close the telescope over
    /// that. The recorded type *is* that Pi (evaluated) — usable by delta
    /// everywhere, exactly as if written out. A body that is a term rather
    /// than a type fails here (its inferred type is not a sort), which is
    /// what keeps type-as-term confusion (e.g. `Nat : Nat`) out. Recording
    /// the body's type (never the body) is load-bearing: inference must
    /// produce types, so saturated uses can never claim `T : T`.
    pub(super) fn check_decl_infer(
        &mut self,
        name: String,
        params: Vec<(String, SExpr)>,
        body: SExpr,
        ckpt: Checkpoint,
    ) {
        let gmap = self.globals_map();
        let mut locals = Vec::new();
        let fail = |this: &mut Self, msg: String| {
            this.urollback(&ckpt);
            this.push_failed(
                name.clone(),
                Core::Sort(Sort::Star),
                Core::Sort(Sort::Star),
                msg,
            );
        };
        let mut ctx = Ctx::default();
        let mut dom_cores: Vec<Core> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        for (pname, pty) in &params {
            let dom_c = match self.scope_in(&mut locals, &gmap, pty) {
                Ok(c) => c,
                Err(e) => {
                    fail(self, format!("in telescope binder '{pname}': {e}"));
                    return;
                }
            };
            let dom_v = match self.check_ty(&dom_c, &ctx) {
                Ok(v) => v,
                Err(e) => {
                    fail(self, format!("in telescope binder '{pname}' evaluation: {e}"));
                    return;
                }
            };
            if let Err(e) = self.is_type_value(&dom_v, &ctx) {
                fail(self, format!("telescope binder '{pname}' is not a type: {e}"));
                return;
            }
            // Same binder treatment as lambdas (shadowing allowed, `_` fresh).
            let internal = if pname == "_" {
                fresh_wild(&mut self.wild_counter)
            } else {
                pname.clone()
            };
            locals.push(internal.clone());
            ctx.push(dom_v, Value::Var(ctx.len()));
            dom_cores.push(dom_c);
            names.push(internal);
        }
        let body_c = match self.scope_in(&mut locals, &gmap, &body) {
            Ok(c) => c,
            Err(e) => {
                fail(self, format!("in codomain body: {e}"));
                return;
            }
        };
        // The body's TYPE is the codomain — never the body itself. Recording
        // the body would file a value as a type, so every saturated use would
        // claim `T : T` for whatever the body denotes (the `bigalias Void :
        // Void` confusion: inference must produce types, and only types).
        // Inferring here also checks the body like any term (lets,
        // ascriptions, arguments — nothing rides along unchecked).
        let body_ty = match self.infer(&body_c, &ctx) {
            Ok(v) => v,
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, Core::Sort(Sort::Star), body_c, format!("in inferred codomain body: {e}"));
                return;
            }
        };
        let mut fuel_body = FUEL_LIMIT;
        match self.whnf(&body_ty, &mut fuel_body) {
            Ok(Value::Sort(_)) => {}
            Ok(other) => {
                self.urollback(&ckpt);
                self.push_failed(
                    name,
                    Core::Sort(Sort::Star),
                    body_c,
                    format!(
                        "inferred codomain is not a type: body has type {}",
                        pretty_value(&other, ctx.len(), &self.gvals, &self.gnames),
                    ),
                );
                return;
            }
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, Core::Sort(Sort::Star), body_c, format!("inferred codomain whnf failed: {e}"));
                return;
            }
        }
        // Quote the inferred type back under the telescope (same de Bruijn
        // convention as the scoped body: level `l` is `Bound(N - 1 - l)`).
        let mut fuel_q = FUEL_LIMIT;
        let body_ty_c = match self.quote(ctx.len(), &body_ty, &mut fuel_q) {
            Ok(c) => c,
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, Core::Sort(Sort::Star), body_c, format!("inferred codomain quote failed: {e}"));
                return;
            }
        };
        // Close the telescope over the body's TYPE two ways: the Pi chain
        // core (the recorded *type*, evaluated like an annotation — domains
        // are closed under their prefixes; codomains stay closures until
        // applied), and the Lam chain core over the body itself (the recorded
        // *value*). The value must be lambda-headed, not the type itself:
        // uses apply the global (`is_center T v i`), and only a Lam
        // beta-reduces through `do_apply` — a Pi-headed value would get stuck
        // as `App(Pi, …)`, making every applied use ill-typed. (Ordinary defs
        // get this for free, since their bodies elaborate as terms.)
        let mut ty_core = body_ty_c;
        let mut lam_core = body_c.clone();
        for (dom_c, internal) in dom_cores.into_iter().rev().zip(names.into_iter().rev()) {
            ty_core = Core::Pi { name: display_name(&internal), dom: Box::new(dom_c), cod: Box::new(ty_core) };
            lam_core = Core::Lam { name: display_name(&internal), body: Box::new(lam_core) };
        }
        let empty: Env = Vec::new();
        let ty_v = match self.eval(&ty_core, &empty) {
            Ok(v) => v,
            Err(e) => {
                self.urollback(&ckpt);
                self.push_failed(name, ty_core, body_c, format!("in codomain evaluation: {e}"));
                return;
            }
        };
        // Formation gate: the closed-over body must be a type (in a sort).
        // This rejects term-bodies and pins universe levels, like checking
        // an annotation — the difference from `def` is only that no value
        // is checked (there is no term; the type is the whole content).
        if let Err(e) = self.is_type_value(&ty_v, &Ctx::default()) {
            self.urollback(&ckpt);
            self.push_failed(name, ty_core, body_c, format!("inferred codomain is not a type: {e}"));
            return;
        }
        // Shared commit pipeline with the plain flow.
        self.finalize_decl(
            DeclCommit {
                name,
                ty_core,
                val_core: lam_core,
                fail_val: body_c,
                pre_ty_v: Some(ty_v),
                val_eval_err_prefix: "in codomain value evaluation",
            },
            &ckpt,
        );
    }
}