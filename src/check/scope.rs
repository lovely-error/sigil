//! Scope resolution: surface SExpr -> de Bruijn Core.

use super::{CheckError, Checker};
use crate::core::Core;
use crate::levels::{Level, LevelSupply, Sort};
use crate::lexer::Span;
use crate::parser::SExpr;
use std::collections::HashMap;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// Scoping
// ---------------------------------------------------------------------------

pub(super) struct Scope<'a> {
    pub(super) locals: &'a mut Vec<String>,
    /// Global name -> (def index, scheme arity). Arity drives instance
    /// minting: each reference gets that many fresh level variables.
    pub(super) globals: &'a HashMap<String, (usize, usize)>,
    pub(super) failed: &'a [bool],
    pub(super) wild_counter: &'a mut u32,
    pub(super) holes: &'a mut u32,
    pub(super) levels: &'a mut LevelSupply,
    pub(super) type_deps: &'a mut Vec<usize>,
    pub(super) ref_names: &'a mut Vec<String>,
}

impl<'a> Scope<'a> {
    fn resolve(&mut self, name: &str) -> Option<Core> {
        // Locals shadow globals (innermost first).
        for (i, n) in self.locals.iter().rev().enumerate() {
            if n == name {
                return Some(Core::Bound(i));
            }
        }
        self.ref_names.push(name.to_string());
        if let Some((ix, arity)) = self.globals.get(name) {
            self.type_deps.push(*ix);
            // Fresh universe instance per reference (typical ambiguity:
            // each use varies independently; the checker records the
            // scheme's retained constraints, substituted).
            let inst: Vec<Level> = (0..*arity).map(|_| self.levels.fresh_level()).collect();
            return Some(Core::Global(*ix, inst));
        }
        None
    }
}

impl Checker {
    pub(super) fn scope_in(
        &mut self,
        locals: &mut Vec<String>,
        gmap: &HashMap<String, (usize, usize)>,
        e: &SExpr,
    ) -> Result<Core, CheckError> {
        let mut scope = Scope {
            locals,
            globals: gmap,
            failed: &self.failed,
            wild_counter: &mut self.wild_counter,
            holes: &mut self.hole_supply,
            levels: &mut self.levels,
            type_deps: &mut self.last_type_deps,
            ref_names: &mut self.last_ref_names,
        };
        scope_expr(&mut scope, e)
    }
}

pub(super) fn fresh_wild(counter: &mut u32) -> String {
    let n = *counter;
    *counter += 1;
    // `$` can never be written by the lexer (idents are alnum/_/'), so this
    // can never be referenced by later user code. Displayed as `_`.
    format!("$wild{n}")
}

pub(super) fn display_name(internal: &str) -> String {
    if internal.starts_with("$wild") {
        "_".to_string()
    } else {
        internal.to_string()
    }
}

pub(super) fn scope_expr(s: &mut Scope<'_>, e: &SExpr) -> Result<Core, CheckError> {
    match e {
        SExpr::Var { name, span } => {
            match s.resolve(name) {
                Some(c) => {
                    if let Core::Global(g, _) = c {
                        if s.failed.get(g).copied().unwrap_or(false) {
                            return Err(CheckError::spanned(
                                format!("reference to failed definition '{name}'"),
                                *span,
                            ));
                        }
                    }
                    Ok(c)
                }
                None => {
                    // Forward reference or typo: distinguish for a better msg.
                    if s.globals.contains_key(name) {
                        Err(CheckError::spanned(
                            format!("forward reference to '{name}' (defs are checked in order; no forward or recursive references in the MVP)"),
                            *span,
                        ))
                    } else {
                        Err(CheckError::spanned(
                            format!("unbound variable '{name}'"),
                            *span,
                        ))
                    }
                }
            }
        }
        SExpr::Wild { span } => {
            // A term hole: fresh id from the hole supply (unique across the
            // whole program — never reset, so a recorded id always means the
            // same hole). Elaboration resolves the id to at most one
            // metavariable per definition (see `ensure_meta`); binders named
            // `_` are unaffected (those use `wild_counter`).
            let id = *s.holes;
            *s.holes += 1;
            Ok(Core::Hole {
                id,
                span: *span,
                spine: None,
            })
        }
        SExpr::Sort { sort, .. } => Ok(Core::Sort(*sort)),
        SExpr::TypeWild { .. } => Ok(Core::Sort(Sort::Type(s.levels.fresh_level()))),
        SExpr::Prim { prim, .. } => Ok(Core::Prim(*prim)),
        SExpr::Pi {
            param,
            param_span: _,
            dom,
            cod,
            ..
        } => {
            let dom_c = scope_expr(s, dom)?;
            let internal = if param == "_" {
                fresh_wild(s.wild_counter)
            } else {
                param.clone()
            };
            s.locals.push(internal.clone());
            let cod_c = scope_expr(s, cod);
            s.locals.pop();
            Ok(Core::Pi {
                name: display_name(&internal),
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        SExpr::Arrow { dom, cod, .. } => {
            let dom_c = scope_expr(s, dom)?;
            // Non-dependent arrow: binder inaccessible.
            let internal = fresh_wild(s.wild_counter);
            s.locals.push(internal);
            let cod_c = scope_expr(s, cod);
            s.locals.pop();
            Ok(Core::Pi {
                name: "_".to_string(),
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        SExpr::Sigma {
            param,
            param_span: _,
            dom,
            cod,
            ..
        } => {
            let dom_c = scope_expr(s, dom)?;
            let internal = if param == "_" {
                fresh_wild(s.wild_counter)
            } else {
                param.clone()
            };
            s.locals.push(internal.clone());
            let cod_c = scope_expr(s, cod);
            s.locals.pop();
            Ok(Core::Sigma {
                name: display_name(&internal),
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        SExpr::And { dom, cod, .. } => {
            let dom_c = scope_expr(s, dom)?;
            // Non-dependent pair type: binder inaccessible.
            let internal = fresh_wild(s.wild_counter);
            s.locals.push(internal);
            let cod_c = scope_expr(s, cod);
            s.locals.pop();
            Ok(Core::Sigma {
                name: "_".to_string(),
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        SExpr::Tuple { first, second, .. } => {
            // Always `Core::Pair` (pair values only — never a type spelling;
            // use `and` for product types).
            Ok(Core::Pair(
                Box::new(scope_expr(s, first)?),
                Box::new(scope_expr(s, second)?),
            ))
        }
        SExpr::Fst { arg, .. } => Ok(Core::Fst(Box::new(scope_expr(s, arg)?))),
        SExpr::Snd { arg, .. } => Ok(Core::Snd(Box::new(scope_expr(s, arg)?))),
        SExpr::Or { dom, cod, .. } => Ok(Core::Either(
            Box::new(scope_expr(s, dom)?),
            Box::new(scope_expr(s, cod)?),
        )),
        SExpr::Inl { arg, .. } => Ok(Core::Inl(Box::new(scope_expr(s, arg)?))),
        SExpr::Inr { arg, .. } => Ok(Core::Inr(Box::new(scope_expr(s, arg)?))),
        SExpr::Quotient { dom, rel, .. } => Ok(Core::Quotient(
            Box::new(scope_expr(s, dom)?),
            Box::new(scope_expr(s, rel)?),
        )),
        SExpr::QuotMk { arg, .. } => Ok(Core::QuotMk(Box::new(scope_expr(s, arg)?))),
        SExpr::Lam {
            params,
            body,
            span: _,
        } => {
            let mut cur_body = scope_lam_params(s, params, body)?;
            // `params` were pushed inside; `scope_lam_params` pops them.
            let _ = &mut cur_body;
            Ok(cur_body)
        }
        SExpr::App { fun, arg, .. } => {
            let f = scope_expr(s, fun)?;
            let a = scope_expr(s, arg)?;
            Ok(Core::app(f, a))
        }
        SExpr::Let {
            name,
            name_span: _,
            ann,
            val,
            body,
            ..
        } => {
            let ann_c = match ann {
                Some(a) => Some(Box::new(scope_expr(s, a)?)),
                None => None,
            };
            // `val` (and `ann`) cannot see the new binder (non-recursive).
            let val_c = scope_expr(s, val)?;
            let internal = if name == "_" {
                fresh_wild(s.wild_counter)
            } else {
                name.clone()
            };
            s.locals.push(internal.clone());
            let body_c = scope_expr(s, body);
            s.locals.pop();
            Ok(Core::Let {
                name: display_name(&internal),
                ann: ann_c,
                val: Box::new(val_c),
                body: Box::new(body_c?),
            })
        }
        SExpr::Ann { term, ty, .. } => {
            let e = scope_expr(s, term)?;
            let t = scope_expr(s, ty)?;
            Ok(Core::Ann(Box::new(e), Box::new(t)))
        }
    }
}

/// Helper: scope a lambda's parameter list (each `_` fresh), then body.
fn scope_lam_params(
    s: &mut Scope<'_>,
    params: &[(String, Span)],
    body: &SExpr,
) -> Result<Core, CheckError> {
    let mut internals: Vec<String> = Vec::new();
    for (p, _) in params {
        let internal = if p == "_" {
            fresh_wild(s.wild_counter)
        } else {
            p.clone()
        };
        // Duplicate binder in one telescope shadows (allowed); no error.
        s.locals.push(internal.clone());
        internals.push(internal);
    }
    let body_c = scope_expr(s, body);
    for _ in params {
        s.locals.pop();
    }
    let mut cur = body_c?;
    for internal in internals.into_iter().rev() {
        cur = Core::Lam {
            name: display_name(&internal),
            body: Arc::new(cur),
        };
    }
    Ok(cur)
}
