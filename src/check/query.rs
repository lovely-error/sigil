//! Ephemeral scratchpad evaluation (`:type`, `:norm`, `:whnf`, `:conv`)
//! against the current prefix or a specific hole's local context, rolling back
//! all universe/meta state cleanly after every query.

use super::{Checker, Ctx};
use crate::core::{
    pretty_core_in_ctx, pretty_value_in_ctx, quote_typed_m, Core, Value, FUEL_LIMIT,
};
use crate::meta::free_levels_value;
use crate::parser::{parse_expr, SItem};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScratchpadQuery {
    TypeOf(String),
    Norm(String),
    Whnf(String),
    Conv { lhs: String, rhs: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScratchpadOutput {
    pub kind: &'static str,
    pub ty: Option<String>,
    pub value: Option<String>,
    pub convertible: Option<bool>,
    pub detail: Option<String>,
}

impl Checker {
    /// Run an ephemeral scratchpad query in the top-level scope after all
    /// currently checked items, leaving `Checker` state untouched.
    pub fn eval_scratchpad(&mut self, query: &ScratchpadQuery) -> Result<ScratchpadOutput, String> {
        let uckpt = self.ucheckpoint();
        let res = self.eval_scratchpad_in_ctx(query, &Ctx::default(), None);
        self.urollback(&uckpt);
        res
    }

    /// Run an ephemeral scratchpad query inside the local context of the
    /// `hole_index`-th unsolved hole of `item`, leaving `Checker` state untouched.
    pub fn eval_scratchpad_in_item_hole(
        &mut self,
        item: SItem,
        item_src: &str,
        hole_index: usize,
        query: &ScratchpadQuery,
    ) -> Result<ScratchpadOutput, String> {
        let item_ckpt = self.item_checkpoint();
        let old_source = std::mem::replace(&mut self.source, item_src.to_string());
        let _ = self.check_item_inner(item);
        let snap = self.last_hole_snapshots.get(hole_index).cloned();
        self.truncate_to(item_ckpt);
        self.source = old_source;

        let Some(snap) = snap else {
            return Err(format!("hole #{hole_index} not found in item"));
        };
        let uckpt = self.ucheckpoint();
        let res = self.eval_scratchpad_in_ctx(query, &snap.origin_ctx, snap.ty.as_ref());
        self.urollback(&uckpt);
        res
    }

    fn pretty_in_ctx(&self, v: &Value, ctx: &Ctx) -> String {
        let zv = self.zonk_value(v).unwrap_or_else(|_| v.clone());
        let mut ls = Vec::new();
        free_levels_value(&zv, &mut ls);
        let lv = ctx
            .len()
            .max(ls.into_iter().max().map(|l| l + 1).unwrap_or(0));
        pretty_value_in_ctx(&zv, lv, &ctx.names, &self.gvals, &self.gnames)
    }

    fn elaborate_query_term(
        &mut self,
        expr_src: &str,
        ctx: &Ctx,
        expected_ty: Option<&Value>,
    ) -> Result<(Core, Value, Option<String>), String> {
        let sexpr = parse_expr(expr_src).map_err(|e| format!("parse error: {e}"))?;
        let gmap = self.globals_map();
        let mut locals = ctx.names.clone();
        let core = self
            .scope_in(&mut locals, &gmap, &sexpr)
            .map_err(|e| format!("{e}"))?;

        match self.infer(&core, ctx) {
            Ok(inferred_ty) => {
                self.drain_postponed().map_err(|e| format!("{e}"))?;
                self.unsolved_holes().map_err(|e| format!("{e}"))?;
                self.unresolved_postponed().map_err(|e| format!("{e}"))?;
                self.ucheck()
                    .map_err(|e| format!("universe inconsistency: {e}"))?;

                let detail = if let Some(exp) = expected_ty {
                    let probe_ckpt = self.ucheckpoint();
                    let fits = self
                        .expect_conv(&inferred_ty, exp, ctx, &core)
                        .and_then(|()| {
                            self.drain_postponed()?;
                            self.unsolved_holes()?;
                            self.unresolved_postponed()?;
                            self.ucheck().map_err(|e| {
                                super::CheckError::new(format!("universe inconsistency: {e}"))
                            })
                        });
                    let msg = match fits {
                        Ok(()) => Some("fits hole expected type".to_string()),
                        Err(e) => Some(format!("does not fit hole: {e}")),
                    };
                    self.urollback(&probe_ckpt);
                    msg
                } else {
                    None
                };
                Ok((core, inferred_ty, detail))
            }
            Err(infer_err) => {
                if let Some(exp) = expected_ty {
                    let ckpt = self.ucheckpoint();
                    if self.check(&core, exp, ctx).is_ok()
                        && self.drain_postponed().is_ok()
                        && self.unsolved_holes().is_ok()
                        && self.unresolved_postponed().is_ok()
                        && self.ucheck().is_ok()
                    {
                        return Ok((
                            core,
                            exp.clone(),
                            Some("checks against hole expected type".to_string()),
                        ));
                    }
                    self.urollback(&ckpt);
                }
                Err(format!("{infer_err}"))
            }
        }
    }

    fn eval_scratchpad_in_ctx(
        &mut self,
        query: &ScratchpadQuery,
        ctx: &Ctx,
        expected_ty: Option<&Value>,
    ) -> Result<ScratchpadOutput, String> {
        match query {
            ScratchpadQuery::TypeOf(src) => {
                let (_core, ty_v, detail) = self.elaborate_query_term(src, ctx, expected_ty)?;
                Ok(ScratchpadOutput {
                    kind: "type",
                    ty: Some(self.pretty_in_ctx(&ty_v, ctx)),
                    value: None,
                    convertible: None,
                    detail,
                })
            }
            ScratchpadQuery::Norm(src) => {
                let (core, ty_v, detail) = self.elaborate_query_term(src, ctx, expected_ty)?;
                let val = self.eval(&core, &ctx.values).map_err(|e| format!("{e}"))?;
                let zval = self.zonk_value(&val).map_err(|e| format!("{e}"))?;
                let mut fuel = FUEL_LIMIT;
                let vt = ctx.conv_types(ctx.len());
                let norm_c = quote_typed_m(
                    ctx.len(),
                    &zval,
                    &vt,
                    &self.gvals,
                    &crate::core::no_metas,
                    &mut fuel,
                    0,
                    false,
                )
                .map_err(|e| format!("{e}"))?;
                let val_s = pretty_core_in_ctx(&norm_c, &ctx.names, &self.gnames);
                Ok(ScratchpadOutput {
                    kind: "norm",
                    ty: Some(self.pretty_in_ctx(&ty_v, ctx)),
                    value: Some(val_s),
                    convertible: None,
                    detail,
                })
            }
            ScratchpadQuery::Whnf(src) => {
                let (core, ty_v, detail) = self.elaborate_query_term(src, ctx, expected_ty)?;
                let val = self.eval(&core, &ctx.values).map_err(|e| format!("{e}"))?;
                let zval = self.zonk_value(&val).map_err(|e| format!("{e}"))?;
                let mut fuel = FUEL_LIMIT;
                let wval = self.norm_head(&zval, ctx, &mut fuel).map_err(|e| format!("{e}"))?;
                Ok(ScratchpadOutput {
                    kind: "whnf",
                    ty: Some(self.pretty_in_ctx(&ty_v, ctx)),
                    value: Some(self.pretty_in_ctx(&wval, ctx)),
                    convertible: None,
                    detail,
                })
            }
            ScratchpadQuery::Conv { lhs, rhs } => {
                let (lhs_c, ty_l, _) = self.elaborate_query_term(lhs, ctx, expected_ty)?;
                let (rhs_c, ty_r, _) = self.elaborate_query_term(rhs, ctx, expected_ty)?;

                let mut fuel = FUEL_LIMIT;
                let mut var_types = ctx.conv_types(ctx.len());
                let ty_l_w = self.whnf(&ty_l, &mut fuel).map_err(|e| format!("{e}"))?;
                let ty_r_w = self.whnf(&ty_r, &mut fuel).map_err(|e| format!("{e}"))?;
                let types_agree = self
                    .conv_type(ctx.len(), &ty_l_w, &ty_r_w, &mut var_types, &mut fuel)
                    .map_err(|e| format!("{e}"))?;
                if !types_agree {
                    return Ok(ScratchpadOutput {
                        kind: "conv",
                        ty: Some(format!(
                            "{} vs {}",
                            self.pretty_in_ctx(&ty_l, ctx),
                            self.pretty_in_ctx(&ty_r, ctx)
                        )),
                        value: None,
                        convertible: Some(false),
                        detail: Some("terms have incompatible types".to_string()),
                    });
                }

                let lv = self.eval(&lhs_c, &ctx.values).map_err(|e| format!("{e}"))?;
                let rv = self.eval(&rhs_c, &ctx.values).map_err(|e| format!("{e}"))?;
                let is_sort = matches!(ty_l_w, Value::Sort(_));
                let eq = if is_sort {
                    self.conv_type(ctx.len(), &lv, &rv, &mut var_types, &mut fuel)
                        .map_err(|e| format!("{e}"))?
                } else {
                    self.conv_at(ctx.len(), &lv, &rv, &ty_l_w, &mut var_types, &mut fuel)
                        .map_err(|e| format!("{e}"))?
                };
                self.ucheck()
                    .map_err(|e| format!("universe inconsistency: {e}"))?;
                Ok(ScratchpadOutput {
                    kind: "conv",
                    ty: Some(self.pretty_in_ctx(&ty_l, ctx)),
                    value: Some(format!(
                        "{} {} {}",
                        self.pretty_in_ctx(&lv, ctx),
                        if eq { "≡" } else { "≢" },
                        self.pretty_in_ctx(&rv, ctx)
                    )),
                    convertible: Some(eq),
                    detail: Some(if eq {
                        "definitionally equal".to_string()
                    } else {
                        "not convertible".to_string()
                    }),
                })
            }
        }
    }
}
