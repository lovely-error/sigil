//! Readback (quoting) from NbE `Value`s back to de Bruijn `Core` terms.

use super::conv::ConvCtx;
use super::eval::EvalCtx;
use super::ir::{
    no_metas, Core, EvalError, GlobalVals, MetaLookup, Value, DEPTH_LIMIT, EVAL_DEPTH_LIMIT,
};
use std::sync::Arc;

pub fn quote(
    level: usize,
    value: &Value,
    globals: &GlobalVals,
    fuel: &mut u32,
    depth: u32,
) -> Result<Core, EvalError> {
    quote_m(level, value, globals, &no_metas, fuel, depth)
}

pub fn quote_m(
    level: usize,
    value: &Value,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
) -> Result<Core, EvalError> {
    let mut ctx = EvalCtx::new(globals, metas, fuel);
    quote_in(level, value, &mut ctx, depth)
}

/// Quote a `Value` to full normal form with ambient `var_types`, normalizing
/// through guarded rewrite rules (and PMCT eta when `allow_pmct` is true)
/// without mutating external universe constraints.
pub fn quote_typed_m(
    level: usize,
    value: &Value,
    var_types: &[Option<Value>],
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
    allow_pmct: bool,
) -> Result<Core, EvalError> {
    if !globals.rules.has_guarded() && !allow_pmct {
        return quote_m(level, value, globals, metas, fuel, depth);
    }
    let mut vt = Vec::with_capacity(level);
    vt.extend(var_types.iter().take(level).cloned());
    while vt.len() < level {
        vt.push(None);
    }
    let mut local_ucs = Vec::new();
    let mut conv = ConvCtx::new(globals, metas, fuel, &mut local_ucs, allow_pmct);
    quote_in_typed(level, value, &mut vt, &mut conv, depth)
}

fn quote_in_typed(
    level: usize,
    value: &Value,
    var_types: &mut Vec<Option<Value>>,
    conv: &mut ConvCtx<'_>,
    depth: u32,
) -> Result<Core, EvalError> {
    if depth > DEPTH_LIMIT {
        return Err(EvalError {
            msg: "quote depth limit exceeded".to_string(),
        });
    }
    if *conv.fuel == 0 {
        return Err(EvalError {
            msg: "evaluation fuel exhausted while quoting".to_string(),
        });
    }
    *conv.fuel -= 1;
    let w = conv.norm_for_conv(value, level, var_types, depth)?;
    match w {
        Value::Var(l) => {
            if l >= level {
                return Err(EvalError {
                    msg: format!("stuck level {l} beyond context {level}"),
                });
            }
            Ok(Core::Bound(level - 1 - l))
        }
        Value::Global(g, inst) => Ok(Core::Global(g, inst.clone())),
        Value::Sort(s) => Ok(Core::Sort(s)),
        Value::Prim(p) => Ok(Core::Prim(p)),
        Value::Pi { name, dom, cod } => {
            let dom_c = quote_in_typed(level, &dom, var_types, conv, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = {
                let mut ectx = EvalCtx::new(conv.globals, conv.metas, conv.fuel);
                ectx.apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?
            };
            var_types.push(Some((*dom).clone()));
            let cod_c = quote_in_typed(level + 1, &cod_v, var_types, conv, depth + 1);
            var_types.pop();
            Ok(Core::Pi {
                name,
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        Value::Sigma { name, dom, cod } => {
            let dom_c = quote_in_typed(level, &dom, var_types, conv, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = {
                let mut ectx = EvalCtx::new(conv.globals, conv.metas, conv.fuel);
                ectx.apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?
            };
            var_types.push(Some((*dom).clone()));
            let cod_c = quote_in_typed(level + 1, &cod_v, var_types, conv, depth + 1);
            var_types.pop();
            Ok(Core::Sigma {
                name,
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c?),
            })
        }
        Value::Pair(a, b) => {
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            let bc = quote_in_typed(level, &b, var_types, conv, depth + 1)?;
            Ok(Core::Pair(Box::new(ac), Box::new(bc)))
        }
        Value::Either(a, b) => {
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            let bc = quote_in_typed(level, &b, var_types, conv, depth + 1)?;
            Ok(Core::Either(Box::new(ac), Box::new(bc)))
        }
        Value::Inl(a) => {
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            Ok(Core::Inl(Box::new(ac)))
        }
        Value::Inr(b) => {
            let bc = quote_in_typed(level, &b, var_types, conv, depth + 1)?;
            Ok(Core::Inr(Box::new(bc)))
        }
        Value::Quotient(a, r) => {
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            let rc = quote_in_typed(level, &r, var_types, conv, depth + 1)?;
            Ok(Core::Quotient(Box::new(ac), Box::new(rc)))
        }
        Value::QuotMk(a) => {
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            Ok(Core::QuotMk(Box::new(ac)))
        }
        Value::Fst(p) => {
            let pc = quote_in_typed(level, &p, var_types, conv, depth + 1)?;
            Ok(Core::Fst(Box::new(pc)))
        }
        Value::Snd(p) => {
            let pc = quote_in_typed(level, &p, var_types, conv, depth + 1)?;
            Ok(Core::Snd(Box::new(pc)))
        }
        Value::Lam { name, body } => {
            let fresh = Value::Var(level);
            let b = {
                let mut ectx = EvalCtx::new(conv.globals, conv.metas, conv.fuel);
                ectx.apply_closure(&body, fresh, EVAL_DEPTH_LIMIT)?
            };
            var_types.push(None);
            let bc = quote_in_typed(level + 1, &b, var_types, conv, depth + 1);
            var_types.pop();
            Ok(Core::Lam {
                name,
                body: Arc::new(bc?),
            })
        }
        Value::App(f, a) => {
            let fc = quote_in_typed(level, &f, var_types, conv, depth + 1)?;
            let ac = quote_in_typed(level, &a, var_types, conv, depth + 1)?;
            Ok(Core::app(fc, ac))
        }
        Value::Meta { id, span, spine } => {
            let mut sp_c = Vec::with_capacity(spine.len());
            for e in &spine {
                sp_c.push(quote_in_typed(level, e, var_types, conv, depth + 1)?);
            }
            Ok(Core::Hole {
                id,
                span,
                spine: Some(sp_c),
            })
        }
    }
}

pub(super) fn quote_in(
    level: usize,
    value: &Value,
    ctx: &mut EvalCtx<'_>,
    depth: u32,
) -> Result<Core, EvalError> {
    if depth > DEPTH_LIMIT {
        return Err(EvalError {
            msg: "quote depth limit exceeded".to_string(),
        });
    }
    if *ctx.fuel == 0 {
        return Err(EvalError {
            msg: "evaluation fuel exhausted while quoting".to_string(),
        });
    }
    *ctx.fuel -= 1;
    let w = ctx.whnf(value)?;
    match w {
        Value::Var(l) => {
            if l >= level {
                return Err(EvalError {
                    msg: format!("stuck level {l} beyond context {level}"),
                });
            }
            Ok(Core::Bound(level - 1 - l))
        }
        Value::Global(g, inst) => Ok(Core::Global(g, inst.clone())),
        Value::Sort(s) => Ok(Core::Sort(s)),
        Value::Prim(p) => Ok(Core::Prim(p)),
        Value::Pi { name, dom, cod } => {
            let dom_c = quote_in(level, &dom, ctx, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = ctx.apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?;
            let cod_c = quote_in(level + 1, &cod_v, ctx, depth + 1)?;
            Ok(Core::Pi {
                name,
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c),
            })
        }
        Value::Sigma { name, dom, cod } => {
            let dom_c = quote_in(level, &dom, ctx, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = ctx.apply_closure(&cod, fresh, EVAL_DEPTH_LIMIT)?;
            let cod_c = quote_in(level + 1, &cod_v, ctx, depth + 1)?;
            Ok(Core::Sigma {
                name,
                dom: Box::new(dom_c),
                cod: Arc::new(cod_c),
            })
        }
        Value::Pair(a, b) => {
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            let bc = quote_in(level, &b, ctx, depth + 1)?;
            Ok(Core::Pair(Box::new(ac), Box::new(bc)))
        }
        Value::Either(a, b) => {
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            let bc = quote_in(level, &b, ctx, depth + 1)?;
            Ok(Core::Either(Box::new(ac), Box::new(bc)))
        }
        Value::Inl(a) => {
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            Ok(Core::Inl(Box::new(ac)))
        }
        Value::Inr(b) => {
            let bc = quote_in(level, &b, ctx, depth + 1)?;
            Ok(Core::Inr(Box::new(bc)))
        }
        Value::Quotient(a, r) => {
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            let rc = quote_in(level, &r, ctx, depth + 1)?;
            Ok(Core::Quotient(Box::new(ac), Box::new(rc)))
        }
        Value::QuotMk(a) => {
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            Ok(Core::QuotMk(Box::new(ac)))
        }
        Value::Fst(p) => {
            let pc = quote_in(level, &p, ctx, depth + 1)?;
            Ok(Core::Fst(Box::new(pc)))
        }
        Value::Snd(p) => {
            let pc = quote_in(level, &p, ctx, depth + 1)?;
            Ok(Core::Snd(Box::new(pc)))
        }
        Value::Lam { name, body } => {
            let fresh = Value::Var(level);
            let b = ctx.apply_closure(&body, fresh, EVAL_DEPTH_LIMIT)?;
            let bc = quote_in(level + 1, &b, ctx, depth + 1)?;
            Ok(Core::Lam {
                name,
                body: Arc::new(bc),
            })
        }
        Value::App(f, a) => {
            let fc = quote_in(level, &f, ctx, depth + 1)?;
            let ac = quote_in(level, &a, ctx, depth + 1)?;
            Ok(Core::app(fc, ac))
        }
        // Preserve the metavariable's spine on quoting so re-evaluating or
        // re-checking a quoted term keeps the exact occurrence spine.
        Value::Meta { id, span, spine } => {
            let mut sp_c = Vec::with_capacity(spine.len());
            for e in &spine {
                sp_c.push(quote_in(level, e, ctx, depth + 1)?);
            }
            Ok(Core::Hole {
                id,
                span,
                spine: Some(sp_c),
            })
        }
    }
}
