//! Readback (quoting) from NbE `Value`s back to de Bruijn `Core` terms.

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
