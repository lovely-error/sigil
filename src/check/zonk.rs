//! Zonking (substituting solved metavariables through values, closures, and
//! core terms).

use super::{instantiate_meta_sol, Checker};
use crate::core::{
    subst_vars_value, Closure, Core, Env, EvalError, Value, DEPTH_LIMIT, FUEL_LIMIT,
};
use crate::meta::{contains_meta, free_levels_value};
use std::collections::HashMap;

impl Checker {
    /// Follow assignments (depth-capped like `quote`/`conv`).
    pub(super) fn zonk_value(&self, v: &Value) -> Result<Value, EvalError> {
        self.zonk_value_in(v, 0)
    }

    pub(super) fn zonk_value_in(&self, v: &Value, depth: u32) -> Result<Value, EvalError> {
        if depth > DEPTH_LIMIT {
            return Err(EvalError {
                msg: "zonk depth limit exceeded".to_string(),
            });
        }
        match v {
            Value::Meta { id, span, spine } => {
                let mut s2 = Vec::with_capacity(spine.len());
                for e in spine {
                    s2.push(self.zonk_value_in(e, depth + 1)?);
                }
                let solved = self.metas.get(id).and_then(|e| e.assigned.clone());
                match solved {
                    Some(sol) => match instantiate_meta_sol(&sol, &s2) {
                        Some(inst) => self.zonk_value_in(&inst, depth + 1),
                        None => Ok(Value::Meta {
                            id: *id,
                            span: *span,
                            spine: s2,
                        }),
                    },
                    None => Ok(Value::Meta {
                        id: *id,
                        span: *span,
                        spine: s2,
                    }),
                }
            }
            Value::Pi { name, dom, cod } => Ok(Value::Pi {
                name: name.clone(),
                dom: Box::new(self.zonk_value_in(dom, depth + 1)?),
                cod: self.zonk_closure(cod, depth + 1)?,
            }),
            Value::Sigma { name, dom, cod } => Ok(Value::Sigma {
                name: name.clone(),
                dom: Box::new(self.zonk_value_in(dom, depth + 1)?),
                cod: self.zonk_closure(cod, depth + 1)?,
            }),
            Value::Lam { name, body } => Ok(Value::Lam {
                name: name.clone(),
                body: self.zonk_closure(body, depth + 1)?,
            }),
            Value::App(f, a) => Ok(Value::App(
                Box::new(self.zonk_value_in(f, depth + 1)?),
                Box::new(self.zonk_value_in(a, depth + 1)?),
            )),
            Value::Pair(a, b) => Ok(Value::Pair(
                Box::new(self.zonk_value_in(a, depth + 1)?),
                Box::new(self.zonk_value_in(b, depth + 1)?),
            )),
            Value::Either(a, b) => Ok(Value::Either(
                Box::new(self.zonk_value_in(a, depth + 1)?),
                Box::new(self.zonk_value_in(b, depth + 1)?),
            )),
            Value::Inl(a) => Ok(Value::Inl(Box::new(self.zonk_value_in(a, depth + 1)?))),
            Value::Inr(b) => Ok(Value::Inr(Box::new(self.zonk_value_in(b, depth + 1)?))),
            Value::Fst(p) => Ok(Value::Fst(Box::new(self.zonk_value_in(p, depth + 1)?))),
            Value::Snd(p) => Ok(Value::Snd(Box::new(self.zonk_value_in(p, depth + 1)?))),
            Value::Quotient(a, r) => Ok(Value::Quotient(
                Box::new(self.zonk_value_in(a, depth + 1)?),
                Box::new(self.zonk_value_in(r, depth + 1)?),
            )),
            Value::QuotMk(a) => Ok(Value::QuotMk(Box::new(self.zonk_value_in(a, depth + 1)?))),
            _ => Ok(v.clone()),
        }
    }

    pub(super) fn zonk_core_in(&self, t: &Core, depth: usize) -> Result<Core, EvalError> {
        match t {
            Core::Hole { id, span, spine } => {
                let solved = self.metas.get(id).and_then(|e| e.assigned.clone());
                if let Some(sp_c) = spine {
                    let mut zsp_c = Vec::with_capacity(sp_c.len());
                    for e in sp_c {
                        zsp_c.push(self.zonk_core_in(e, depth)?);
                    }
                    let Some(sol) = solved else {
                        return Ok(Core::Hole {
                            id: *id,
                            span: *span,
                            spine: Some(zsp_c),
                        });
                    };
                    let env: Env = (0..depth).map(Value::Var).collect();
                    let mut sp_v = Vec::with_capacity(zsp_c.len());
                    for e in &zsp_c {
                        sp_v.push(self.eval(e, &env)?);
                    }
                    if let Some(inst) = instantiate_meta_sol(&sol, &sp_v) {
                        let zinst = self.zonk_value(&inst)?;
                        if !contains_meta(&zinst) {
                            let mut fuel = FUEL_LIMIT;
                            return self.quote(depth, &zinst, &mut fuel);
                        }
                    }
                    return Ok(Core::Hole {
                        id: *id,
                        span: *span,
                        spine: Some(zsp_c),
                    });
                }
                let Some(sol) = solved else {
                    return Ok(Core::Hole {
                        id: *id,
                        span: *span,
                        spine: None,
                    });
                };
                let zbody = self.zonk_value(&sol.body)?;
                if contains_meta(&zbody) {
                    return Ok(Core::Hole {
                        id: *id,
                        span: *span,
                        spine: None,
                    });
                }
                let mut fuel = FUEL_LIMIT;
                if sol.params.len() == depth {
                    let mut map = HashMap::new();
                    for (j, &p) in sol.params.iter().enumerate() {
                        map.insert(p, Value::Var(j));
                    }
                    let remapped = subst_vars_value(&zbody, &map);
                    self.quote(depth, &remapped, &mut fuel)
                } else {
                    let mut ls = Vec::new();
                    free_levels_value(&zbody, &mut ls);
                    if ls.is_empty() {
                        self.quote(0, &zbody, &mut fuel)
                    } else {
                        Err(EvalError { msg: format!("hole {id} depth mismatch during zonking (expected {}, got {depth})", sol.params.len()) })
                    }
                }
            }
            Core::Pi { name, dom, cod } => Ok(Core::Pi {
                name: name.clone(),
                dom: Box::new(self.zonk_core_in(dom, depth)?),
                cod: Box::new(self.zonk_core_in(cod, depth + 1)?),
            }),
            Core::Sigma { name, dom, cod } => Ok(Core::Sigma {
                name: name.clone(),
                dom: Box::new(self.zonk_core_in(dom, depth)?),
                cod: Box::new(self.zonk_core_in(cod, depth + 1)?),
            }),
            Core::Lam { name, body } => Ok(Core::Lam {
                name: name.clone(),
                body: Box::new(self.zonk_core_in(body, depth + 1)?),
            }),
            Core::Pair(a, b) => Ok(Core::Pair(
                Box::new(self.zonk_core_in(a, depth)?),
                Box::new(self.zonk_core_in(b, depth)?),
            )),
            Core::Either(a, b) => Ok(Core::Either(
                Box::new(self.zonk_core_in(a, depth)?),
                Box::new(self.zonk_core_in(b, depth)?),
            )),
            Core::App(f, a) => Ok(Core::App(
                Box::new(self.zonk_core_in(f, depth)?),
                Box::new(self.zonk_core_in(a, depth)?),
            )),
            Core::Quotient(a, r) => Ok(Core::Quotient(
                Box::new(self.zonk_core_in(a, depth)?),
                Box::new(self.zonk_core_in(r, depth)?),
            )),
            Core::Ann(e, ty) => Ok(Core::Ann(
                Box::new(self.zonk_core_in(e, depth)?),
                Box::new(self.zonk_core_in(ty, depth)?),
            )),
            Core::Inl(a) => Ok(Core::Inl(Box::new(self.zonk_core_in(a, depth)?))),
            Core::Inr(a) => Ok(Core::Inr(Box::new(self.zonk_core_in(a, depth)?))),
            Core::Fst(p) => Ok(Core::Fst(Box::new(self.zonk_core_in(p, depth)?))),
            Core::Snd(p) => Ok(Core::Snd(Box::new(self.zonk_core_in(p, depth)?))),
            Core::QuotMk(a) => Ok(Core::QuotMk(Box::new(self.zonk_core_in(a, depth)?))),
            Core::Let {
                name,
                ann,
                val,
                body,
            } => {
                let ann2 = match ann {
                    Some(a) if matches!(a.as_ref(), Core::Hole { .. }) => None,
                    Some(a) => Some(Box::new(self.zonk_core_in(a, depth)?)),
                    None => None,
                };
                Ok(Core::Let {
                    name: name.clone(),
                    ann: ann2,
                    val: Box::new(self.zonk_core_in(val, depth)?),
                    body: Box::new(self.zonk_core_in(body, depth + 1)?),
                })
            }
            _ => Ok(t.clone()),
        }
    }

    pub(super) fn zonk_closure(&self, c: &Closure, depth: u32) -> Result<Closure, EvalError> {
        let env: Vec<Value> = c
            .env
            .iter()
            .map(|e| self.zonk_value_in(e, depth))
            .collect::<Result<Vec<_>, _>>()?;
        // A closure's term lives under `env.len() + 1` binders (its captured
        // environment plus its own pending argument slot).
        let term = self.zonk_core_in(&c.term, env.len() + 1)?;
        Ok(Closure {
            env,
            term: Box::new(term),
        })
    }
}
