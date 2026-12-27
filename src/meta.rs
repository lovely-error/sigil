//! Metavariable and free-level traversals over `Value`/`Closure`/`Core`.
//!
//! Hole elaboration in `check.rs` needs three structural queries:
//! - `contains_meta` — does a value mention any metavariable? Routes
//!   conversion around `conv`, which decides only closed problems.
//! - `occurs_meta` — does a value mention a specific metavariable? The
//!   occurs check that keeps hole assignment from building infinite terms.
//! - `free_levels_value` — which absolute context levels does a value
//!   mention? Bounds hole solutions to the context that created them.
//!
//! Closure terms are resolved through their environments in stack order,
//! exactly like evaluation: a core de Bruijn index that reaches past the
//! term's own binders selects an environment entry (0 = innermost), and
//! core binders / the pending value-binder carry no absolute level. All
//! traversals are total and structural; depth is bounded by the value.

use crate::core::ir::{Closure, Core, Env, MetaLookup, Value, DEPTH_LIMIT};

/// Whether a value mentions any metavariable (used to route conversion
/// around `conv`, which only decides closed problems).
pub fn contains_meta(v: &Value) -> bool {
    match v {
        Value::Meta { .. } => true,
        Value::Var(_) | Value::Global(_, _) | Value::Sort(_) | Value::Prim(_) => false,
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            contains_meta(f) || contains_meta(a)
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            contains_meta(dom) || contains_meta_closure(cod)
        }
        Value::Lam { body, .. } => contains_meta_closure(body),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            contains_meta(a)
        }
    }
}

fn contains_meta_closure(c: &Closure) -> bool {
    c.env.iter().any(contains_meta) || contains_meta_core(&c.term)
}

pub fn contains_meta_core(t: &Core) -> bool {
    match t {
        Core::Hole { .. } => true,
        Core::Bound(_) | Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => false,
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            contains_meta_core(dom) || contains_meta_core(cod)
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => contains_meta_core(a) || contains_meta_core(b),
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            contains_meta_core(a)
        }
        Core::Lam { body: a, .. } => contains_meta_core(a),
        Core::Let { ann, val, body, .. } => {
            ann.as_ref().is_some_and(|a| contains_meta_core(a))
                || contains_meta_core(val)
                || contains_meta_core(body)
        }
    }
}

/// Whether metavariable `id` occurs in a value (occurs check for assignment:
/// assigning `?id := v` with `?id` inside `v` would build an infinite term).
/// Metavariables are absolute by id, so no environment resolution is needed
/// here — every node is visited, including closure environments and terms.
pub fn occurs_meta(id: u32, v: &Value) -> bool {
    match v {
        Value::Meta { id: j, spine, .. } => *j == id || spine.iter().any(|e| occurs_meta(id, e)),
        Value::Var(_) | Value::Global(_, _) | Value::Sort(_) | Value::Prim(_) => false,
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            occurs_meta(id, f) || occurs_meta(id, a)
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            occurs_meta(id, dom) || occurs_meta_closure(id, cod)
        }
        Value::Lam { body, .. } => occurs_meta_closure(id, body),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            occurs_meta(id, a)
        }
    }
}

fn occurs_meta_closure(id: u32, c: &Closure) -> bool {
    c.env.iter().any(|e| occurs_meta(id, e)) || occurs_meta_core(id, &c.term)
}

fn occurs_meta_core(id: u32, t: &Core) -> bool {
    match t {
        Core::Hole { id: j, spine, .. } => {
            *j == id
                || spine
                    .as_ref()
                    .is_some_and(|sp| sp.iter().any(|e| occurs_meta_core(id, e)))
        }
        Core::Bound(_) | Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => false,
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            occurs_meta_core(id, dom) || occurs_meta_core(id, cod)
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => occurs_meta_core(id, a) || occurs_meta_core(id, b),
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            occurs_meta_core(id, a)
        }
        Core::Lam { body: a, .. } => occurs_meta_core(id, a),
        Core::Let { ann, val, body, .. } => {
            ann.as_ref().is_some_and(|a| occurs_meta_core(id, a))
                || occurs_meta_core(id, val)
                || occurs_meta_core(id, body)
        }
    }
}

/// Collect the free de Bruijn *levels* of a value (duplicates kept; use a set
/// at the call site if needed). Resolution mirrors evaluation exactly: core
/// binders and the closure pending slot carry no absolute level and are
/// skipped; deeper indices resolve through the environment stack, and
/// non-variable entries contribute the levels inside them. Used to bound
/// metavariable solutions to the context that created them.
pub fn free_levels_value(v: &Value, out: &mut Vec<usize>) {
    match v {
        Value::Var(l) => out.push(*l),
        Value::Global(_, _) | Value::Sort(_) | Value::Prim(_) => {}
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            free_levels_value(f, out);
            free_levels_value(a, out);
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            free_levels_value(dom, out);
            free_levels_closure(cod, out);
        }
        Value::Lam { body, .. } => free_levels_closure(body, out),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            free_levels_value(a, out);
        }
        // A metavariable's own level footprint is its spine's (the unknown
        // itself contributes no level; its solution must fit the spine).
        Value::Meta { spine, .. } => {
            for e in spine {
                free_levels_value(e, out);
            }
        }
    }
}

fn free_levels_closure(c: &Closure, out: &mut Vec<usize>) {
    for e in &c.env {
        free_levels_value(e, out);
    }
    free_levels_core(&c.term, &c.env, 0, out);
}

fn free_levels_core(t: &Core, env: &Env, c: usize, out: &mut Vec<usize>) {
    match t {
        Core::Bound(ix) => {
            // Core binders and the pending slot carry no absolute level.
            if *ix < c + 1 {
                return;
            }
            // Stack offset into the environment (0 = innermost entry).
            let e = ix - c - 1;
            let Some(entry) = env.get_rev(e) else {
                return;
            };
            match entry {
                // The entry IS the variable: record its absolute level.
                Value::Var(l) => out.push(*l),
                // Otherwise the index denotes this value: collect inside it.
                _ => free_levels_value(entry, out),
            }
        }
        Core::Hole { spine, .. } => {
            if let Some(sp) = spine {
                for e in sp {
                    free_levels_core(e, env, c, out);
                }
            }
        }
        Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => {}
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            free_levels_core(dom, env, c, out);
            free_levels_core(cod, env, c + 1, out);
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => {
            free_levels_core(a, env, c, out);
            free_levels_core(b, env, c, out);
        }
        // `Inl`/`Inr`/`Fst`/`Snd`/`QuotMk` wrap terms without binding
        // anything (only `Lam` and `let` bodies extend `c`).
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            free_levels_core(a, env, c, out)
        }
        Core::Lam { body: a, .. } => free_levels_core(a, env, c + 1, out),
        Core::Let { ann, val, body, .. } => {
            if let Some(a) = ann {
                free_levels_core(a, env, c, out);
            }
            free_levels_core(val, env, c, out);
            free_levels_core(body, env, c + 1, out);
        }
    }
}

/// Collect only the *actually used* free de Bruijn levels of a value:
/// unlike [`free_levels_value`], skips unused `Closure.env` slots (while
/// conservatively inspecting all `env` slots on `Core::Hole { spine: None }`).
pub fn used_free_levels_value(v: &Value, out: &mut Vec<usize>) {
    match v {
        Value::Var(l) => out.push(*l),
        Value::Global(_, _) | Value::Sort(_) | Value::Prim(_) => {}
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            used_free_levels_value(f, out);
            used_free_levels_value(a, out);
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            used_free_levels_value(dom, out);
            used_free_levels_core(&cod.term, &cod.env, 0, out);
        }
        Value::Lam { body, .. } => used_free_levels_core(&body.term, &body.env, 0, out),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            used_free_levels_value(a, out);
        }
        Value::Meta { spine, .. } => {
            for e in spine {
                used_free_levels_value(e, out);
            }
        }
    }
}

fn used_free_levels_core(t: &Core, env: &Env, c: usize, out: &mut Vec<usize>) {
    match t {
        Core::Bound(ix) => {
            if *ix < c + 1 {
                return;
            }
            let e = ix - c - 1;
            let Some(entry) = env.get_rev(e) else {
                return;
            };
            match entry {
                Value::Var(l) => out.push(*l),
                _ => used_free_levels_value(entry, out),
            }
        }
        Core::Hole {
            spine: Some(sp), ..
        } => {
            for e in sp {
                used_free_levels_core(e, env, c, out);
            }
        }
        Core::Hole { spine: None, .. } => {
            for e in env {
                used_free_levels_value(e, out);
            }
        }
        Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => {}
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            used_free_levels_core(dom, env, c, out);
            used_free_levels_core(cod, env, c + 1, out);
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => {
            used_free_levels_core(a, env, c, out);
            used_free_levels_core(b, env, c, out);
        }
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            used_free_levels_core(a, env, c, out);
        }
        Core::Lam { body: a, .. } => used_free_levels_core(a, env, c + 1, out),
        Core::Let { ann, val, body, .. } => {
            if let Some(a) = ann {
                used_free_levels_core(a, env, c, out);
            }
            used_free_levels_core(val, env, c, out);
            used_free_levels_core(body, env, c + 1, out);
        }
    }
}

/// Whether a value contains any metavariable that remains unsolved after
/// following assignments in `metas`.
pub fn has_unsolved_meta(v: &Value, metas: MetaLookup<'_>) -> bool {
    has_unsolved_meta_in(v, metas, 0)
}

fn has_unsolved_meta_in(v: &Value, metas: MetaLookup<'_>, depth: u32) -> bool {
    if depth > DEPTH_LIMIT {
        return true;
    }
    match v {
        Value::Meta { id, spine, .. } => match metas(*id, spine) {
            Some(resolved) => has_unsolved_meta_in(&resolved, metas, depth + 1),
            None => true,
        },
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            has_unsolved_meta_in(f, metas, depth + 1) || has_unsolved_meta_in(a, metas, depth + 1)
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            has_unsolved_meta_in(dom, metas, depth + 1)
                || has_unsolved_meta_closure(cod, metas, depth + 1)
        }
        Value::Lam { body, .. } => has_unsolved_meta_closure(body, metas, depth + 1),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            has_unsolved_meta_in(a, metas, depth + 1)
        }
        _ => false,
    }
}

fn has_unsolved_meta_closure(c: &Closure, metas: MetaLookup<'_>, depth: u32) -> bool {
    if depth > DEPTH_LIMIT {
        return true;
    }
    c.env
        .iter()
        .any(|e| has_unsolved_meta_in(e, metas, depth + 1))
        || has_unsolved_meta_core(&c.term, c.env.len() + 1, metas, depth + 1)
}

fn has_unsolved_meta_core(t: &Core, env_len: usize, metas: MetaLookup<'_>, depth: u32) -> bool {
    if depth > DEPTH_LIMIT {
        return true;
    }
    match t {
        Core::Hole { id, spine, .. } => {
            let sp_len = match spine {
                Some(sp) => {
                    if sp
                        .iter()
                        .any(|e| has_unsolved_meta_core(e, env_len, metas, depth + 1))
                    {
                        return true;
                    }
                    sp.len()
                }
                None => env_len,
            };
            let dummy: Vec<Value> = (0..sp_len).map(Value::Var).collect();
            match metas(*id, &dummy) {
                Some(resolved) => has_unsolved_meta_in(&resolved, metas, depth + 1),
                None => true,
            }
        }
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            has_unsolved_meta_core(dom, env_len, metas, depth + 1)
                || has_unsolved_meta_core(cod, env_len + 1, metas, depth + 1)
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => {
            has_unsolved_meta_core(a, env_len, metas, depth + 1)
                || has_unsolved_meta_core(b, env_len, metas, depth + 1)
        }
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            has_unsolved_meta_core(a, env_len, metas, depth + 1)
        }
        Core::Lam { body, .. } => has_unsolved_meta_core(body, env_len + 1, metas, depth + 1),
        Core::Let { ann, val, body, .. } => {
            ann.as_ref().is_some_and(|a| {
                !matches!(a.as_ref(), Core::Hole { .. })
                    && has_unsolved_meta_core(a, env_len, metas, depth + 1)
            }) || has_unsolved_meta_core(val, env_len, metas, depth + 1)
                || has_unsolved_meta_core(body, env_len + 1, metas, depth + 1)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lvl(l: usize) -> Value {
        Value::Var(l)
    }

    #[test]
    fn free_levels_sees_through_nonbinders() {
        // `Inl`/`Inr`/`Fst`/`Snd`/`QuotMk` bind nothing: a variable under
        // them resolves through the environment like anywhere else (the
        // level must be collected for hole solutions to stay in scope).
        let env = Env::from(vec![lvl(3)]);
        let mut out = Vec::new();
        free_levels_core(&Core::Inl(Box::new(Core::Bound(1))), &env, 0, &mut out);
        assert_eq!(out, vec![3]);
        let mut out2 = Vec::new();
        free_levels_core(&Core::Fst(Box::new(Core::Bound(1))), &env, 0, &mut out2);
        assert_eq!(out2, vec![3]);
        // ...while a genuine core binder still shadows its index ...
        let lam = Core::Lam {
            name: "x".into(),
            body: std::sync::Arc::new(Core::Inl(Box::new(Core::Bound(1)))),
        };
        let mut out3 = Vec::new();
        free_levels_core(&lam, &env, 0, &mut out3);
        assert!(out3.is_empty());
        // ... and resolution continues correctly beneath binders (the old
        // grouping skipped this: `Bound(2)` denotes the outer entry).
        let env2 = Env::from(vec![lvl(7), lvl(8)]);
        let lam2 = Core::Lam {
            name: "x".into(),
            body: std::sync::Arc::new(Core::Inl(Box::new(Core::Bound(2)))),
        };
        let mut out4 = Vec::new();
        free_levels_core(&lam2, &env2, 0, &mut out4);
        assert_eq!(out4, vec![8]);
    }

    fn meta(id: u32, spine: Vec<Value>) -> Value {
        Value::Meta {
            id,
            span: crate::lexer::Span::empty(0),
            spine,
        }
    }

    #[test]
    fn occurs_meta_through_assignments_shape() {
        // Direct occurrence, nested in spine, nested in closure envs/terms.
        assert!(occurs_meta(3, &meta(3, vec![lvl(0)])));
        assert!(occurs_meta(3, &meta(4, vec![meta(3, vec![])])));
        assert!(!occurs_meta(3, &meta(4, vec![lvl(0)])));
        assert!(occurs_meta(
            3,
            &Value::Lam {
                name: "x".into(),
                body: Closure {
                    env: Env::from(vec![meta(3, vec![])]),
                    term: std::sync::Arc::new(Core::Bound(1)),
                },
            }
        ));
        assert!(!occurs_meta(3, &lvl(3)));
    }

    #[test]
    fn free_levels_resolves_env() {
        // `Bound(2)` with env `[Var(7), Var(2), Var(8)]` resolves (stack
        // order, past the pending slot) to `Var(2)` — level 2 is free.
        let env = Env::from(vec![lvl(7), lvl(2), lvl(8)]);
        let mut out = Vec::new();
        free_levels_core(&Core::Bound(2), &env, 0, &mut out);
        assert_eq!(out, vec![2]);
        // Pending slot and core binders contribute nothing.
        let mut out2 = Vec::new();
        free_levels_core(&Core::Bound(0), &env, 0, &mut out2);
        assert!(out2.is_empty());
        let lam = Core::Lam {
            name: "x".into(),
            body: std::sync::Arc::new(Core::Bound(0)),
        };
        let mut out3 = Vec::new();
        free_levels_core(&lam, &env, 0, &mut out3);
        assert!(out3.is_empty());
        // Non-variable entries contribute the levels inside them.
        let env2 = Env::from(vec![Value::App(
            std::sync::Arc::new(lvl(5)),
            std::sync::Arc::new(lvl(6)),
        )]);
        let mut out4 = Vec::new();
        free_levels_core(&Core::Bound(1), &env2, 0, &mut out4);
        assert_eq!(out4, vec![5, 6]);
        // Values: meta spines contribute, the unknown itself nothing.
        let mut out5 = Vec::new();
        free_levels_value(&meta(9, vec![lvl(4)]), &mut out5);
        assert_eq!(out5, vec![4]);
    }
}
