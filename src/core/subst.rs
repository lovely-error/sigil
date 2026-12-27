//! De Bruijn level substitution, universe level substitution, and level
//! variable collection.

use super::ir::{Closure, Core, GlobalVals, Value};
use crate::levels::{Constraint, Level, Sort};
use std::collections::HashMap;
use std::sync::Arc;

impl GlobalVals {
    pub fn type_of(&self, ix: usize, inst: &[Level]) -> Option<Value> {
        let def = self.get(ix)?.as_ref()?;
        if def.levels.len() != inst.len() {
            return None;
        }
        if def.levels.is_empty() {
            return Some(def.ty.clone());
        }
        let m: HashMap<u32, Level> = def
            .levels
            .iter()
            .copied()
            .zip(inst.iter().copied())
            .collect();
        Some(subst_level_value(&def.ty, &m))
    }
}

// ---------------------------------------------------------------------------
// Level substitution + collection (universe polymorphism instantiation)
// ---------------------------------------------------------------------------

/// Substitute de Bruijn levels (`Value::Var(l)`) through a value.
/// Closure environments are walked recursively; closure terms only use
/// de Bruijn indices into their environments, so substitution is
/// capture-avoiding by construction.
pub fn subst_vars_value(v: &Value, m: &HashMap<usize, Value>) -> Value {
    if m.is_empty() {
        return v.clone();
    }
    match v {
        Value::Var(l) => m.get(l).cloned().unwrap_or(Value::Var(*l)),
        Value::Global(ix, inst) => Value::Global(*ix, inst.clone()),
        Value::Sort(s) => Value::Sort(*s),
        Value::Prim(p) => Value::Prim(*p),
        Value::Pi { name, dom, cod } => Value::Pi {
            name: name.clone(),
            dom: Arc::new(subst_vars_value(dom, m)),
            cod: Closure {
                env: cod.env.map(|e| subst_vars_value(e, m)),
                term: cod.term.clone(),
            },
        },
        Value::Sigma { name, dom, cod } => Value::Sigma {
            name: name.clone(),
            dom: Arc::new(subst_vars_value(dom, m)),
            cod: Closure {
                env: cod.env.map(|e| subst_vars_value(e, m)),
                term: cod.term.clone(),
            },
        },
        Value::Lam { name, body } => Value::Lam {
            name: name.clone(),
            body: Closure {
                env: body.env.map(|e| subst_vars_value(e, m)),
                term: body.term.clone(),
            },
        },
        Value::Pair(a, b) => Value::Pair(
            Arc::new(subst_vars_value(a, m)),
            Arc::new(subst_vars_value(b, m)),
        ),
        Value::Fst(p) => Value::Fst(Arc::new(subst_vars_value(p, m))),
        Value::Snd(p) => Value::Snd(Arc::new(subst_vars_value(p, m))),
        Value::Either(a, b) => Value::Either(
            Arc::new(subst_vars_value(a, m)),
            Arc::new(subst_vars_value(b, m)),
        ),
        Value::Inl(a) => Value::Inl(Arc::new(subst_vars_value(a, m))),
        Value::Inr(b) => Value::Inr(Arc::new(subst_vars_value(b, m))),
        Value::Quotient(a, r) => Value::Quotient(
            Arc::new(subst_vars_value(a, m)),
            Arc::new(subst_vars_value(r, m)),
        ),
        Value::QuotMk(a) => Value::QuotMk(Arc::new(subst_vars_value(a, m))),
        Value::App(f, a) => Value::App(
            Arc::new(subst_vars_value(f, m)),
            Arc::new(subst_vars_value(a, m)),
        ),
        Value::Meta { id, span, spine } => Value::Meta {
            id: *id,
            span: *span,
            spine: spine.iter().map(|e| subst_vars_value(e, m)).collect(),
        },
    }
}

/// Substitute universe levels through a sort (`Var` nodes only).
pub fn subst_level_sort(s: &Sort, m: &HashMap<u32, Level>) -> Sort {
    match s {
        Sort::Star => Sort::Star,
        Sort::Type(Level::Const(n)) => Sort::Type(Level::Const(*n)),
        Sort::Type(Level::Var(a)) => match m.get(a) {
            Some(l) => Sort::Type(*l),
            None => Sort::Type(Level::Var(*a)),
        },
    }
}

fn subst_level_inst(inst: &[Level], m: &HashMap<u32, Level>) -> Vec<Level> {
    inst.iter()
        .map(|l| match l {
            Level::Const(n) => Level::Const(*n),
            Level::Var(a) => m.get(a).copied().unwrap_or(Level::Var(*a)),
        })
        .collect()
}

fn subst_level_closure(c: &Closure, m: &HashMap<u32, Level>) -> Closure {
    Closure {
        env: c.env.map(|v| subst_level_value(v, m)),
        term: Arc::new(subst_level_core(&c.term, m)),
    }
}

/// Substitute universe levels through a core term (including `Global`
/// instances — nested uses freshen consistently with the outer term).
pub fn subst_level_core(c: &Core, m: &HashMap<u32, Level>) -> Core {
    match c {
        Core::Bound(ix) => Core::Bound(*ix),
        Core::Global(ix, inst) => Core::Global(*ix, subst_level_inst(inst, m)),
        Core::Sort(s) => Core::Sort(subst_level_sort(s, m)),
        Core::Prim(p) => Core::Prim(*p),
        Core::Pi { name, dom, cod } => Core::Pi {
            name: name.clone(),
            dom: Box::new(subst_level_core(dom, m)),
            cod: Arc::new(subst_level_core(cod, m)),
        },
        Core::Sigma { name, dom, cod } => Core::Sigma {
            name: name.clone(),
            dom: Box::new(subst_level_core(dom, m)),
            cod: Arc::new(subst_level_core(cod, m)),
        },
        Core::Pair(a, b) => Core::Pair(
            Box::new(subst_level_core(a, m)),
            Box::new(subst_level_core(b, m)),
        ),
        Core::Fst(p) => Core::Fst(Box::new(subst_level_core(p, m))),
        Core::Snd(p) => Core::Snd(Box::new(subst_level_core(p, m))),
        Core::Either(a, b) => Core::Either(
            Box::new(subst_level_core(a, m)),
            Box::new(subst_level_core(b, m)),
        ),
        Core::Inl(a) => Core::Inl(Box::new(subst_level_core(a, m))),
        Core::Inr(b) => Core::Inr(Box::new(subst_level_core(b, m))),
        Core::Quotient(a, r) => Core::Quotient(
            Box::new(subst_level_core(a, m)),
            Box::new(subst_level_core(r, m)),
        ),
        Core::QuotMk(a) => Core::QuotMk(Box::new(subst_level_core(a, m))),
        Core::Lam { name, body } => Core::Lam {
            name: name.clone(),
            body: Arc::new(subst_level_core(body, m)),
        },
        Core::App(f, a) => Core::App(
            Box::new(subst_level_core(f, m)),
            Box::new(subst_level_core(a, m)),
        ),
        Core::Let {
            name,
            ann,
            val,
            body,
        } => Core::Let {
            name: name.clone(),
            ann: ann.as_ref().map(|a| Box::new(subst_level_core(a, m))),
            val: Box::new(subst_level_core(val, m)),
            body: Box::new(subst_level_core(body, m)),
        },
        Core::Ann(e, t) => Core::Ann(
            Box::new(subst_level_core(e, m)),
            Box::new(subst_level_core(t, m)),
        ),
        // Holes carry no universe levels directly; walk explicit spines if present.
        Core::Hole { id, span, spine } => Core::Hole {
            id: *id,
            span: *span,
            spine: spine
                .as_ref()
                .map(|sp| sp.iter().map(|e| subst_level_core(e, m)).collect()),
        },
    }
}

/// Substitute universe levels through a value (closures' environments and
/// terms; `Global` instances).
pub fn subst_level_value(v: &Value, m: &HashMap<u32, Level>) -> Value {
    match v {
        Value::Var(l) => Value::Var(*l),
        Value::Global(ix, inst) => Value::Global(*ix, subst_level_inst(inst, m)),
        Value::Sort(s) => Value::Sort(subst_level_sort(s, m)),
        Value::Prim(p) => Value::Prim(*p),
        Value::Pi { name, dom, cod } => Value::Pi {
            name: name.clone(),
            dom: Arc::new(subst_level_value(dom, m)),
            cod: subst_level_closure(cod, m),
        },
        Value::Sigma { name, dom, cod } => Value::Sigma {
            name: name.clone(),
            dom: Arc::new(subst_level_value(dom, m)),
            cod: subst_level_closure(cod, m),
        },
        Value::Pair(a, b) => Value::Pair(
            Arc::new(subst_level_value(a, m)),
            Arc::new(subst_level_value(b, m)),
        ),
        Value::Fst(p) => Value::Fst(Arc::new(subst_level_value(p, m))),
        Value::Snd(p) => Value::Snd(Arc::new(subst_level_value(p, m))),
        Value::Either(a, b) => Value::Either(
            Arc::new(subst_level_value(a, m)),
            Arc::new(subst_level_value(b, m)),
        ),
        Value::Inl(a) => Value::Inl(Arc::new(subst_level_value(a, m))),
        Value::Inr(b) => Value::Inr(Arc::new(subst_level_value(b, m))),
        Value::Quotient(a, r) => Value::Quotient(
            Arc::new(subst_level_value(a, m)),
            Arc::new(subst_level_value(r, m)),
        ),
        Value::QuotMk(a) => Value::QuotMk(Arc::new(subst_level_value(a, m))),
        Value::Lam { name, body } => Value::Lam {
            name: name.clone(),
            body: subst_level_closure(body, m),
        },
        Value::App(f, a) => Value::App(
            Arc::new(subst_level_value(f, m)),
            Arc::new(subst_level_value(a, m)),
        ),
        // The node is level-free; spine entries may mention level variables.
        Value::Meta { id, span, spine } => Value::Meta {
            id: *id,
            span: *span,
            spine: spine.iter().map(|e| subst_level_value(e, m)).collect(),
        },
    }
}

fn collect_sorted(out: &mut Vec<u32>, a: u32) {
    if !out.contains(&a) {
        out.push(a);
    }
}

/// Collect level-variable ids in a universe constraint (for scheme
/// generalization: every variable a retained constraint mentions must be
/// quantified, or instantiation would re-record the raw id and leak one
/// use's bounds into the next).
pub fn level_vars_constraint(c: &Constraint, out: &mut Vec<u32>) {
    for l in [&c.lhs, &c.rhs] {
        if let Level::Var(a) = l {
            collect_sorted(out, *a);
        }
    }
}

/// Collect level-variable ids in a value (for scheme generalization).
pub fn level_vars_value(v: &Value, out: &mut Vec<u32>) {
    match v {
        Value::Sort(Sort::Type(Level::Var(a))) => collect_sorted(out, *a),
        Value::Global(_, inst) => {
            for l in inst {
                if let Level::Var(a) = l {
                    collect_sorted(out, *a);
                }
            }
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            level_vars_value(dom, out);
            for e in &cod.env {
                level_vars_value(e, out);
            }
            level_vars_core(&cod.term, out);
        }
        Value::Pair(a, b) | Value::Either(a, b) | Value::App(a, b) => {
            level_vars_value(a, out);
            level_vars_value(b, out);
        }
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) => {
            level_vars_value(a, out);
        }
        Value::Quotient(a, r) => {
            level_vars_value(a, out);
            level_vars_value(r, out);
        }
        Value::QuotMk(a) => level_vars_value(a, out),
        Value::Lam { body, .. } => {
            for e in &body.env {
                level_vars_value(e, out);
            }
            level_vars_core(&body.term, out);
        }
        // Spine entries can mention sorts with level variables (e.g. a
        // universe-polymorphic value captured in a hole's context).
        Value::Meta { spine, .. } => {
            for e in spine {
                level_vars_value(e, out);
            }
        }
        _ => {}
    }
}

/// Collect level-variable ids that semantically affect the evaluated value of `v`:
/// includes `Sort::Type(Var(_))` directly and, for nested `Global(g, inst)`,
/// only the `inst` positions in `g`'s own `value_level_ixs` (ignoring transitively
/// phantom internal scheme variables and erased `Ann`/`Let` type annotations).
pub fn level_vars_value_effective(v: &Value, globals: &GlobalVals, out: &mut Vec<u32>) {
    match v {
        Value::Sort(Sort::Type(Level::Var(a))) => collect_sorted(out, *a),
        Value::Global(g, inst) => match globals.get(*g).and_then(|o| o.as_ref()) {
            Some(def) if def.levels.len() == inst.len() => {
                for &k in &def.value_level_ixs {
                    if let Level::Var(a) = inst[k] {
                        collect_sorted(out, a);
                    }
                }
            }
            _ => {
                for l in inst {
                    if let Level::Var(a) = l {
                        collect_sorted(out, *a);
                    }
                }
            }
        },
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            level_vars_value_effective(dom, globals, out);
            for e in &cod.env {
                level_vars_value_effective(e, globals, out);
            }
            level_vars_core_effective(&cod.term, globals, out);
        }
        Value::Pair(a, b) | Value::Either(a, b) | Value::App(a, b) => {
            level_vars_value_effective(a, globals, out);
            level_vars_value_effective(b, globals, out);
        }
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) => {
            level_vars_value_effective(a, globals, out);
        }
        Value::Quotient(a, r) => {
            level_vars_value_effective(a, globals, out);
            level_vars_value_effective(r, globals, out);
        }
        Value::QuotMk(a) => level_vars_value_effective(a, globals, out),
        Value::Lam { body, .. } => {
            for e in &body.env {
                level_vars_value_effective(e, globals, out);
            }
            level_vars_core_effective(&body.term, globals, out);
        }
        Value::Meta { spine, .. } => {
            for e in spine {
                level_vars_value_effective(e, globals, out);
            }
        }
        _ => {}
    }
}

fn level_vars_core_effective(c: &Core, globals: &GlobalVals, out: &mut Vec<u32>) {
    match c {
        Core::Sort(Sort::Type(Level::Var(a))) => collect_sorted(out, *a),
        Core::Global(g, inst) => match globals.get(*g).and_then(|o| o.as_ref()) {
            Some(def) if def.levels.len() == inst.len() => {
                for &k in &def.value_level_ixs {
                    if let Level::Var(a) = inst[k] {
                        collect_sorted(out, a);
                    }
                }
            }
            _ => {
                for l in inst {
                    if let Level::Var(a) = l {
                        collect_sorted(out, *a);
                    }
                }
            }
        },
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            level_vars_core_effective(dom, globals, out);
            level_vars_core_effective(cod, globals, out);
        }
        Core::Pair(a, b) | Core::Either(a, b) | Core::App(a, b) => {
            level_vars_core_effective(a, globals, out);
            level_vars_core_effective(b, globals, out);
        }
        Core::Ann(e, _) => level_vars_core_effective(e, globals, out),
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            level_vars_core_effective(a, globals, out)
        }
        Core::Lam { body: a, .. } => level_vars_core_effective(a, globals, out),
        Core::Quotient(a, r) => {
            level_vars_core_effective(a, globals, out);
            level_vars_core_effective(r, globals, out);
        }
        Core::Let { val, body, .. } => {
            level_vars_core_effective(val, globals, out);
            level_vars_core_effective(body, globals, out);
        }
        Core::Hole {
            spine: Some(sp), ..
        } => {
            for e in sp {
                level_vars_core_effective(e, globals, out);
            }
        }
        _ => {}
    }
}

/// Collect level-variable ids in a core term.
pub fn level_vars_core(c: &Core, out: &mut Vec<u32>) {
    match c {
        Core::Sort(Sort::Type(Level::Var(a))) => collect_sorted(out, *a),
        Core::Global(_, inst) => {
            for l in inst {
                if let Level::Var(a) = l {
                    collect_sorted(out, *a);
                }
            }
        }
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            level_vars_core(dom, out);
            level_vars_core(cod, out);
        }
        Core::Pair(a, b) | Core::Either(a, b) | Core::App(a, b) | Core::Ann(a, b) => {
            level_vars_core(a, out);
            level_vars_core(b, out);
        }
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            level_vars_core(a, out)
        }
        Core::Lam { body: a, .. } => level_vars_core(a, out),
        Core::Quotient(a, r) => {
            level_vars_core(a, out);
            level_vars_core(r, out);
        }
        Core::Let { ann, val, body, .. } => {
            if let Some(a) = ann {
                level_vars_core(a, out);
            }
            level_vars_core(val, out);
            level_vars_core(body, out);
        }
        Core::Hole {
            spine: Some(sp), ..
        } => {
            for e in sp {
                level_vars_core(e, out);
            }
        }
        _ => {}
    }
}
