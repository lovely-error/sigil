//! Universe level constraint recording, satisfiability checking, sort bounds,
//! and polymorphic global scheme instantiation.

use super::{CheckError, Checker};
use crate::core::{eval_prim_type, Core, EvalError, Prim, Sort, Value};
use crate::levels::{check_satisfiable, subst_level_constraint, Constraint, Level, Rel};
use std::collections::HashMap;

impl Checker {
    // -- universe levels ----------------------------------------------------

    pub(super) fn urecord(&mut self, c: Constraint) {
        if !c.is_trivial() {
            self.ucons.push(c);
        }
    }

    /// Cycle-check the accumulated constraints (called at each successful def
    /// end; the store is monotone, so checking the whole prefix is sound).
    pub(super) fn ucheck(&self) -> Result<(), CheckError> {
        check_satisfiable(&self.ucons).map_err(CheckError::new)
    }

    /// Subsumption on sorts: `actual <= expected` (a type in `actual` is also
    /// usable in `expected`). `*` lifts anywhere for free; concrete levels
    /// compare directly; anything else records a single-direction `<=`
    /// constraint. A `Type` side never fits in `*` (no downward lifting).
    pub(super) fn require_sort_le(
        &mut self,
        actual: &Sort,
        expected: &Sort,
    ) -> Result<(), CheckError> {
        match (actual, expected) {
            (Sort::Star, _) => Ok(()),
            (Sort::Type(a), Sort::Type(b)) if a == b => Ok(()),
            (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => {
                if m <= n {
                    Ok(())
                } else {
                    Err(CheckError::new(format!(
                        "{actual} does not fit in {expected} (large type in small universe)"
                    )))
                }
            }
            (Sort::Type(a), Sort::Type(b)) => {
                self.urecord(Constraint::new(*a, Rel::Le, *b));
                Ok(())
            }
            (Sort::Type(_), Sort::Star) => Err(CheckError::new(format!(
                "{actual} does not fit in * (large type in small universe)"
            ))),
        }
    }

    /// Predicative maximum of two sorts (Sigma/Either formation): both
    /// small stays small; `*` is the identity (no constraint); concrete
    /// levels compute directly; anything else mints a fresh variable bounded
    /// below by both sides. (No symbolic `max` nodes anywhere.)
    pub(super) fn predicative_max(&mut self, x: &Sort, y: &Sort) -> Sort {
        match (x, y) {
            (Sort::Star, Sort::Star) => Sort::Star,
            (Sort::Star, s) => *s,
            (s, Sort::Star) => *s,
            (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => {
                Sort::Type(Level::Const(*m.max(n)))
            }
            (Sort::Type(a), Sort::Type(b)) if a == b => Sort::Type(*a),
            (Sort::Type(a), Sort::Type(b)) => {
                let w = self.fresh_level();
                self.urecord(Constraint::new(*a, Rel::Le, w));
                self.urecord(Constraint::new(*b, Rel::Le, w));
                Sort::Type(w)
            }
        }
    }

    /// Pi sort: impredicative into `*` (any domain level — ECC's
    /// `(Type_i, Prop) -> Prop`, which keeps Leibniz `path` in `*` for data
    /// at any level), otherwise the predicative maximum.
    pub(super) fn pi_sort(&mut self, sdom: &Sort, scod: &Sort) -> Sort {
        if *scod == Sort::Star {
            Sort::Star
        } else {
            self.predicative_max(sdom, scod)
        }
    }

    /// The type `W : (A:Type(?a)) -> (B:(A -> Type(?b))) -> Type(?m)` with
    /// `?a, ?b <= ?m`. Uses the shared primitive type builder and records the
    /// formation upper-bound constraints.
    pub(super) fn w_type(&mut self) -> Result<Value, EvalError> {
        let la = self.fresh_level();
        let lb = self.fresh_level();
        let lm = self.fresh_level();
        self.urecord(Constraint::new(la, Rel::Le, lm));
        self.urecord(Constraint::new(lb, Rel::Le, lm));
        let mut sorts = [la, lb, lm].into_iter();
        eval_prim_type(Prim::W, &mut || {
            Core::Sort(Sort::Type(sorts.next().expect("W has 3 sort slots")))
        })
        .expect("W has a primitive type")
    }

    /// Validate a global reference and record its retained universe scheme
    /// constraints substituted through `inst`.
    pub(super) fn instantiate_global_constraints(
        &mut self,
        g: usize,
        inst: &[Level],
    ) -> Result<(), CheckError> {
        if self.failed.get(g).copied().unwrap_or(true) {
            let nm = self
                .gnames
                .get(g)
                .cloned()
                .unwrap_or_else(|| format!("g{g}"));
            return Err(CheckError::new(format!(
                "reference to failed/unknown definition '{nm}'"
            )));
        }
        let Some(scheme) = self.gschemes.get(g) else {
            return Err(CheckError::new(format!("unknown global g{g}")));
        };
        if scheme.arity() != inst.len() {
            return Err(CheckError::new(format!(
                "global g{g} takes {} universe levels, got {} (stale reference — please report)",
                scheme.arity(),
                inst.len(),
            )));
        }
        if !scheme.constraints.is_empty() {
            let map: HashMap<u32, Level> = scheme
                .vars
                .iter()
                .copied()
                .zip(inst.iter().copied())
                .collect();
            for c in &scheme.constraints {
                let sc = subst_level_constraint(c, &map);
                if !sc.is_trivial() {
                    self.ucons.push(sc);
                }
            }
        }
        Ok(())
    }
}
