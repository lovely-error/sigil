//! De Bruijn core terms, runtime values, closures, evaluation, quoting,
//! type-directed conversion, substitution, and pretty-printing.
//!
//! Indexing conventions (the usual NbE split):
//! - [Core] uses de Bruijn *indices* (Bound(0) = nearest binder).
//! - [Value] uses de Bruijn *levels* (Var(0) = outermost).
//! - [Env] is a stack of values indexed by level.
//!
//! Globals (Global(i)) refer to top-level defs by source order. They are
//! neutral until unfolded by whnf (only backwards references exist, so
//! unfolding terminates modulo object-level divergence, which is cut off by
//! [FUEL_LIMIT]).

pub mod conv;
pub mod eval;
pub mod ir;
pub mod pretty;
pub mod prim;
pub mod quote;
pub mod rewrite;
pub mod subst;

#[cfg(test)]
mod tests;

pub use crate::levels::Sort;
pub use conv::{value_type, ConvCtx};
#[cfg(test)]
pub use eval::whnf;
pub use eval::{eval, eval_m, whnf_m, EvalCtx};
pub use ir::{
    no_metas, Closure, Core, Env, EvalError, GlobalDef, GlobalVals, MetaLookup, Prim, Value,
    DEPTH_LIMIT, EVAL_DEPTH_LIMIT, FUEL_LIMIT,
};
pub use pretty::{
    pretty_core, pretty_core_display, pretty_core_human, pretty_core_in_ctx, pretty_value,
    pretty_value_display, pretty_value_in_ctx,
};
pub use prim::{eval_prim_type, prim_conv_type, prim_type_core};
pub use quote::{quote, quote_m, quote_typed_m};
pub use rewrite::{
    apply_pat_subst, apply_pat_subst_shifted, classify_lhs_head, core_to_pat, cpo_gt,
    has_free_local, is_admissible_prim_head, is_unary_miller_var, level_vars_pat_non_wild,
    unify_pats, unify_pats_nested, validate_direction, validate_direction_pat, DirectionReject,
    EtaBind, Pat, PatUnify, RewriteHead, RewriteReject, RewriteRule, RewriteTable, SortFamilyGuard,
    WildEqGuard,
};
pub use subst::{
    level_vars_constraint, level_vars_core, level_vars_value, level_vars_value_effective,
    subst_level_core, subst_level_sort, subst_level_value, subst_vars_value,
};
