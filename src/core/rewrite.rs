//! Proof-gated rewrite rules: pattern IR, rule table, LPO termination ordering,
//! pattern unification (for critical pairs), and binder-aware NbE matching.

use std::collections::HashMap;
use std::fmt;
use std::sync::Arc;

use super::eval::EvalCtx;
use super::ir::{Core, Env, EvalError, Prim, Value};
use super::subst::{level_vars_core, subst_level_core};
use crate::levels::{Level, Sort};
use crate::meta::free_levels_value;

// ---------------------------------------------------------------------------
// Head classification & rejection diagnostics
// ---------------------------------------------------------------------------

/// Dispatch head for a fully-normalized, non-variable neutral LHS pattern.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RewriteHead {
    /// Spine `Prim(p) a_1 ... a_k` (`k >= prim_min_lhs_arity(p)`) for an
    /// eliminator (with scrutinee exposed) or stuck axiom.
    Prim(Prim),
    /// Outermost `Fst(e)`.
    Fst,
    /// Outermost `Snd(e)`.
    Snd,
    /// Application spine rooted at a projection (`App(... App(Fst/Snd(e), a_1) ..., a_k)`).
    ProjApp,
}

/// Whether `p` is an admissible rigid primitive head (eliminator or stuck axiom,
/// never a type former or constructor).
pub fn is_admissible_prim_head(p: Prim) -> bool {
    matches!(
        p,
        Prim::WRect
            | Prim::EitherRect
            | Prim::SigRect
            | Prim::QuotLift
            | Prim::QuotInd
            | Prim::UnitRect
            | Prim::Absurd
            | Prim::QuotSound
    )
}

/// Minimum spine arity required for an admissible primitive LHS head so every
/// eliminator exposes its scrutinee to Gate 3A iota-critical-pair checking.
pub fn prim_min_lhs_arity(p: Prim) -> usize {
    match p {
        Prim::Absurd => 2,
        Prim::UnitRect => 3,
        Prim::SigRect | Prim::WRect | Prim::QuotSound => 5,
        Prim::EitherRect | Prim::QuotLift | Prim::QuotInd => 6,
        _ => usize::MAX,
    }
}

/// Reason a single orientation (`l ⇝ r` or `r ⇝ l`) was rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DirectionReject {
    /// LHS head is a variable, constructor, type former, or lambda.
    InvalidHead,
    /// A telescope variable appears more than once in LHS and is not forced by typing.
    NonLinearVar(usize),
    /// A telescope variable does not appear in LHS (unsafe if its type is uninhabited).
    UnusedBinder(usize),
    /// A universe level variable in RHS is not bound by LHS.
    UnboundLevelVar(u32),
    /// LHS contains a β-redex or ι-redex.
    ContainsRedex,
    /// LHS or RHS contains an unexpected non-normal node (`Global`, `Let`, `Ann`, `Hole`, out-of-range `Bound`).
    InvalidPatternNode,
    /// A theorem binder's type is not determined by the LHS syntax (e.g. refined Sigma or hidden premise).
    UnforcedBinderType(usize),
    /// RHS does not strictly decrease under the CPO termination ordering.
    NotDecreasing,
}

impl fmt::Display for DirectionReject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DirectionReject::InvalidHead => {
                write!(f, "LHS head is not an admissible non-variable neutral")
            }
            DirectionReject::NonLinearVar(v) => {
                write!(
                    f,
                    "pattern variable #{v} occurs more than once in LHS (and is not forced by typing)"
                )
            }
            DirectionReject::UnusedBinder(v) => {
                write!(f, "quantified binder #{v} does not occur in LHS")
            }
            DirectionReject::UnboundLevelVar(u) => {
                write!(f, "universe level variable ?{u} in RHS is not bound in LHS")
            }
            DirectionReject::ContainsRedex => {
                write!(f, "LHS pattern contains a beta or iota redex")
            }
            DirectionReject::InvalidPatternNode => {
                write!(f, "pattern contains a non-normal node")
            }
            DirectionReject::UnforcedBinderType(v) => {
                write!(
                    f,
                    "pattern variable #{v}'s theorem type is not determined by the LHS syntax"
                )
            }
            DirectionReject::NotDecreasing => {
                write!(
                    f,
                    "RHS is not strictly smaller under CPO termination ordering"
                )
            }
        }
    }
}

/// Structured reason a `rewrite <name>;` directive was rejected.
#[derive(Debug, Clone)]
pub enum RewriteReject {
    UnknownGlobal,
    FailedGlobal,
    ConstrainedUniverseScheme,
    NotLeibnizEquality,
    AlreadyConvertible,
    Unorientable {
        fwd: DirectionReject,
        rev: DirectionReject,
    },
    NonJoinableIotaCp {
        scrutinee_var: usize,
        ctor: &'static str,
    },
    NonJoinableRuleCp {
        other_rule: String,
    },
    EvalError(EvalError),
}

impl fmt::Display for RewriteReject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RewriteReject::UnknownGlobal => write!(f, "unknown theorem"),
            RewriteReject::FailedGlobal => write!(f, "theorem failed to type-check"),
            RewriteReject::ConstrainedUniverseScheme => {
                write!(
                    f,
                    "theorem has constrained universe scheme (not supported in rewrite rules)"
                )
            }
            RewriteReject::NotLeibnizEquality => {
                write!(f, "theorem type is not a closed quantified Leibniz equality `(P : T -> *) -> P l -> P r`")
            }
            RewriteReject::AlreadyConvertible => {
                write!(f, "equation already holds by conversion (redundant rule)")
            }
            RewriteReject::Unorientable { fwd, rev } => {
                write!(
                    f,
                    "neither direction is admissible (l ~> r: {fwd}; r ~> l: {rev})"
                )
            }
            RewriteReject::NonJoinableIotaCp {
                scrutinee_var,
                ctor,
            } => {
                write!(
                    f,
                    "non-joinable iota critical pair on binder #{scrutinee_var} := {ctor}"
                )
            }
            RewriteReject::NonJoinableRuleCp { other_rule } => {
                write!(
                    f,
                    "non-joinable or ambiguous critical pair with rule '{other_rule}'"
                )
            }
            RewriteReject::EvalError(e) => write!(f, "{e}"),
        }
    }
}

// ---------------------------------------------------------------------------
// Pattern AST
// ---------------------------------------------------------------------------

/// Fully-normalized pattern AST for rewrite rules.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pat {
    /// Quantified theorem variable `0..arity` (level-independent ID).
    Var(usize),
    /// Type-forced dot-pattern wildcard: matches any well-typed subterm that
    /// does not mention local sentinels outside `allowed_locals`.
    Wild {
        /// Local binder depths (`0..bdepth`) that matched values may reference.
        allowed_locals: Vec<usize>,
        /// Original normalized pattern preserved for `to_core` and CP reconstruction.
        orig: Box<Pat>,
    },
    /// Bound variable referencing an enclosing pattern binder (`Lam`/`Pi`/`Sigma`), de Bruijn index.
    Local(usize),
    Sort(Sort),
    Prim(Prim),
    Pi {
        dom: Box<Pat>,
        cod: Box<Pat>,
    },
    Sigma {
        dom: Box<Pat>,
        cod: Box<Pat>,
    },
    Pair(Box<Pat>, Box<Pat>),
    Fst(Box<Pat>),
    Snd(Box<Pat>),
    Either(Box<Pat>, Box<Pat>),
    Inl(Box<Pat>),
    Inr(Box<Pat>),
    Quotient(Box<Pat>, Box<Pat>),
    QuotMk(Box<Pat>),
    Lam(Box<Pat>),
    App(Box<Pat>, Box<Pat>),
}

impl Pat {
    /// Convert a `Pat` back into a `Core` term at binder depth `bdepth` over `arity` outer variables.
    pub fn to_core(&self, arity: usize, bdepth: usize) -> Core {
        match self {
            Pat::Var(v) => Core::Bound(bdepth + (arity - 1 - *v)),
            Pat::Wild { orig, .. } => orig.to_core(arity, bdepth),
            Pat::Local(ix) => Core::Bound(*ix),
            Pat::Sort(s) => Core::Sort(*s),
            Pat::Prim(p) => Core::Prim(*p),
            Pat::Pi { dom, cod } => Core::Pi {
                name: "_".to_string(),
                dom: Box::new(dom.to_core(arity, bdepth)),
                cod: Arc::new(cod.to_core(arity, bdepth + 1)),
            },
            Pat::Sigma { dom, cod } => Core::Sigma {
                name: "_".to_string(),
                dom: Box::new(dom.to_core(arity, bdepth)),
                cod: Arc::new(cod.to_core(arity, bdepth + 1)),
            },
            Pat::Pair(a, b) => Core::Pair(
                Box::new(a.to_core(arity, bdepth)),
                Box::new(b.to_core(arity, bdepth)),
            ),
            Pat::Fst(p) => Core::Fst(Box::new(p.to_core(arity, bdepth))),
            Pat::Snd(p) => Core::Snd(Box::new(p.to_core(arity, bdepth))),
            Pat::Either(a, b) => Core::Either(
                Box::new(a.to_core(arity, bdepth)),
                Box::new(b.to_core(arity, bdepth)),
            ),
            Pat::Inl(a) => Core::Inl(Box::new(a.to_core(arity, bdepth))),
            Pat::Inr(b) => Core::Inr(Box::new(b.to_core(arity, bdepth))),
            Pat::Quotient(a, r) => Core::Quotient(
                Box::new(a.to_core(arity, bdepth)),
                Box::new(r.to_core(arity, bdepth)),
            ),
            Pat::QuotMk(a) => Core::QuotMk(Box::new(a.to_core(arity, bdepth))),
            Pat::Lam(body) => Core::Lam {
                name: "_".to_string(),
                body: Arc::new(body.to_core(arity, bdepth + 1)),
            },
            Pat::App(f, a) => Core::App(
                Box::new(f.to_core(arity, bdepth)),
                Box::new(a.to_core(arity, bdepth)),
            ),
        }
    }

    /// Flatten a trailing `Pat::App` spine into `(base, args)` in outside-in order.
    pub fn flatten_app(&self) -> (&Pat, Vec<&Pat>) {
        let mut cur = self;
        let mut args = Vec::new();
        while let Pat::App(f, a) = cur {
            args.push(a.as_ref());
            cur = f.as_ref();
        }
        args.reverse();
        (cur, args)
    }

    /// Shift all `Pat::Var(v)` by `+offset` (used when renaming pattern variables for unification).
    pub fn shift_vars(&self, offset: usize) -> Pat {
        if offset == 0 {
            return self.clone();
        }
        match self {
            Pat::Var(v) => Pat::Var(*v + offset),
            Pat::Wild {
                allowed_locals,
                orig,
            } => Pat::Wild {
                allowed_locals: allowed_locals.clone(),
                orig: Box::new(orig.shift_vars(offset)),
            },
            Pat::Local(ix) => Pat::Local(*ix),
            Pat::Sort(s) => Pat::Sort(*s),
            Pat::Prim(p) => Pat::Prim(*p),
            Pat::Pi { dom, cod } => Pat::Pi {
                dom: Box::new(dom.shift_vars(offset)),
                cod: Box::new(cod.shift_vars(offset)),
            },
            Pat::Sigma { dom, cod } => Pat::Sigma {
                dom: Box::new(dom.shift_vars(offset)),
                cod: Box::new(cod.shift_vars(offset)),
            },
            Pat::Pair(a, b) => Pat::Pair(
                Box::new(a.shift_vars(offset)),
                Box::new(b.shift_vars(offset)),
            ),
            Pat::Fst(p) => Pat::Fst(Box::new(p.shift_vars(offset))),
            Pat::Snd(p) => Pat::Snd(Box::new(p.shift_vars(offset))),
            Pat::Either(a, b) => Pat::Either(
                Box::new(a.shift_vars(offset)),
                Box::new(b.shift_vars(offset)),
            ),
            Pat::Inl(a) => Pat::Inl(Box::new(a.shift_vars(offset))),
            Pat::Inr(b) => Pat::Inr(Box::new(b.shift_vars(offset))),
            Pat::Quotient(a, r) => Pat::Quotient(
                Box::new(a.shift_vars(offset)),
                Box::new(r.shift_vars(offset)),
            ),
            Pat::QuotMk(a) => Pat::QuotMk(Box::new(a.shift_vars(offset))),
            Pat::Lam(b) => Pat::Lam(Box::new(b.shift_vars(offset))),
            Pat::App(f, a) => Pat::App(
                Box::new(f.shift_vars(offset)),
                Box::new(a.shift_vars(offset)),
            ),
        }
    }
}

/// Convert a fully-normalized `Core` term (quoted at `level = arity`) into a `Pat`.
/// When `check_redexes` is true (LHS validation), rejects any β-redex or ι-redex inside the pattern.
pub fn core_to_pat(core: &Core, arity: usize, check_redexes: bool) -> Result<Pat, DirectionReject> {
    core_to_pat_in(core, arity, 0, check_redexes)
}

fn core_to_pat_in(
    core: &Core,
    arity: usize,
    bdepth: usize,
    check_redexes: bool,
) -> Result<Pat, DirectionReject> {
    match core {
        Core::Bound(ix) => {
            if *ix < bdepth {
                Ok(Pat::Local(*ix))
            } else {
                let outer = *ix - bdepth;
                if outer < arity {
                    Ok(Pat::Var(arity - 1 - outer))
                } else {
                    Err(DirectionReject::InvalidPatternNode)
                }
            }
        }
        Core::Global(_, _) | Core::Let { .. } | Core::Ann(_, _) | Core::Hole { .. } => {
            Err(DirectionReject::InvalidPatternNode)
        }
        Core::Sort(s) => Ok(Pat::Sort(*s)),
        Core::Prim(p) => Ok(Pat::Prim(*p)),
        Core::Pi { dom, cod, .. } => Ok(Pat::Pi {
            dom: Box::new(core_to_pat_in(dom, arity, bdepth, check_redexes)?),
            cod: Box::new(core_to_pat_in(cod, arity, bdepth + 1, check_redexes)?),
        }),
        Core::Sigma { dom, cod, .. } => Ok(Pat::Sigma {
            dom: Box::new(core_to_pat_in(dom, arity, bdepth, check_redexes)?),
            cod: Box::new(core_to_pat_in(cod, arity, bdepth + 1, check_redexes)?),
        }),
        Core::Pair(a, b) => Ok(Pat::Pair(
            Box::new(core_to_pat_in(a, arity, bdepth, check_redexes)?),
            Box::new(core_to_pat_in(b, arity, bdepth, check_redexes)?),
        )),
        Core::Fst(p) => {
            if check_redexes && matches!(p.as_ref(), Core::Pair(_, _)) {
                return Err(DirectionReject::ContainsRedex);
            }
            Ok(Pat::Fst(Box::new(core_to_pat_in(
                p,
                arity,
                bdepth,
                check_redexes,
            )?)))
        }
        Core::Snd(p) => {
            if check_redexes && matches!(p.as_ref(), Core::Pair(_, _)) {
                return Err(DirectionReject::ContainsRedex);
            }
            Ok(Pat::Snd(Box::new(core_to_pat_in(
                p,
                arity,
                bdepth,
                check_redexes,
            )?)))
        }
        Core::Either(a, b) => Ok(Pat::Either(
            Box::new(core_to_pat_in(a, arity, bdepth, check_redexes)?),
            Box::new(core_to_pat_in(b, arity, bdepth, check_redexes)?),
        )),
        Core::Inl(a) => Ok(Pat::Inl(Box::new(core_to_pat_in(
            a,
            arity,
            bdepth,
            check_redexes,
        )?))),
        Core::Inr(b) => Ok(Pat::Inr(Box::new(core_to_pat_in(
            b,
            arity,
            bdepth,
            check_redexes,
        )?))),
        Core::Quotient(a, r) => Ok(Pat::Quotient(
            Box::new(core_to_pat_in(a, arity, bdepth, check_redexes)?),
            Box::new(core_to_pat_in(r, arity, bdepth, check_redexes)?),
        )),
        Core::QuotMk(a) => Ok(Pat::QuotMk(Box::new(core_to_pat_in(
            a,
            arity,
            bdepth,
            check_redexes,
        )?))),
        Core::Lam { body, .. } => Ok(Pat::Lam(Box::new(core_to_pat_in(
            body,
            arity,
            bdepth + 1,
            check_redexes,
        )?))),
        Core::App(f, a) => {
            if check_redexes {
                if matches!(f.as_ref(), Core::Lam { .. }) {
                    return Err(DirectionReject::ContainsRedex);
                }
                if is_core_iota_redex(core) {
                    return Err(DirectionReject::ContainsRedex);
                }
            }
            Ok(Pat::App(
                Box::new(core_to_pat_in(f, arity, bdepth, check_redexes)?),
                Box::new(core_to_pat_in(a, arity, bdepth, check_redexes)?),
            ))
        }
    }
}

fn is_core_iota_redex(core: &Core) -> bool {
    let mut head = core;
    let mut args = Vec::new();
    while let Core::App(f, a) = head {
        args.push(a.as_ref());
        head = f.as_ref();
    }
    args.reverse();
    match head {
        Core::Prim(Prim::SigRect) => args.len() == 5 && matches!(args[4], Core::Pair(_, _)),
        Core::Prim(Prim::EitherRect) => {
            args.len() == 6 && matches!(args[5], Core::Inl(_) | Core::Inr(_))
        }
        Core::Prim(Prim::UnitRect) => args.len() == 3 && matches!(args[2], Core::Prim(Prim::Pt)),
        Core::Prim(Prim::QuotLift) | Core::Prim(Prim::QuotInd) => {
            args.len() == 6 && matches!(args[5], Core::QuotMk(_))
        }
        Core::Prim(Prim::WRect) if args.len() == 5 => {
            let mut sh = args[4];
            let mut sc = 0usize;
            while let Core::App(f, _) = sh {
                sc += 1;
                sh = f.as_ref();
            }
            matches!(sh, Core::Prim(Prim::Sup)) && sc == 4
        }
        _ => false,
    }
}

/// Classify an LHS `Pat`'s dispatch head and trailing `App` spine arity.
pub fn classify_lhs_head(lhs: &Pat) -> Option<(RewriteHead, usize)> {
    match lhs {
        Pat::Fst(_) => Some((RewriteHead::Fst, 0)),
        Pat::Snd(_) => Some((RewriteHead::Snd, 0)),
        Pat::App(_, _) => {
            let (base, args) = lhs.flatten_app();
            match base {
                Pat::Prim(p)
                    if is_admissible_prim_head(*p) && args.len() >= prim_min_lhs_arity(*p) =>
                {
                    Some((RewriteHead::Prim(*p), args.len()))
                }
                Pat::Fst(_) | Pat::Snd(_) if !args.is_empty() => {
                    Some((RewriteHead::ProjApp, args.len()))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Validate one orientation `lhs_core ⇝ rhs_core`:
/// head admissibility, pattern hygiene, left-linearity, strict binder exhaustiveness,
/// universe level binding, and relaxed structural CPO decrease.
pub fn validate_direction(
    lhs_core: &Core,
    rhs_core: &Core,
    arity: usize,
    scheme_vars: &[u32],
) -> Result<(RewriteHead, usize, Pat, Pat), DirectionReject> {
    let lhs = core_to_pat(lhs_core, arity, true)?;
    validate_direction_pat(lhs, lhs_core, rhs_core, arity, scheme_vars)
}

/// Validate an already-linearized LHS pattern (possibly containing verified
/// `Pat::Wild` forced dot-patterns) against `rhs_core`: head admissibility,
/// strict left-linearity & binder exhaustiveness of non-wildcard vars,
/// universe level binding (only from non-wildcard LHS nodes), and relaxed
/// structural CPO decrease.
pub fn validate_direction_pat(
    lhs: Pat,
    _lhs_core: &Core,
    rhs_core: &Core,
    arity: usize,
    scheme_vars: &[u32],
) -> Result<(RewriteHead, usize, Pat, Pat), DirectionReject> {
    let rhs = core_to_pat(rhs_core, arity, false)?;
    let Some((head, spine_arity)) = classify_lhs_head(&lhs) else {
        return Err(DirectionReject::InvalidHead);
    };

    // Count non-wildcard pattern variable occurrences in LHS: must be strictly linear and exhaustive (count == 1).
    let mut counts = vec![0usize; arity];
    count_pat_vars(&lhs, &mut counts);
    for (v, &c) in counts.iter().enumerate() {
        if c == 0 {
            return Err(DirectionReject::UnusedBinder(v));
        }
        if c > 1 {
            return Err(DirectionReject::NonLinearVar(v));
        }
    }

    // Check universe level variables: every scheme var appearing in RHS must be
    // matched by a non-wildcard `Pat::Sort` node in LHS (never hidden in `Pat::Wild`).
    if !scheme_vars.is_empty() {
        let mut lhs_lvs = Vec::new();
        let mut rhs_lvs = Vec::new();
        level_vars_pat_non_wild(&lhs, &mut lhs_lvs);
        level_vars_core(rhs_core, &mut rhs_lvs);
        for &u in &rhs_lvs {
            if scheme_vars.contains(&u) && !lhs_lvs.contains(&u) {
                return Err(DirectionReject::UnboundLevelVar(u));
            }
        }
    }

    // Termination check: relaxed structural CPO strict decrease.
    if !cpo_gt(&lhs, &rhs) {
        return Err(DirectionReject::NotDecreasing);
    }

    Ok((head, spine_arity, lhs, rhs))
}

pub fn level_vars_pat_non_wild(p: &Pat, out: &mut Vec<u32>) {
    match p {
        Pat::Sort(Sort::Type(Level::Var(u))) => {
            if !out.contains(u) {
                out.push(*u);
            }
        }
        Pat::Wild { .. } | Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            level_vars_pat_non_wild(dom, out);
            level_vars_pat_non_wild(cod, out);
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            level_vars_pat_non_wild(a, out);
            level_vars_pat_non_wild(b, out);
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            level_vars_pat_non_wild(a, out);
        }
    }
}

/// Returns `Some(v)` if `p` is a unary Miller codomain pattern `App(Var(v), Local(0))`.
pub fn is_unary_miller_var(p: &Pat) -> Option<usize> {
    match p {
        Pat::App(base, arg) => match (base.as_ref(), arg.as_ref()) {
            (Pat::Var(v), Pat::Local(0)) => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

fn count_pat_vars(p: &Pat, counts: &mut [usize]) {
    match p {
        Pat::Var(v) => counts[*v] += 1,
        Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => {}
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            count_pat_vars(dom, counts);
            count_pat_vars(cod, counts);
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            count_pat_vars(a, counts);
            count_pat_vars(b, counts);
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            count_pat_vars(a, counts);
        }
    }
}

// ---------------------------------------------------------------------------
// Relaxed structural CPO termination ordering on `Pat`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CpoSym {
    Prim(Prim),
    Fst,
    Snd,
    QuotMk,
    Inl,
    Inr,
    Pair,
    Quotient,
    Either,
    Sigma,
    Pi,
    Sort(Sort),
}

impl CpoSym {
    /// Strict well-founded precedence rank. Symmetric pairs (`Fst`/`Snd`, `Inl`/`Inr`,
    /// type formers) share rank so distinct siblings remain incomparable.
    fn rank(self) -> u8 {
        match self {
            CpoSym::Prim(Prim::WRect) => 16,
            CpoSym::Prim(Prim::QuotInd) => 15,
            CpoSym::Prim(Prim::QuotLift) => 14,
            CpoSym::Prim(Prim::EitherRect) => 13,
            CpoSym::Prim(Prim::SigRect) => 12,
            CpoSym::Prim(Prim::UnitRect) => 11,
            CpoSym::Fst | CpoSym::Snd => 10,
            CpoSym::Prim(Prim::QuotSound) => 9,
            CpoSym::Prim(Prim::Absurd) => 8,
            CpoSym::Prim(Prim::Sup) => 6,
            CpoSym::QuotMk => 5,
            CpoSym::Inl | CpoSym::Inr => 4,
            CpoSym::Pair => 3,
            CpoSym::Prim(Prim::Pt) => 2,
            CpoSym::Quotient
            | CpoSym::Prim(Prim::W)
            | CpoSym::Prim(Prim::Void)
            | CpoSym::Prim(Prim::Unit)
            | CpoSym::Either
            | CpoSym::Sigma
            | CpoSym::Pi => 1,
            CpoSym::Sort(_) => 0,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LocalTag {
    /// Matched binder opened on both LHS and RHS simultaneously.
    Shared(usize),
    /// Unmatched binder crossed inside LHS during subterm extraction.
    SOnly,
    /// Fresh binder opened on RHS (`X`-variable in CPO).
    XVar,
}

/// Decompose a function-symbol `Pat` (excluding `Var`, `Wild`, `Local`, `Lam`,
/// and non-`Prim` `App`) into `(head_symbol, children, binder_child_idx)`.
fn cpo_sym_view(p: &Pat) -> Option<(CpoSym, Vec<&Pat>, Option<usize>)> {
    match p {
        Pat::Var(_) | Pat::Wild { .. } | Pat::Local(_) | Pat::Lam(_) => None,
        Pat::Sort(s) => Some((CpoSym::Sort(*s), Vec::new(), None)),
        Pat::Prim(pr) => Some((CpoSym::Prim(*pr), Vec::new(), None)),
        Pat::Pi { dom, cod } => Some((CpoSym::Pi, vec![dom.as_ref(), cod.as_ref()], Some(1))),
        Pat::Sigma { dom, cod } => Some((CpoSym::Sigma, vec![dom.as_ref(), cod.as_ref()], Some(1))),
        Pat::Pair(a, b) => Some((CpoSym::Pair, vec![a.as_ref(), b.as_ref()], None)),
        Pat::Fst(a) => Some((CpoSym::Fst, vec![a.as_ref()], None)),
        Pat::Snd(a) => Some((CpoSym::Snd, vec![a.as_ref()], None)),
        Pat::Either(a, b) => Some((CpoSym::Either, vec![a.as_ref(), b.as_ref()], None)),
        Pat::Inl(a) => Some((CpoSym::Inl, vec![a.as_ref()], None)),
        Pat::Inr(b) => Some((CpoSym::Inr, vec![b.as_ref()], None)),
        Pat::Quotient(a, r) => Some((CpoSym::Quotient, vec![a.as_ref(), r.as_ref()], None)),
        Pat::QuotMk(a) => Some((CpoSym::QuotMk, vec![a.as_ref()], None)),
        Pat::App(_, _) => {
            let (base, args) = p.flatten_app();
            if let Pat::Prim(pr) = base {
                Some((CpoSym::Prim(*pr), args, None))
            } else {
                None
            }
        }
    }
}

fn lookup_local_tag(env: &[LocalTag], ix: usize) -> Option<LocalTag> {
    if ix < env.len() {
        Some(env[env.len() - 1 - ix])
    } else {
        None
    }
}

/// Structural equality under CPO binder stacks (`Pat::Wild` never equals anything
/// so subterms are never extracted from wildcard positions).
fn pat_eq_cpo(
    s: &Pat,
    t: &Pat,
    s_env: &mut Vec<LocalTag>,
    t_env: &mut Vec<LocalTag>,
    next_id: &mut usize,
) -> bool {
    match (s, t) {
        (Pat::Wild { .. }, _) | (_, Pat::Wild { .. }) => false,
        (Pat::Var(a), Pat::Var(b)) => a == b,
        (Pat::Local(si), Pat::Local(ti)) => {
            match (lookup_local_tag(s_env, *si), lookup_local_tag(t_env, *ti)) {
                (Some(LocalTag::Shared(a)), Some(LocalTag::Shared(b))) => a == b,
                _ => false,
            }
        }
        (Pat::Sort(a), Pat::Sort(b)) => a == b,
        (Pat::Prim(a), Pat::Prim(b)) => a == b,
        (Pat::Lam(sb), Pat::Lam(tb)) => {
            let id = *next_id;
            *next_id += 1;
            s_env.push(LocalTag::Shared(id));
            t_env.push(LocalTag::Shared(id));
            let eq = pat_eq_cpo(sb, tb, s_env, t_env, next_id);
            s_env.pop();
            t_env.pop();
            eq
        }
        (Pat::Pi { dom: sd, cod: sc }, Pat::Pi { dom: td, cod: tc })
        | (Pat::Sigma { dom: sd, cod: sc }, Pat::Sigma { dom: td, cod: tc }) => {
            if !pat_eq_cpo(sd, td, s_env, t_env, next_id) {
                return false;
            }
            let id = *next_id;
            *next_id += 1;
            s_env.push(LocalTag::Shared(id));
            t_env.push(LocalTag::Shared(id));
            let eq = pat_eq_cpo(sc, tc, s_env, t_env, next_id);
            s_env.pop();
            t_env.pop();
            eq
        }
        (Pat::Pair(a1, b1), Pat::Pair(a2, b2))
        | (Pat::Either(a1, b1), Pat::Either(a2, b2))
        | (Pat::Quotient(a1, b1), Pat::Quotient(a2, b2))
        | (Pat::App(a1, b1), Pat::App(a2, b2)) => {
            pat_eq_cpo(a1, a2, s_env, t_env, next_id) && pat_eq_cpo(b1, b2, s_env, t_env, next_id)
        }
        (Pat::Fst(a), Pat::Fst(b))
        | (Pat::Snd(a), Pat::Snd(b))
        | (Pat::Inl(a), Pat::Inl(b))
        | (Pat::Inr(a), Pat::Inr(b))
        | (Pat::QuotMk(a), Pat::QuotMk(b)) => pat_eq_cpo(a, b, s_env, t_env, next_id),
        _ => false,
    }
}

/// Whether `p` references any `Pat::Local` index escaping beyond `inner_bdepth`.
pub fn has_free_local(p: &Pat, inner_bdepth: usize) -> bool {
    match p {
        Pat::Local(ix) => *ix >= inner_bdepth,
        Pat::Wild { orig, .. } => has_free_local(orig, inner_bdepth),
        Pat::Var(_) | Pat::Sort(_) | Pat::Prim(_) => false,
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            has_free_local(dom, inner_bdepth) || has_free_local(cod, inner_bdepth + 1)
        }
        Pat::Lam(b) => has_free_local(b, inner_bdepth + 1),
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            has_free_local(a, inner_bdepth) || has_free_local(b, inner_bdepth)
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) => {
            has_free_local(a, inner_bdepth)
        }
    }
}

/// Relaxed structural Computability Path Ordering `s >_CPO t` over normalized `Pat` terms.
/// Supports higher-order `@-right`, `λ-right`, matched `Lam`/`App` descent, and variadic
/// `Prim` spines; relies on `FUEL_LIMIT` for impredicative edge cases.
pub fn cpo_gt(s: &Pat, t: &Pat) -> bool {
    let mut s_env = Vec::new();
    let mut t_env = Vec::new();
    let mut next_id = 0usize;
    cpo_gt_in(s, t, &mut s_env, &mut t_env, &mut next_id)
}

fn cpo_ge_in(
    s: &Pat,
    t: &Pat,
    s_env: &mut Vec<LocalTag>,
    t_env: &mut Vec<LocalTag>,
    next_id: &mut usize,
) -> bool {
    pat_eq_cpo(s, t, s_env, t_env, next_id) || cpo_gt_in(s, t, s_env, t_env, next_id)
}

fn cpo_gt_in(
    s: &Pat,
    t: &Pat,
    s_env: &mut Vec<LocalTag>,
    t_env: &mut Vec<LocalTag>,
    next_id: &mut usize,
) -> bool {
    match s {
        Pat::Var(_) | Pat::Local(_) | Pat::Wild { .. } => false,
        Pat::Lam(sb) => {
            // Subterm extraction across `s`'s binder.
            s_env.push(LocalTag::SOnly);
            let sub = cpo_ge_in(sb, t, s_env, t_env, next_id);
            s_env.pop();
            if sub {
                return true;
            }
            // Matched `Lam` descent only (no `@-right`/`λ-right`/`X`-var under `Lam`).
            if let Pat::Lam(tb) = t {
                let id = *next_id;
                *next_id += 1;
                s_env.push(LocalTag::Shared(id));
                t_env.push(LocalTag::Shared(id));
                let ok = cpo_gt_in(sb, tb, s_env, t_env, next_id);
                s_env.pop();
                t_env.pop();
                return ok;
            }
            false
        }
        Pat::App(u1, u2) if cpo_sym_view(s).is_none() => {
            // Non-`Prim` application: subterm or strict monotone descent on matched `App`.
            if cpo_ge_in(u1, t, s_env, t_env, next_id) || cpo_ge_in(u2, t, s_env, t_env, next_id) {
                return true;
            }
            if let Pat::App(v1, v2) = t {
                if cpo_sym_view(t).is_none() {
                    let g1 = cpo_gt_in(u1, v1, s_env, t_env, next_id);
                    let ge2 = cpo_ge_in(u2, v2, s_env, t_env, next_id);
                    if g1 && ge2 {
                        return true;
                    }
                    let ge1 = cpo_ge_in(u1, v1, s_env, t_env, next_id);
                    let g2 = cpo_gt_in(u2, v2, s_env, t_env, next_id);
                    return ge1 && g2;
                }
            }
            false
        }
        _ => {
            let Some((fs, s_args, s_binder)) = cpo_sym_view(s) else {
                return false;
            };
            // Rule 1 (subterm): ∃ i, s_i >=_CPO t.
            for (i, si) in s_args.iter().enumerate() {
                if s_binder == Some(i) {
                    s_env.push(LocalTag::SOnly);
                    let ok = cpo_ge_in(si, t, s_env, t_env, next_id);
                    s_env.pop();
                    if ok {
                        return true;
                    }
                } else if cpo_ge_in(si, t, s_env, t_env, next_id) {
                    return true;
                }
            }
            // Rule 2 (`X`-var): freshly opened RHS-only local variable.
            if let Pat::Local(ix) = t {
                if lookup_local_tag(t_env, *ix) == Some(LocalTag::XVar) {
                    return true;
                }
            }
            // Rule 3 (`@-right`): non-`Prim` application on RHS.
            if let Pat::App(v1, v2) = t {
                if cpo_sym_view(t).is_none() {
                    return cpo_gt_in(s, v1, s_env, t_env, next_id)
                        && cpo_gt_in(s, v2, s_env, t_env, next_id);
                }
            }
            // Rule 4 (`λ-right`): abstraction on RHS opens an `X`-var.
            if let Pat::Lam(tb) = t {
                t_env.push(LocalTag::XVar);
                let ok = cpo_gt_in(s, tb, s_env, t_env, next_id);
                t_env.pop();
                return ok;
            }
            let Some((ft, t_args, t_binder)) = cpo_sym_view(t) else {
                return false;
            };
            // Rule 5 (precedence): fs > ft and ∀ j, s >_CPO t_j.
            if fs.rank() > ft.rank() {
                return t_args.iter().enumerate().all(|(j, tj)| {
                    if t_binder == Some(j) {
                        t_env.push(LocalTag::XVar);
                        let ok = cpo_gt_in(s, tj, s_env, t_env, next_id);
                        t_env.pop();
                        ok
                    } else {
                        cpo_gt_in(s, tj, s_env, t_env, next_id)
                    }
                });
            }
            // Rule 6 (same symbol, variadic/prefix lexicographic status).
            if fs == ft {
                let prefix_len = s_args.len().min(t_args.len());
                for k in 0..prefix_len {
                    let both_bind = s_binder == Some(k) && t_binder == Some(k);
                    if both_bind {
                        let id = *next_id;
                        *next_id += 1;
                        s_env.push(LocalTag::Shared(id));
                        t_env.push(LocalTag::Shared(id));
                        let eq = pat_eq_cpo(s_args[k], t_args[k], s_env, t_env, next_id);
                        if eq {
                            s_env.pop();
                            t_env.pop();
                            continue;
                        }
                        let gt = cpo_gt_in(s_args[k], t_args[k], s_env, t_env, next_id);
                        s_env.pop();
                        t_env.pop();
                        if !gt {
                            return false;
                        }
                    } else {
                        if pat_eq_cpo(s_args[k], t_args[k], s_env, t_env, next_id) {
                            continue;
                        }
                        if !cpo_gt_in(s_args[k], t_args[k], s_env, t_env, next_id) {
                            return false;
                        }
                    }
                    // Strictly decreased at index `k`: verify `s > t_j` for all remaining `j > k`.
                    return t_args.iter().enumerate().skip(k + 1).all(|(j, tj)| {
                        if t_binder == Some(j) {
                            t_env.push(LocalTag::XVar);
                            let ok = cpo_gt_in(s, tj, s_env, t_env, next_id);
                            t_env.pop();
                            ok
                        } else {
                            cpo_gt_in(s, tj, s_env, t_env, next_id)
                        }
                    });
                }
                // Equal prefixes: strictly longer spine is strictly larger.
                return s_args.len() > t_args.len();
            }
            false
        }
    }
}

// ---------------------------------------------------------------------------
// First-order `Pat` unification (for rule-vs-rule critical pairs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatUnify {
    /// Patterns cannot unify.
    NoOverlap,
    /// Patterns unify with MGU substitution indexed by `0..total_vars`.
    Unified(Vec<Option<Pat>>),
    /// Conservative fail-closed overlap (e.g., `Pat::Lam` vs neutral `App` under η).
    Ambiguous,
}

/// Unify two `Pat`s over a shared variable space `0..total_vars` at root depth.
pub fn unify_pats(p1: &Pat, p2: &Pat, total_vars: usize) -> PatUnify {
    unify_pats_nested(p1, p2, total_vars, total_vars, 0)
}

struct DeferredWild {
    lhs: Pat,
    rhs: Pat,
    depth: usize,
    bdepth: usize,
}

/// Tag for canonical, injective type formers (which never participate in
/// type-level η or irrelevance, so two distinct tags are provably non-convertible).
fn canonical_type_tag(p: &Pat) -> Option<u8> {
    match p {
        Pat::Sort(_) => Some(0),
        Pat::Prim(Prim::Unit) => Some(1),
        Pat::Prim(Prim::Void) => Some(2),
        Pat::Pi { .. } => Some(3),
        Pat::Sigma { .. } => Some(4),
        Pat::Either(_, _) => Some(5),
        Pat::Quotient(_, _) => Some(6),
        Pat::App(f, _) if matches!(f.as_ref(), Pat::App(h, _) if matches!(h.as_ref(), Pat::Prim(Prim::W))) => {
            Some(7)
        }
        _ => None,
    }
}

/// Conservatively check whether two already-substituted patterns are provably
/// non-convertible under every possible instantiation (distinct canonical sum
/// injections or distinct rigid type formers / concrete sorts).
fn pats_provably_apart(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Inl(_), Pat::Inr(_)) | (Pat::Inr(_), Pat::Inl(_)) => true,
        (Pat::Inl(x), Pat::Inl(y)) | (Pat::Inr(x), Pat::Inr(y)) => pats_provably_apart(x, y),
        (Pat::Sort(s1), Pat::Sort(s2)) => match (s1, s2) {
            (Sort::Star, Sort::Type(_)) | (Sort::Type(_), Sort::Star) => true,
            (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => m != n,
            _ => false,
        },
        (Pat::Either(a1, b1), Pat::Either(a2, b2)) => {
            pats_provably_apart(a1, a2) || pats_provably_apart(b1, b2)
        }
        (Pat::Pi { dom: d1, cod: c1 }, Pat::Pi { dom: d2, cod: c2 })
        | (Pat::Sigma { dom: d1, cod: c1 }, Pat::Sigma { dom: d2, cod: c2 }) => {
            pats_provably_apart(d1, d2) || pats_provably_apart(c1, c2)
        }
        (Pat::Quotient(a1, _), Pat::Quotient(a2, _)) => pats_provably_apart(a1, a2),
        (Pat::App(f1, _), Pat::App(f2, _))
            if matches!(f1.as_ref(), Pat::App(h, _) if matches!(h.as_ref(), Pat::Prim(Prim::W)))
                && matches!(f2.as_ref(), Pat::App(h, _) if matches!(h.as_ref(), Pat::Prim(Prim::W))) =>
        {
            if let (Pat::App(_, a1), Pat::App(_, a2)) = (f1.as_ref(), f2.as_ref()) {
                pats_provably_apart(a1, a2)
            } else {
                false
            }
        }
        _ => match (canonical_type_tag(a), canonical_type_tag(b)) {
            (Some(t1), Some(t2)) => t1 != t2,
            _ => false,
        },
    }
}

/// Unify `inner_pat` (pattern variables `0..inner_arity`, closed at root) against
/// `outer_sub` (a subterm of an outer LHS sitting under `outer_bdepth` enclosing
/// binders, whose pattern variables are `inner_arity..total_vars`).
///
/// Enclosing outer locals (`Pat::Local(ix)` with `ix >= bdepth` at internal
/// depth `bdepth`) may be captured by inner variables (`< inner_arity`) because
/// `inner` executes *inside* `outer`'s binders at runtime, whereas outer
/// variables (`>= inner_arity`) may never capture any local.
///
/// Forced dot-patterns (`Pat::Wild`) are deferred to Phase 2 after the non-wild
/// skeleton unifies: because `WildEqGuard` checks *definitional* equality at
/// runtime, syntactic non-unifiability at a `Wild` slot never proves `NoOverlap`
/// unless the substituted terms are provably apart (`pats_provably_apart`).
pub fn unify_pats_nested(
    inner_pat: &Pat,
    outer_sub: &Pat,
    total_vars: usize,
    inner_arity: usize,
    outer_bdepth: usize,
) -> PatUnify {
    let mut subst = vec![None; total_vars];
    let mut deferred: Vec<DeferredWild> = Vec::new();
    let step = unify_pat_in(
        inner_pat,
        outer_sub,
        &mut subst,
        0,
        0,
        inner_arity,
        outer_bdepth,
        &mut deferred,
    );
    match step {
        UnifyStep::Fail => return PatUnify::NoOverlap,
        UnifyStep::Ambiguous => return PatUnify::Ambiguous,
        UnifyStep::Ok => {}
    }

    // Phase 1 outer-variable escape check: a non-wild outer variable (`>= inner_arity`)
    // transitively referencing a free local cannot match at runtime.
    if outer_bdepth > 0 {
        for w in inner_arity..total_vars {
            if subst[w].is_some() {
                let resolved = apply_pat_subst_shifted(&Pat::Var(w), &subst, 0);
                if has_free_local(&resolved, 0) {
                    return PatUnify::NoOverlap;
                }
            }
        }
    }

    // Phase 2: resolve deferred `Pat::Wild` constraints conservatively.
    while let Some(dw) = deferred.pop() {
        let a_inst = apply_pat_subst_shifted(&dw.lhs, &subst, dw.bdepth);
        let b_inst = apply_pat_subst_shifted(&dw.rhs, &subst, dw.bdepth);
        if pats_provably_apart(&a_inst, &b_inst) {
            return PatUnify::NoOverlap;
        }
        let step2 = unify_pat_in(
            &dw.lhs,
            &dw.rhs,
            &mut subst,
            dw.depth,
            dw.bdepth,
            inner_arity,
            outer_bdepth,
            &mut deferred,
        );
        match step2 {
            UnifyStep::Ok => {}
            // Syntactic unification failure at a `Pat::Wild` slot does NOT rule out
            // definitional equality under `WildEqGuard` (e.g. Unit/Sigma/Void/PMCT eta).
            UnifyStep::Fail | UnifyStep::Ambiguous => return PatUnify::Ambiguous,
        }
    }

    if outer_bdepth > 0 {
        for w in inner_arity..total_vars {
            if subst[w].is_some() {
                let resolved = apply_pat_subst_shifted(&Pat::Var(w), &subst, 0);
                if has_free_local(&resolved, 0) {
                    return PatUnify::Ambiguous;
                }
            }
        }
    }

    PatUnify::Unified(subst)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UnifyStep {
    Ok,
    Fail,
    Ambiguous,
}

/// Shift all `Pat::Local(ix)` with `ix >= cutoff` by `delta`.
pub fn shift_pat_locals(p: &Pat, cutoff: usize, delta: isize) -> Pat {
    if delta == 0 {
        return p.clone();
    }
    match p {
        Pat::Local(ix) => {
            if *ix >= cutoff {
                Pat::Local((*ix as isize + delta) as usize)
            } else {
                Pat::Local(*ix)
            }
        }
        Pat::Wild {
            allowed_locals,
            orig,
        } => Pat::Wild {
            allowed_locals: allowed_locals.clone(),
            orig: Box::new(shift_pat_locals(orig, cutoff, delta)),
        },
        Pat::Var(_) | Pat::Sort(_) | Pat::Prim(_) => p.clone(),
        Pat::Pi { dom, cod } => Pat::Pi {
            dom: Box::new(shift_pat_locals(dom, cutoff, delta)),
            cod: Box::new(shift_pat_locals(cod, cutoff + 1, delta)),
        },
        Pat::Sigma { dom, cod } => Pat::Sigma {
            dom: Box::new(shift_pat_locals(dom, cutoff, delta)),
            cod: Box::new(shift_pat_locals(cod, cutoff + 1, delta)),
        },
        Pat::Lam(b) => Pat::Lam(Box::new(shift_pat_locals(b, cutoff + 1, delta))),
        Pat::Pair(a, b) => Pat::Pair(
            Box::new(shift_pat_locals(a, cutoff, delta)),
            Box::new(shift_pat_locals(b, cutoff, delta)),
        ),
        Pat::Fst(a) => Pat::Fst(Box::new(shift_pat_locals(a, cutoff, delta))),
        Pat::Snd(a) => Pat::Snd(Box::new(shift_pat_locals(a, cutoff, delta))),
        Pat::Either(a, b) => Pat::Either(
            Box::new(shift_pat_locals(a, cutoff, delta)),
            Box::new(shift_pat_locals(b, cutoff, delta)),
        ),
        Pat::Inl(a) => Pat::Inl(Box::new(shift_pat_locals(a, cutoff, delta))),
        Pat::Inr(a) => Pat::Inr(Box::new(shift_pat_locals(a, cutoff, delta))),
        Pat::Quotient(a, r) => Pat::Quotient(
            Box::new(shift_pat_locals(a, cutoff, delta)),
            Box::new(shift_pat_locals(r, cutoff, delta)),
        ),
        Pat::QuotMk(a) => Pat::QuotMk(Box::new(shift_pat_locals(a, cutoff, delta))),
        Pat::App(f, a) => Pat::App(
            Box::new(shift_pat_locals(f, cutoff, delta)),
            Box::new(shift_pat_locals(a, cutoff, delta)),
        ),
    }
}

/// Whether `p` contains a free local index strictly bound *inside* the current
/// unified subterm (`cutoff <= ix < cutoff + bdepth`, or any `ix >= cutoff`
/// when `outer_bdepth == 0`).
fn has_internal_free_local(p: &Pat, cutoff: usize, bdepth: usize, outer_bdepth: usize) -> bool {
    match p {
        Pat::Local(ix) => {
            *ix >= cutoff && (outer_bdepth == 0 || *ix < cutoff + bdepth)
        }
        Pat::Wild { orig, .. } => has_internal_free_local(orig, cutoff, bdepth, outer_bdepth),
        Pat::Var(_) | Pat::Sort(_) | Pat::Prim(_) => false,
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            has_internal_free_local(dom, cutoff, bdepth, outer_bdepth)
                || has_internal_free_local(cod, cutoff + 1, bdepth, outer_bdepth)
        }
        Pat::Lam(b) => has_internal_free_local(b, cutoff + 1, bdepth, outer_bdepth),
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            has_internal_free_local(a, cutoff, bdepth, outer_bdepth)
                || has_internal_free_local(b, cutoff, bdepth, outer_bdepth)
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) => {
            has_internal_free_local(a, cutoff, bdepth, outer_bdepth)
        }
    }
}

fn resolve_pat_var(p: &Pat, subst: &[Option<Pat>], bdepth: usize) -> Pat {
    let mut cur = p.clone();
    let mut resolved_from_subst = false;
    while let Pat::Var(v) = cur {
        if let Some(Some(next)) = subst.get(v) {
            cur = next.clone();
            resolved_from_subst = true;
        } else {
            break;
        }
    }
    if resolved_from_subst && bdepth > 0 {
        shift_pat_locals(&cur, 0, bdepth as isize)
    } else {
        cur
    }
}

fn occurs_pat_var(v: usize, p: &Pat, subst: &[Option<Pat>]) -> bool {
    match p {
        Pat::Var(w) => {
            if *w == v {
                true
            } else if let Some(Some(next)) = subst.get(*w) {
                occurs_pat_var(v, next, subst)
            } else {
                false
            }
        }
        Pat::Wild { .. } | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => false,
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            occurs_pat_var(v, dom, subst) || occurs_pat_var(v, cod, subst)
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            occurs_pat_var(v, a, subst) || occurs_pat_var(v, b, subst)
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            occurs_pat_var(v, a, subst)
        }
    }
}

/// Apply a `Pat` substitution (returned by `unify_pats`) to a `Pat`.
pub fn apply_pat_subst(p: &Pat, subst: &[Option<Pat>]) -> Pat {
    apply_pat_subst_shifted(p, subst, 0)
}

/// Apply a `Pat` substitution while shifting any enclosing `Pat::Local`s inside
/// substituted values by the binder depth `bdepth` accumulated within `p`.
pub fn apply_pat_subst_shifted(p: &Pat, subst: &[Option<Pat>], bdepth: usize) -> Pat {
    match p {
        Pat::Var(v) => {
            if let Some(Some(t)) = subst.get(*v) {
                let resolved = apply_pat_subst_shifted(t, subst, 0);
                shift_pat_locals(&resolved, 0, bdepth as isize)
            } else {
                Pat::Var(*v)
            }
        }
        Pat::Wild {
            allowed_locals,
            orig,
        } => Pat::Wild {
            allowed_locals: allowed_locals.clone(),
            orig: Box::new(apply_pat_subst_shifted(orig, subst, bdepth)),
        },
        Pat::Local(ix) => Pat::Local(*ix),
        Pat::Sort(s) => Pat::Sort(*s),
        Pat::Prim(pr) => Pat::Prim(*pr),
        Pat::Pi { dom, cod } => Pat::Pi {
            dom: Box::new(apply_pat_subst_shifted(dom, subst, bdepth)),
            cod: Box::new(apply_pat_subst_shifted(cod, subst, bdepth + 1)),
        },
        Pat::Sigma { dom, cod } => Pat::Sigma {
            dom: Box::new(apply_pat_subst_shifted(dom, subst, bdepth)),
            cod: Box::new(apply_pat_subst_shifted(cod, subst, bdepth + 1)),
        },
        Pat::Pair(a, b) => Pat::Pair(
            Box::new(apply_pat_subst_shifted(a, subst, bdepth)),
            Box::new(apply_pat_subst_shifted(b, subst, bdepth)),
        ),
        Pat::Fst(a) => Pat::Fst(Box::new(apply_pat_subst_shifted(a, subst, bdepth))),
        Pat::Snd(a) => Pat::Snd(Box::new(apply_pat_subst_shifted(a, subst, bdepth))),
        Pat::Either(a, b) => Pat::Either(
            Box::new(apply_pat_subst_shifted(a, subst, bdepth)),
            Box::new(apply_pat_subst_shifted(b, subst, bdepth)),
        ),
        Pat::Inl(a) => Pat::Inl(Box::new(apply_pat_subst_shifted(a, subst, bdepth))),
        Pat::Inr(b) => Pat::Inr(Box::new(apply_pat_subst_shifted(b, subst, bdepth))),
        Pat::Quotient(a, r) => Pat::Quotient(
            Box::new(apply_pat_subst_shifted(a, subst, bdepth)),
            Box::new(apply_pat_subst_shifted(r, subst, bdepth)),
        ),
        Pat::QuotMk(a) => Pat::QuotMk(Box::new(apply_pat_subst_shifted(a, subst, bdepth))),
        Pat::Lam(b) => Pat::Lam(Box::new(apply_pat_subst_shifted(b, subst, bdepth + 1))),
        Pat::App(f, a) => Pat::App(
            Box::new(apply_pat_subst_shifted(f, subst, bdepth)),
            Box::new(apply_pat_subst_shifted(a, subst, bdepth)),
        ),
    }
}

fn is_pat_neutral(p: &Pat) -> bool {
    matches!(
        p,
        Pat::Local(_) | Pat::App(_, _) | Pat::Fst(_) | Pat::Snd(_)
    ) || matches!(p, Pat::Prim(pr) if pr.is_callable_const())
}

fn pat_contains_wild(p: &Pat) -> bool {
    match p {
        Pat::Wild { .. } => true,
        Pat::Var(_) | Pat::Local(_) | Pat::Sort(_) | Pat::Prim(_) => false,
        Pat::Pi { dom, cod } | Pat::Sigma { dom, cod } => {
            pat_contains_wild(dom) || pat_contains_wild(cod)
        }
        Pat::Pair(a, b) | Pat::Either(a, b) | Pat::Quotient(a, b) | Pat::App(a, b) => {
            pat_contains_wild(a) || pat_contains_wild(b)
        }
        Pat::Fst(a) | Pat::Snd(a) | Pat::Inl(a) | Pat::Inr(a) | Pat::QuotMk(a) | Pat::Lam(a) => {
            pat_contains_wild(a)
        }
    }
}

fn unify_miller_with_body(
    v: usize,
    body: &Pat,
    subst: &mut [Option<Pat>],
    depth: usize,
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
    deferred: &mut Vec<DeferredWild>,
) -> UnifyStep {
    if pat_contains_wild(body) || has_free_local(body, 1) {
        return UnifyStep::Ambiguous;
    }
    let lam = Pat::Lam(Box::new(body.clone()));
    if let Pat::Var(rv) = resolve_pat_var(&Pat::Var(v), subst, bdepth) {
        if occurs_pat_var(rv, &lam, subst) {
            return UnifyStep::Ambiguous;
        }
    }
    unify_pat_in(
        &Pat::Var(v),
        &lam,
        subst,
        depth + 1,
        bdepth,
        inner_arity,
        outer_bdepth,
        deferred,
    )
}

fn unify_binder_body(
    b1: &Pat,
    b2: &Pat,
    subst: &mut [Option<Pat>],
    depth: usize,
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
    deferred: &mut Vec<DeferredWild>,
) -> UnifyStep {
    match (is_unary_miller_var(b1), is_unary_miller_var(b2)) {
        (Some(v1), Some(v2)) => unify_pat_in(
            &Pat::Var(v1),
            &Pat::Var(v2),
            subst,
            depth + 1,
            bdepth,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
        (Some(v1), None) => unify_miller_with_body(
            v1,
            b2,
            subst,
            depth,
            bdepth,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
        (None, Some(v2)) => unify_miller_with_body(
            v2,
            b1,
            subst,
            depth,
            bdepth,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
        (None, None) => unify_pat_in(
            b1,
            b2,
            subst,
            depth + 1,
            bdepth + 1,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
    }
}

fn bind_pat_var(
    v: usize,
    other: &Pat,
    subst: &mut [Option<Pat>],
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
) -> UnifyStep {
    if occurs_pat_var(v, other, subst) {
        return UnifyStep::Fail;
    }
    if v < inner_arity {
        if has_internal_free_local(other, 0, bdepth, outer_bdepth) {
            return UnifyStep::Fail;
        }
        let stored = if bdepth > 0 {
            shift_pat_locals(other, bdepth, -(bdepth as isize))
        } else {
            other.clone()
        };
        subst[v] = Some(stored);
        UnifyStep::Ok
    } else {
        if has_free_local(other, 0) {
            return UnifyStep::Fail;
        }
        subst[v] = Some(other.clone());
        UnifyStep::Ok
    }
}

fn pat_is_irrefutable_pair(p: &Pat) -> bool {
    match p {
        Pat::Pair(a, b) => pat_is_irrefutable_pair(a) && pat_is_irrefutable_pair(b),
        Pat::Var(_) | Pat::Wild { .. } | Pat::Prim(Prim::Pt) => true,
        _ => false,
    }
}

/// Test whether a nested `Pat::Lam` subterm can match a stuck neutral `neutral`
/// via Π-η in `match_pat_node` (peeling `k >= 1` leading lambdas and testing
/// `App(...App(shift(neutral, k), Local(k-1))..., Local(0))` against the body).
/// Irrefutable unary Miller patterns `\x. v x` bind `v := neutral` directly and
/// remain joinable (`Fail` / `NoOverlap`), as do rigid non-`App` bodies (such as
/// `\_. C -> D` or `\_. inr ()`) that cannot match stuck `App(neutral, s0)`.
fn nested_lam_eta_overlap(
    lam_pat: &Pat,
    neutral: &Pat,
    subst: &[Option<Pat>],
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
) -> UnifyStep {
    let mut k = 0usize;
    let mut body = lam_pat;
    while let Pat::Lam(inner) = body {
        k += 1;
        body = inner.as_ref();
    }
    if (k == 1 && is_unary_miller_var(body).is_some())
        || matches!(body, Pat::Wild { .. } | Pat::Prim(Prim::Pt))
    {
        return UnifyStep::Fail;
    }
    let mut eta_lhs = shift_pat_locals(neutral, 0, k as isize);
    for i in 0..k {
        eta_lhs = Pat::App(Box::new(eta_lhs), Box::new(Pat::Local(k - 1 - i)));
    }
    if matches!(body, Pat::Pair(_, _)) {
        return nested_pair_eta_overlap(body, &eta_lhs, subst, bdepth + k, inner_arity, outer_bdepth);
    }
    let mut local_subst = subst.to_vec();
    let mut local_deferred = Vec::new();
    let step = unify_pat_in(
        &eta_lhs,
        body,
        &mut local_subst,
        1,
        bdepth + k,
        inner_arity,
        outer_bdepth,
        &mut local_deferred,
    );
    match step {
        UnifyStep::Fail => UnifyStep::Fail,
        UnifyStep::Ambiguous => UnifyStep::Ambiguous,
        UnifyStep::Ok => {
            for w in inner_arity..local_subst.len() {
                if local_subst[w].is_some() {
                    let resolved = apply_pat_subst_shifted(&Pat::Var(w), &local_subst, 0);
                    if has_free_local(&resolved, 0) {
                        return UnifyStep::Fail;
                    }
                }
            }
            for dw in &local_deferred {
                let a_inst = apply_pat_subst_shifted(&dw.lhs, &local_subst, dw.bdepth);
                let b_inst = apply_pat_subst_shifted(&dw.rhs, &local_subst, dw.bdepth);
                if pats_provably_apart(&a_inst, &b_inst) {
                    return UnifyStep::Fail;
                }
            }
            UnifyStep::Ambiguous
        }
    }
}

/// Test whether a nested `Pat::Pair` subterm can match a stuck neutral `neutral`
/// via Σ-η in `match_pat_node` (`(fst neutral, snd neutral)`). Irrefutable pairs
/// of variables/wildcards/`()` remain joinable (`Fail` / `NoOverlap`).
fn nested_pair_eta_overlap(
    pair_pat: &Pat,
    neutral: &Pat,
    subst: &[Option<Pat>],
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
) -> UnifyStep {
    if pat_is_irrefutable_pair(pair_pat) {
        return UnifyStep::Fail;
    }
    let Pat::Pair(pa, pb) = pair_pat else {
        return UnifyStep::Fail;
    };
    let mut local_subst = subst.to_vec();
    let mut local_deferred = Vec::new();
    let fst_n = Pat::Fst(Box::new(neutral.clone()));
    let snd_n = Pat::Snd(Box::new(neutral.clone()));
    let s1 = unify_pat_in(
        &fst_n,
        pa,
        &mut local_subst,
        1,
        bdepth,
        inner_arity,
        outer_bdepth,
        &mut local_deferred,
    );
    if matches!(s1, UnifyStep::Fail) {
        return UnifyStep::Fail;
    }
    let s2 = unify_pat_in(
        &snd_n,
        pb,
        &mut local_subst,
        1,
        bdepth,
        inner_arity,
        outer_bdepth,
        &mut local_deferred,
    );
    if matches!(s2, UnifyStep::Fail) {
        return UnifyStep::Fail;
    }
    if matches!((s1, s2), (UnifyStep::Ok, UnifyStep::Ok)) && outer_bdepth > 0 {
        for w in inner_arity..local_subst.len() {
            if local_subst[w].is_some() {
                let resolved = apply_pat_subst_shifted(&Pat::Var(w), &local_subst, 0);
                if has_free_local(&resolved, 0) {
                    return UnifyStep::Fail;
                }
            }
        }
    }
    UnifyStep::Ambiguous
}

#[allow(clippy::too_many_arguments)]
fn unify_pat_in(
    p1: &Pat,
    p2: &Pat,
    subst: &mut [Option<Pat>],
    depth: usize,
    bdepth: usize,
    inner_arity: usize,
    outer_bdepth: usize,
    deferred: &mut Vec<DeferredWild>,
) -> UnifyStep {
    let a = resolve_pat_var(p1, subst, bdepth);
    let b = resolve_pat_var(p2, subst, bdepth);
    match (&a, &b) {
        // Conservative fail-closed guard for any remaining unary Miller pattern
        // `App(Var(v), Local(0))` against ANY pattern (including `Pat::Var` and
        // `Pat::Wild`, which would otherwise fail on `has_free_local` or
        // `Pat::Wild` deferral and falsely report `NoOverlap`).
        (m, _) | (_, m) if is_unary_miller_var(m).is_some() => UnifyStep::Ambiguous,
        // Defer `Pat::Wild` forced dot-patterns until after the non-wild skeleton
        // unifies so definitional `WildEqGuard` overlaps cannot be falsely dropped.
        (Pat::Wild { orig: o1, .. }, Pat::Wild { orig: o2, .. }) => {
            deferred.push(DeferredWild {
                lhs: (**o1).clone(),
                rhs: (**o2).clone(),
                depth,
                bdepth,
            });
            UnifyStep::Ok
        }
        (Pat::Wild { orig, .. }, other) => {
            deferred.push(DeferredWild {
                lhs: (**orig).clone(),
                rhs: other.clone(),
                depth,
                bdepth,
            });
            UnifyStep::Ok
        }
        (other, Pat::Wild { orig, .. }) => {
            deferred.push(DeferredWild {
                lhs: other.clone(),
                rhs: (**orig).clone(),
                depth,
                bdepth,
            });
            UnifyStep::Ok
        }
        (Pat::Var(v1), Pat::Var(v2)) if v1 == v2 => UnifyStep::Ok,
        // Always bind an inner var (`< inner_arity`) to an outer var (`>= inner_arity`)
        // so outer vars never transitively absorb enclosing outer locals.
        (Pat::Var(v1), Pat::Var(v2)) if *v1 >= inner_arity && *v2 < inner_arity => {
            bind_pat_var(*v2, &Pat::Var(*v1), subst, bdepth, inner_arity, outer_bdepth)
        }
        (Pat::Var(v), other) => {
            bind_pat_var(*v, other, subst, bdepth, inner_arity, outer_bdepth)
        }
        (other, Pat::Var(v)) => {
            bind_pat_var(*v, other, subst, bdepth, inner_arity, outer_bdepth)
        }
        (Pat::Local(i), Pat::Local(j)) => {
            if i == j {
                UnifyStep::Ok
            } else {
                UnifyStep::Fail
            }
        }
        (Pat::Prim(x), Pat::Prim(y)) => {
            if x == y {
                UnifyStep::Ok
            } else {
                UnifyStep::Fail
            }
        }
        (Pat::Sort(s1), Pat::Sort(s2)) => match (s1, s2) {
            (Sort::Star, Sort::Star) => UnifyStep::Ok,
            (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => {
                if m == n {
                    UnifyStep::Ok
                } else {
                    UnifyStep::Fail
                }
            }
            (Sort::Type(_), Sort::Type(_)) => UnifyStep::Ok,
            _ => UnifyStep::Fail,
        },
        (Pat::Pi { dom: d1, cod: c1 }, Pat::Pi { dom: d2, cod: c2 })
        | (Pat::Sigma { dom: d1, cod: c1 }, Pat::Sigma { dom: d2, cod: c2 }) => {
            match unify_pat_in(
                d1,
                d2,
                subst,
                depth + 1,
                bdepth,
                inner_arity,
                outer_bdepth,
                deferred,
            ) {
                UnifyStep::Ok => unify_binder_body(
                    c1,
                    c2,
                    subst,
                    depth,
                    bdepth,
                    inner_arity,
                    outer_bdepth,
                    deferred,
                ),
                other => other,
            }
        }
        (Pat::Pair(a1, b1), Pat::Pair(a2, b2))
        | (Pat::Either(a1, b1), Pat::Either(a2, b2))
        | (Pat::Quotient(a1, b1), Pat::Quotient(a2, b2))
        | (Pat::App(a1, b1), Pat::App(a2, b2)) => {
            match unify_pat_in(
                a1,
                a2,
                subst,
                depth + 1,
                bdepth,
                inner_arity,
                outer_bdepth,
                deferred,
            ) {
                UnifyStep::Ok => unify_pat_in(
                    b1,
                    b2,
                    subst,
                    depth + 1,
                    bdepth,
                    inner_arity,
                    outer_bdepth,
                    deferred,
                ),
                other => other,
            }
        }
        (Pat::Fst(x), Pat::Fst(y))
        | (Pat::Snd(x), Pat::Snd(y))
        | (Pat::Inl(x), Pat::Inl(y))
        | (Pat::Inr(x), Pat::Inr(y))
        | (Pat::QuotMk(x), Pat::QuotMk(y)) => unify_pat_in(
            x,
            y,
            subst,
            depth + 1,
            bdepth,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
        (Pat::Lam(x), Pat::Lam(y)) => unify_binder_body(
            x,
            y,
            subst,
            depth,
            bdepth,
            inner_arity,
            outer_bdepth,
            deferred,
        ),
        // Conservative fail-closed guards for η-overlaps between canonical constructors
        // (`Lam`, `Pair`, `()`) and stuck neutrals inside compound heads (`depth > 0`).
        // At `depth == 0` (proper-subterm comparison in `unify_pats_nested`), test
        // `Lam`/`Pair` directly via Π-η / Σ-η so refutable nested η-overlaps are caught
        // without falsely rejecting unrelated types or irrefutable slots; `()` at a
        // proper subterm binds no variables and matches every `Unit` WHNF joinably.
        (Pat::Lam(_), other) if is_pat_neutral(other) => {
            if depth > 0 {
                UnifyStep::Ambiguous
            } else {
                nested_lam_eta_overlap(&a, other, subst, bdepth, inner_arity, outer_bdepth)
            }
        }
        (other, Pat::Lam(_)) if is_pat_neutral(other) => {
            if depth > 0 {
                UnifyStep::Ambiguous
            } else {
                nested_lam_eta_overlap(&b, other, subst, bdepth, inner_arity, outer_bdepth)
            }
        }
        (Pat::Pair(_, _), other) if is_pat_neutral(other) => {
            if depth > 0 {
                UnifyStep::Ambiguous
            } else {
                nested_pair_eta_overlap(&a, other, subst, bdepth, inner_arity, outer_bdepth)
            }
        }
        (other, Pat::Pair(_, _)) if is_pat_neutral(other) => {
            if depth > 0 {
                UnifyStep::Ambiguous
            } else {
                nested_pair_eta_overlap(&b, other, subst, bdepth, inner_arity, outer_bdepth)
            }
        }
        (Pat::Prim(Prim::Pt), other) | (other, Pat::Prim(Prim::Pt))
            if depth > 0 && is_pat_neutral(other) =>
        {
            UnifyStep::Ambiguous
        }
        _ => UnifyStep::Fail,
    }
}

// ---------------------------------------------------------------------------
// RewriteRule & RewriteTable
// ---------------------------------------------------------------------------

/// Targeted runtime guard for a pattern variable whose theorem type narrows a
/// primitive's polymorphic `Type(?l)` family to a smaller concrete sort
/// (e.g. `A : *`, `B : A -> *`, or `A : Type0`).
#[derive(Debug, Clone)]
pub struct SortFamilyGuard {
    /// Pattern variable index `0..arity`.
    pub var: usize,
    /// Domain telescope types `doms[j]` quoted at `level = arity + j`.
    pub doms: Vec<Core>,
    /// Maximum allowed codomain sort (`Sort::Star` or concrete `Sort::Type(Const(n))`).
    pub max_sort: Sort,
}

/// How a pattern variable inside a lifted eta/irrelevance `Pat::Wild` subterm
/// (`Void`, `PMCT`-eta `Pi`, or compound `Unit`) is recovered at match time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EtaBind {
    /// Bind the variable to the matched value itself (sound at `bdepth == 0` when
    /// the variable's type is definitionally equal to the lifted irrelevant type).
    MatchedVal,
    /// Bind the variable to `()` (sound whenever the variable's type is `Unit`).
    UnitPt,
}

/// Targeted runtime guard verifying that a `Pat::Wild` occurrence matched at
/// runtime is definitionally equal to its original pattern `orig` (blocking
/// subsumption widening such as `* <: Type0` in `either_eta`'s motive, and
/// providing congruent type-directed matching for `Void`/`PMCT`/compound `Unit`
/// subpatterns).
#[derive(Debug, Clone)]
pub struct WildEqGuard {
    /// Types of the `allowed_locals` binders, each quoted at `level = arity + j`.
    pub allowed_local_tys: Vec<Core>,
    /// Original expected pattern quoted at `level = arity + allowed_locals.len()`.
    pub orig: Core,
    /// Expected type of `orig`, quoted at `level = arity + allowed_locals.len()`.
    pub orig_ty: Core,
    /// Optional bindings synthesized from irrelevant/singleton types at match time.
    pub eta_binds: Vec<(usize, EtaBind)>,
}

#[derive(Debug, Clone)]
pub struct RewriteRule {
    pub id: usize,
    /// Global def index of the justifying proven theorem.
    pub proof_global: usize,
    /// Human-readable name of the justifying theorem.
    pub proof_name: String,
    /// Unconstrained universe scheme variables quantified by the theorem.
    pub level_vars: Vec<u32>,
    /// Number of universally quantified term variables (`0..arity`).
    pub arity: usize,
    /// Normalized telescope variable types (`var_types[k]` is quoted at `level = k`).
    pub var_types: Vec<Core>,
    /// Normalized carrier type `T` of the Leibniz equation (quoted at `level = arity`).
    pub eq_ty: Core,
    /// O(1) dispatch head.
    pub head: RewriteHead,
    /// Trailing `App` spine length of `lhs` (`0` for `Fst`/`Snd`, `>= 1` for `Prim`/`ProjApp`).
    pub spine_arity: usize,
    /// Fully-normalized left-linear LHS pattern.
    pub lhs: Pat,
    /// Fully-normalized RHS template (quoted at `level = arity`, evaluated directly with `bindings`).
    pub rhs: Core,
    /// Targeted runtime sort guards (empty when every `Pat::Var`'s forced type
    /// statically subsumes into `var_types`).
    pub sort_guards: Vec<SortFamilyGuard>,
    /// Targeted runtime equality guards for every `Pat::Wild` occurrence (in
    /// deterministic preorder matching `match_pat_node`).
    pub wild_guards: Vec<WildEqGuard>,
}

impl RewriteRule {
    /// True when the rule is 100% statically verified with zero runtime guards
    /// and may fire directly inside untyped `EvalCtx::whnf_in`.
    pub fn is_unconditional(&self) -> bool {
        self.sort_guards.is_empty() && self.wild_guards.is_empty()
    }
}

#[derive(Debug, Clone, Default)]
pub struct RewriteTable {
    rules: Vec<RewriteRule>,
    by_head: HashMap<RewriteHead, Vec<usize>>,
    guarded_count: usize,
}

impl RewriteTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    pub fn has_guarded(&self) -> bool {
        self.guarded_count > 0
    }

    pub fn len(&self) -> usize {
        self.rules.len()
    }

    pub fn rules(&self) -> &[RewriteRule] {
        &self.rules
    }

    pub fn get(&self, id: usize) -> Option<&RewriteRule> {
        self.rules.get(id)
    }

    pub fn rules_for(&self, head: RewriteHead) -> &[usize] {
        self.by_head.get(&head).map(|v| v.as_slice()).unwrap_or(&[])
    }

    pub fn push(&mut self, mut rule: RewriteRule) -> usize {
        let id = self.rules.len();
        rule.id = id;
        let head = rule.head;
        if !rule.is_unconditional() {
            self.guarded_count += 1;
        }
        self.rules.push(rule);
        self.by_head.entry(head).or_default().push(id);
        id
    }

    /// Roll back the rewrite table to a prefix of `len` rules.
    pub fn truncate(&mut self, len: usize) {
        self.rules.truncate(len);
        self.guarded_count = self.rules.iter().filter(|r| !r.is_unconditional()).count();
        for ids in self.by_head.values_mut() {
            ids.retain(|&id| id < len);
        }
        self.by_head.retain(|_, ids| !ids.is_empty());
    }
}

// ---------------------------------------------------------------------------
// Binder-aware runtime matcher (called from `EvalCtx::whnf_in`)
// ---------------------------------------------------------------------------

fn is_callable_for_eta(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_) | Value::Global(_, _) | Value::App(_, _) | Value::Fst(_) | Value::Snd(_)
    ) || matches!(v, Value::Prim(p) if p.is_callable_const())
}

fn is_neutral_for_eta(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_) | Value::Global(_, _) | Value::App(_, _) | Value::Fst(_) | Value::Snd(_)
    )
}

fn val_eta_eq(a: &Value, b: &Value, depth: u32) -> bool {
    if depth == 0 {
        return false;
    }
    match (a, b) {
        (Value::Var(i), Value::Var(j)) => i == j,
        (Value::Global(g1, l1), Value::Global(g2, l2)) => g1 == g2 && l1 == l2,
        (Value::Prim(p1), Value::Prim(p2)) => p1 == p2,
        (Value::Sort(s1), Value::Sort(s2)) => s1 == s2,
        (Value::App(f1, a1), Value::App(f2, a2)) => {
            (Arc::ptr_eq(f1, f2) || val_eta_eq(f1, f2, depth - 1))
                && (Arc::ptr_eq(a1, a2) || val_eta_eq(a1, a2, depth - 1))
        }
        (Value::Fst(x), Value::Fst(y)) | (Value::Snd(x), Value::Snd(y)) => {
            Arc::ptr_eq(x, y) || val_eta_eq(x, y, depth - 1)
        }
        _ => false,
    }
}

/// Exact free-level check for sentinel variables (`l >= sentinel_base`): unlike
/// `meta::free_levels_value`, only inspects `Closure.env` slots actually
/// referenced by `Closure.term` (so unused captured sentinels inside `\_. (\z. z)`
/// do not spuriously fail the scope check).
fn mentions_sentinel_value(v: &Value, sentinel_base: usize) -> bool {
    mentions_forbidden_sentinel_value(v, sentinel_base, &[], &[])
}

fn mentions_sentinel_core(t: &Core, env: &Env, c: usize, sentinel_base: usize) -> bool {
    mentions_forbidden_sentinel_core(t, env, c, sentinel_base, &[], &[])
}

fn is_forbidden_sentinel(
    l: usize,
    sentinel_base: usize,
    local_sentinels: &[usize],
    allowed_locals: &[usize],
) -> bool {
    l >= sentinel_base
        && !allowed_locals
            .iter()
            .any(|&d| local_sentinels.get(d) == Some(&l))
}

fn mentions_forbidden_sentinel_value(
    v: &Value,
    sentinel_base: usize,
    local_sentinels: &[usize],
    allowed_locals: &[usize],
) -> bool {
    match v {
        Value::Var(l) => is_forbidden_sentinel(*l, sentinel_base, local_sentinels, allowed_locals),
        Value::Global(_, _) | Value::Sort(_) | Value::Prim(_) => false,
        Value::App(f, a) | Value::Pair(f, a) | Value::Either(f, a) | Value::Quotient(f, a) => {
            mentions_forbidden_sentinel_value(f, sentinel_base, local_sentinels, allowed_locals)
                || mentions_forbidden_sentinel_value(
                    a,
                    sentinel_base,
                    local_sentinels,
                    allowed_locals,
                )
        }
        Value::Pi { dom, cod, .. } | Value::Sigma { dom, cod, .. } => {
            mentions_forbidden_sentinel_value(dom, sentinel_base, local_sentinels, allowed_locals)
                || mentions_forbidden_sentinel_core(
                    &cod.term,
                    &cod.env,
                    0,
                    sentinel_base,
                    local_sentinels,
                    allowed_locals,
                )
        }
        Value::Lam { body, .. } => mentions_forbidden_sentinel_core(
            &body.term,
            &body.env,
            0,
            sentinel_base,
            local_sentinels,
            allowed_locals,
        ),
        Value::Inl(a) | Value::Inr(a) | Value::Fst(a) | Value::Snd(a) | Value::QuotMk(a) => {
            mentions_forbidden_sentinel_value(a, sentinel_base, local_sentinels, allowed_locals)
        }
        Value::Meta { spine, .. } => spine.iter().any(|e| {
            mentions_forbidden_sentinel_value(e, sentinel_base, local_sentinels, allowed_locals)
        }),
    }
}

fn mentions_forbidden_sentinel_core(
    t: &Core,
    env: &Env,
    c: usize,
    sentinel_base: usize,
    local_sentinels: &[usize],
    allowed_locals: &[usize],
) -> bool {
    match t {
        Core::Bound(ix) => {
            if *ix < c + 1 {
                return false;
            }
            let e = ix - c - 1;
            let Some(entry) = env.get_rev(e) else {
                return false;
            };
            mentions_forbidden_sentinel_value(
                entry,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }
        Core::Hole {
            spine: Some(sp), ..
        } => sp.iter().any(|e| {
            mentions_forbidden_sentinel_core(
                e,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }),
        Core::Hole { spine: None, .. } => env.iter().any(|e| {
            mentions_forbidden_sentinel_value(e, sentinel_base, local_sentinels, allowed_locals)
        }),
        Core::Global(_, _) | Core::Sort(_) | Core::Prim(_) => false,
        Core::Pi { dom, cod, .. } | Core::Sigma { dom, cod, .. } => {
            mentions_forbidden_sentinel_core(
                dom,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            ) || mentions_forbidden_sentinel_core(
                cod,
                env,
                c + 1,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Quotient(a, b)
        | Core::Ann(a, b) => {
            mentions_forbidden_sentinel_core(
                a,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            ) || mentions_forbidden_sentinel_core(
                b,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }
        Core::Inl(a) | Core::Inr(a) | Core::Fst(a) | Core::Snd(a) | Core::QuotMk(a) => {
            mentions_forbidden_sentinel_core(
                a,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }
        Core::Lam { body, .. } => mentions_forbidden_sentinel_core(
            body,
            env,
            c + 1,
            sentinel_base,
            local_sentinels,
            allowed_locals,
        ),
        Core::Let { ann, val, body, .. } => {
            ann.as_ref().is_some_and(|a| {
                mentions_forbidden_sentinel_core(
                    a,
                    env,
                    c,
                    sentinel_base,
                    local_sentinels,
                    allowed_locals,
                )
            }) || mentions_forbidden_sentinel_core(
                val,
                env,
                c,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            ) || mentions_forbidden_sentinel_core(
                body,
                env,
                c + 1,
                sentinel_base,
                local_sentinels,
                allowed_locals,
            )
        }
    }
}

/// Captured bindings and wildcard subterms from a syntactic match of a
/// `RewriteRule` (used by `ConvCtx` to validate targeted runtime guards before
/// instantiating `rule.rhs`).
pub(super) struct RuleMatchCapture {
    pub bindings: Vec<Value>,
    pub level_map: HashMap<u32, Level>,
    /// One entry per `Pat::Wild` in preorder: `(matched_val, captured_allowed_sentinel_levels)`.
    pub wild_captures: Vec<(Value, Vec<usize>)>,
    /// Next fresh sentinel level strictly above every free level in the target and captures.
    pub next_sentinel: usize,
}

/// Try syntactically matching `rule` against an already-WHNF'd stuck neutral
/// `target_root`, returning captured bindings and wildcard subterms.
/// `min_sentinel_base` ensures generated sentinels sit strictly above both the
/// target's free levels and any ambient context `level`.
pub(super) fn try_match_rule_capture(
    rule: &RewriteRule,
    target_root: &Value,
    min_sentinel_base: usize,
    ctx: &mut EvalCtx<'_>,
    depth: u32,
) -> Result<Option<RuleMatchCapture>, EvalError> {
    if depth == 0 {
        return Err(EvalError {
            msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                .to_string(),
        });
    }
    let mut ls = Vec::new();
    free_levels_value(target_root, &mut ls);
    let sentinel_base = ls
        .into_iter()
        .max()
        .map(|l| l + 1)
        .unwrap_or(0)
        .max(min_sentinel_base);
    let mut next_sentinel = sentinel_base;
    let mut local_sentinels: Vec<usize> = Vec::new();
    let mut bindings: Vec<Option<Value>> = vec![None; rule.arity];
    let mut level_map: HashMap<u32, Level> = HashMap::new();
    let mut wild_captures: Vec<(Value, Vec<usize>)> = Vec::with_capacity(rule.wild_guards.len());

    let matched = match_pat_node(
        rule,
        &rule.lhs,
        target_root,
        false, // root is already in WHNF — do NOT re-enter `whnf_in` on it!
        ctx,
        depth - 1,
        sentinel_base,
        &mut next_sentinel,
        &mut local_sentinels,
        &mut bindings,
        &mut level_map,
        &mut wild_captures,
    )?;
    if !matched {
        return Ok(None);
    }

    let mut resolved_bindings = Vec::with_capacity(rule.arity);
    for slot in bindings {
        let Some(v) = slot else {
            return Ok(None);
        };
        resolved_bindings.push(v);
    }

    Ok(Some(RuleMatchCapture {
        bindings: resolved_bindings,
        level_map,
        wild_captures,
        next_sentinel,
    }))
}

/// Evaluate `rule.rhs` from a validated `RuleMatchCapture`.
pub(super) fn eval_rule_rhs(
    rule: &RewriteRule,
    cap: &RuleMatchCapture,
    ctx: &mut EvalCtx<'_>,
    depth: u32,
) -> Result<Value, EvalError> {
    if depth == 0 {
        return Err(EvalError {
            msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                .to_string(),
        });
    }
    let env: Env = cap.bindings.iter().cloned().collect();
    ctx.spend()?;
    if cap.level_map.is_empty() {
        ctx.eval_in(&rule.rhs, &env, depth - 1)
    } else {
        let rhs_inst = subst_level_core(&rule.rhs, &cap.level_map);
        ctx.eval_in(&rhs_inst, &env, depth - 1)
    }
}

/// Try matching an *unconditional* `rule` against an already-WHNF'd stuck
/// neutral `target_root` (without re-calling `whnf_in` on `target_root` itself
/// to avoid self-re-entry). Guarded rules are skipped here and handled in
/// `ConvCtx::norm_for_conv`.
pub(super) fn try_match_rule(
    rule: &RewriteRule,
    target_root: &Value,
    ctx: &mut EvalCtx<'_>,
    depth: u32,
) -> Result<Option<Value>, EvalError> {
    if !rule.is_unconditional() {
        return Ok(None);
    }
    let Some(cap) = try_match_rule_capture(rule, target_root, 0, ctx, depth)? else {
        return Ok(None);
    };
    Ok(Some(eval_rule_rhs(rule, &cap, ctx, depth)?))
}

#[allow(clippy::too_many_arguments)]
fn match_pat_node(
    rule: &RewriteRule,
    pat: &Pat,
    val: &Value,
    need_whnf: bool,
    ctx: &mut EvalCtx<'_>,
    depth: u32,
    sentinel_base: usize,
    next_sentinel: &mut usize,
    local_sentinels: &mut Vec<usize>,
    bindings: &mut [Option<Value>],
    level_map: &mut HashMap<u32, Level>,
    wild_captures: &mut Vec<(Value, Vec<usize>)>,
) -> Result<bool, EvalError> {
    if depth == 0 {
        return Err(EvalError {
            msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)"
                .to_string(),
        });
    }

    if let Pat::Var(v) = pat {
        // Resolve an already-assigned Meta at head without forcing WHNF on arbitrary terms.
        let resolved;
        let val_ref = if let Value::Meta { id, spine, .. } = val {
            if let Some(r) = (ctx.metas)(*id, spine) {
                resolved = r;
                &resolved
            } else {
                val
            }
        } else {
            val
        };
        // Scope check: captured value must not actually reference any local sentinel binder.
        if mentions_sentinel_value(val_ref, sentinel_base) {
            return Ok(false);
        }
        bindings[*v] = Some(val_ref.clone());
        return Ok(true);
    }

    if let Pat::Wild { allowed_locals, .. } = pat {
        // Resolve an already-assigned Meta at head without forcing WHNF on arbitrary terms.
        let resolved;
        let val_ref = if let Value::Meta { id, spine, .. } = val {
            if let Some(r) = (ctx.metas)(*id, spine) {
                resolved = r;
                &resolved
            } else {
                return Ok(false);
            }
        } else {
            val
        };
        // Scope guard: forced dot-pattern must not reference forbidden local sentinels.
        if mentions_forbidden_sentinel_value(
            val_ref,
            sentinel_base,
            local_sentinels,
            allowed_locals,
        ) {
            return Ok(false);
        }
        let mut cap_sentinels = Vec::with_capacity(allowed_locals.len());
        for &d in allowed_locals {
            let Some(&s_lvl) = local_sentinels.get(d) else {
                return Ok(false);
            };
            cap_sentinels.push(s_lvl);
        }
        let guard_idx = wild_captures.len();
        if let Some(guard) = rule.wild_guards.get(guard_idx) {
            for &(var_k, bind_kind) in &guard.eta_binds {
                match bind_kind {
                    EtaBind::MatchedVal => {
                        if mentions_sentinel_value(val_ref, sentinel_base) {
                            return Ok(false);
                        }
                        bindings[var_k] = Some(val_ref.clone());
                    }
                    EtaBind::UnitPt => {
                        bindings[var_k] = Some(Value::Prim(Prim::Pt));
                    }
                }
            }
        }
        wild_captures.push((val_ref.clone(), cap_sentinels));
        return Ok(true);
    }

    let w_owned;
    let w: &Value = if need_whnf {
        w_owned = ctx.whnf_in(val, depth - 1)?;
        &w_owned
    } else {
        val
    };

    // Unsolved metavariables never match structural pattern constructors.
    if matches!(w, Value::Meta { .. }) {
        return Ok(false);
    }

    match (pat, w) {
        (Pat::Local(ix), Value::Var(l)) => {
            Ok(*ix < local_sentinels.len()
                && local_sentinels[local_sentinels.len() - 1 - *ix] == *l)
        }
        (Pat::Prim(p1), Value::Prim(p2)) => Ok(p1 == p2),
        // Unit-eta: any stuck neutral at a `Unit` position (`Pat::Prim(Prim::Pt)`)
        // is definitionally equal to `()`, preserving congruence `u ≡ () ⟹ F u ≡ F ()`.
        (Pat::Prim(Prim::Pt), other) if is_neutral_for_eta(other) => Ok(true),
        (Pat::Sort(ps), Value::Sort(vs)) => match (ps, vs) {
            (Sort::Star, Sort::Star) => Ok(true),
            (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => Ok(m == n),
            (Sort::Type(Level::Var(u)), Sort::Type(vl)) if rule.level_vars.contains(u) => {
                if let Some(&existing) = level_map.get(u) {
                    Ok(existing == *vl)
                } else {
                    level_map.insert(*u, *vl);
                    Ok(true)
                }
            }
            (Sort::Type(pl), Sort::Type(vl)) => Ok(pl == vl),
            _ => Ok(false),
        },
        (Pat::App(pf, pa), Value::App(vf, va)) => {
            // Note: `vf` of a root `Value::App` is already WHNF'd, while `va` may not be.
            if !match_pat_node(
                rule,
                pf,
                vf,
                need_whnf,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )? {
                return Ok(false);
            }
            match_pat_node(
                rule,
                pa,
                va,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )
        }
        (Pat::Pair(pa, pb), Value::Pair(va, vb))
        | (Pat::Either(pa, pb), Value::Either(va, vb))
        | (Pat::Quotient(pa, pb), Value::Quotient(va, vb)) => {
            if !match_pat_node(
                rule,
                pa,
                va,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )? {
                return Ok(false);
            }
            match_pat_node(
                rule,
                pb,
                vb,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )
        }
        // Sigma-eta: any stuck neutral at a `Sigma` position matches `(pa, pb)`
        // by eta-expanding to `(fst other, snd other)`.
        (Pat::Pair(pa, pb), other) if is_neutral_for_eta(other) => {
            let fst_v = Value::Fst(Arc::new(other.clone()));
            let snd_v = Value::Snd(Arc::new(other.clone()));
            if !match_pat_node(
                rule,
                pa,
                &fst_v,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )? {
                return Ok(false);
            }
            match_pat_node(
                rule,
                pb,
                &snd_v,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )
        }
        // Reverse Sigma-eta contraction: `(fst p, snd p)` matches a non-`Pair`
        // pattern against `p` when both projections target the same neutral `p`.
        (other_pat, Value::Pair(va, vb)) if !matches!(other_pat, Pat::Pair(_, _)) => {
            let fa = ctx.whnf_in(va, depth - 1)?;
            let sb = ctx.whnf_in(vb, depth - 1)?;
            if let (Value::Fst(p1), Value::Snd(p2)) = (fa, sb) {
                if val_eta_eq(&p1, &p2, 16) {
                    return match_pat_node(
                        rule,
                        other_pat,
                        &p1,
                        true,
                        ctx,
                        depth - 1,
                        sentinel_base,
                        next_sentinel,
                        local_sentinels,
                        bindings,
                        level_map,
                        wild_captures,
                    );
                }
            }
            Ok(false)
        }
        (Pat::Fst(p), Value::Fst(v))
        | (Pat::Snd(p), Value::Snd(v))
        | (Pat::Inl(p), Value::Inl(v))
        | (Pat::Inr(p), Value::Inr(v))
        | (Pat::QuotMk(p), Value::QuotMk(v)) => match_pat_node(
            rule,
            p,
            v,
            true,
            ctx,
            depth - 1,
            sentinel_base,
            next_sentinel,
            local_sentinels,
            bindings,
            level_map,
            wild_captures,
        ),
        (Pat::Lam(pbody), Value::Lam { body, .. }) => {
            if let Some(v) = is_unary_miller_var(pbody) {
                if mentions_sentinel_core(&body.term, &body.env, 0, sentinel_base) {
                    return Ok(false);
                }
                bindings[v] = Some(Value::Lam {
                    name: "_".to_string(),
                    body: body.clone(),
                });
                return Ok(true);
            }
            let s_lvl = *next_sentinel;
            *next_sentinel += 1;
            let vbody = ctx.apply_closure(body, Value::Var(s_lvl), depth - 1)?;
            local_sentinels.push(s_lvl);
            let res = match_pat_node(
                rule,
                pbody,
                &vbody,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            );
            local_sentinels.pop();
            res
        }
        (Pat::Lam(pbody), other) if is_callable_for_eta(other) => {
            if let Some(v) = is_unary_miller_var(pbody) {
                if mentions_sentinel_value(other, sentinel_base) {
                    return Ok(false);
                }
                bindings[v] = Some(other.clone());
                return Ok(true);
            }
            let s_lvl = *next_sentinel;
            *next_sentinel += 1;
            let vbody = ctx.do_apply(other.clone(), Value::Var(s_lvl), depth - 1)?;
            local_sentinels.push(s_lvl);
            let res = match_pat_node(
                rule,
                pbody,
                &vbody,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            );
            local_sentinels.pop();
            res
        }
        (
            Pat::Pi { dom: pd, cod: pc },
            Value::Pi {
                dom: vd, cod: vc, ..
            },
        )
        | (
            Pat::Sigma { dom: pd, cod: pc },
            Value::Sigma {
                dom: vd, cod: vc, ..
            },
        ) => {
            if !match_pat_node(
                rule,
                pd,
                vd,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            )? {
                return Ok(false);
            }
            if let Some(v) = is_unary_miller_var(pc) {
                if mentions_sentinel_core(&vc.term, &vc.env, 0, sentinel_base) {
                    return Ok(false);
                }
                bindings[v] = Some(Value::Lam {
                    name: "_".to_string(),
                    body: vc.clone(),
                });
                return Ok(true);
            }
            let s_lvl = *next_sentinel;
            *next_sentinel += 1;
            let vcod = ctx.apply_closure(vc, Value::Var(s_lvl), depth - 1)?;
            local_sentinels.push(s_lvl);
            let res = match_pat_node(
                rule,
                pc,
                &vcod,
                true,
                ctx,
                depth - 1,
                sentinel_base,
                next_sentinel,
                local_sentinels,
                bindings,
                level_map,
                wild_captures,
            );
            local_sentinels.pop();
            res
        }
        _ => Ok(false),
    }
}
