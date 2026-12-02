//! De Bruijn core terms, runtime values, closures, evaluation and quoting.
//!
//! Indexing conventions (the usual NbE split):
//! - [`Core`] uses de Bruijn *indices* (`Bound(0)` = nearest binder).
//! - [`Value`] uses de Bruijn *levels* (`Var(0)` = outermost).
//! - [`Env`] is a stack of values indexed by level.
//!
//! Globals (`Global(i)`) refer to top-level `def`s by source order. They are
//! neutral until unfolded by `whnf` (only backwards references exist, so
//! unfolding terminates modulo object-level divergence, which is cut off by
//! [`FUEL_LIMIT`]).
//!
//! Sorts: `*` (impredicative bottom) and `Type(l)` levels (`Type(0)` concrete
//! as `Type0`, ambiguous surface `Type` elaborating to a fresh level variable).
//! `* : Type(0)`; `Type(n) : Type(n + 1)`; cumulativity goes up. See
//! `levels.rs` for constraints and `check.rs` for the Pi rule.

use std::collections::HashMap;
use std::fmt;
use crate::levels::{Constraint, Level, Rel};

use crate::lexer::Span;
use crate::meta::{contains_meta, free_levels_value};

/// Evaluation fuel: bounds beta/delta steps so diverging terms (e.g.
/// `(\x. x x) (\x. x x)`) become errors instead of hangs. Calibrated at
/// 100k (not 20k): conversion walks unfolded proof terms with a shared
/// budget, and `nat_ind`/`funext`-scale chains (nested transports through
/// delta-unfolded globals) legitimately need tens of thousands of steps —
/// verified by `nat_ind_stuck_at_sound`, which exhausts 20k but settles
/// well under 100k. Raised to 400k after `examples/afsnat.sig`: AFS-style
/// subtype certificates (`limSucc`-shaped Σ-pairs unfolding inside
/// Leibniz-path types against abstract variables) peak just under 150k
/// steps for one conversion, and chained derivations multiply that.
/// Diverging terms still error, only slightly later (steps are
/// microseconds; the depth cap, not fuel, guards the stack).
pub const FUEL_LIMIT: u32 = 400_000;
/// Nesting-depth cap for evaluation (threaded functionally: each nested call
/// gets `depth - 1`, so no decrement discipline can leak). Bounds Rust-stack
/// use no matter what the step budget allows: depth and work are capped
/// independently, and deep-but-shallow-nesting computation is unaffected.
/// Calibrated for small host stacks (Windows main thread is ~1MB in debug
/// builds with fat frames): whatever nesting survives a diverging probe
/// cleanly also bounds legitimate code, which nests far shallower.
pub const EVAL_DEPTH_LIMIT: u32 = 256;
/// Structural recursion cap for conversion/quote.
pub const DEPTH_LIMIT: u32 = 200;

// ---------------------------------------------------------------------------
// Sorts
// ---------------------------------------------------------------------------

/// The sorts. `Star` (`*`) is the impredicative bottom; `Type(l)` is level
/// `l` of a predicative-in-the-large hierarchy (`Type0`, `Type1`, ... and
/// inference variables from bare surface `Type`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Star,
    Type(Level),
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Star => write!(f, "*"),
            Sort::Type(Level::Const(0)) => write!(f, "Type0"),
            Sort::Type(Level::Const(n)) => write!(f, "Type{n}"),
            Sort::Type(Level::Var(a)) => write!(f, "Type(?{a})"),
        }
    }
}

// ---------------------------------------------------------------------------
// Core terms (de Bruijn indices)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Core {
    Bound(usize),
    /// Global use with an explicit universe instance: `inst` assigns the
    /// global's scheme variables (in scheme order — see `check.rs`).
    Global(usize, Vec<Level>),
    Sort(Sort),
    /// Empty type (no constructors). `Void : *`.
    Void,
    /// Vacuous eliminator, `absurd : (A:*) -> Void -> A`. Primitive constant:
    /// underivable by design (no case to split on). Applications stay stuck
    /// (no iota rule needed — no canonical scrutinee can exist).
    Absurd,
    Pi { name: String, dom: Box<Core>, cod: Box<Core> },
    /// Dependent pair type `(x : A) and B` (cod under binder). Non-dependent
    /// `A and B` uses `"_"`. Formation is PREDICATIVE (see `check.rs`).
    Sigma { name: String, dom: Box<Core>, cod: Box<Core> },
    /// Pair value `(a, b)` (checked against Sigma types only; unlike
    /// `and`, it never forms a type — see `check.rs`).
    Pair(Box<Core>, Box<Core>),
    /// Projections (term formers, so their types come from the scrutinee).
    Fst(Box<Core>),
    Snd(Box<Core>),
    /// Dependent eliminator `sig_rect : (A:*) -> (B:A->*) -> (P:SigmaAB->*)
    /// -> ((a:A) -> (b:B a) -> P (a,b)) -> (p:SigmaAB) -> P p` (primitive
    /// constant, like `Absurd`: all args explicit, iota in `do_apply`).
    SigRect,
    /// Non-dependent sum type `A or B` (predicative formation, like Sigma).
    Either(Box<Core>, Box<Core>),
    /// Left / right injection (check-only against a known sum, like pairs).
    Inl(Box<Core>),
    Inr(Box<Core>),
    /// Sum eliminator `either_rect : (A:*) -> (B:*) -> (P:(A or B -> *))
    /// -> ((a:A) -> P (inl a)) -> ((b:B) -> P (inr b)) -> (e:A or B) -> P e`.
    EitherRect,
    /// Quotient type former `Quot A R` (predicative formation, like sums:
    /// lives at the max of its parts' levels).
    Quotient(Box<Core>, Box<Core>),
    /// Quotient introduction `quot_mk a` (check-only against a known
    /// quotient, like injections).
    QuotMk(Box<Core>),
    /// Quotient eliminator (primitive constant; iota in `do_apply`).
    QuotLift,
    /// Dependent quotient eliminator (primitive constant; iota in `do_apply`).
    QuotInd,
    /// Soundness axiom (stuck-neutral primitive constant, like `Absurd`:
    /// `quot_sound A R a b h : path-enc (Quot A R) (mk a) (mk b)` — no iota).
    QuotSound,
    /// One-element type (`Unit : *`).
    Unit,
    /// Its sole value `()`.
    Pt,
    /// Unit eliminator `unit_rect : (P:(Unit -> *)) -> P () -> (u:Unit) -> P u`.
    UnitRect,
    /// Well-founded trees `W : (A:*) -> (B:(A -> *)) -> *` (primitive).
    W,
    /// Introduction `sup` (all args explicit; iota lives with `w_rect`).
    Sup,
    /// W eliminator (primitive constant; iota needs an environment — see
    /// `w_rect_env_redex` — so it fires in `eval`, not `do_apply`).
    WRect,
    Lam { name: String, body: Box<Core> },
    App(Box<Core>, Box<Core>),
    Let { name: String, ann: Option<Box<Core>>, val: Box<Core>, body: Box<Core> },
    /// `(e : T)`. Preserved for pretty-printing; evaluation ignores the type.
    Ann(Box<Core>, Box<Core>),
    /// A surface `_` hole. Scoped once (the `id` is globally unique, minted
    /// from the checker's hole supply); evaluation snapshots the environment
    /// into a [`Value::Meta`], and elaboration resolves the id to at most one
    /// metavariable per definition (see `check.rs`).
    Hole { id: u32, span: Span },
}

impl Core {
    pub fn app(f: Core, a: Core) -> Self {
        Core::App(Box::new(f), Box::new(a))
    }
}

// ---------------------------------------------------------------------------
// Values (de Bruijn levels) + closures
// ---------------------------------------------------------------------------

/// Environment: value for each level (index == level).
pub type Env = Vec<Value>;

#[derive(Debug, Clone)]
pub struct Closure {
    pub env: Env,
    pub term: Box<Core>,
}

/// Callback for resolving assigned metavariables on the fly during
/// evaluation/whnf/conversion. Returns `None` if unsolved or unknown.
pub type MetaLookup<'a> = &'a dyn Fn(u32, &[Value]) -> Option<Value>;

pub fn no_metas(_id: u32, _spine: &[Value]) -> Option<Value> {
    None
}

impl Closure {
    pub fn new(env: Env, term: Core) -> Self {
        Self { env, term: Box::new(term) }
    }
    /// Beta-step with fuel: every closure application consumes one unit, so
    /// diverging terms (e.g. `(\x. x x) (\x. x x)`) exhaust fuel instead of
    /// overflowing the host stack. Nested calls share the budget; each
    /// top-level [`eval_m`]/[`Closure::apply_m`] call starts a fresh one, so one
    /// diverging subterm cannot starve unrelated checking.
    pub fn apply_m(&self, arg: Value, globals: &GlobalVals, metas: MetaLookup<'_>) -> Result<Value, EvalError> {
        let mut fuel = FUEL_LIMIT;
        self.apply_in(arg, globals, metas, &mut fuel, EVAL_DEPTH_LIMIT)
    }
    fn apply_in(&self, arg: Value, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32, depth: u32) -> Result<Value, EvalError> {
        if *fuel == 0 {
            return Err(EvalError { msg: "evaluation fuel exhausted (possibly diverging term)".to_string() });
        }
        if depth == 0 {
            return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
        }
        *fuel -= 1;
        let mut env = self.env.clone();
        env.push(arg);
        eval_in(&self.term, &env, globals, metas, fuel, depth - 1)
    }
}

#[derive(Debug, Clone)]
pub enum Value {
    Var(usize),
    /// Stuck global use (unfolds in `whnf` by instantiating the stored
    /// scheme value with `inst`).
    Global(usize, Vec<Level>),
    Sort(Sort),
    Void,
    /// Stuck eliminator constant (never unfolds; applications of it are
    /// neutral — there is no canonical `Void` value to reduce against).
    Absurd,
    Pi { name: String, dom: Box<Value>, cod: Closure },
    Sigma { name: String, dom: Box<Value>, cod: Closure },
    Pair(Box<Value>, Box<Value>),
    /// Stuck projections (iota fires in `eval`/`whnf` when the scrutinee is
    /// a `Pair`; otherwise neutral).
    Fst(Box<Value>),
    Snd(Box<Value>),
    /// Stuck eliminator constant (iota fires in `do_apply` on a complete
    /// `sig_rect A B P f (a, b)` redex; otherwise neutral, like `Absurd`).
    SigRect,
    /// Sum type (predicative; both sides ordinary values).
    Either(Box<Value>, Box<Value>),
    /// Canonical injections (no reduction: introduction forms).
    Inl(Box<Value>),
    Inr(Box<Value>),
    /// Stuck sum-eliminator constant (iota on complete
    /// `either_rect A B P f g (inl a | inr b)` redexes; else neutral).
    EitherRect,
    /// Quotient type (predicative; parts ordinary values).
    Quotient(Box<Value>, Box<Value>),
    /// Canonical quotient introduction (no reduction: introduction form).
    QuotMk(Box<Value>),
    /// Stuck quotient-eliminator constant (iota on complete
    /// `quot_lift A R B f h (quot_mk a)` redexes; else neutral).
    QuotLift,
    /// Stuck dependent quotient-eliminator constant (iota on complete
    /// `quot_ind A R P f coh (quot_mk a)` redexes; else neutral).
    QuotInd,
    /// Stuck soundness-axiom constant (never unfolds; applications neutral —
    /// there is no canonical `R`-proof shape to reduce against, like `Absurd`).
    QuotSound,
    /// One-element type value.
    Unit,
    /// Its sole value (canonical; no reduction).
    Pt,
    /// Stuck unit-eliminator constant (iota on `unit_rect P b ()`; else neutral).
    UnitRect,
    /// Stuck W-type former (applied `W A B` is a type; see `check.rs`).
    W,
    /// Stuck W introduction (canonical tree once fully applied).
    Sup,
    /// Stuck W eliminator (iota needs an environment — see
    /// `w_rect_env_redex` — so unlike the other eliminators it never fires
    /// in `do_apply`/`whnf`, only in `eval`).
    WRect,
    Lam { name: String, body: Closure },
    App(Box<Value>, Box<Value>),
    /// An unsolved elaboration hole: `id` matches the [`Core::Hole`] it was
    /// elaborated from, `span` locates the surface `_` for error messages,
    /// and `spine` snapshots the environment at elaboration (levels are
    /// absolute, so the snapshot stays meaningful wherever checking goes —
    /// same convention as [`Closure`]). Stuck everywhere (no iota, no delta):
    /// solving happens in the checker's unification, never here.
    Meta { id: u32, span: Span, spine: Vec<Value> },
}

#[derive(Debug, Clone)]
pub struct EvalError {
    pub msg: String,
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "evaluation error: {}", self.msg)
    }
}

impl std::error::Error for EvalError {}

/// Values of already-checked globals, by def index. `None` = failed/unknown
/// (never unfolded; referencing one is a scope/check error raised earlier).
#[derive(Debug, Clone, Default)]
pub struct GlobalVals {
    vals: Vec<Option<GlobalDef>>,
}

/// One global definition: its value plus its scheme level-variables in
/// instance order, so `Global(g, inst)` unfolds by substituting `inst`.
#[derive(Debug, Clone)]
pub struct GlobalDef {
    pub value: Value,
    pub ty: Value,
    pub levels: Vec<u32>,
}

impl GlobalVals {
    pub fn new() -> Self {
        Self { vals: Vec::new() }
    }
    pub fn push(&mut self, v: Option<GlobalDef>) {
        self.vals.push(v);
    }
    pub fn get(&self, ix: usize) -> Option<&Option<GlobalDef>> {
        self.vals.get(ix)
    }
    pub fn type_of(&self, ix: usize, inst: &[Level]) -> Option<Value> {
        let def = self.get(ix)?.as_ref()?;
        if def.levels.len() != inst.len() {
            return None;
        }
        let m: HashMap<u32, Level> =
            def.levels.iter().copied().zip(inst.iter().copied()).collect();
        Some(subst_level_value(&def.ty, &m))
    }
    #[allow(dead_code)]
    pub fn len(&self) -> usize {
        self.vals.len()
    }
}

/// Unfold `Global(g, inst)`: substitute the instance for the scheme variables
/// in the stored value. `None` = unknown/failed global or arity mismatch —
/// evaluation stays stuck (never fails on stuck terms); the checker rejects
/// mismatches with a clean error when inferring the same node.
fn unfold_global(g: usize, inst: &[Level], globals: &GlobalVals) -> Option<Value> {
    let def = globals.get(g)?.as_ref()?;
    if def.levels.len() != inst.len() {
        return None;
    }
    let m: HashMap<u32, Level> =
        def.levels.iter().copied().zip(inst.iter().copied()).collect();
    Some(subst_level_value(&def.value, &m))
}

// ---------------------------------------------------------------------------
// Evaluation (weak-head, closure-based)
// ---------------------------------------------------------------------------

fn lookup(env: &Env, ix: usize) -> Result<Value, EvalError> {
    if ix >= env.len() {
        return Err(EvalError { msg: format!("stuck de Bruijn index {ix} (env size {})", env.len()) });
    }
    Ok(env[env.len() - 1 - ix].clone())
}

pub fn eval(term: &Core, env: &Env, globals: &GlobalVals) -> Result<Value, EvalError> {
    eval_m(term, env, globals, &no_metas)
}

pub fn eval_m(term: &Core, env: &Env, globals: &GlobalVals, metas: MetaLookup<'_>) -> Result<Value, EvalError> {
    let mut fuel = FUEL_LIMIT;
    eval_in(term, env, globals, metas, &mut fuel, EVAL_DEPTH_LIMIT)
}

fn eval_in(term: &Core, env: &Env, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32, depth: u32) -> Result<Value, EvalError> {
    // Depth is threaded functionally (each nested call gets `depth - 1`),
    // so the cap cannot leak: exceeding it is always a clean error.
    if depth == 0 {
        return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
    }
    // Structural recursion over the finite term; every potentially looping
    // step (beta via `apply`, iota below, delta via `whnf`) spends fuel, so
    // `eval` always terminates — with `EvalError`, never host-stack overflow.
    match term {
        Core::Bound(ix) => lookup(env, *ix),
        Core::Global(g, inst) => Ok(Value::Global(*g, inst.clone())),
        Core::Sort(s) => Ok(Value::Sort(*s)),
        Core::Void => Ok(Value::Void),
        Core::Absurd => Ok(Value::Absurd),
        Core::SigRect => Ok(Value::SigRect),
        Core::Unit => Ok(Value::Unit),
        Core::Pt => Ok(Value::Pt),
        Core::UnitRect => Ok(Value::UnitRect),
        Core::W => Ok(Value::W),
        Core::Sup => Ok(Value::Sup),
        Core::WRect => Ok(Value::WRect),
        Core::Either(a, b) => {
            Ok(Value::Either(
                Box::new(eval_in(a, env, globals, metas, fuel, depth - 1)?),
                Box::new(eval_in(b, env, globals, metas, fuel, depth - 1)?),
            ))
        }
        Core::Inl(a) => Ok(Value::Inl(Box::new(eval_in(a, env, globals, metas, fuel, depth - 1)?))),
        Core::Inr(b) => Ok(Value::Inr(Box::new(eval_in(b, env, globals, metas, fuel, depth - 1)?))),
        Core::EitherRect => Ok(Value::EitherRect),
        Core::Quotient(a, r) => {
            Ok(Value::Quotient(
                Box::new(eval_in(a, env, globals, metas, fuel, depth - 1)?),
                Box::new(eval_in(r, env, globals, metas, fuel, depth - 1)?),
            ))
        }
        Core::QuotMk(a) => Ok(Value::QuotMk(Box::new(eval_in(a, env, globals, metas, fuel, depth - 1)?))),
        Core::QuotLift => Ok(Value::QuotLift),
        Core::QuotInd => Ok(Value::QuotInd),
        Core::QuotSound => Ok(Value::QuotSound),
        Core::Pi { name, dom, cod } => {
            let dom_v = eval_in(dom, env, globals, metas, fuel, depth - 1)?;
            Ok(Value::Pi {
                name: name.clone(),
                dom: Box::new(dom_v),
                cod: Closure::new(env.clone(), (**cod).clone()),
            })
        }
        Core::Sigma { name, dom, cod } => {
            let dom_v = eval_in(dom, env, globals, metas, fuel, depth - 1)?;
            Ok(Value::Sigma {
                name: name.clone(),
                dom: Box::new(dom_v),
                cod: Closure::new(env.clone(), (**cod).clone()),
            })
        }
        Core::Pair(a, b) => {
            Ok(Value::Pair(
                Box::new(eval_in(a, env, globals, metas, fuel, depth - 1)?),
                Box::new(eval_in(b, env, globals, metas, fuel, depth - 1)?),
            ))
        }
        Core::Fst(p) => {
            // Iota eagerly: project now when canonical, else stuck-neutral.
            match eval_in(p, env, globals, metas, fuel, depth - 1)? {
                Value::Pair(a, _) => Ok(*a),
                v => Ok(Value::Fst(Box::new(v))),
            }
        }
        Core::Snd(p) => {
            match eval_in(p, env, globals, metas, fuel, depth - 1)? {
                Value::Pair(_, b) => Ok(*b),
                v => Ok(Value::Snd(Box::new(v))),
            }
        }
        Core::Lam { name, body } => Ok(Value::Lam {
            name: name.clone(),
            body: Closure::new(env.clone(), (**body).clone()),
        }),
        Core::App(f, a) => {
            let fv = eval_in(f, env, globals, metas, fuel, depth - 1)?;
            let av = eval_in(a, env, globals, metas, fuel, depth - 1)?;
            // W-iota needs the environment (to build the IH closure), so it
            // fires here — where `env` exists — and never in `do_apply` /
            // `whnf`, which lack one (see `w_rect_env_redex`).
            if let Some(v) = w_rect_env_redex(&fv, &av, env, globals, metas, fuel, depth)? {
                return Ok(v);
            }
            do_apply(fv, av, globals, metas, fuel, depth - 1)
        }
        Core::Let { val, body, .. } => {
            let vv = eval_in(val, env, globals, metas, fuel, depth - 1)?;
            let mut env2 = env.clone();
            env2.push(vv);
            eval_in(body, &env2, globals, metas, fuel, depth - 1)
        }
        Core::Ann(e, _) => eval_in(e, env, globals, metas, fuel, depth - 1),
        // Holes resolve immediately if already assigned, otherwise evaluate to
        // metas snapshotting the environment.
        Core::Hole { id, span } => {
            if let Some(resolved) = metas(*id, env) {
                Ok(resolved)
            } else {
                Ok(Value::Meta { id: *id, span: *span, spine: env.clone() })
            }
        }
    }
}

fn do_apply(fun: Value, arg: Value, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32, depth: u32) -> Result<Value, EvalError> {
    if depth == 0 {
        return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
    }
    match fun {
        Value::Lam { body, .. } => body.apply_in(arg, globals, metas, fuel, depth - 1),
        // Delta: a global unfolding to a lambda applies too (instantiated).
        Value::Global(g, inst) => {
            // Only unfold one step here; `whnf` loops as needed. To avoid
            // infinite regress on (impossible) cyclic globals, unfold at
            // most once per `do_apply` and leave the rest to `whnf`.
            match unfold_global(g, &inst, globals) {
                Some(Value::Lam { body, .. }) => body.apply_in(arg, globals, metas, fuel, depth - 1),
                _ => Ok(Value::App(
                    Box::new(Value::Global(g, inst.clone())),
                    Box::new(arg),
                )),
            }
        }
        _ => {
            // Eliminator iota (see `elim_redex`): complete redexes reduce
            // (`sig_rect` / `either_rect` / `unit_rect`); otherwise
            // stuck-neutral, exactly as before.
            if let Some(v) = elim_redex(&fun, &arg, globals, metas, fuel, depth)? {
                return Ok(v);
            }
            Ok(Value::App(Box::new(fun), Box::new(arg)))
        }
    }
}

/// Detect an eliminator iota redex: `fun` must unfold (fuel-bounded, so a
/// global-aliased eliminator applied later still counts) to an eliminator-
/// rooted spine with all-but-one arguments collected, and `arg` must unfold
/// to a canonical introduction form. Returns the reduct, else `None` (stuck
/// terms — partial applications, neutrals — are never errors here).
/// Shapes: `sig_rect A B P f (a, b) ≡ f a b`;
/// `either_rect A B P f g (inl a) ≡ f a`,
/// `either_rect A B P f g (inr b) ≡ g b`;
/// `unit_rect P b () ≡ b`;
/// `quot_lift A R B f h (quot_mk a) ≡ f a`;
/// `quot_ind A R P f coh (quot_mk a) ≡ f a`.
fn elim_redex(
    fun: &Value,
    arg: &Value,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
) -> Result<Option<Value>, EvalError> {
    if depth == 0 {
        return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
    }
    let mut head = whnf_in(fun, globals, metas, fuel, depth)?;
    let mut args: Vec<Value> = Vec::new();
    loop {
        match head {
            Value::App(f, a) => {
                args.push(*a);
                head = *f;
            }
            _ => break,
        }
    }
    // Collected innermost-first; reverse to outside-in argument order.
    args.reverse();
    // The iota step itself spends fuel like a beta-step; reconstruction
    // nests with `depth - 1`.
    let spend = |fuel: &mut u32| -> Result<(), EvalError> {
        if *fuel == 0 {
            return Err(EvalError { msg: "evaluation fuel exhausted (possibly diverging term)".to_string() });
        }
        *fuel -= 1;
        Ok(())
    };
    match head {
        Value::SigRect => {
            if args.len() != 4 {
                return Ok(None);
            }
            let f = args.pop().expect("sig_rect spine has four args");
            match whnf_in(arg, globals, metas, fuel, depth)? {
                Value::Pair(a, b) => {
                    spend(fuel)?;
                    let fa = do_apply(f, *a, globals, metas, fuel, depth - 1)?;
                    Ok(Some(do_apply(fa, *b, globals, metas, fuel, depth - 1)?))
                }
                _ => Ok(None),
            }
        }
        Value::EitherRect => {
            if args.len() != 5 {
                return Ok(None);
            }
            let g = args.pop().expect("either_rect spine has five args");
            let f = args.pop().expect("either_rect spine has five args");
            match whnf_in(arg, globals, metas, fuel, depth)? {
                Value::Inl(a) => {
                    spend(fuel)?;
                    Ok(Some(do_apply(f, *a, globals, metas, fuel, depth - 1)?))
                }
                Value::Inr(b) => {
                    spend(fuel)?;
                    Ok(Some(do_apply(g, *b, globals, metas, fuel, depth - 1)?))
                }
                _ => Ok(None),
            }
        }
        Value::UnitRect => {
            if args.len() != 2 {
                return Ok(None);
            }
            let b = args.pop().expect("unit_rect spine has two args");
            match whnf_in(arg, globals, metas, fuel, depth)? {
                Value::Pt => {
                    spend(fuel)?;
                    Ok(Some(b))
                }
                _ => Ok(None),
            }
        }
        Value::QuotLift => {
            if args.len() != 5 {
                return Ok(None);
            }
            let _h = args.pop().expect("quot_lift spine has five args");
            let f = args.pop().expect("quot_lift spine has five args");
            match whnf_in(arg, globals, metas, fuel, depth)? {
                Value::QuotMk(a) => {
                    spend(fuel)?;
                    Ok(Some(do_apply(f, *a, globals, metas, fuel, depth - 1)?))
                }
                _ => Ok(None),
            }
        }
        Value::QuotInd => {
            if args.len() != 5 {
                return Ok(None);
            }
            let _coh = args.pop().expect("quot_ind spine has five args");
            let f = args.pop().expect("quot_ind spine has five args");
            match whnf_in(arg, globals, metas, fuel, depth)? {
                Value::QuotMk(a) => {
                    spend(fuel)?;
                    Ok(Some(do_apply(f, *a, globals, metas, fuel, depth - 1)?))
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

/// Detect the `w_rect` iota redex — `w_rect A B P s w` with `w` canonical —
/// and reduce it to `s a f ih`, where `ih` is the induction-hypothesis
/// function `λb. w_rect A B P s (f b)`.
///
/// WHY HERE (IN `eval`, WITH AN ENVIRONMENT) AND NOT IN `do_apply`: building
/// `ih` needs a closure, closures pair a core term with an environment (to
/// resolve the quoted components' indices), and only `eval` has one.
/// `do_apply`/`whnf` work on bare values, whose levels carry no environment
/// mapping, so W-iota can never fire there.
///
/// This asymmetry is sound and complete *given fixed globals*: `eval`
/// normalizes every canonically-headed redex it evaluates (unfolding the
/// scrutinee first, so global-aliased trees count), while any redex `eval`
/// leaves stuck has a truly neutral scrutinee (variables, unknown globals,
/// stuck applications) — which later `whnf` calls over the same globals also
/// leave stuck. Deterministic either way; fuel exhaustion is fail-closed,
/// never a wrong answer. (The other eliminators need no environment — their
/// reducts rearrange existing values — so theirs lives in `do_apply`.)
///
/// Concretely: peel the eliminator spine (cheap filter first — most heads
/// are not eliminators, so no fuel is spent on ordinary applications);
/// require `WRect` (possibly global-aliased, unfolded fuel-bounded) with
/// exactly four collected args `[A, B, P, s]` plus a scrutinee unfolding to
/// a canonical `sup` application `[A', B', a, f]` (`A'`/`B'` were validated
/// at check time); quote the five IH components one level above the current
/// environment (quoting at `level + 1` lifts past the new `b` binder for
/// free — no explicit lift pass needed); evaluate the IH lambda in the
/// extended environment; rebuild `s a f ih` by nested application.
/// Shape: `w_rect A B P s (sup A B a f) ≡ s a f (λb. w_rect A B P s (f b))`.
fn w_rect_env_redex(
    fun: &Value,
    arg: &Value,
    env: &Env,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
) -> Result<Option<Value>, EvalError> {
    if depth == 0 {
        return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
    }
    // Cheap syntactic filter: peel the App spine with no unfolding or fuel.
    // Only `WRect`- or possibly-aliased `Global`/`Fst`/`Snd`/`Meta`-rooted spines proceed.
    let mut head: &Value = fun;
    loop {
        match head {
            Value::App(f, _) => {
                head = f;
            }
            _ => break,
        }
    }
    match head {
        Value::WRect | Value::Global(_, _) | Value::Fst(_) | Value::Snd(_) | Value::Meta { .. } => {}
        _ => return Ok(None),
    }
    // Full check with unfolding (fuel-bounded): re-peel the unfolded head.
    let mut head_w = whnf_in(fun, globals, metas, fuel, depth)?;
    let mut args: Vec<Value> = Vec::new();
    loop {
        match head_w {
            Value::App(f, a) => {
                args.push(*a);
                head_w = *f;
            }
            _ => break,
        }
    }
    args.reverse();
    // Need exactly `[A, B, P, s]` (the 5th argument is `arg` itself).
    if !matches!(head_w, Value::WRect) || args.len() != 4 {
        return Ok(None);
    }
    // Scrutinee canonical (unfolding for globals)?
    let mut shead = whnf_in(arg, globals, metas, fuel, depth)?;
    let mut sargs: Vec<Value> = Vec::new();
    loop {
        match shead {
            Value::App(f, a) => {
                sargs.push(*a);
                shead = *f;
            }
            _ => break,
        }
    }
    sargs.reverse();
    if !matches!(shead, Value::Sup) || sargs.len() != 4 {
        return Ok(None);
    }
    let a = sargs[2].clone();
    let f = sargs[3].clone();
    let (w_a, w_b, w_p, w_s) =
        (args[0].clone(), args[1].clone(), args[2].clone(), args[3].clone());
    // Metas in the components stay stuck: quoting drops `Meta` spines (they
    // quote to bare holes), so re-evaluating through the mirror would change
    // their meaning. Bailing (no iota) is fail-safe — the neutral redex is
    // revisited after the holes solve, if they ever do.
    if contains_meta(&w_a) || contains_meta(&w_b) || contains_meta(&w_p) || contains_meta(&w_s) || contains_meta(&f) {
        return Ok(None);
    }
    // Quote components one level above the highest free de Bruijn level (and
    // at least `env.len()`): inside a closed closure evaluated under outer
    // binders (from `eval` or `conv`/`quote`), `env.len()` can be smaller than
    // the free `Var(l)` levels flowing in via arguments. Using `max_level + 1`
    // ensures `quote_m` never clips or captures outer `Var(l)`s under `w_s`/`ih`.
    let mut ls = Vec::new();
    for v in [&w_a, &w_b, &w_p, &w_s, &f] {
        free_levels_value(v, &mut ls);
    }
    let level = ls.into_iter().max().map(|l| l + 1).unwrap_or(0).max(env.len());
    let mut qc = |v: &Value| quote_m(level + 1, v, globals, metas, fuel, 0);
    let ih_core = Core::Lam {
        name: "b".to_string(),
        body: Box::new(Core::app(
            Core::app(
                Core::app(Core::app(Core::app(Core::WRect, qc(&w_a)?), qc(&w_b)?), qc(&w_p)?),
                qc(&w_s)?,
            ),
            Core::app(qc(&f)?, Core::Bound(0)),
        )),
    };
    // Evaluate the IH lambda in the mirror environment (no placeholder
    // entry: the binder's value arrives with the application, and the
    // quoted parts already account for exactly that one push).
    let mirror: Env = (0..level).map(Value::Var).collect();
    let ih = eval_in(&ih_core, &mirror, globals, metas, fuel, depth - 1)?;
    // Reconstruct `s a f ih` by nested application.
    if *fuel == 0 {
        return Err(EvalError { msg: "evaluation fuel exhausted (possibly diverging term)".to_string() });
    }
    *fuel -= 1;
    let sa = do_apply(w_s, a, globals, metas, fuel, depth - 1)?;
    let saf = do_apply(sa, f, globals, metas, fuel, depth - 1)?;
    Ok(Some(do_apply(saf, ih, globals, metas, fuel, depth - 1)?))
}

/// Weak-head normal form with fuel. Unfolds `Global`s whose values are known
/// and beta-reduces head redexes. Never fails on stuck terms; returns
/// `EvalError` only when fuel runs out.
#[cfg(test)]
pub fn whnf(value: &Value, globals: &GlobalVals, fuel: &mut u32) -> Result<Value, EvalError> {
    whnf_m(value, globals, &no_metas, fuel)
}

pub fn whnf_m(value: &Value, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32) -> Result<Value, EvalError> {
    whnf_in(value, globals, metas, fuel, EVAL_DEPTH_LIMIT)
}

fn whnf_in(value: &Value, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32, depth: u32) -> Result<Value, EvalError> {
    let mut cur = value.clone();
    loop {
        if depth == 0 {
            return Err(EvalError { msg: "maximum evaluation depth exceeded (diverging term or excessively deep nesting)".to_string() });
        }
        if *fuel == 0 {
            return Err(EvalError { msg: "evaluation fuel exhausted (possibly diverging term)".to_string() });
        }
        *fuel -= 1;
        match cur {
            Value::Meta { id, span, spine } => {
                if let Some(resolved) = metas(id, &spine) {
                    cur = resolved;
                } else {
                    return Ok(Value::Meta { id, span, spine });
                }
            }
            Value::App(f, a) => {
                let head = whnf_in(&f, globals, metas, fuel, depth - 1)?;
                match head {
                    Value::Lam { body, .. } => {
                        cur = body.apply_in((*a).clone(), globals, metas, fuel, depth - 1)?;
                    }
                    Value::Global(g, inst) => {
                        match unfold_global(g, &inst, globals) {
                            Some(Value::Lam { body, .. }) => {
                                cur = body.apply_in((*a).clone(), globals, metas, fuel, depth - 1)?;
                            }
                            Some(gv) => {
                                if matches!(&gv, Value::Global(g2, inst2) if *g2 == g && *inst2 == inst)
                                {
                                    return Ok(Value::App(
                                        Box::new(Value::Global(g, inst.clone())),
                                        a,
                                    ));
                                }
                                let recombined = do_apply(gv, (*a).clone(), globals, metas, fuel, depth - 1)?;
                                cur = recombined;
                            }
                            None => {
                                return Ok(Value::App(
                                    Box::new(Value::Global(g, inst.clone())),
                                    a,
                                ))
                            }
                        }
                    }
                    other => return do_apply(other, (*a).clone(), globals, metas, fuel, depth - 1),
                }
            }
            Value::Global(g, inst) => {
                match unfold_global(g, &inst, globals) {
                    Some(gv) => {
                        if matches!(&gv, Value::Global(g2, inst2) if *g2 == g && *inst2 == inst)
                        {
                            return Ok(Value::Global(g, inst));
                        }
                        cur = gv;
                    }
                    _ => return Ok(Value::Global(g, inst)),
                }
            }
            Value::Fst(p) => {
                match whnf_in(&p, globals, metas, fuel, depth - 1)? {
                    Value::Pair(a, _) => cur = *a,
                    _ => return Ok(Value::Fst(p)),
                }
            }
            Value::Snd(p) => {
                match whnf_in(&p, globals, metas, fuel, depth - 1)? {
                    Value::Pair(_, b) => cur = *b,
                    _ => return Ok(Value::Snd(p)),
                }
            }
            _ => return Ok(cur),
        }
    }
}

// ---------------------------------------------------------------------------
// Quoting (value -> core, for error messages) and conversion
// ---------------------------------------------------------------------------

pub fn quote(level: usize, value: &Value, globals: &GlobalVals, fuel: &mut u32, depth: u32) -> Result<Core, EvalError> {
    quote_m(level, value, globals, &no_metas, fuel, depth)
}

pub fn quote_m(level: usize, value: &Value, globals: &GlobalVals, metas: MetaLookup<'_>, fuel: &mut u32, depth: u32) -> Result<Core, EvalError> {
    if depth > DEPTH_LIMIT {
        return Err(EvalError { msg: "quote depth limit exceeded".to_string() });
    }
    if *fuel == 0 {
        return Err(EvalError { msg: "evaluation fuel exhausted while quoting".to_string() });
    }
    *fuel -= 1;
    let w = whnf_m(value, globals, metas, fuel)?;
    match w {
        Value::Var(l) => {
            if l >= level {
                return Err(EvalError { msg: format!("stuck level {l} beyond context {level}") });
            }
            Ok(Core::Bound(level - 1 - l))
        }
        Value::Global(g, inst) => Ok(Core::Global(g, inst.clone())),
        Value::Sort(s) => Ok(Core::Sort(s)),
        Value::Void => Ok(Core::Void),
        Value::Absurd => Ok(Core::Absurd),
        Value::SigRect => Ok(Core::SigRect),
        Value::EitherRect => Ok(Core::EitherRect),
        Value::Unit => Ok(Core::Unit),
        Value::Pt => Ok(Core::Pt),
        Value::UnitRect => Ok(Core::UnitRect),
        Value::W => Ok(Core::W),
        Value::Sup => Ok(Core::Sup),
        Value::WRect => Ok(Core::WRect),
        Value::Pi { name, dom, cod } => {
            let dom_c = quote_m(level, &dom, globals, metas, fuel, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = cod.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let cod_c = quote_m(level + 1, &cod_v, globals, metas, fuel, depth + 1)?;
            Ok(Core::Pi { name, dom: Box::new(dom_c), cod: Box::new(cod_c) })
        }
        Value::Sigma { name, dom, cod } => {
            let dom_c = quote_m(level, &dom, globals, metas, fuel, depth + 1)?;
            let fresh = Value::Var(level);
            let cod_v = cod.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let cod_c = quote_m(level + 1, &cod_v, globals, metas, fuel, depth + 1)?;
            Ok(Core::Sigma { name, dom: Box::new(dom_c), cod: Box::new(cod_c) })
        }
        Value::Pair(a, b) => {
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            let bc = quote_m(level, &b, globals, metas, fuel, depth + 1)?;
            Ok(Core::Pair(Box::new(ac), Box::new(bc)))
        }
        Value::Either(a, b) => {
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            let bc = quote_m(level, &b, globals, metas, fuel, depth + 1)?;
            Ok(Core::Either(Box::new(ac), Box::new(bc)))
        }
        Value::Inl(a) => {
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            Ok(Core::Inl(Box::new(ac)))
        }
        Value::Inr(b) => {
            let bc = quote_m(level, &b, globals, metas, fuel, depth + 1)?;
            Ok(Core::Inr(Box::new(bc)))
        }
        Value::Quotient(a, r) => {
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            let rc = quote_m(level, &r, globals, metas, fuel, depth + 1)?;
            Ok(Core::Quotient(Box::new(ac), Box::new(rc)))
        }
        Value::QuotMk(a) => {
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            Ok(Core::QuotMk(Box::new(ac)))
        }
        Value::QuotLift => Ok(Core::QuotLift),
        Value::QuotInd => Ok(Core::QuotInd),
        Value::QuotSound => Ok(Core::QuotSound),
        Value::Fst(p) => {
            let pc = quote_m(level, &p, globals, metas, fuel, depth + 1)?;
            Ok(Core::Fst(Box::new(pc)))
        }
        Value::Snd(p) => {
            let pc = quote_m(level, &p, globals, metas, fuel, depth + 1)?;
            Ok(Core::Snd(Box::new(pc)))
        }
        Value::Lam { name, body } => {
            let fresh = Value::Var(level);
            let b = body.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let bc = quote_m(level + 1, &b, globals, metas, fuel, depth + 1)?;
            Ok(Core::Lam { name, body: Box::new(bc) })
        }
        Value::App(f, a) => {
            let fc = quote_m(level, &f, globals, metas, fuel, depth + 1)?;
            let ac = quote_m(level, &a, globals, metas, fuel, depth + 1)?;
            Ok(Core::app(fc, ac))
        }
        // Metas quote back to their hole (re-elaboration resolves the same
        // id — the spine is elaboration state, not syntax). The span survives
        // so requoted holes still report locations.
        Value::Meta { id, span, .. } => Ok(Core::Hole { id, span }),
    }
}

/// Sort equality inside conversion. Identical sorts hold. Distinct concrete
/// levels fail (no constraint can equate them). `*` does NOT lift into
/// `Type` here: conversion is equality (anything involving a level variable
/// records both-direction `<=` — wherever conversion runs, the two sides
/// must denote the same universe — and holds). One-directional cumulativity
/// (`*` fits in any `Type`, levels go up) lives in the checker's subsumption
/// (`require_sort_le` / `expect_conv`'s both-sorts fast path), not here:
/// lifting inside conversion equates small and large motive families, which
/// smuggles large elimination through small proofs (`liftPath`-shaped
/// ascriptions). `*`-motives against level-general primitives still check —
/// those go through subsumption, never this arm.
fn conv_sort_eq(x: Sort, y: Sort, ucs: &mut Vec<Constraint>) -> bool {
    match (x, y) {
        (Sort::Star, Sort::Star) => true,
        (Sort::Star, Sort::Type(_)) => false,
        (Sort::Type(a), Sort::Type(b)) if a == b => true,
        (Sort::Type(Level::Const(m)), Sort::Type(Level::Const(n))) => m == n,
        (Sort::Type(a), Sort::Type(b)) => {
            ucs.push(Constraint::new(a, Rel::Le, b));
            ucs.push(Constraint::new(b, Rel::Le, a));
            true
        }
        _ => false,
    }
}
fn value_type(
    v: &Value,
    var_types: &[Option<Value>],
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
) -> Result<Option<Value>, EvalError> {
    if depth > DEPTH_LIMIT {
        return Ok(None);
    }
    match v {
        Value::Var(i) => Ok(var_types.get(*i).cloned().flatten()),
        Value::Global(g, inst) => Ok(globals.type_of(*g, inst)),
        Value::App(f, a) => {
            let Some(ft) = value_type(f, var_types, globals, metas, fuel, depth + 1)? else {
                return Ok(None);
            };
            let ft = whnf_m(&ft, globals, metas, fuel)?;
            match ft {
                Value::Pi { cod, .. } =>
                    Ok(Some(cod.apply_in((**a).clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?)),
                _ => Ok(None),
            }
        }
        Value::Fst(p) => {
            let Some(pt) = value_type(p, var_types, globals, metas, fuel, depth + 1)? else {
                return Ok(None);
            };
            let pt = whnf_m(&pt, globals, metas, fuel)?;
            match pt {
                Value::Sigma { dom, .. } => Ok(Some((*dom).clone())),
                _ => Ok(None),
            }
        }
        Value::Snd(p) => {
            let Some(pt) = value_type(p, var_types, globals, metas, fuel, depth + 1)? else {
                return Ok(None);
            };
            let pt = whnf_m(&pt, globals, metas, fuel)?;
            match pt {
                Value::Sigma { cod, .. } => {
                    let fst = Value::Fst(Box::new(p.as_ref().clone()));
                    Ok(Some(cod.apply_in(fst, globals, metas, fuel, EVAL_DEPTH_LIMIT)?))
                }
                _ => Ok(None),
            }
        }
        _ => Ok(None),
    }
}

fn is_pmct_eta_type(
    ty: &Value,
    level: usize,
    var_types: &[Option<Value>],
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
    ucs: &mut Vec<Constraint>,
) -> Result<bool, EvalError> {
    if depth > DEPTH_LIMIT || contains_meta(ty) {
        return Ok(false);
    }
    let ty = whnf_m(ty, globals, metas, fuel)?;
    if contains_meta(&ty) {
        return Ok(false);
    }
    let Value::Pi { dom: pdom, cod: outer_cod, .. } = ty else {
        return Ok(false);
    };
    let pdom = whnf_m(&pdom, globals, metas, fuel)?;
    let Value::Pi { cod: pdom_cod, .. } = pdom else {
        return Ok(false);
    };
    let sort = pdom_cod.apply_in(Value::Var(level), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
    let sort = whnf_m(&sort, globals, metas, fuel)?;
    if !matches!(sort, Value::Sort(Sort::Star)) {
        return Ok(false);
    }
    let body = outer_cod.apply_in(Value::Var(level), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
    let body = whnf_m(&body, globals, metas, fuel)?;
    let Value::Pi { dom, cod: inner_cod, .. } = body else {
        return Ok(false);
    };
    let dom = whnf_m(&dom, globals, metas, fuel)?;
    let Value::App(head, arg) = dom else {
        return Ok(false);
    };
    if !matches!(head.as_ref(), Value::Var(i) if *i == level) {
        return Ok(false);
    }
    let result = inner_cod.apply_in(Value::Var(level + 1), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
    let result = whnf_m(&result, globals, metas, fuel)?;
    let Value::App(head2, arg2) = result else {
        return Ok(false);
    };
    if !matches!(head2.as_ref(), Value::Var(i) if *i == level) {
        return Ok(false);
    }
    for v in [&arg, &arg2] {
        let mut levels = Vec::new();
        free_levels_value(v, &mut levels);
        if levels.iter().any(|l| *l >= level) {
            return Ok(false);
        }
    }
    let mut local_types = var_types.to_vec();
    let mut local_ucs = Vec::new();
    let eq = conv_m(
        level,
        &arg,
        &arg2,
        &mut local_types,
        globals,
        metas,
        fuel,
        depth + 1,
        &mut local_ucs,
        false,
    )?;
    if eq {
        ucs.extend(local_ucs);
    }
    Ok(eq)
}

fn identity_value(arity: usize) -> Value {
    let mut term = Core::Bound(0);
    for _ in 0..arity {
        term = Core::Lam { name: "_".to_string(), body: Box::new(term) };
    }
    eval(&term, &Vec::new(), &GlobalVals::new()).expect("closed identity evaluates")
}

fn may_be_pmct(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_)
            | Value::Global(_, _)
            | Value::App(_, _)
            | Value::Fst(_)
            | Value::Snd(_)
    )
}

fn is_neutral_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Var(_)
            | Value::Global(_, _)
            | Value::App(_, _)
            | Value::Fst(_)
            | Value::Snd(_)
            | Value::Meta { .. }
    )
}

fn pmct_eta_normalize(
    v: &Value,
    level: usize,
    var_types: &[Option<Value>],
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
    ucs: &mut Vec<Constraint>,
) -> Result<Value, EvalError> {
    if depth > DEPTH_LIMIT {
        return Ok(v.clone());
    }
    if let Some(ty) = value_type(v, var_types, globals, metas, fuel, depth + 1)? {
        if is_pmct_eta_type(&ty, level, var_types, globals, metas, fuel, depth + 1, ucs)? {
            return Ok(identity_value(2));
        }
    }
    let mut head = v;
    let mut args: Vec<&Value> = Vec::new();
    while let Value::App(f, a) = head {
        args.push(a.as_ref());
        head = f.as_ref();
    }
    if args.is_empty() {
        return Ok(v.clone());
    }
    if let Some(ty) = value_type(head, var_types, globals, metas, fuel, depth + 1)? {
        if is_pmct_eta_type(&ty, level, var_types, globals, metas, fuel, depth + 1, ucs)? {
            args.reverse();
            return match args.len() {
                1 => Ok(identity_value(1)),
                _ => {
                    // `p P x a2 ... ak` reduces `p P x` to `x` and applies
                    // all remaining arguments `a2 ... ak`.
                    let mut cur = args[1].clone();
                    for extra in &args[2..] {
                        cur = do_apply(cur, (*extra).clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
                    }
                    Ok(cur)
                }
            };
        }
    }
    Ok(v.clone())
}

/// Type-directed definitional equality with beta/delta and eta for
/// functions, pairs, Unit, and PMCT.
#[cfg(test)]
pub fn conv(
    level: usize,
    a: &Value,
    b: &Value,
    var_types: &mut Vec<Option<Value>>,
    globals: &GlobalVals,
    fuel: &mut u32,
    depth: u32,
    ucs: &mut Vec<Constraint>,
    allow_pmct: bool,
) -> Result<bool, EvalError> {
    conv_m(level, a, b, var_types, globals, &no_metas, fuel, depth, ucs, allow_pmct)
}

pub fn conv_m(
    level: usize,
    a: &Value,
    b: &Value,
    var_types: &mut Vec<Option<Value>>,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
    ucs: &mut Vec<Constraint>,
    allow_pmct: bool,
) -> Result<bool, EvalError> {
    if depth > DEPTH_LIMIT {
        return Ok(false);
    }
    if *fuel == 0 {
        return Err(EvalError { msg: "evaluation fuel exhausted during conversion".to_string() });
    }
    let mut local_var_types = Vec::new();
    let var_types: &mut Vec<Option<Value>> = if var_types.len() == level {
        var_types
    } else {
        local_var_types.extend(var_types.iter().take(level).cloned());
        while local_var_types.len() < level {
            local_var_types.push(None);
        }
        &mut local_var_types
    };
    let use_pmct = allow_pmct && (may_be_pmct(a) || may_be_pmct(b));
    // NB: share fuel across both whnfs (no clones of the budget).
    let (wa, wb) = if use_pmct {
        let a0 = pmct_eta_normalize(a, level, var_types, globals, metas, fuel, depth, ucs)?;
        let b0 = pmct_eta_normalize(b, level, var_types, globals, metas, fuel, depth, ucs)?;
        let wa = whnf_m(&a0, globals, metas, fuel)?;
        let wb = whnf_m(&b0, globals, metas, fuel)?;
        let wa = pmct_eta_normalize(&wa, level, var_types, globals, metas, fuel, depth, ucs)?;
        let wb = pmct_eta_normalize(&wb, level, var_types, globals, metas, fuel, depth, ucs)?;
        let wa = whnf_m(&wa, globals, metas, fuel)?;
        let wb = whnf_m(&wb, globals, metas, fuel)?;
        (wa, wb)
    } else {
        (whnf_m(a, globals, metas, fuel)?, whnf_m(b, globals, metas, fuel)?)
    };
    let structural = match (&wa, &wb) {
        (Value::Sort(x), Value::Sort(y)) => conv_sort_eq(*x, *y, ucs),
        (Value::Void, Value::Void) => true,
        (Value::Absurd, Value::Absurd) => true,
        (Value::SigRect, Value::SigRect) => true,
        (Value::EitherRect, Value::EitherRect) => true,
        (Value::Unit, Value::Unit) => true,
        (Value::Pt, Value::Pt) => true,
        (Value::UnitRect, Value::UnitRect) => true,
        (Value::W, Value::W) => true,
        (Value::Sup, Value::Sup) => true,
        (Value::WRect, Value::WRect) => true,
        (Value::Var(x), Value::Var(y)) => x == y,
        (Value::Global(x, xi), Value::Global(y, yi)) => {
            if x != y || xi.len() != yi.len() {
                false
            } else {
                let mut ok = true;
                for (a, b) in xi.iter().zip(yi.iter()) {
                    match (a, b) {
                        (Level::Const(m), Level::Const(n)) => {
                            if m != n {
                                ok = false;
                                break;
                            }
                        }
                        _ if a == b => {}
                        _ => {
                            ucs.push(Constraint::new(*a, Rel::Le, *b));
                            ucs.push(Constraint::new(*b, Rel::Le, *a));
                        }
                    }
                }
                ok
            }
        }
        (Value::Pi { dom: d1, cod: c1, .. }, Value::Pi { dom: d2, cod: c2, .. }) => {
            if !conv_m(level, d1, d2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                false
            } else {
                let fresh = Value::Var(level);
                let v1 = c1.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
                let v2 = c2.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
                var_types.push(Some((**d1).clone()));
                let r = conv_m(level + 1, &v1, &v2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct);
                var_types.pop();
                r?
            }
        }
        (Value::Sigma { dom: d1, cod: c1, .. }, Value::Sigma { dom: d2, cod: c2, .. }) => {
            if !conv_m(level, d1, d2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                false
            } else {
                let fresh = Value::Var(level);
                let v1 = c1.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
                let v2 = c2.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
                var_types.push(Some((**d1).clone()));
                let r = conv_m(level + 1, &v1, &v2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct);
                var_types.pop();
                r?
            }
        }
        (Value::Pair(a1, b1), Value::Pair(a2, b2)) => {
            conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                && conv_m(level, b1, b2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Pair(a, b), other) if is_neutral_value(other) => {
            let type_ok = match value_type(other, var_types, globals, metas, fuel, depth + 1)? {
                Some(ty) => matches!(whnf_m(&ty, globals, metas, fuel)?, Value::Sigma { .. }),
                None => true,
            };
            if !type_ok {
                false
            } else {
                let fa = Value::Fst(Box::new((*other).clone()));
                let fb = Value::Snd(Box::new((*other).clone()));
                conv_m(level, a, &fa, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                    && conv_m(level, b, &fb, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
            }
        }
        (other, Value::Pair(a, b)) if is_neutral_value(other) => {
            let type_ok = match value_type(other, var_types, globals, metas, fuel, depth + 1)? {
                Some(ty) => matches!(whnf_m(&ty, globals, metas, fuel)?, Value::Sigma { .. }),
                None => true,
            };
            if !type_ok {
                false
            } else {
                let fa = Value::Fst(Box::new((*other).clone()));
                let fb = Value::Snd(Box::new((*other).clone()));
                conv_m(level, &fa, a, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                    && conv_m(level, &fb, b, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
            }
        }
        (Value::Either(a1, b1), Value::Either(a2, b2)) => {
            conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                && conv_m(level, b1, b2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Inl(a1), Value::Inl(a2)) => {
            conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Inr(b1), Value::Inr(b2)) => {
            conv_m(level, b1, b2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Quotient(a1, r1), Value::Quotient(a2, r2)) => {
            conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                && conv_m(level, r1, r2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::QuotMk(a1), Value::QuotMk(a2)) => {
            conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::QuotLift, Value::QuotLift) => true,
        (Value::QuotInd, Value::QuotInd) => true,
        (Value::QuotSound, Value::QuotSound) => true,
        (Value::Fst(p1), Value::Fst(p2)) => {
            conv_m(level, p1, p2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Snd(p1), Value::Snd(p2)) => {
            conv_m(level, p1, p2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Lam { body: b1, .. }, Value::Lam { body: b2, .. }) => {
            let fresh = Value::Var(level);
            let v1 = b1.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let v2 = b2.apply_in(fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            var_types.push(None);
            let r = conv_m(level + 1, &v1, &v2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct);
            var_types.pop();
            r?
        }
        (Value::Lam { body, .. }, other) | (other, Value::Lam { body, .. }) => {
            let dom_ty = match value_type(other, var_types, globals, metas, fuel, depth + 1)? {
                Some(ty) => match whnf_m(&ty, globals, metas, fuel)? {
                    Value::Pi { dom, .. } => Some(*dom),
                    _ => None,
                },
                None => None,
            };
            let fresh = Value::Var(level);
            let v1 = body.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let v2 = do_apply((*other).clone(), fresh, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            var_types.push(dom_ty);
            let r = conv_m(level + 1, &v1, &v2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct);
            var_types.pop();
            r?
        }
        (Value::Pt, other) | (other, Value::Pt) if is_neutral_value(other) => {
            match value_type(other, var_types, globals, metas, fuel, depth + 1)? {
                Some(ty) => matches!(whnf_m(&ty, globals, metas, fuel)?, Value::Unit),
                None => true,
            }
        }
        (Value::App(f1, a1), Value::App(f2, a2)) => {
            conv_m(level, f1, f2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
                && conv_m(level, a1, a2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)?
        }
        (Value::Meta { id: i1, spine: s1, .. }, Value::Meta { id: i2, spine: s2, .. }) => {
            if i1 != i2 || s1.len() != s2.len() {
                false
            } else {
                let mut ok = true;
                for (a, b) in s1.iter().zip(s2.iter()) {
                    if !conv_m(level, a, b, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                        ok = false;
                        break;
                    }
                }
                ok
            }
        }
        _ => false,
    };
    if structural {
        return Ok(true);
    }
    // Type-directed transitivity for Unit-eta, Sigma-eta, Pi-eta, and PMCT on
    // neutral pairs that already failed structural equality: resolve purely by
    // type structure so `Fst(wa) == Fst(wb)` never cycles back into `wa == wb`.
    if is_neutral_value(&wa) && is_neutral_value(&wb) {
        if let (Some(ta), Some(tb)) = (
            value_type(&wa, var_types, globals, metas, fuel, depth + 1)?,
            value_type(&wb, var_types, globals, metas, fuel, depth + 1)?,
        ) {
            return neutral_eta_eq(
                level, &wa, &wb, &ta, &tb, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct,
            );
        }
    }
    Ok(false)
}

#[allow(clippy::too_many_arguments)]
fn neutral_eta_eq(
    level: usize,
    a: &Value,
    b: &Value,
    ta: &Value,
    tb: &Value,
    var_types: &mut Vec<Option<Value>>,
    globals: &GlobalVals,
    metas: MetaLookup<'_>,
    fuel: &mut u32,
    depth: u32,
    ucs: &mut Vec<Constraint>,
    allow_pmct: bool,
) -> Result<bool, EvalError> {
    if depth > DEPTH_LIMIT {
        return Ok(false);
    }
    let taw = whnf_m(ta, globals, metas, fuel)?;
    let tbw = whnf_m(tb, globals, metas, fuel)?;
    if allow_pmct
        && is_pmct_eta_type(&taw, level, var_types, globals, metas, fuel, depth + 1, ucs)?
        && is_pmct_eta_type(&tbw, level, var_types, globals, metas, fuel, depth + 1, ucs)?
    {
        return Ok(true);
    }
    match (&taw, &tbw) {
        (Value::Unit, Value::Unit) => Ok(true),
        (Value::Sigma { dom: d1, cod: c1, .. }, Value::Sigma { dom: d2, cod: c2, .. }) => {
            if !conv_m(level, d1, d2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                return Ok(false);
            }
            let fa = Value::Fst(Box::new(a.clone()));
            let fb = Value::Fst(Box::new(b.clone()));
            if !neutral_eta_eq(level, &fa, &fb, d1, d2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                return Ok(false);
            }
            let ca = c1.apply_in(fa, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let cb = c2.apply_in(fb, globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let sa = Value::Snd(Box::new(a.clone()));
            let sb = Value::Snd(Box::new(b.clone()));
            neutral_eta_eq(level, &sa, &sb, &ca, &cb, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)
        }
        (Value::Pi { dom: d1, cod: c1, .. }, Value::Pi { dom: d2, cod: c2, .. }) => {
            if !conv_m(level, d1, d2, var_types, globals, metas, fuel, depth + 1, ucs, allow_pmct)? {
                return Ok(false);
            }
            let fresh = Value::Var(level);
            let ca = c1.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let cb = c2.apply_in(fresh.clone(), globals, metas, fuel, EVAL_DEPTH_LIMIT)?;
            let aa = Value::App(Box::new(a.clone()), Box::new(fresh.clone()));
            let ab = Value::App(Box::new(b.clone()), Box::new(fresh));
            var_types.push(Some((**d1).clone()));
            let r = neutral_eta_eq(
                level + 1,
                &aa,
                &ab,
                &ca,
                &cb,
                var_types,
                globals,
                metas,
                fuel,
                depth + 1,
                ucs,
                allow_pmct,
            );
            var_types.pop();
            r
        }
        _ => Ok(false),
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        // Structural equality is only used in tests, never for typing
        // (typing uses `conv` modulo unfolding/eta). Keep it simple.
        match (self, other) {
            (Value::Var(a), Value::Var(b)) => a == b,
            (Value::Global(a, ai), Value::Global(b, bi)) => a == b && ai == bi,
            (Value::Sort(a), Value::Sort(b)) => a == b,
            (Value::Void, Value::Void) => true,
            (Value::Absurd, Value::Absurd) => true,
            (Value::SigRect, Value::SigRect) => true,
            (Value::EitherRect, Value::EitherRect) => true,
            (Value::QuotLift, Value::QuotLift) => true,
            (Value::QuotInd, Value::QuotInd) => true,
            (Value::QuotSound, Value::QuotSound) => true,
            (Value::Unit, Value::Unit) => true,
            (Value::Pt, Value::Pt) => true,
            (Value::UnitRect, Value::UnitRect) => true,
            (Value::W, Value::W) => true,
            (Value::Sup, Value::Sup) => true,
            (Value::WRect, Value::WRect) => true,
            (Value::Meta { id: a, .. }, Value::Meta { id: b, .. }) => a == b,
            _ => false,
        }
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
        Value::Void
        | Value::Absurd
        | Value::SigRect
        | Value::EitherRect
        | Value::Unit
        | Value::Pt
        | Value::UnitRect
        | Value::W
        | Value::Sup
        | Value::WRect
        | Value::QuotLift
        | Value::QuotInd
        | Value::QuotSound => v.clone(),
        Value::Pi { name, dom, cod } => Value::Pi {
            name: name.clone(),
            dom: Box::new(subst_vars_value(dom, m)),
            cod: Closure {
                env: cod.env.iter().map(|e| subst_vars_value(e, m)).collect(),
                term: cod.term.clone(),
            },
        },
        Value::Sigma { name, dom, cod } => Value::Sigma {
            name: name.clone(),
            dom: Box::new(subst_vars_value(dom, m)),
            cod: Closure {
                env: cod.env.iter().map(|e| subst_vars_value(e, m)).collect(),
                term: cod.term.clone(),
            },
        },
        Value::Lam { name, body } => Value::Lam {
            name: name.clone(),
            body: Closure {
                env: body.env.iter().map(|e| subst_vars_value(e, m)).collect(),
                term: body.term.clone(),
            },
        },
        Value::Pair(a, b) => Value::Pair(
            Box::new(subst_vars_value(a, m)),
            Box::new(subst_vars_value(b, m)),
        ),
        Value::Fst(p) => Value::Fst(Box::new(subst_vars_value(p, m))),
        Value::Snd(p) => Value::Snd(Box::new(subst_vars_value(p, m))),
        Value::Either(a, b) => Value::Either(
            Box::new(subst_vars_value(a, m)),
            Box::new(subst_vars_value(b, m)),
        ),
        Value::Inl(a) => Value::Inl(Box::new(subst_vars_value(a, m))),
        Value::Inr(b) => Value::Inr(Box::new(subst_vars_value(b, m))),
        Value::Quotient(a, r) => Value::Quotient(
            Box::new(subst_vars_value(a, m)),
            Box::new(subst_vars_value(r, m)),
        ),
        Value::QuotMk(a) => Value::QuotMk(Box::new(subst_vars_value(a, m))),
        Value::App(f, a) => Value::App(
            Box::new(subst_vars_value(f, m)),
            Box::new(subst_vars_value(a, m)),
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
        env: c.env.iter().map(|v| subst_level_value(v, m)).collect(),
        term: Box::new(subst_level_core(&c.term, m)),
    }
}

/// Substitute universe levels through a core term (including `Global`
/// instances — nested uses freshen consistently with the outer term).
pub fn subst_level_core(c: &Core, m: &HashMap<u32, Level>) -> Core {
    match c {
        Core::Bound(ix) => Core::Bound(*ix),
        Core::Global(ix, inst) => Core::Global(*ix, subst_level_inst(inst, m)),
        Core::Sort(s) => Core::Sort(subst_level_sort(s, m)),
        Core::Void => Core::Void,
        Core::Absurd => Core::Absurd,
        Core::SigRect => Core::SigRect,
        Core::EitherRect => Core::EitherRect,
        Core::Unit => Core::Unit,
        Core::Pt => Core::Pt,
        Core::UnitRect => Core::UnitRect,
        Core::W => Core::W,
        Core::Sup => Core::Sup,
        Core::WRect => Core::WRect,
        Core::Pi { name, dom, cod } => Core::Pi {
            name: name.clone(),
            dom: Box::new(subst_level_core(dom, m)),
            cod: Box::new(subst_level_core(cod, m)),
        },
        Core::Sigma { name, dom, cod } => Core::Sigma {
            name: name.clone(),
            dom: Box::new(subst_level_core(dom, m)),
            cod: Box::new(subst_level_core(cod, m)),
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
            body: Box::new(subst_level_core(body, m)),
        },
        Core::QuotLift => Core::QuotLift,
        Core::QuotInd => Core::QuotInd,
        Core::QuotSound => Core::QuotSound,
        Core::App(f, a) => Core::App(
            Box::new(subst_level_core(f, m)),
            Box::new(subst_level_core(a, m)),
        ),
        Core::Let { name, ann, val, body } => Core::Let {
            name: name.clone(),
            ann: ann.as_ref().map(|a| Box::new(subst_level_core(a, m))),
            val: Box::new(subst_level_core(val, m)),
            body: Box::new(subst_level_core(body, m)),
        },
        Core::Ann(e, t) => Core::Ann(
            Box::new(subst_level_core(e, m)),
            Box::new(subst_level_core(t, m)),
        ),
        // Holes carry no universe levels (separate namespace).
        Core::Hole { id, span } => Core::Hole { id: *id, span: *span },
    }
}

/// Substitute universe levels through a value (closures' environments and
/// terms; `Global` instances).
pub fn subst_level_value(v: &Value, m: &HashMap<u32, Level>) -> Value {
    match v {
        Value::Var(l) => Value::Var(*l),
        Value::Global(ix, inst) => Value::Global(*ix, subst_level_inst(inst, m)),
        Value::Sort(s) => Value::Sort(subst_level_sort(s, m)),
        Value::Void => Value::Void,
        Value::Absurd => Value::Absurd,
        Value::SigRect => Value::SigRect,
        Value::EitherRect => Value::EitherRect,
        Value::Unit => Value::Unit,
        Value::Pt => Value::Pt,
        Value::UnitRect => Value::UnitRect,
        Value::W => Value::W,
        Value::Sup => Value::Sup,
        Value::WRect => Value::WRect,
        Value::Pi { name, dom, cod } => Value::Pi {
            name: name.clone(),
            dom: Box::new(subst_level_value(dom, m)),
            cod: subst_level_closure(cod, m),
        },
        Value::Sigma { name, dom, cod } => Value::Sigma {
            name: name.clone(),
            dom: Box::new(subst_level_value(dom, m)),
            cod: subst_level_closure(cod, m),
        },
        Value::Pair(a, b) => Value::Pair(
            Box::new(subst_level_value(a, m)),
            Box::new(subst_level_value(b, m)),
        ),
        Value::Fst(p) => Value::Fst(Box::new(subst_level_value(p, m))),
        Value::Snd(p) => Value::Snd(Box::new(subst_level_value(p, m))),
        Value::Either(a, b) => Value::Either(
            Box::new(subst_level_value(a, m)),
            Box::new(subst_level_value(b, m)),
        ),
        Value::Inl(a) => Value::Inl(Box::new(subst_level_value(a, m))),
        Value::Inr(b) => Value::Inr(Box::new(subst_level_value(b, m))),
        Value::Quotient(a, r) => Value::Quotient(
            Box::new(subst_level_value(a, m)),
            Box::new(subst_level_value(r, m)),
        ),
        Value::QuotMk(a) => Value::QuotMk(Box::new(subst_level_value(a, m))),
        Value::Lam { name, body } => Value::Lam {
            name: name.clone(),
            body: subst_level_closure(body, m),
        },
        Value::QuotLift => Value::QuotLift,
        Value::QuotInd => Value::QuotInd,
        Value::QuotSound => Value::QuotSound,
        Value::App(f, a) => Value::App(
            Box::new(subst_level_value(f, m)),
            Box::new(subst_level_value(a, m)),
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
        Core::Pair(a, b)
        | Core::Either(a, b)
        | Core::App(a, b)
        | Core::Ann(a, b) => {
            level_vars_core(a, out);
            level_vars_core(b, out);
        }
        Core::Inl(a)
        | Core::Inr(a)
        | Core::Fst(a)
        | Core::Snd(a)
        | Core::QuotMk(a)
        | Core::Lam { body: a, .. } => level_vars_core(a, out),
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
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Pretty-printing (de Bruijn core with a name stack)
// ---------------------------------------------------------------------------

/// Render a core term with shadowing-avoiding names. `names` maps levels to
/// display names (outermost first); globals render as `g<ix>` unless global
/// names are supplied.
pub fn pretty_core(term: &Core, globals_names: &[String]) -> String {
    let mut names: Vec<String> = Vec::new();
    pretty_core_with(term, &mut names, globals_names)
}

fn freshen(base: &str, taken: &[String]) -> String {
    if !taken.iter().any(|n| n == base) {
        return base.to_string();
    }
    let mut i = 1u32;
    loop {
        let cand = format!("{base}{i}");
        if !taken.iter().any(|n| n == &cand) {
            return cand;
        }
        i += 1;
    }
}

fn pretty_core_with(term: &Core, names: &mut Vec<String>, gnames: &[String]) -> String {
    match term {
        Core::Bound(ix) => {
            if *ix < names.len() {
                names[names.len() - 1 - ix].clone()
            } else {
                format!("?b{ix}")
            }
        }
        Core::Global(g, _) => gnames.get(*g).cloned().unwrap_or_else(|| format!("g{g}")),
        Core::Sort(s) => s.to_string(),
        Core::Void => "Void".to_string(),
        Core::Absurd => "absurd".to_string(),
        Core::SigRect => "sig_rect".to_string(),
        Core::EitherRect => "either_rect".to_string(),
        Core::Unit => "Unit".to_string(),
        Core::Pt => "()".to_string(),
        Core::UnitRect => "unit_rect".to_string(),
        Core::W => "W".to_string(),
        Core::Sup => "sup".to_string(),
        Core::WRect => "w_rect".to_string(),
        Core::Pi { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            let dom_s = pretty_core_with(dom, names, gnames);
            names.push(disp.clone());
            let cod_s = pretty_core_with(cod, names, gnames);
            names.pop();
            if disp == "_" {
                format!("({dom_s} -> {cod_s})")
            } else {
                format!("(({disp} : {dom_s}) -> {cod_s})")
            }
        }
        Core::Lam { name, body } => {
            // Collect nested lambdas: `\x y. b`.
            let mut params = vec![name.clone()];
            let mut cur = &**body;
            while let Core::Lam { name: n, body: b } = cur {
                params.push(n.clone());
                cur = b;
            }
            // Freshen all params against the context.
            let mut disp_params = Vec::new();
            for p in &params {
                let d = if p == "_" || p.is_empty() {
                    "_".to_string()
                } else {
                    freshen(p, names)
                };
                names.push(d.clone());
                disp_params.push(d);
            }
            let body_s = pretty_core_with(cur, names, gnames);
            for _ in &params {
                names.pop();
            }
            format!("\\{} . {body_s}", disp_params.join(" "))
        }
        Core::Sigma { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            let dom_s = pretty_core_with(dom, names, gnames);
            names.push(disp.clone());
            let cod_s = pretty_core_with(cod, names, gnames);
            names.pop();
            if disp == "_" {
                format!("({dom_s} and {cod_s})")
            } else {
                format!("(({disp} : {dom_s}) and {cod_s})")
            }
        }
        Core::Pair(a, b) => {
            format!(
                "({}, {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(b, names, gnames)
            )
        }
        Core::Either(a, b) => {
            format!(
                "({} or {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(b, names, gnames)
            )
        }
        Core::Inl(a) => {
            format!("(inl {})", pretty_core_with(a, names, gnames))
        }
        Core::Inr(b) => {
            format!("(inr {})", pretty_core_with(b, names, gnames))
        }
        Core::Quotient(a, r) => {
            format!(
                "(Quot {} {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(r, names, gnames)
            )
        }
        Core::QuotMk(a) => {
            format!("(quot_mk {})", pretty_core_with(a, names, gnames))
        }
        Core::QuotLift => "quot_lift".to_string(),
        Core::QuotInd => "quot_ind".to_string(),
        Core::QuotSound => "quot_sound".to_string(),
        Core::Fst(p) => {
            format!("(fst {})", pretty_core_with(p, names, gnames))
        }
        Core::Snd(p) => {
            format!("(snd {})", pretty_core_with(p, names, gnames))
        }
        Core::App(f, a) => {
            format!("({} {})", pretty_core_with(f, names, gnames), pretty_core_with(a, names, gnames))
        }
        Core::Let { name, ann, val, body } => {
            let ann_s = match ann {
                Some(a) => pretty_core_with(a, names, gnames),
                None => "_".to_string(),
            };
            let val_s = pretty_core_with(val, names, gnames);
            let disp = if name == "_" { "_".to_string() } else { freshen(name, names) };
            names.push(disp.clone());
            let body_s = pretty_core_with(body, names, gnames);
            names.pop();
            format!("(let {disp} : {ann_s} = {val_s} in {body_s})")
        }
        Core::Ann(e, t) => {
            format!(
                "({} : {})",
                pretty_core_with(e, names, gnames),
                pretty_core_with(t, names, gnames)
            )
        }
        // Holes display as written (`_`); positions come from spans in hole
        // error messages, so distinct holes need no numbering here.
        Core::Hole { .. } => "_".to_string(),
    }
}

/// Render a value by quoting it first (for error messages).
pub fn pretty_value(v: &Value, level: usize, globals: &GlobalVals, gnames: &[String]) -> String {
    let mut fuel = FUEL_LIMIT;
    match quote(level, v, globals, &mut fuel, 0) {
        Ok(c) => pretty_core(&c, gnames),
        Err(_) => "<stuck>".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn beta_reduces() {
        // (\x. x) * == *
        let globals = GlobalVals::new();
        let lam = Core::Lam { name: "x".into(), body: Box::new(Core::Bound(0)) };
        let app = Core::app(lam, Core::Sort(Sort::Star));
        let empty: Env = Vec::new();
        let v = eval(&app, &empty, &globals).unwrap();
        let mut fuel = FUEL_LIMIT;
        let w = whnf(&v, &globals, &mut fuel).unwrap();
        assert!(matches!(w, Value::Sort(Sort::Star)));
    }

    #[test]
    fn beta() {
        beta_reduces();
    }

    #[test]
    fn eta_conv_holds() {
        // \x. f x === f  (eta)
        let globals = GlobalVals::new();
        let f: Env = vec![Value::Var(0)];
        let lam_core = Core::Lam {
            name: "x".into(),
            body: Box::new(Core::App(
                Box::new(Core::Bound(1)),
                Box::new(Core::Bound(0)),
            )),
        };
        let lam_v = eval(&lam_core, &f, &globals).unwrap();
        let f_v = Value::Var(0);
        let mut fuel = FUEL_LIMIT;
        assert!(conv(1, &lam_v, &f_v, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
    }

    #[test]
    fn level_subst_renames_vars() {
        // `Type(?3)` under `[?3 := Type(?7)]` becomes `Type(?7)`; concrete
        // levels and `*` are untouched; instance entries map too.
        let mut m = HashMap::new();
        m.insert(3u32, Level::Var(7));
        let v = Value::Pi {
            name: "A".to_string(),
            dom: Box::new(Value::Sort(Sort::Type(Level::Var(3)))),
            cod: Closure::new(
                vec![Value::Sort(Sort::Star)],
                Core::Sort(Sort::Type(Level::Var(3))),
            ),
        };
        let out = subst_level_value(&v, &m);
        match out {
            Value::Pi { dom, cod, .. } => {
                assert!(matches!(*dom, Value::Sort(Sort::Type(Level::Var(7)))));
                assert!(matches!(*cod.term, Core::Sort(Sort::Type(Level::Var(7)))));
                // Closure env walked as well (`*` untouched).
                assert!(matches!(cod.env[0], Value::Sort(Sort::Star)));
            }
            _ => panic!("expected Pi"),
        }
        let g = Value::Global(2, vec![Level::Var(3), Level::Const(1)]);
        match subst_level_value(&g, &m) {
            Value::Global(2, inst) => {
                assert_eq!(inst, vec![Level::Var(7), Level::Const(1)]);
            }
            _ => panic!("expected Global"),
        }
    }

    #[test]
    fn level_vars_collected_once() {
        // Collector finds variables in types, closure envs, and instances —
        // deduplicated, in first-seen order.
        let v = Value::App(
            Box::new(Value::Global(0, vec![Level::Var(9)])),
            Box::new(Value::Sort(Sort::Type(Level::Var(4)))),
        );
        let mut out = Vec::new();
        level_vars_value(&v, &mut out);
        assert_eq!(out, vec![9, 4]);
        let mut out2 = Vec::new();
        level_vars_core(&Core::Sort(Sort::Star), &mut out2);
        assert!(out2.is_empty());
    }

    #[test]
    fn unit_eta_conv() {
        // Definitional uniqueness of `()`: converts with neutrals (which may
        // be Unit-typed), never with canonical intros of other types, sorts,
        // or type formers.
        let globals = GlobalVals::new();
        let t = |a: &Value, b: &Value| {
            let mut fuel = FUEL_LIMIT;
            conv(0, a, b, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap()
        };
        let pt = Value::Pt;
        // Neutrals: equal (both directions).
        assert!(t(&pt, &Value::Var(0)));
        assert!(t(&Value::Var(0), &pt));
        assert!(t(
            &pt,
            &Value::App(Box::new(Value::Var(0)), Box::new(Value::Var(1)))
        ));
        assert!(t(&pt, &Value::Global(3, vec![])));
        // Canonical others: unequal.
        assert!(!t(&pt, &Value::Inl(Box::new(Value::Var(0)))));
        assert!(!t(
            &pt,
            &Value::Pair(Box::new(Value::Pt), Box::new(Value::Pt))
        ));
        assert!(!t(&pt, &Value::Sort(Sort::Star)));
        assert!(!t(&pt, &Value::Void));
        assert!(!t(&pt, &Value::Unit));
    }

    #[test]
    fn sorts_not_equal() {
        let globals = GlobalVals::new();
        let mut fuel = FUEL_LIMIT;
        // Distinct concrete levels never convert ...
        assert!(!conv(
            0,
            &Value::Sort(Sort::Type(Level::Const(0))),
            &Value::Sort(Sort::Type(Level::Const(1))),
            &mut Vec::new(),
            &globals,
            &mut fuel,
            0,
            &mut Vec::new(),
            true
        )
        .unwrap());
        // ... and nothing lifts down into `*` ...
        assert!(!conv(
            0,
            &Value::Sort(Sort::Type(Level::Const(0))),
            &Value::Sort(Sort::Star),
            &mut Vec::new(),
            &globals,
            &mut fuel,
            0,
            &mut Vec::new(),
            true
        )
        .unwrap());
        // ... and `*` does NOT convert into `Type` (conversion is equality;
        // the `*`-into-`Type` direction is subsumption, which lives in the
        // checker's `require_sort_le`, not here — equating them inside
        // conversion collapses small and large motive families and smuggles
        // large elimination through small proofs).
        assert!(!conv(
            0,
            &Value::Sort(Sort::Star),
            &Value::Sort(Sort::Type(Level::Const(0))),
            &mut Vec::new(),
            &globals,
            &mut fuel,
            0,
            &mut Vec::new(),
            true
        )
        .unwrap());
        assert!(!conv(
            0,
            &Value::Sort(Sort::Star),
            &Value::Sort(Sort::Type(Level::Var(7))),
            &mut Vec::new(),
            &globals,
            &mut fuel,
            0,
            &mut Vec::new(),
            true
        )
        .unwrap());
    }

    #[test]
    fn w_rect_env_redex_fires_and_discriminates() {
        // Direct helper test (shape-only — no typing here): a complete
        // `w_rect` chain over a canonical `sup` chain reduces to `s a f ih`
        // (here `s` returns its first arg, so the result is `a`); partial
        // chains, neutral scrutinees, and non-W heads stay stuck (None).
        let globals = GlobalVals::new();
        let empty: Env = Vec::new();
        let mut fuel = FUEL_LIMIT;
        let a_ty = Core::Void;
        let b_fam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Void) };
        let p_mot = Core::Lam { name: "_".to_string(), body: Box::new(Core::Void) };
        // s := \a f ih. a
        let s_lam = Core::Lam {
            name: "a".to_string(),
            body: Box::new(Core::Lam {
                name: "f".to_string(),
                body: Box::new(Core::Lam {
                    name: "ih".to_string(),
                    body: Box::new(Core::Bound(2)),
                }),
            }),
        };
        let chain = |f: Core, a: Core| Core::app(f, a);
        let wre = chain(
            chain(chain(chain(chain(Core::WRect, a_ty.clone()), b_fam.clone()), p_mot.clone()), s_lam.clone()),
            chain(chain(chain(chain(Core::Sup, a_ty.clone()), b_fam.clone()), a_ty.clone()), b_fam.clone()),
        );
        let v = eval(&wre, &empty, &globals).unwrap();
        // `s a f ih` with `s` returning `a` (here `a` is `Void` itself).
        assert!(matches!(v, Value::Void));
        // Partial chain (4 args, missing scrutinee): stuck, not iota.
        let partial = chain(
            chain(chain(chain(Core::WRect, a_ty.clone()), b_fam.clone()), p_mot.clone()),
            s_lam.clone(),
        );
        let pv = eval(&partial, &empty, &globals).unwrap();
        let r = w_rect_env_redex(&pv, &Value::Pt, &empty, &globals, &no_metas, &mut fuel, EVAL_DEPTH_LIMIT).unwrap();
        assert!(r.is_none());
        // Neutral scrutinee (unknown global): stuck.
        let nv = eval(&partial, &empty, &globals).unwrap();
        let r2 = w_rect_env_redex(&nv, &Value::Global(7, Vec::new()), &empty, &globals, &no_metas, &mut fuel, EVAL_DEPTH_LIMIT).unwrap();
        assert!(r2.is_none());
        // Non-W head: stuck.
        let lamv = eval(&s_lam, &empty, &globals).unwrap();
        let r3 = w_rect_env_redex(&lamv, &Value::Pt, &empty, &globals, &no_metas, &mut fuel, EVAL_DEPTH_LIMIT).unwrap();
        assert!(r3.is_none());
    }

    #[test]
    fn w_rect_rebuild_keeps_free_vars() {
        // Iota through a NON-mirroring environment with an OPEN family:
        // the payload family mentions an outer free variable (`Var(0)`),
        // but the environment holds closed entries at every position. The
        // rebuilt IH must keep the free variable free — resolving quoted
        // indices against the live env rebinds it (here to `Void`) and
        // silently puts a type where a term belongs.
        let globals = GlobalVals::new();
        let mut fuel = FUEL_LIMIT;
        let void = Core::Void;
        let closed_fam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Void) };
        // s := \a f ih. ih Pt (forces the rebuilt IH, exposing its target).
        let s_lam = Core::Lam {
            name: "a".to_string(),
            body: Box::new(Core::Lam {
                name: "f".to_string(),
                body: Box::new(Core::Lam {
                    name: "ih".to_string(),
                    body: Box::new(Core::App(
                        Box::new(Core::Bound(0)),
                        Box::new(Core::Pt),
                    )),
                }),
            }),
        };
        // f := \_. Bound(1): ignores its argument, returns the outer free var.
        let f_lam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Bound(1)) };
        let chain = |f: Core, a: Core| Core::app(f, a);
        let wre = chain(
            chain(chain(chain(Core::WRect, void.clone()), closed_fam.clone()), closed_fam.clone()),
            s_lam.clone(),
        );
        let sup = chain(
            chain(chain(chain(Core::Sup, void.clone()), closed_fam.clone()), void.clone()),
            f_lam.clone(),
        );
        // Outer free variable at level 0; evaluation env mirrors nothing.
        let outer: Env = vec![Value::Var(0)];
        let funv = eval(&wre, &outer, &globals).unwrap();
        let argv = eval(&sup, &outer, &globals).unwrap();
        let env2: Env = vec![Value::Void, Value::Void];
        let r = w_rect_env_redex(&funv, &argv, &env2, &globals, &no_metas, &mut fuel, EVAL_DEPTH_LIMIT)
            .unwrap()
            .expect("canonical sup target must fire iota");
        // Peel the rebuilt stuck spine `w_rect A B P s w`; the target `w`
        // is `(f Pt)` = the outer free variable, still free.
        let mut head = r;
        let mut args = Vec::new();
        loop {
            match head {
                Value::App(f, a) => {
                    args.push(*a);
                    head = *f;
                }
                _ => break,
            }
        }
        assert!(matches!(head, Value::WRect));
        assert_eq!(args.len(), 5);
        assert!(
            matches!(args[0], Value::Var(0)),
            "rebuilt target must stay free, got {:?}",
            args[0]
        );
    }

    #[test]
    fn unit_iota() {
        // `unit_rect P b ()` reduces to `b` (iota); partial applications
        // stay stuck-neutral.
        let globals = GlobalVals::new();
        let empty: Env = Vec::new();
        let redex = Core::app(
            Core::app(Core::app(Core::UnitRect, Core::Absurd), Core::Void),
            Core::Pt,
        );
        let v = eval(&redex, &empty, &globals).unwrap();
        assert!(matches!(v, Value::Void));
        let partial = Core::app(Core::UnitRect, Core::Absurd);
        let w = eval(&partial, &empty, &globals).unwrap();
        assert!(matches!(w, Value::App(_, _)));
    }

    #[test]
    fn absurd_is_stuck_neutral() {
        // `absurd` never unfolds and has no iota rule: applications of it are
        // neutral, and it is only convertible to itself.
        let globals = GlobalVals::new();
        let mut fuel = FUEL_LIMIT;
        let app = Value::App(Box::new(Value::Absurd), Box::new(Value::Void));
        let w = whnf(&app, &globals, &mut fuel).unwrap();
        assert!(matches!(w, Value::App(_, _)));
        let mut fuel = FUEL_LIMIT;
        assert!(conv(0, &Value::Absurd, &Value::Absurd, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
        let mut fuel = FUEL_LIMIT;
        assert!(!conv(0, &Value::Absurd, &Value::Void, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
    }

    #[test]
    fn pair_iota() {
        // `fst (a, b)` and `snd (a, b)` reduce; stuck scrutinees stay stuck.
        let globals = GlobalVals::new();
        let empty: Env = Vec::new();
        let pair = Core::Pair(Box::new(Core::Sort(Sort::Star)), Box::new(Core::Void));
        let f = Core::Fst(Box::new(pair.clone()));
        let v = eval(&f, &empty, &globals).unwrap();
        assert!(matches!(v, Value::Sort(Sort::Star)));
        let s = Core::Snd(Box::new(pair));
        let v = eval(&s, &empty, &globals).unwrap();
        assert!(matches!(v, Value::Void));
        // Neutral scrutinee: stuck.
        let stuck = Core::Fst(Box::new(Core::Bound(0)));
        let env: Env = vec![Value::Var(0)];
        let v = eval(&stuck, &env, &globals).unwrap();
        assert!(matches!(v, Value::Fst(_)));
    }

    #[test]
    fn sigma_pair_duality() {
        // `(a, b)` is values only: `A and B` does NOT convert with it.
        let globals = GlobalVals::new();
        let mut fuel = FUEL_LIMIT;
        let empty: Env = Vec::new();
        let sigma = Core::Sigma {
            name: "_".to_string(),
            dom: Box::new(Core::Sort(Sort::Star)),
            cod: Box::new(Core::Sort(Sort::Star)),
        };
        let pair = Core::Pair(Box::new(Core::Sort(Sort::Star)), Box::new(Core::Sort(Sort::Star)));
        let sv = eval(&sigma, &empty, &globals).unwrap();
        let pv = eval(&pair, &empty, &globals).unwrap();
        assert!(!conv(0, &sv, &pv, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
    }

    #[test]
    fn sigma_eta() {
        // `p ≡ (fst p, snd p)`: a neutral converts with its expansion, and
        // a pair converts with a neutral iff the components do.
        let globals = GlobalVals::new();
        let mut fuel = FUEL_LIMIT;
        let p = Value::Var(0);
        let eta = Value::Pair(
            Box::new(Value::Fst(Box::new(Value::Var(0)))),
            Box::new(Value::Snd(Box::new(Value::Var(0)))),
        );
        assert!(conv(0, &p, &eta, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
        // Control: different neutrals stay unequal through eta.
        let mut fuel = FUEL_LIMIT;
        let q = Value::Pair(
            Box::new(Value::Fst(Box::new(Value::Var(1)))),
            Box::new(Value::Snd(Box::new(Value::Var(1)))),
        );
        assert!(!conv(0, &p, &q, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
        // Canonicals of other types never expand.
        let mut fuel = FUEL_LIMIT;
        let inl = Value::Inl(Box::new(Value::Var(0)));
        assert!(!conv(0, &eta, &inl, &mut Vec::new(), &globals, &mut fuel, 0, &mut Vec::new(), true).unwrap());
    }
}
