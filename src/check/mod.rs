//! Scope checking (surface -> de Bruijn core) + bidirectional type checking.
//!
//! ## Scope
//! - Locals resolve to `Bound` indices; shadowing allowed; `_` becomes a
//!   fresh inaccessible binder (`$wild<n>` internally, `_` on display).
//! - Globals resolve to `Global(ix)` for earlier `def`s only. Forward and
//!   self references are rejected (keeps unfolding well-founded without a
//!   separate productivity analysis; recursion/fixpoints are deferred).
//! - Referencing a *failed* earlier def is also an error (avoids cascades).
//!
//! ## Typing (bidirectional, ECC-shaped, cumulative upward)
//! - Sorts: `*` (impredicative bottom); `Type(l)` levels above. `* : Type0`;
//!   `Type(n) : Type(n+1)`; `Type(?a) : Type(?m)` with `?a < ?m`.
//! - `infer`: Var / Sort / App / Ann.
//! - `check`: Lam against Pi; everything else via `infer` + `expect_conv`
//!   (cumulativity for sorts, subsumption for functions, unification after),
//!   except neutrals denoting types against sort expectations, which
//!   formation-check instead (applied families in formation position;
//!   `Nat : Nat` still fails since its expectation is no sort).
//! - Telescope defs (`def f (x:A) ... [: R] = b`): with `: R`, sugar for
//!   Pi/Lam; without, the body's *type* is inferred and the recorded type
//!   closes the telescope over it (codomain inference for families).
//! - Holes (`_` in term position, `examples/holes.sig`): scope to
//!   `Core::Hole` (globally unique ids); `check` fills determined shapes
//!   (Pi eta-expansion, `()` for `Unit`) or records a metavariable;
//!   `expect_conv` routes through `unify` (Miller-pattern solving with
//!   occurs check + level bound, postponement with drain, zonking); unsolved
//!   holes fail the def with located typed-hole errors; `_` annotations
//!   infer like unannotated `let`s.
//! - `infer_sort(t)`: the sort `s` such that `t : s`.
//! - Pi formation (impredicative into `*`, predicative `max` otherwise).
//! - Conversion: NbE `conv` (beta/delta + eta; conversion is equality —
//!   sorts compare by equality, level variables by mutual `<=`).
//!   Fuel-limited; exhaustion is a checked error, never a hang.
//!   One-directional cumulativity (`*` and lower levels lift) and
//!   function subsumption live in the checker's `expect_conv`, not here.
//! - Universe constraints (`<=`/`<` over levels) accumulate in a global
//!   monotone store, checkpointed per def and cycle-checked (Bellman-Ford)
//!   at each successful def end. A failed comparison leaves no trace.
//!
//! ## Pi rule (sorts of domain-type × codomain-type → Pi sort)
//! - codomain a `*`-type → `*` (impredicative, ANY domain level — ECC's
//!   `(Type_i, Prop)`; Leibniz `path` needs exactly this).
//! - otherwise → predicative `max` (computed when concrete; fresh variable
//!   with `<=` bounds when variables are involved — no symbolic max nodes).
//!   Consequences, all intended:
//! - Leibniz `path` (motives `(T -> *)`-typed) lives in `*` for `T` at any
//!   level and eliminates definitionally.
//! - `* -> *`, `T -> *` live in `Type0`; quantifying over `Type(n)` lands in
//!   `Type(n+1)`; Hurkens' `V` lands in `Type0`, not `*`.
//! - Predicative Sigma/sums with full projections/case: formation is `max`
//!   (a small pair/sum never smuggles a large component). No `Type(n)` that
//!   contains itself (Girard-analog, checked directly + by the solver).
//!
//! ## Sigma (predicative — the cautious part)
//! `(x : A) and B` / `A and B` live at the LARGER of their parts (`max`,
//! computed when concrete, fresh-bounded variable otherwise). A small Sigma
//! never smuggles a large component, so projecting can never manufacture
//! largeness. Concretely: `Void and *` fits `Type0`, never `*` (pinned below).
//! `(a, b)` is values only (never a type spelling).
//!
//! ## `sig_rect` (dependent eliminator — implemented, same cautious footing)
//! `sig_rect A B P f (a, b) : P (a, b)` with iota `sig_rect A B P f (a, b) ≡ f a b`
//! (primitive constant, all args explicit, motives at any level). Safe for the
//! same reason predicative Sigma is: it eliminates a predicative Sigma,
//! exactly Coq's `sigT`-in-`Type` configuration. Iota is type-preserving
//! by construction (the reduct `f a b` is checked against `P (a, b)` at the
//! minor premise), spends fuel like beta, and fires via spine analysis in
//! `do_apply` (so global-aliased eliminators count) plus `whnf` routing (so
//! redexes completed by unfolding still reduce). Pair-eta holds definitionally
//! (`p ≡ (fst p, snd p)` in `conv`, like function and Unit eta).
//!
//! ## `either_rect` (sums — same cautious footing as Sigma)
//! `A or B` forms predicatively (`max`); `inl`/`inr` check against known
//! sums; `either_rect A B P f g e : P e` with iota on both sides (primitive
//! constant, motives at any level, sides at any level — large sides are now
//! expressible, predicative formation keeps them honest).
//!
//! ## Quotients (`Quot A R` — predicative set-quotients, `examples/quot.sig`)
//! Formation needs `A : Type ?` and `R : A -> A -> Type ?` (validated shape —
//! bare relations, no equivalence proofs required); the quotient lives at the
//! `max`. `quot_mk a` checks against a known quotient (ambiguous bare, like
//! injections). `quot_lift A R B f h q : B` needs explicit respectfulness
//! (`h : ∀ a b, R a b → LEIB(B, f a, f b)`, Leibniz inlined); iota
//! `lift … (quot_mk a) ≡ f a` fires in `do_apply` on complete spines.
//! `quot_sound A R a b h` turns `R`-proofs into `path` proofs (delta+beta
//! interop with the inlined shape) — the one axiom: stuck-neutral primitive,
//! no iota, no exactness (reflection stays out).
//! `quot_ind` (dependent, `*`-motives only — Leibniz transport applies the
//! proof to `P` itself, which needs `P : Q -> *`, exactly why `path_subst`
//! pins its motive) carries transport-stated coherence; see its builder.
//! Truncation (`Squash`) is derived from the trivial relation, not primitive.
//!
//! ## `Unit` (`Unit : *`, `()` inferable, `unit_rect` dependent, Unit-eta)
//! Single-constructor types need no paradox review: `Unit` adds no smuggling
//! (no content to project) and `unit_rect P b u : P u` eliminates into
//! motives at any level with iota `unit_rect P b () ≡ b`. `()` infers
//! unambiguously (unlike pairs/sums there is no missing side), so it joins
//! the neutrals; this also unlocks closed sum inhabitants (`inl ()`).
//! Conversion (`conv_at_m`) identifies every neutral at type `Unit` with `()`
//! (definitional uniqueness — no axiom, strictly type-directed at `Unit`).
//!
//! ## `W` (well-founded trees — the general (co)recursion scheme)
//! `W : (A:Type(?a)) -> (B:(A->Type(?b))) -> Type(?m)` with `?a, ?b <= ?m`;
//! complete `W A B` spines compute their level from the actuals (small-data
//! trees still live in `*`). `sup` introduction and dependent `w_rect` (all
//! primitive constants, all args explicit, motives at any level). The iota rule
//! `w_rect A B P s (sup A B a f) ≡ s a f (λb. w_rect A B P s (f b))` builds
//! its induction-hypothesis closure inside `elim_redex` (`w_rect_reduce`,
//! quoting one level above the maximum free level in `A, B, P, s, f` into a
//! mirror environment), so it fires uniformly across `eval`, `do_apply`, and
//! `whnf` (including when `sup` emerges after another eliminator reduces).
//!
//! ## Nat, derived two ways (`examples/nat.sig`), induction included
//! - STRUCTURAL (`WNat := W Bool Bf` with split `Bf(inl)=Void`,
//!   `Bf(inr)=Unit` written with `either_rect`): formation, introduction,
//!   non-dependent recursion (`nat_rec`, computing definitionally), AND
//!   dependent induction (`nat_ind`) all check. The ingredients, each
//!   load-bearing: (i) `either_rect` motives generalize over every
//!   scrutinee-dependent premise (`f2`, `ih2` as motive binders — the
//!   convoy pattern), so canonical labels let stuck families reduce by
//!   iota; (ii) definitional Unit-eta discharges payload equalities;
//!   (iii) funext derived from quotients (`examples/funext.sig` — classes
//!   by `quot_sound`, reflexivity transported along the class-path,
//!   conversion closing by iota-under-eta, no exactness) discharges
//!   child-function equalities; (iv) the inner `either_rect` motive
//!   generalizes over the induction hypothesis, since `f : Bf a` cannot
//!   fit `Bf a2` for abstract `a2`.
//! - COMPUTATIONAL (Church `Nat := (T:*) -> T -> (T -> T) -> T`, admitted by
//!   impredicativity into `*`): closed numerals compute definitionally by
//!   beta alone (`plus one one ≡ two`, proven); dependent induction still
//!   missing (Geuvers: underivable for Church encodings).
//!
//! CONSISTENCY GATE: `fail_hurkens_star.sig` must keep failing. Motives at
//! any level plus the impredicative bottom is the historically loaded shape
//! (cf. Coq's singleton restriction on `Prop`); if that probe ever checks,
//! motives go back to small levels.
//!
//! ## Universe polymorphism (typical ambiguity + explicit instances)
//! Bare surface `Type` elaborates to a fresh level variable per occurrence.
//! Each definition is generalized over the variables in its type+value,
//! retaining the constraints added while checking it (schemes live alongside
//! globals). Every *reference* mints a fresh instance (`Global(ix, inst)` in
//! the core — positional, in scheme order): inference substitutes the
//! instance into the stored type and re-adds retained constraints
//! (substituted); evaluation unfolds by substituting into the stored value
//! (pure — instances are data). Conversion compares instances pairwise,
//! recording both-direction `<=` on variables. So one `id` serves `Type0`
//! and `Type5` alike (pinned by tests below); conflicting requirements never
//! meet across uses. Primitives are schematic for free (fresh variables per
//! `infer` call, no retained constraints).

mod scope;
mod decl;
mod rewrite;
mod universes;
mod typing;
mod unify;
mod zonk;

#[cfg(test)]
mod tests;

use crate::core::{
    eval_m, pretty_core, quote_m, subst_vars_value, value_type, whnf_m,
    Closure, ConvCtx, Core, Env, EvalCtx, EvalError, GlobalVals, RewriteReject, Sort, Value,
    DEPTH_LIMIT, FUEL_LIMIT,
};
use crate::levels::{Constraint, Level, LevelSupply};
use crate::lexer::{Span, line_col};
use crate::meta::free_levels_value;
use std::collections::HashMap;
use std::fmt;

// ---------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct CheckError {
    pub msg: String,
    pub span: Option<Span>,
}

impl CheckError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self { msg: msg.into(), span: None }
    }
    pub fn spanned(msg: impl Into<String>, span: Span) -> Self {
        Self { msg: msg.into(), span: Some(span) }
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.span {
            Some(sp) => write!(f, "{} (at {}..{})", self.msg, sp.start, sp.end),
            None => write!(f, "{}", self.msg),
        }
    }
}

impl std::error::Error for CheckError {}

impl From<EvalError> for CheckError {
    fn from(e: EvalError) -> Self {
        CheckError::new(e.msg)
    }
}


// ---------------------------------------------------------------------------
// Checker state
// ---------------------------------------------------------------------------

/// A checked (or failed) top-level definition.
#[derive(Debug, Clone)]
pub struct Decl {
    pub name: String,
    pub ty: Core,
    pub val: Core,
    pub ok: bool,
    pub error: Option<String>,
}

/// Result of a top-level `rewrite <name>;` directive.
#[derive(Debug, Clone)]
pub struct RewriteEntry {
    pub name: String,
    pub span: Span,
    /// `Ok(rule_id)` indexes into `gvals.rules`; `Err(reason)` records why admission failed.
    pub outcome: Result<usize, RewriteReject>,
}

/// A universe scheme: the level variables a definition was generalized over
/// (in instance order) plus the constraints mentioning them. Uses freshen
/// every variable and re-add retained constraints (substituted), so one
/// definition serves all levels.
#[derive(Debug, Clone, Default)]
pub struct Scheme {
    /// Scheme variable ids, in instance order (`inst[i]` replaces `vars[i]`).
    pub vars: Vec<u32>,
    /// Constraints retained from checking (over `vars`).
    pub constraints: Vec<Constraint>,
}

impl Scheme {
    fn arity(&self) -> usize {
        self.vars.len()
    }
}

/// Typing context: parallel stacks for types and values of locals.
#[derive(Debug, Clone, Default)]
struct Ctx {
    types: Vec<Option<Value>>, // types of levels (`None` only for untyped padding)
    values: Env,               // values of levels
}

impl Ctx {
    fn len(&self) -> usize {
        self.types.len()
    }
    fn push(&mut self, ty: Value, val: Value) {
        self.types.push(Some(ty));
        self.values.push(val);
    }
    fn push_untyped(&mut self, val: Value) {
        self.types.push(None);
        self.values.push(val);
    }
    fn conv_types(&self, level: usize) -> Vec<Option<Value>> {
        let mut types: Vec<Option<Value>> = self.types.iter().take(level).cloned().collect();
        while types.len() < level {
            types.push(None);
        }
        types
    }
}

pub struct Checker {
    /// Global names in source order.
    pub gnames: Vec<String>,
    /// Global types (as values, for application checking) by def index.
    gtypes: Vec<Option<Value>>,
    /// Global values (for delta) by def index.
    gvals: GlobalVals,
    /// Universe schemes by def index (parallel to globals; empty for failed
    /// defs, which poisons later references before instantiation matters).
    gschemes: Vec<Scheme>,
    /// Whether each def failed (poisons later references).
    failed: Vec<bool>,
    /// Checked decls in order.
    pub decls: Vec<Decl>,
    /// Checked `rewrite <name>;` directives in source order.
    pub rewrites: Vec<RewriteEntry>,
    wild_counter: u32,
    /// Fresh-hole supply for surface and elaboration-generated holes. Never
    /// reset or rolled back: uniqueness is forever, like `wild_counter`.
    hole_supply: u32,
    /// Per-checker universe level variable supply (no process-global state).
    levels: LevelSupply,
    /// Universe constraints collected during checking (global, monotone).
    /// Solved (cycle-checked) at each successful def end; truncated back to a
    /// per-def checkpoint on failure so speculative constraints never leak.
    ucons: Vec<Constraint>,
    /// Metavariables elaborated from `_` holes for the current definition,
    /// keyed by globally unique hole id. Cleared at each `check_decl` start
    /// (no metavariable may escape a definition) and snapshotted in full by
    /// `Checkpoint` so speculative checks roll back cleanly.
    metas: HashMap<u32, MetaEntry>,
    /// Deferred conversion problems involving metas (flex-flex pairs and
    /// non-pattern flex-rigid pairs), stored alongside the checking context
    /// and optional comparison type so draining preserves type-directed
    /// conversion, binder types, and scope.
    postponed: Vec<(Ctx, Value, Value, Option<Value>)>,
    /// Program source, for rendering hole spans as line:col in error
    /// messages (set once per `check_program`).
    source: String,
}

/// Checkpoint covering every mutable checking store: universe constraints,
/// metavariable table (cloned so pre-existing meta assignments and metadata
/// roll back atomically), and postponed unification equations.
#[derive(Clone)]
struct Checkpoint {
    ucons: usize,
    metas: HashMap<u32, MetaEntry>,
    postponed: usize,
}

/// Outcome of one unification step. `Defer` means consistent-so-far
/// (postponed, or solved without changing the verdict): callers accept, the
/// end-of-def drain decides. Only `Mismatch` is a type error here; internal
/// `Err` is fuel/exhaustion, never a mismatch.
#[derive(Debug, PartialEq, Eq)]
enum UOut {
    Eq,
    Defer,
    Mismatch,
}

/// A solved metavariable's template: `params` records the de Bruijn levels
/// from the Miller-pattern spine at solving time; instantiating at `spine`
/// substitutes `Var(params[j]) -> spine[j]` into `body`.
#[derive(Debug, Clone)]
struct MetaSolution {
    params: Vec<usize>,
    body: Value,
}

/// One elaborated `_` hole: at most one metavariable per surface hole per
/// definition (re-encounters — e.g. quote-then-infer roundtrips — resolve the
/// same id; see `ensure_meta`).
#[derive(Debug, Clone)]
struct MetaEntry {
    /// Surface location of the `_` (for typed-hole errors).
    span: Span,
    /// The hole's type, if known (check-mode and `check_ty` elaboration
    /// always know it; lazy unify contact in unit tests may not).
    ty: Option<Value>,
    /// Checking context at the hole's creation site (where `ty` lives).
    /// Solutions are inverted back into this context and typechecked against
    /// `ty` before assignment.
    origin_ctx: Option<Ctx>,
    /// Minimum context length across encounters. Solutions may only mention
    /// pattern positions below this.
    origin_len: usize,
    /// The solution, if assigned (always a spine-parameterized template).
    assigned: Option<MetaSolution>,
}

impl Default for Checker {
    fn default() -> Self {
        Self::new()
    }
}

impl Checker {
    pub fn new() -> Self {
        Self {
            gnames: Vec::new(),
            gtypes: Vec::new(),
            gvals: GlobalVals::new(),
            gschemes: Vec::new(),
            failed: Vec::new(),
            decls: Vec::new(),
            rewrites: Vec::new(),
            wild_counter: 0,
            hole_supply: 0,
            levels: LevelSupply::new(),
            ucons: Vec::new(),
            metas: HashMap::new(),
            postponed: Vec::new(),
            source: String::new(),
        }
    }

    pub fn has_errors(&self) -> bool {
        self.failed.iter().any(|f| *f) || self.rewrites.iter().any(|r| r.outcome.is_err())
    }

    pub fn rewrite_rules(&self) -> &[crate::core::RewriteRule] {
        self.gvals.rules.rules()
    }

    pub(super) fn fresh_level(&mut self) -> Level {
        self.levels.fresh_level()
    }

    /// Fresh ambiguous sort core (`Type(?a)`, typical ambiguity). Every call
    /// mints an independent variable — shares nothing.
    pub(super) fn fresh_sort(&mut self) -> Core {
        Core::Sort(Sort::Type(self.levels.fresh_level()))
    }

    fn eval(&self, term: &Core, env: &Env) -> Result<Value, EvalError> {
        eval_m(term, env, &self.gvals, &|id, sp| resolve_meta(&self.metas, id, sp))
    }

    fn whnf(&self, v: &Value, fuel: &mut u32) -> Result<Value, EvalError> {
        whnf_m(v, &self.gvals, &|id, sp| resolve_meta(&self.metas, id, sp), fuel)
    }

    fn quote(&self, level: usize, v: &Value, fuel: &mut u32) -> Result<Core, EvalError> {
        quote_m(level, v, &self.gvals, &|id, sp| resolve_meta(&self.metas, id, sp), fuel, 0)
    }

    fn conv_type(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        var_types: &mut Vec<Option<Value>>,
        fuel: &mut u32,
    ) -> Result<bool, EvalError> {
        let metas = &self.metas;
        let lookup = |id, sp: &[Value]| resolve_meta(metas, id, sp);
        let mut conv = ConvCtx::new(&self.gvals, &lookup, fuel, &mut self.ucons, true);
        conv.conv_type(level, a, b, var_types, 0)
    }

    fn conv_at(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        ty: &Value,
        var_types: &mut Vec<Option<Value>>,
        fuel: &mut u32,
    ) -> Result<bool, EvalError> {
        let metas = &self.metas;
        let lookup = |id, sp: &[Value]| resolve_meta(metas, id, sp);
        let mut conv = ConvCtx::new(&self.gvals, &lookup, fuel, &mut self.ucons, true);
        conv.conv_at(level, a, b, ty, var_types, 0)
    }

    fn conv_neutral(
        &mut self,
        level: usize,
        a: &Value,
        b: &Value,
        var_types: &mut Vec<Option<Value>>,
        fuel: &mut u32,
    ) -> Result<Option<Value>, EvalError> {
        let metas = &self.metas;
        let lookup = |id, sp: &[Value]| resolve_meta(metas, id, sp);
        let mut conv = ConvCtx::new(&self.gvals, &lookup, fuel, &mut self.ucons, true);
        conv.conv_neutral(level, a, b, var_types, 0)
    }

    fn synth_value_type(
        &self,
        v: &Value,
        ctx: &Ctx,
        level: usize,
    ) -> Result<Option<Value>, CheckError> {
        let var_types = ctx.conv_types(level);
        let mut fuel = FUEL_LIMIT;
        let lookup = |id, sp: &[Value]| resolve_meta(&self.metas, id, sp);
        let mut ectx = EvalCtx::new(&self.gvals, &lookup, &mut fuel);
        value_type(v, &var_types, &mut ectx, 0).map_err(CheckError::from)
    }

    fn apply_closure(&self, c: &Closure, arg: Value) -> Result<Value, EvalError> {
        c.apply_m(arg, &self.gvals, &|id, sp| resolve_meta(&self.metas, id, sp))
    }

    pub fn report(&self) -> String {
        let mut s = String::new();
        for d in &self.decls {
            if !d.ok {
                s.push_str(&format!(
                    "def {} (FAIL) : {}\n  = {}\n",
                    d.name,
                    pretty_core(&d.ty, &self.gnames),
                    pretty_core(&d.val, &self.gnames),
                ));
            }
            if let Some(e) = &d.error {
                s.push_str(&format!("  error: {e}\n"));
            }
        }
        for r in &self.rewrites {
            if let Err(reason) = &r.outcome {
                s.push_str(&format!(
                    "rewrite {} (FAIL)\n  error: {reason}\n",
                    r.name,
                ));
            }
        }
        if !self.has_errors() {
            s.push_str("=> all definitions checked OK\n");
        } else {
            s.push_str("=> some definitions FAILED to check\n");
        }
        s
    }

    fn globals_map(&self) -> HashMap<String, (usize, usize)> {
        // First occurrence wins: later duplicates are recorded as failures
        // (see `check_program`), and later references must keep resolving to
        // the original — pointing them at the failed duplicate entry would
        // poison uses of a good definition (fail-closed either way, but the
        // error would blame the wrong def).
        let mut m = HashMap::new();
        for (i, n) in self.gnames.iter().enumerate() {
            let arity = self.gschemes.get(i).map(|s| s.arity()).unwrap_or(0);
            m.entry(n.clone()).or_insert((i, arity));
        }
        m
    }

    // -- holes / metavariables -----------------------------------------------
    // Surface `_` in term position elaborates to a hole the checker must
    // fill (see `Core::Hole` / `Value::Meta`). Holes solve in two ways:
    // determined shapes checked directly (Pi eta-expansion, the `()` inhabitant
    // of `Unit`), and Miller-pattern unification against rigid terms. Anything
    // else stays deferred and becomes a typed-hole error at the end of the
    // definition (unsolved holes fail the def — never recorded facts).
    //
    // Soundness notes (all load-bearing):
    // - One assignment per id, ever: solving substitutes a value valid in
    //   every occurrence context (Miller-pattern spine, occurs-checked,
    //   levels below `origin_len`, which contexts only grow past).
    // - Unknowns never alias: flex-flex pairs postpone, never assign.
    // - Nothing escapes: `check_decl` drains postponements, reports unsolved
    //   holes, zonks, and asserts meta-freedom before recording globals.

    /// Checkpoint covering every mutable checking store (universes, metas,
    /// postponements): a failed or speculative check leaves no trace anywhere.
    fn ucheckpoint(&self) -> Checkpoint {
        Checkpoint {
            ucons: self.ucons.len(),
            metas: self.metas.clone(),
            postponed: self.postponed.len(),
        }
    }

    fn urollback(&mut self, ckpt: &Checkpoint) {
        self.ucons.truncate(ckpt.ucons);
        self.metas = ckpt.metas.clone();
        self.postponed.truncate(ckpt.postponed);
    }

    /// Fresh hole id (surface and elaboration-generated holes share one
    /// never-reset supply, so ids are globally unique).
    fn fresh_hole(&mut self) -> u32 {
        let id = self.hole_supply;
        self.hole_supply += 1;
        id
    }

    /// Location string for a hole span (`line:col`, or byte offsets when no
    /// source was stashed — e.g. hand-built test programs).
    fn hole_loc(&self, span: Span) -> String {
        if self.source.is_empty() {
            return format!("byte {}..{}", span.start, span.end);
        }
        let (l, c) = line_col(&self.source, span.start);
        format!("line {l}, col {c}")
    }
}

fn resolve_meta(metas: &HashMap<u32, MetaEntry>, id: u32, spine: &[Value]) -> Option<Value> {
    resolve_meta_in(metas, id, spine, 0)
}

fn resolve_meta_in(
    metas: &HashMap<u32, MetaEntry>,
    id: u32,
    spine: &[Value],
    depth: u32,
) -> Option<Value> {
    if depth > DEPTH_LIMIT {
        return None;
    }
    let sol = metas.get(&id).and_then(|e| e.assigned.as_ref())?;
    let inst = instantiate_meta_sol(sol, spine)?;
    match inst {
        Value::Meta { id: next_id, span, spine: next_spine } => Some(
            resolve_meta_in(metas, next_id, &next_spine, depth + 1)
                .unwrap_or(Value::Meta { id: next_id, span, spine: next_spine }),
        ),
        other => Some(other),
    }
}

fn instantiate_meta_sol(sol: &MetaSolution, spine: &[Value]) -> Option<Value> {
    if sol.params.len() == spine.len() {
        let mut map = HashMap::new();
        for (&p, v) in sol.params.iter().zip(spine.iter()) {
            map.insert(p, v.clone());
        }
        return Some(subst_vars_value(&sol.body, &map));
    }
    let mut ls = Vec::new();
    free_levels_value(&sol.body, &mut ls);
    if ls.is_empty() {
        return Some(sol.body.clone());
    }
    let mut map = HashMap::new();
    for l in ls {
        let pos = sol.params.iter().position(|&p| p == l)?;
        let v = spine.get(pos)?;
        map.insert(l, v.clone());
    }
    Some(subst_vars_value(&sol.body, &map))
}

fn whnfed(v: &Value, c: &Checker) -> Value {
    let mut fuel = FUEL_LIMIT;
    c.whnf(v, &mut fuel).unwrap_or_else(|_| v.clone())
}

fn is_type_head(v: &Value) -> bool {
    matches!(
        v,
        Value::Sort(_)
            | Value::Pi { .. }
            | Value::Sigma { .. }
            | Value::Either(_, _)
            | Value::Quotient(_, _)
    ) || matches!(v, Value::Prim(p) if p.is_type_head())
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

/// Parse + scope + check a program. Never panics on user input; per-def
/// failures are recorded in the returned [`Checker`].
pub fn check_program(src: &str) -> Result<Checker, String> {
    let decls = crate::parser::parse_program(src)
        .map_err(|e| format!("{e} at {} ({})", e.span.start, snippet(src, e.span)))?;
    let mut checker = Checker::new();
    checker.source = src.to_string();
    checker.check_program(decls);
    Ok(checker)
}

fn snippet(src: &str, span: Span) -> String {
    use crate::lexer::line_col;
    let (l, c) = line_col(src, span.start);
    let line = src.lines().nth(l.saturating_sub(1)).unwrap_or("");
    format!("line {l}, col {c}: {line:.80}")
}