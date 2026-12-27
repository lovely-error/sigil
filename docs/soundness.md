# Soundness argument

An auditable inventory of what sigil-neo's soundness relies on: per rule,
the trusted premise, why it holds, where it is enforced in code, and where
it is pinned by tests. Cross-references: [`rules.md`](rules.md) for the
rule statements, [`theory.md`](theory.md) for the design rationale.

**Status.** Nothing below is fully mechanized yet; the soundness case
today is (a) adaptation of prior art (Luo's ECC for the core calculus),
(b) local code-enforced invariants ("type-preserving by construction",
"fail-safe toward stuckness"), and (c) an adversarial test corpus that
pins every known attack path. The final section lists what full assurance
still requires.

## What soundness means here

1. **Checker totality** — no crash, no hang on any input. Largely bought
   by construction: 100% safe Rust, `#![forbid(unsafe_code)]`, stdlib only,
   and fuel/depth caps on every evaluation gateway (`eval`, `whnf`,
   `do_apply`, `quote`, `conv` — `src/core.rs`). Exhaustion is an
   `EvalError`/`CheckError`, never a wrong answer or a hang.
2. **Type safety** — subject reduction (typing survives beta, delta, every
   iota, and eta) and canonical forms. This is where
   most of the inventory below lives.
3. **Consistency** — no closed term of `Void`. Via `absurd` this yields:
   nothing is provably always-false; in particular `Type0 : Type0` is
   underivable, and the impredicative bottom cannot be levered into a
   paradox.

## Design-level anchors (why the calculus shape is safe)

- **ECC shape, by construction.** `* : Type0` with `Type(n) : Type(n+1)`
  (`infer_sort_value`, `src/check.rs`) is Luo's ECC bottom `*`
  under a predicative hierarchy. However, because `*` is impredicative and
  supports large elimination on `Unit or Unit : *` (via `either_rect`), a
  classical set-theoretic model **does not** apply: impredicative `*` +
  large boolean elimination refutes classical Excluded Middle (Reynolds'
  theorem, demonstrated in `examples/hurkens_from_em.sig`). Consistency
  instead requires a constructive realizability / $\omega$-set / PER model
  (as in Luo 1994 inside a constructive metatheory, with `either`/`Sigma`/`W`
  and `Quot` interpreted without classical choice or proof irrelevance on `*`).
- **Stratification cannot collapse.** `Type(n) : Type(n)` is rejected
  directly ✗ (`examples/fail_levels.sig`, `fail_typetype.sig`,
  `fail_pi_level.sig`) and structurally: no symbolic `Succ`/`Max` nodes
  (`src/levels.rs`), so integer-represented levels cannot hide a
  self-containment; cycle formation surfaces as an unsatisfiable
  difference constraint.
- **The impredicative lever is capped.** Impredicativity into `*`
  (`pi_sort` `src/check.rs:1434`) is the historically loaded rule; it is
  safe only as long as nothing *projects* out of `*`-types into large
  types. Nothing does: `path` eliminates by application on `*`-motives
  only (`✗ examples/fail_leib_lift.sig`), `absurd` targets `A : Type ?`
  from an uninhabited `Void`, and everything inhabiting `*` (Sigma, sums,
  `W`, `Quot`) forms **predicatively** via `max` (`predicative_max`,
  `src/check.rs:1414`) — a small pair/sum/tree/quotient never smuggles a
  large component. Large elimination into `Type0` of predicatively formed
  data is permitted and is not a lever (`examples/either.sig` `bigcase`
  comment). The gate: `examples/fail_hurkens_star.sig` must keep failing
  (if it ever checks, the impredicative arm must revert to small motives).
- **Termination of unfolding is structural.** Globals reference *earlier*
  defs only — forward and self references are rejected ✗
  (`examples/fail_forward.sig`, `fail_self.sig`), so delta unfolds
  well-foundedly. There are no fixpoints and no primitives capable of
  building one ✗ (`examples/fail_bogus_rec.sig`). Behavior divergence is
  impossible; fuel exhaustion is the only failure mode.
- **Batch checking with markers.** Referencing a failed def is rejected
  (no cascade becoming "meaningful" later), and every def's universe
  constraints are solved (Bellman-Ford, `levels.rs:check_satisfiable`)
  before its global is recorded; stores are checkpointed per def and
  rolled back, so a failed comparison leaves no trace.

## Subject-reduction premises, per rule

Each item: the rule's sound premise, the argument, the enforcement point,
and the pin.

### Beta, delta, eta (Pi, Sigma, Unit) and Void irrelevance

- **Premise**: beta/delta preserve typing (standard application-calculus
  fact); eta (`Pi`, `Sigma`, `Unit`) and `Void` irrelevance are
  **type-directed**: conversion (`conv_type_m`, `conv_at_m`,
  `conv_neutral_m`, `src/core/conv.rs`) threads the comparison type through
  every recursive step, so Unit-eta fires solely at type `Unit`, `Void`
  irrelevance (`u ≡ v : Void` for neutrals) solely at type `Void`, Pair-eta
  solely at `Sigma`, and Pi-eta (pushing `Some(dom)` into `var_types`)
  solely at `Pi` — with no untyped `None => true` fallbacks.
- **Why it holds**: every entry point supplies either type-level
  equality (`conv_type_m`) or a concrete comparison type (`conv_at_m`),
  and failed comparisons roll back any speculative universe constraints
  pushed into `ucs`. Contravariant function subsumption (`subsumes`,
  `src/check.rs`) binds the fresh variable at the subtype domain `d2`
  (never the supertype `d1`) when comparing codomains.
- **Enforcement**: the typed conversion engine in `src/core.rs` plus
  type-directed unification in `src/check.rs`; pinned by the full
  checking suite, `examples/prelude.sig` `etaDemo`,
  `unit_and_sigma_neutral_transitivity`, `unit_eta_no_spurious_universe_cycle`,
  and `✗ examples/fail_subsumes_pmct.sig`.

### PMCT eta (parametricity)

- **Rule**: at any small-predicate type `(P:T -> *) -> P v -> P v`,
  every inhabitant converts uniformly with `\P x. x`; consequently
  `p P x ≡ x` for all `P : T -> *` and `x : P v` (including reflexive
  `quot_sound A R a b h` when `a ≡ b`).
- **Premise**: this is the parametricity/free-theorem principle behind
  `axiom pmct_eta_1` in Lean — a uniformity property of polymorphic
  terms, not an ordinary beta/delta/eta computation. It is an *adopted
  trusted rule*, alongside `quot_sound`. The rule is restricted to small
  predicate families `P : T -> *`; `P : T -> Type` is deliberately not
  identified (`✗ examples/fail_subsumes_pmct.sig`).
- **Enforcement**: `conv_at_m` and `pmct_eta_step` (`src/core/conv.rs`) use
  the threaded comparison type, context variable types (including domain
  types pushed under `Lam`/`Lam`), primitive constant types
  (`prim_conv_type`), and recorded global types (`GlobalDef.ty`),
  comparing endpoints type-directed at `T` under a bounded nesting budget
  (`PMCT_NESTING_LIMIT = 8`, decremented in `is_pmct_eta_type` so nested
  PMCT-equal endpoints reduce while recursion stays strictly bounded;
  sequential PMCT chains do not consume the budget). `pmct_eta_step` also
  normalizes projection heads (both bare `fst p`/`snd p` and applied
  `(fst p) a...`) and eliminator scrutinees (only when the scrutinee
  itself takes a PMCT step), and `typing.rs` / `unify.rs` reuse
  PMCT-aware head normalization (`norm_head`, `zonk_norm_head`,
  `value_type_norm`) with universe-constraint rollback on failure. Because
  `Lam`/`Lam` pushes `Some(dom)` and `subsumes` binds `d2`, `PMCT eta` is
  transitive, congruent under Pi subsumption and eliminators, and never
  leaks onto `P : T -> Type0`. Pins:
  `pmct_eta_holds`, `pmct_eta_preserves_extra_args`,
  `pmct_eta_lambda_transitivity_and_reflexive_sound`,
  `pmct_eta_eliminator_scrutinees_and_congruence`,
  `pmct_eta_proj_headed_applications`,
  `pmct_eta_type_head_normalization`,
  `pmct_eta_nested_endpoints`,
  `pmct_eta_unification_with_holes`,
  `subsumes_binds_subtype_domain_and_allows_small_congruence`.

### Sigma (pairs)

- **Introduction** (`check_pair` `src/check.rs:2876`): `(a, b)` checks
  only against a known Sigma — bare pairs cannot claim types
  (✗ `examples/fail_alias_let.sig`/`fail_alias_fst.sig` pin the
  corresponding smuggling of families through lets/projections).
- **Formation** (`predicative_max`): the `max` rule is what keeps
  projection sound — component types come from the Sigma's *validated*
  type, so `fst p : A` cannot manufacture largeness the formation refused
  (✗ `examples/fail_proj.sig`, `fail_sigma.sig`).
- **Iota**: `fst`/`snd`/`sig_rect` reduce by spine analysis in `do_apply`
  plus `whnf` routing; the `sig_rect` minor premise checks the reduct
  `f a b` against `P (a, b)` *at check time*, so iota is type-preserving
  by construction (`src/check.rs:62-71`).
- **Pair eta** (`src/core.rs:1140-1165`): components convert with
  projections; sound under the same conv contract as above.

### Sums (`or`)

- **Introduction** (`check_inject` `src/check.rs:2914`): the goal must
  whnf to a canonical sum, and the payload checks against the matching
  side; bare injections are rejected ✗ (`examples/fail_either.sig`).
- **`either_rect` iota** (`src/core.rs`): both sides reduce on
  canonical scrutinees; reducts are pre-checked against `P (inl a)` /
  `P (inr b)` at the minor premises. Dependent elimination uses an
  explicit motive (`examples/nat.sig`).

### `Void` and `Unit`

- **No `Void` introduction exists**: no constructors; `absurd`
  applications are stuck-neutral, so evaluation can never manufacture a
  canonical `Void` (✗ `examples/fail_void.sig`). This is the concrete
  form of the consistency claim.
- **Void irrelevance** (`conv_at`, `src/core/conv.rs`): any two neutrals
  `u, v : Void` convert at type `Void` (canonical values of other types,
  lambdas, sorts, and type formers are still rejected, and no `Void`-domain
  function eta is added). Pinned by `void_irrelevance_conv` and
  `void_irrelevance_holds`.
- **Unit eta** (`src/check.rs:107-115`): every neutral `u : Unit`
  converts with `()`. Sound under the conv contract; discharges payload
  equalities that older formulations needed axioms for
  (`examples/funext.sig`, `examples/nat.sig`).

### `W` (trees)

- **Formation** (`w_type` `src/check.rs:1446`): `?a, ?b <= ?m` — the
  formation level bounds both parts; complete spines recompute the level
  from actuals (`w_types_match_surface_spellings`), so small trees stay
  in `*`. ✗ `examples/fail_w.sig`.
- **Introduction**: `sup` has an explicit, validated Pi type
  (`sup_type`). ✗ malformed uses in `fail_w.sig`, `fail_bogus_rec.sig`.
- **Iota (`w_rect_reduce` inside `elim_redex`, `src/core.rs`)**:
  `w_rect` iota fires uniformly across `eval`, `do_apply`, and `whnf`
  (looping in `whnf_in` so chained eliminator reductions such as
  `either_rect` followed by `w_rect` reduce cleanly). The IH closure
  quotes its components one level above the maximum free level appearing
  in `A, B, P, s, f` and evaluates in a mirror environment `[Var(0)..Var(L-1)]`,
  preserving outer binders without capture (`w_rect_outer_binder_no_capture`,
  `w_rect_iota_fires_after_either_rect`).
- **Pin**: `examples/nat.sig` runs full `nat_ind` end-to-end (formation,
  iota, transport, eta interplay all exercised), and `nat_ind_stuck_at_sound`
  verifies that closed `indBool wtwo` computes via uniform PMCT eta while
  non-reflexive `quot_sound` stays stuck.

### Quotients and truncation

- **Formation**: predicative `max`; the relation is validated as
  `A -> A -> Type ?` — no equivalence proofs are *demanded*, so coherence
  obligations surface at elimination, not formation ✗
  (`examples/fail_quot_sort.sig`, `fail_quot.sig`).
- **`quot_lift`**: respectfulness `h : (a b : A) -> R a b -> LEIB(B, f a,
  f b)` is an *explicit* proof obligation (Leibniz inlined) — the
  eliminator cannot slide along non-respecting functions. Motive is
  non-dependent `B`; the dependent eliminator `quot_ind` is pinned to
  `*`-motives with transport-stated coherence, the same shape that makes
  Lean's `Quot.ind` sound.
- **`quot_sound`** is the system's primitive axiom (no iota, no
  exactness/reflection; non-reflexive `quot_sound` with `a ≢ b` stays
  stuck-neutral ✗ `examples/fail_quot_stuck.sig`, while reflexive
  `quot_sound` with `a ≡ b` satisfies uniform PMCT eta):
  relation proofs become `path` proofs between classes. Consistency is
  *relative to* the set-quotient model — the same standing
  Lean-type-theoretic axiom, not a computation rule. The only other
  adopted identification is [PMCT eta](#pmct-eta-parametricity), which is
  a conversion rule rather than a term former.
- **`Squash`** (derived): elimination requires an explicit constancy
  proof, which is precisely the obligation that makes Prop-free
  truncation sound; computation holds definitionally
  (`examples/quot.sig` `squashBeta`).

### Metas and holes

- **`unify` and `solve_meta`** (`src/check.rs`): Miller-pattern solving
  only, with occurs check, level scope bound to `origin_len`, and
  **creation-context typechecking**: candidate solutions are inverted
  back into the hole's `origin_ctx` and checked against its recorded type
  under an atomic `Checkpoint`/`urollback` (which snapshots `ucons`, the
  full `metas` table, and `postponed`). Quoting preserves metavariable
  spines (`Core::Hole { spine: Some(..) }`), and re-inferring a quoted
  hole validates every spine argument against `origin_ctx.types` (blocking
  both direct and second-order universe/subtyping smuggling).
- Bare `_` in type position (`check_ty`) elaborates as a typed hole of
  sort `Type(?l)` (so non-type or cyclic solutions fail).
- `drain_postponed` preserves any constraints pushed while solving, and
  both `check_decl_plain` and `check_decl_infer` reject definitions with
  any unsolved hole (`unsolved_holes`) OR any remaining deferred equation
  (`unresolved_postponed`), then zonk and assert meta-freedom before
  recording globals. Pins: `examples/holes.sig`,
  ✗ `fail_hole*.sig` (including `fail_hole_subtyping.sig`),
  `fail_alias` family.
- Conservative by design: postponement costs completeness, never
  soundness.

### Proof-gated rewrite rules (`rewrite <name>;`)

- **Rule**: a top-level `rewrite <name>;` directive promotes a closed,
  already-checked theorem `∀x̄. (P : T -> *) -> P l -> P r` into a
  computational rewrite rule `nf(l) ⇝ nf(r)` (or `nf(r) ⇝ nf(l)`).
  Unconditional rules (linear rules whose binder types are completely
  determined by LHS syntax with no `Pat::Wild` nodes or concrete sort
  narrowings) execute directly in `EvalCtx::whnf_in` (`src/core/eval.rs`);
  guarded rules execute in `ConvCtx::norm_for_conv` (`src/core/conv.rs`)
  and `quote_typed_m` (`src/core/quote.rs`) under a bounded nesting budget
  (`RW_GUARD_NESTING_LIMIT = 8`) once all runtime guards pass. A rejected
  directive records a checked error while leaving `<name>` valid as an
  ordinary theorem.
- **Premise**:
  1. **Consistency & subject reduction**: every rule restates a closed
     theorem already checked by the kernel in the empty context (nothing is
     postulated). Gate 2 requires *every* quantified binder `x_i` in the
     theorem telescope to appear in the normalized LHS so vacuous theorems
     over uninhabited types (such as `v : Void`,
     ✗ `examples/fail_rewrite_unused_void.sig`) can never become rules.
     Crucially, **non-circular static pattern forcing**
     (`verify_forced_pattern_and_guards`, `src/check/rewrite.rs`) re-checks
     every candidate LHS (both strictly linear and wildcard-linearized) with
     fresh unknown type metavariables `?Tk` for every theorem binder instead
     of assuming `var_types_norm`:
     - Any binder whose theorem type is not statically forced by the LHS
       eliminator/spine syntax is rejected (`DirectionReject::UnforcedBinderType`,
       blocking ✗ `examples/fail_rewrite_untyped_var.sig`), and duplicate
       occurrences that were only solvable circularly from telescope
       assumptions cannot become `Pat::Wild`
       (blocking ✗ `examples/fail_rewrite_forced_dot.sig`).
     - When a binder's forced type differs from its theorem type solely by
       narrowing `Type(?l)` to concrete `*` or `Type(n)` under matching
       contravariant `Pi` domains, Gate 2 emits a `SortFamilyGuard`, checked
       fail-closed at runtime by `ConvCtx::is_sort_le` without pushing
       universe constraints.
     - Every `Pat::Wild` dot-pattern emits a `WildEqGuard`, verified at
       runtime by `ConvCtx::check_wild_eq_guard` via typed `conv_at` against
       the rule's expected `orig` term — blocking subtyping/cumulativity
       widening attacks (e.g., `either_eta` on `either_rect * * (\_. Type0 or Type0)`).
     - Any universe level variable occurring in RHS must be bound by a
       non-wildcard LHS `Pat::Sort` node (`level_vars_pat_non_wild`).
  2. **Semantic lift**: turning a closed small-predicate Leibniz theorem
     `(P : T -> *) -> P l -> P r` into conversion also makes `M l ≡ M r`
     hold for large motives `M : T -> Type0`. This is sound in the
     constructive PER / set-quotient realizability model (where closed
     Leibniz-equal terms denote identical equivalence classes), while local
     hypotheses remain blocked from conversion (preserving
     ✗ `examples/fail_leib_lift.sig`).
  3. **Confluence & termination**: normalizing both sides to full
     $\beta\delta\iota R$-normal form via `quote_typed_m` eliminates
     $\delta$-overlaps; Gate 2 enforces non-variable neutral heads, redex
     freedom, strict binder exhaustiveness, non-circular forced dot-patterns
     (`Pat::Wild` with `allowed_locals` scope guards + runtime `WildEqGuard`),
     unary Miller codomain matching with outer-sentinel scope checks, and a
     relaxed structural CPO termination ordering (`@_right`, `λ_right`,
     matched `Lam`/`App` descent, variadic `Prim` spines; relaxed
     impredicative extraction relies on `FUEL_LIMIT`). Gate 3A verifies
     joinability of every $\iota$-critical pair on eliminator scrutinee
     variables in LHS while rejecting reducible non-variable scrutinees
     (`Pat::Wild`, `Pat::App(Pat::Var(_), ...)`, and
     `Pat::App(Pat::Wild { .. }, ...)`); Gate 3B verifies joinability of
     every rule-vs-rule critical pair (including proper self-overlaps and
     both `orig` payload + `allowed_locals` checks on `(Pat::Wild, Pat::Wild)`
     overlaps) via typed `conv_at` (failing closed on ambiguous $\lambda$/neutral
     or unary Miller overlaps). `FUEL_LIMIT` and `EVAL_DEPTH_LIMIT` remain
     the hard totality backstop. Note: confluence of user rewrite rules
     combined with typed $\eta$ remains an open theoretical gap outside
     mechanized metatheory.
- **Enforcement**: `src/core/rewrite.rs` (pattern validation, non-wildcard
  level-var checks, CPO, pattern unification, unconditional vs guarded rule
  capture), `src/core/conv.rs` (`SortFamilyGuard`, `WildEqGuard`,
  `guarded_rewrite_step` in `norm_for_conv`), `src/core/quote.rs`
  (`quote_typed_m`), and `src/check/rewrite.rs` (4-gate admission pipeline
  with non-circular static pattern forcing). Pins: `examples/rewrite.sig`,
  `examples/fail_funext_beta.sig`,
  ✗ `examples/fail_rewrite_comm.sig`,
  ✗ `examples/fail_rewrite_unused_void.sig`,
  ✗ `examples/fail_rewrite_iota_cp.sig`,
  ✗ `examples/fail_rewrite_overlap.sig`,
  ✗ `examples/fail_rewrite_untyped_var.sig`,
  ✗ `examples/fail_rewrite_forced_dot.sig`,
  `rewrite_soundness_rejects_untyped_var_and_circular_forced_dot`,
  `rewrite_wild_eq_guard_blocks_either_eta_subject_reduction_widening`,
  `rewrite_sort_family_guard_and_unconditional_classification`.

## The adversarial corpus (regression gates)

Every known attack path is pinned; run them as part of `cargo test`
(`include_str!` over `examples/`):

| Gate file | Attack it blocks |
|---|---|
| `fail_hurkens_star.sig` | **Consistency gate**: impredicativity + large motives → Hurkens' `V` in `*` |
| `fail_levels.sig`, `fail_typetype.sig`, `fail_pi_level.sig`, `fail_global_scheme_ty.sig` | `Type : Type` via concrete/inferred levels and retained global scheme constraints in type positions |
| `fail_alias*.sig`, `fail_tele.sig` | Saturated families smuggled as terms (via aliases, lets, projections, telescopes) |
| `fail_k_conv.sig` | K-as-conversion over-identifying branches |
| `fail_leib_lift.sig` | Leibniz proofs lifted into large motives |
| `fail_subsumes_pmct.sig` | Contravariant Pi subsumption leaking small-predicate PMCT eta onto large predicates |
| `fail_quot*.sig` | Bad carrier/relation shapes; stuck non-reflexive `quot_sound` eliminations |
| `fail_forward.sig`, `fail_self.sig`, `fail_bogus_rec.sig` | Non-terminating or self-referential unfolding |
| `fail_hole*.sig`, `fail_hole_subtyping.sig` | Unchecked/meta solutions escaping, context/subtyping mismatch (`* : *`, `Type0 : Type0`, second-order spine smuggling, closed Hurkens `Void`) |
| `fail_void.sig`, `fail_unit.sig` | Sort confusion (`() : Void`, `Unit : Unit`) |
| `fail_either.sig` | Bare injections, non-sum scrutinees, bad motives |
| `fail_rewrite_*.sig` | Unorientable commutativity, vacuous `Void` binder escape, non-joinable $\iota$-critical pairs, non-joinable rule-vs-rule overlaps, unforced binder types (`fail_rewrite_untyped_var.sig`), and circular `Pat::Wild` forcing (`fail_rewrite_forced_dot.sig`) |

Plus the positive corpus (each `examples/*.sig`) doubles as an
end-to-end exercise: `nat.sig`/`funext.sig` exercise the entire
W-iota + transport + eta machinery.

## Not claimed (yet)

Honest boundaries of the current assurance:

1. **Conversion is type-directed, not independently proof-checked.**
   `conv_at_m` / `conv_type_m` / `conv_neutral_m` enforce eta rules from
   the threaded comparison type with no untyped fallbacks, but there is
   still no independent kernel proof-term re-checker verifying that every
   caller passes a well-typed comparison type.
2. **Strong normalization is not proven.** Divergence is prevented
   operationally (fuel/depth caps make the checker total); the terms' own
   normalizability is empirical, backed by no fixpoints/no
   forward-refs + the ECC anchor.
3. **`quot_sound` is an adopted axiom** — consistent relative to a
   set-quotient model, but the model is not built here. **PMCT eta is an
   adopted parametricity principle**; consistency is relative to a
   parametric model of the calculus, which is likewise not built here.
4. **No mechanized metatheory.** The pen-and-paper subject-reduction
   argument is distributed across the code comments above.

## Roadmap to full assurance

1. **Engine invariants** (days): property tests — generated well-typed
   conversions must be symmetric and transitive in outcome; the
   `Void`-search oracle: a fuel-bounded generator enumerating candidate
   closed `Void` inhabitants must fail on every one.
2. **Grow the corpus** (ongoing): port the remaining standard paradoxes
   (Russell/Girard encodings, Coquand-style domain attacks) as new
   `fail_*` pins.
3. **Pen-and-paper metatheory** (weeks): the standard lemma list —
   context well-formedness, validity, subject reduction per reduction
   kind (beta, delta, each iota, eta, W closure), then normalization.
   The genuinely nonstandard delta is W-iota's environment quoting
   (`w_rect_reduce`, `src/core.rs`).
4. **Mechanization** (months, definitive): embed the core in Lean or
   Isabelle — syntax, typing, small-step reduction, Progress, Subject
   Reduction; then consistency by model. Given impredicative `*` plus large
   elimination on `Unit or Unit : *` (which refutes classical EM), the
   model must be a **constructive realizability / $\omega$-set / PER model**
   (not a classical proof-irrelevant set-theoretic model), into which
   Sigma/sums/`W`/quotients extend and `quot_sound` is validated.
