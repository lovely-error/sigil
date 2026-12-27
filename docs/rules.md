# Formation, introduction, elimination, computation

Every type former of `sigil-neo` as its four rule kinds, as implemented.
Each rule carries its code anchor; ✗ lines fail by design and each such
boundary is pinned in an `examples/fail_*.sig` file (tour in
`docs/examples.md`). Snippets check with `cargo run -- check`.

## Notation

- `Γ` — a context (telescope of `x : T` bindings); `Γ, x : A` extends it
  with `x : A`. Judgments `Γ ⊢ t : T` are read by the bidirectional checker
  (`src/check.rs:check`) as "check `t` against `T`" or "infer `T` for `t`"
  depending on the form of `t` (see *Checking direction* below).
- `s`, `s₁`, `s₂` — sorts; the two sort families are `*` and `Type(l)`.
- `max(s₁, s₂)` — the larger sort (`predicative_max`,
  `src/check.rs:1414`): computed when both sides are concrete, else a fresh
  level variable with `<=` bounds from both sides — no symbolic max nodes.
- `b[a/x]` — capture-avoiding substitution of `a` for `x` in `b`.
- `LEIB(X, u, v)` — the Leibniz shape *inlined* at use sites:
  `(P : (X -> *)) -> P u -> P v` (the statement `path X u v` makes;
  `src/check.rs` header). Primitives inline it rather than depending on
  the derived `path` — that is why the notation exists.
- `≡` — definitional equality: holds in type-directed conversion
  (`conv_type_m` / `conv_at_m` / `conv_neutral_m`, `src/core.rs`, NbE —
  beta + delta + iota + eta, including uniform PMCT eta), so it
  needs no proof term. `quot_sound` is the primitive axiom: equations
  between distinct classes go through that proof.

## Checking direction

Introductions never infer (`src/check.rs:check`): lambdas check against a
Pi, pairs against a Sigma, `inl`/`inr` against a known sum, `quot_mk`
against a known quotient — bare, their types are ambiguous (any sum, any
Sigma; and ✗ pairs are never type spellings, `examples/fail_sigma.sig`).
Two exceptions with fully determined types: `()` infers
(`infer` `Pt` arm) and `sup` infers (a primitive with an explicit Pi
type). Eliminators always infer (via `infer`'s App arm). The rules below
mark the check-only introductions.

Motives: `sig_rect`/`either_rect`/`unit_rect`/`w_rect` take motives at any
level (predicative formation keeps large elimination honest);
`quot_ind` is pinned to `*`-motives (`docs/theory.md`).

## Sorts

- **Formation** (axioms, `infer_sort_value` `src/check.rs:1261`):

```text
⊢ *        : Type0
⊢ Type(n)  : Type(n+1)
⊢ Type(?a) : Type(?m)          -- fresh ?m with ?a < ?m
```

  Bare `Type` elaborates to a fresh level variable per occurrence and
  generalizes per definition (`docs/theory.md`).
- **Introduction**: the connectives below are how sorts are inhabited;
  sorts themselves have none.
- **Elimination / Computation**: none (no universe case analysis).

```sigil
def climb : Type1 = Type0;   -- ok: Type0 : Type1
```

✗ `Type(n) : Type(n)` and `* : *` (`examples/fail_levels.sig`,
`fail_typetype.sig`).

## Pi: `(x : A) -> B` / `A -> B`

- **Formation** (`pi_sort` `src/check.rs:1434`):

```text
Γ ⊢ A : s₁     Γ, x:A ⊢ B : s₂
─────────────────────────────────   s = pi_sort(s₁, s₂)
Γ ⊢ (x : A) -> B : s
```

  `pi_sort`: codomain a `*`-type → `*`, for *any* domain level
  (impredicative, ECC's `(Type_i, Prop)`); otherwise predicative
  `max(s₁, s₂)`.
- **Introduction** (check-only, `check` `src/check.rs:2639`):

```text
Γ, x:A ⊢ b : B
────────────────────────────
Γ ⊢ \x. b : (x : A) -> B
```

- **Elimination** (`infer` App; computed by `do_apply` `src/core.rs:486`):

```text
Γ ⊢ f : (x : A) -> B     Γ ⊢ a : A
──────────────────────────────────
Γ ⊢ f a : B[a/x]
```

  No other eliminator.
- **Computation** (all hold in `conv`):

```text
(\x. b) a  ≡  b[a/x]        -- beta
g          ≡  body          -- delta: defined globals unfold
f          ≡  \x. f x       -- eta
```

  Delta is well-founded (backward-only references); `examples/path.sig`
  `id_subst` is *proved* by delta + beta alone. Cumulativity (`*` and lower
  levels lift) and function subsumption (`A' <: A`, `B <: B'` give
  `(A -> B) <: (A' -> B')`) live in the checker's `expect_conv`
  (`src/check.rs:2789`) / `require_sort_le` (`src/check.rs:1387`), not in
  `conv` (`docs/theory.md`).

```sigil
def polyid : (P : * -> *) -> (u : *) -> P u -> P u = \P u x. x;   -- impredicative arm
def applyType : (F : * -> *) -> (A : *) -> * = \F A. F A;         -- * -> * : Type0
```

✗ `examples/fail_pi_level.sig`: stratification enforced through `pi_sort`.

## Sigma: `(x : A) and B` / `A and B`

- **Formation** (`predicative_max` via `infer_sort` `src/check.rs:1203`):

```text
Γ ⊢ A : s₁     Γ, x:A ⊢ B : s₂
─────────────────────────────────
Γ ⊢ (x : A) and B : max(s₁, s₂)
```

  Predicative: a small Sigma never smuggles a large component —
  `Void and * : Type0`, never `*`. `(a, b)` is values only (✗
  `def s : * = (Void, Void);`, `examples/fail_sigma.sig`).
- **Introduction** (check-only, `check_pair` `src/check.rs:2876`):

```text
Γ ⊢ a : A     Γ ⊢ b : B[a/x]     Γ ⊢ (x : A) and B : s
──────────────────────────────────────────────────────
Γ ⊢ (a, b) : (x : A) and B
```

  Bare pairs cannot infer (no Sigma to check against — see *Checking
  direction*).
- **Elimination** (`sig_rect_type` `src/check.rs:3067`; iota routed by
  `do_apply` + `whnf`):

```text
Γ ⊢ p : (x : A) and B
────────────────────────────────
Γ ⊢ fst p : A     Γ ⊢ snd p : B (fst p)
```

  `sig_rect A B P f p : P p` with `f : (a:A) -> (b:B a) -> P (a, b)`;
  motives at any level; `fst`/`snd` are definable from it
  (`examples/sigma.sig` `fst2`/`snd2`).
- **Computation** (all in `conv`):

```text
fst (a, b)              ≡  a
snd (a, b)              ≡  b
sig_rect A B P f (a, b) ≡  f a b
p                       ≡  (fst p, snd p)      -- eta
```

```sigil
def vpair : * = Void and Void;
def big : Type = Void and *;                       -- any Type0 part forces Type0
def mk : (v:Void) -> ((x:Void) and Void) = \v. (absurd Void v, absurd Void v);
```

## Sums: `A or B`

- **Formation** (same `predicative_max` route as Sigma):

```text
Γ ⊢ A : s₁     Γ ⊢ B : s₂
─────────────────────────────
Γ ⊢ A or B : max(s₁, s₂)
```

  Large sides live in `Type0`: `Void or * : Type0`.
- **Introduction** (check-only, `check` `src/check.rs:2639`; ✗ bare
  injections `examples/fail_either.sig`):

```text
Γ ⊢ a : A     S ≡ A or B         Γ ⊢ b : B     S ≡ A or B
────────────────────────         ─────────────────────────
Γ ⊢ inl a : S                    Γ ⊢ inr b : S
```

- **Elimination**:
  - `either_rect A B P f g e : P e` (`either_rect_type`
    `src/check.rs:3126`) with `f : (a:A) -> P (inl a)`,
    `g : (b:B) -> P (inr b)`; motives at any level. Dependent elimination
    uses an explicit motive and the convoy pattern where needed
    (`examples/nat.sig`).
- **Computation** (iota, both sides):

```text
either_rect A B P f g (inl a)  ≡  f a
either_rect A B P f g (inr b)  ≡  g b
```

  Iota fires on canonical scrutinees and stays stuck on neutrals.

```sigil
def vsum : * = Void or Void;
def bigsum : Type = Void or *;
def inlDemo : (v:Void) -> (Void or Void) = \v. inl (absurd Void v);
```

## Void

- **Formation** (axiom, `infer_sort_value` `src/check.rs:1261`):

```text
⊢ Void : *
```

- **Introduction**: none — no constructors.
- **Elimination** (`absurd_type` `src/check.rs:3036`):
  `absurd A v : A` for `A` at any level — stuck-neutral primitive,
  level-polymorphic explosion.
- **Computation**: none. `absurd` applications never reduce (no canonical
  `Void` value exists to drive iota), so evaluation can never manufacture
  one — consistency is sharply statable: no closed `Void` term exists by
  construction (`examples/void.sig`, ✗ `fail_void.sig`).
- **Definitional irrelevance** (`conv_at` `src/core/conv.rs`): any two
  neutral expressions convert at type `Void` (`u ≡ v : Void`). This rule is
  strictly type-directed (mirroring `Unit`-eta) — canonical values of other
  types, sorts, lambdas, and type formers remain rejected at `Void`, and no
  `Void`-domain function eta rule is added.

```sigil
def exfalso : (A:*) -> Void -> A = \A v. absurd A v;
```

## Unit

- **Formation** (axiom, `infer_sort_value` `src/check.rs:1261`):

```text
⊢ Unit : *
```

- **Introduction**: `()` — infers (`infer` `Pt` arm): single constructor,
  no missing side (see *Checking direction*). This is what unlocks closed
  sum inhabitants (`inl ()`).
- **Elimination** (`unit_rect_type` `src/check.rs:3536`):
  `unit_rect P b u : P u` with `b : P ()`; motives at any level.
- **Computation** (in `conv`):

```text
unit_rect P b ()  ≡  b         -- iota
u : Unit          ≡  ()        -- eta: every neutral converts with ()
```

  Unit-eta is what discharges payload equalities in the `WNat` `inl`-case
  (`examples/funext.sig`, `examples/nat.sig`). Enforced type-directed by
  `conv_at_m` exclusively at type `Unit`.

```sigil
def unitVal : Unit = ();
def leftIsUnit : Unit = either_rect Unit Unit (\_. Unit) (\_. ()) (\_. ()) (inl ());
```

## W: `W A B` (well-founded trees)

- **Formation** (`w_type` `src/check.rs:1446` — the only hand-built type
  recording constraints):

```text
Γ ⊢ A : Type ?a     Γ, x:A ⊢ B : Type ?b     ?a ≤ ?m     ?b ≤ ?m
──────────────────────────────────────────────────────────────────
Γ ⊢ W A B : Type ?m
```

  A complete spine recomputes its level from the actuals
  (`w_types_match_surface_spellings`), so small-data trees stay in `*`:
  `def WNat : * = W Bool Bf;`.
- **Introduction** (`sup_type` `src/check.rs:3187` — infers, all args
  explicit):

```text
Γ ⊢ a : A     Γ, b : B a ⊢ f : W A B
────────────────────────────────────
Γ ⊢ sup A B a f : W A B
```

- **Elimination** (`w_rect_type` `src/check.rs:3462`):
  `w_rect A B P s t : P t` with
  `s : (a:A) -> (f:(b:B a) -> W A B) -> ((b:B a) -> P (f b)) -> P (sup A B a f)`;
  motives at any level — the general recursion scheme behind `Nat`
  (`examples/nat.sig`).
- **Computation**:

```text
w_rect A B P s (sup A B a f)  ≡  s a f (\b. w_rect A B P s (f b))
```

  The reduct builds an induction-hypothesis closure by quoting components
  one level above the maximum free level appearing in `A, B, P, s, f`
  inside `w_rect_reduce` (`elim_redex`, `src/core.rs`), so W-iota fires
  uniformly across `eval`, `do_apply`, and `whnf` (including when `sup`
  only emerges after another eliminator reduces).

```sigil
def Bool : * = Unit or Unit;
def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
def WNat : * = W Bool Bf;
def wzero : WNat = sup Bool Bf (inl ()) (\x. absurd WNat x);
```

## Quotients: `Quot A R` (and `Squash`)

- **Formation** (formation-checked in `check_ty`/`infer_sort`,
  `src/check.rs:1217`):

```text
Γ ⊢ A : Type s₁     Γ ⊢ R : (a:A) -> (b:A) -> Type s₂
──────────────────────────────────────────────────────
Γ ⊢ Quot A R : max(s₁, s₂)
```

  `R` is validated as a bare relation — no equivalence proofs required
  (✗ bad shapes `examples/fail_quot*.sig`).
- **Introduction** (check-only, `check`): `quot_mk a` against a known
  quotient.
- **Elimination**:
  - `quot_lift A R B f h q : B` (`quot_lift_type` `src/check.rs:3238`)
    with respectfulness `h : (a b : A) -> R a b -> LEIB(B, f a, f b)`
    (inlined — see *Notation*).
  - `quot_ind A R P f coh q : P q` (`quot_ind_type` `src/check.rs:3372`) —
    dependent, `*`-motives only, coherence `coh` stated via `quot_sound`
    transport (`docs/theory.md` why).
  - `quot_sound A R a b h : path (Quot A R) (quot_mk a) (quot_mk b)`
    (`quot_sound_type` `src/check.rs:3308`) — the primitive axiom: turns
    relation proofs into equality proofs.
- **Computation**:

```text
quot_lift A R B f h (quot_mk a)  ≡  f a        -- iota (same on quot_ind)
quot_sound A R a b h             — no iota: stuck-neutral when a ≢ b (reflexive a ≡ b reduces by uniform PMCT eta)
```

  Derived truncation: `Squash A := Quot A (\_ _. Unit)`; `squash_rect`
  demands an explicit constancy proof, discharged by expanding to
  `quot_lift`'s respectfulness; `squashBeta` computes definitionally
  (`examples/quot.sig`).


## Leibniz `path` (derived, not primitive)

- **Formation**: `path T a b := (P : (T -> *)) -> (P a) -> (P b)`, and
  `path T a b : *` for `T` at *any* level — the whole reason the
  impredicative bottom exists (`docs/theory.md`).
- **Introduction**: reflexivity is a term, not a primitive:
  `id_path T v := \P h. h`.
- **Elimination**: `path_subst T a b p M v : M b` — apply the proof to the
  motive (`p M v`). This *is* application; there is no other eliminator.
- **Computation**: none of its own — it is a definition, so delta + beta
  alone give it:

```text
path_subst T v v (id_path T v) M h  ≡  h
```

  provable by `id_path (M v) h` with no further work (`examples/path.sig`
  `id_subst`).
- ✗ a large-family lift (`P : T -> Type`) is rejected — conversion is
  equality, not lifting (`examples/fail_leib_lift.sig`).

- **Eta** (type-directed, `conv_at_m` / `pmct_eta_step`, `src/core.rs`):
  any term `p` whose type unfolds to `(P:T -> *) -> P v -> P v` converts
  uniformly with `\P x. x` (including reflexive `quot_sound` when
  `a ≡ b`); consequently `p P x ≡ x` for every `P : T -> *` and
  `x : P v`.
- This is the parametricity/free-theorem principle behind the Lean axiom
  `axiom pmct_eta_1 {v:T} (p : (P:T -> Sort _) -> P v -> P v) :
  p = fun _ x => x`. It is stronger than ordinary function eta and is an
  adopted trusted rule, not a derivable computation rule. It is
  deliberately restricted to `P : T -> *`; the large-family version
  (`P : T -> Type`) is not identified (`✗ examples/fail_subsumes_pmct.sig`).
- Every eta rule (`Unit`, `Sigma`, `Pi`, `PMCT`) is driven by the
  comparison type threaded through `conv_at_m` alongside variable types
  (including domains pushed under `Lam`/`Lam`), primitive constant types,
  and global recorded types; there is no untyped conversion API.
- **Pin**: `pmct_eta_holds`, `pmct_eta_lambda_transitivity_and_reflexive_sound`,
  and `subsumes_binds_subtype_domain_and_allows_small_congruence`
  (`src/check.rs`).

```sigil
def pmct_beta : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P v -> P v) ->
  (P:(T -> *)) -> (x:P v) -> path (P v) (p P x) x =
  \T v p P x. id_path (P v) x;
```

## Proof-gated rewrite rules (`rewrite <name>;`)

- **Trigger**: top-level `rewrite <name>;` targeting an already-checked
  closed `def` whose type has the quantified Leibniz shape
  `∀x̄. (P : T -> *) -> P l -> P r`. Local hypotheses never become rules.
- **Admission pipeline** (`src/check/rewrite.rs`, `src/core/rewrite.rs`):
  1. **Proof & scheme gate**: `<name>` must be a checked global whose
     normalized equation mentions no constrained universe level variables.
  2. **Extract & full normalization**: peel `∀x̄`, recognize
     `(P : T -> *) -> P l -> P r`, reject if `l ≡ r` already holds, and
     quote both sides to full $\beta\delta\iota R$-normal form via
     `quote_typed_m` (unfolding all transparent `def`s and applying both
     unconditional and guarded active rules to eliminate $\delta$-overlaps).
  3. **Pattern hygiene, non-circular type forcing, & CPO orientation**: try
     `nf(l) ⇝ nf(r)`, then `nf(r) ⇝ nf(l)`. The LHS must be rooted at a
     non-variable stuck neutral (`w_rect`, `either_rect`, `sig_rect`,
     `quot_lift`, `quot_ind`, `unit_rect`, `absurd`, `quot_sound`, `fst`,
     `snd`, or a projection application spine) and contain no
     $\beta$/$\iota$-redexes. Every quantified binder `x_i` must occur at
     least once, every RHS universe level variable must be bound by a
     non-wildcard LHS `Pat::Sort` node, and every candidate pattern (linear
     or wildcard-linearized) must pass non-circular static pattern forcing
     (`verify_forced_pattern_and_guards`, starting theorem binders with
     fresh unknown type metas instead of assuming theorem-telescope types).
     Binders whose theorem type narrows `Type(?l)` to concrete `*` or
     `Type(n)` emit `SortFamilyGuard`s; forced dot-patterns (`Pat::Wild`
     with `allowed_locals` scope guards) emit `WildEqGuard`s; any unforced
     binder type is rejected (`UnforcedBinderType`). Termination uses
     relaxed structural CPO (`@_right`, `λ_right`, matched `Lam`/`App`
     descent, variadic `Prim` spines, and `QuotSound`/`Absurd` above
     constructors; impredicative edge cases rely on `FUEL_LIMIT`), and unary
     Miller codomain patterns `B x` bind dependent/non-dependent families
     directly.
  4. **Confluence**: verify joinability (via typed `conv_at`) of all
     $\iota$-critical pairs on eliminator scrutinee variables in the LHS
     (rejecting reducible non-variable scrutinees: `Pat::Wild` and applied
     `Var`/`Wild` scrutinees) and all rule-vs-rule critical pairs (including
     proper self-overlaps and `(Pat::Wild, Pat::Wild)` payload/scope checks).
- **Computation**: unconditional rules (no `SortFamilyGuard`s or
  `WildEqGuard`s) fire directly in `EvalCtx::whnf_in` (`src/core/eval.rs`);
  guarded rules fire in `ConvCtx::norm_for_conv` (`src/core/conv.rs`, under
  `RW_GUARD_NESTING_LIMIT = 8`) and `quote_typed_m` after verifying all
  runtime guards (including under binders, which together with typed
  $\Pi$-$\eta$ turns pointwise equalities into definitional function
  equalities — `examples/rewrite.sig`). A rejected `rewrite` directive fails
  checking while leaving `<name>` valid as a theorem.

## Derived data (no rules of their own)

`Nat` is not primitive: it is derived on top of the rules above, two ways
(`examples/nat.sig`) — structurally as `WNat := W Bool Bf` with the
`either_rect`-split `w_rect` step (convoy pattern; formation, introduction,
recursion and full dependent induction all check), and as a Church encoding
admitted by the impredicative-into-`*` Pi rule (numerals compute by beta
alone; dependent induction underivable there).
