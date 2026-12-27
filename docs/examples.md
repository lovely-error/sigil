# Examples tour

Conventions: `cargo run -- check <file>` exits `0` for `examples/*.sig`
(without `fail_` prefix) and `1` for `examples/fail_*.sig`. Each `fail_*`
file documents one boundary; a representative subset is pinned by
`include_str!` tests in `src/check.rs` (no cwd fragility); the pass/fail
convention is sampled by the tour below.

## Should pass

| File | What it proves |
|---|---|
| `prelude.sig` | Polymorphic `id`, `const`, `compose`, `* -> *` application, impredicative `P : * -> *` use, annotated/inferred `let`, eta. |
| `path.sig` | Definitional Leibniz `path`, `path_subst`, `id_path`, `path_symm`, computation `id_subst` by delta+beta, and PMCT eta 1/2 (`pmct_eta_1`/`pmct_eta_2`) via large-domain function extensionality. No primitive `Eq`. |
| `void.sig` | `exfalso`, `absurdVoid`, explosion at `T -> T`. No closed `Void` inhabitant exists. |
| `sigma.sig` | Small/large Sigma formation (`Void and * : Type0`), intro, `fst`/`snd`, `fst` applying through, `sig_rect`-defined projections. |
| `either.sig` | Small/large sums, `inl`/`inr` intro, full case `either_rect`, predicative large elimination into `Type0`. |
| `quot.sig` | Small/large `Quot` formation, classes, `quot_lift` collapse + `collapseBeta`, `quot_sound` transport, vacuous `quot_ind` over empty quotient, derived `Squash` + `squash_rect` + `squashBeta`. |
| `rewrite.sig` | Proof-gated rewrite rules including `bnot_bnot`, `fst_pair_branch_rev`, `w_id_eq`, polymorphic `either_eta` (forced dot-patterns), higher-order variadic `either_rect_app` (CPO), and `happly_fext_prop` (CPO + forced dots + Miller codomain capture). |
| `funext.sig` | Derived funext from quotient classes + `quot_sound` transport + iota-under-eta, plus first use (WNat `inl`-case transport). No exactness. |
| `unit.sig` | `unitVal`, `unit_rect`, first closed sum computation on `inl ()` / `inr ()`. |
| `nat.sig` | W-derived `WNat` (formation, `wzero`/`wsucc`, `nat_rec` computing, full `nat_ind`, `wplus` + commutativity) and Church `Nat` (`plus one one ≡ two`). |
| `holes.sig` | `_ : Unit` is `()`, holes under lambdas, holes in pairs, `_` annotation inference, solving through application (`id_path _ ()`). |
| `wmap.sig` | Weak maps, fibers, quotient splicing ported from Lean (transports, both quotient maps, roundtrip equation). Coherence proofs documented as future work in-file. |
| `afsnat.sig` | AFS refinement `Nat := Σ(ν:NatStar) Lim(ν)` (arXiv:1802.02820 §4): subtype + `Lim′` certificates (`nlim`/`limZero`/`limSucc`/`limTwo`), `rec` as `pr₁`-application, definitional `beta_zero`/`beta_succ`, numeral computation, `etaMid`, and—via PMCT-derived UIP + quotient `fext`—`nlim_prop`, eq. (4.7) (`rec_id`), full `eta`, dependent `nat_ind`, `plus_zero_right`, and decidable equality (`decEq` via `isZero`, Kleene-pair `pred`, `zero_ne_succ`, and `succ_inj`). |
| `afsw.sig` | Impredicative W-types `WImp A B := Σ(w:WStar A B) LimW A B w` (Bronsveld, arXiv:2505.13495v1 ch. 8) derived without primitive `W`/`sup`/`w_rect`: `WStar`/`supStar`/`recWStar`, `MorphW`, `LimW` + single-quotient `limW_prop`, `LimWSup`, `supW`, `recW`, definitional `betaW`, `RecWId`, `etaW`, dependent `indW`, plus `NatW` (`doubleW`, `natW_ind`, `addW_zero_right`) and `ListW` (`lengthW`). |
| `afsm.sig` | Impredicative M-types `MImp A B := Quot (MStar A B) (CoLimM A B)` (Bronsveld, arXiv:2505.13495v1 ch. 9) derived without primitive M-types or `ExistsId`: `Ex`/`IndEx`, `MStar`/`corecMStar`/`elimMStar`/definitional `betaMStar`, `MorphM`/`CoLimM`, `MImp`/`corecM`/`elimM`/definitional `betaM`, `corecM_id`, `etaM`, `IsBisimM`/`BiSimM`/`path_to_bisim`/`CoIndM`, plus `StreamM` (`hd_beta`, `tl_beta`, coinductive `trues_eq`) and `PIListM` (`pinil`, `pirepeat`). |
| `berardi.sig` | Excluded middle on `*` is refutable: `((P:*) -> P or (P -> Void)) -> Void` checks, so strong elimination keeps `Bool`'s elements distinct. |
| `hurkens_from_em.sig` | Hurkens' paradox relative to strong excluded middle in `*`: `((Q:*) -> Q or (Q -> Void)) -> Void` checks. |

## Should fail (boundaries)

| File | Boundary pinned |
|---|---|
| `fail_alias.sig` | Saturated families are types, never terms: `bigalias Void : Void` rejected (`Type(?n) :! Void`). |
| `fail_alias_let.sig`, `fail_alias_fst.sig` | Smuggled families via `let`/pair projection rejected. |
| `fail_ann.sig`, `fail_letann.sig` | Unchecked ascriptions / unchecked `let`s in types rejected. |
| `fail_app.sig` | Bad applications rejected. |
| `fail_bogus_rec.sig` | Bogus recursion shapes rejected. |
| `fail_either.sig` | Non-sum scrutinees, bad motives, bare injections rejected. |
| `fail_forward.sig`, `fail_self.sig` | Forward/self references rejected. |
| `fail_funext_beta.sig` | With `rewrite happly_fext_prop;` admitted, `happly (fext p) a ≡ p a` holds definitionally, while non-`happly` motives (single-point transport, constant, multi-point, binder, `WNat` constructor) still fail and the `Pat::Wild` scope guard blocks `\h. path (B a) (h a) (h a)`. |
| `fail_global_scheme_ty.sig` | Bare global type aliases must instantiate retained universe scheme constraints in `check_ty`. |
| `fail_hole.sig` | Undetermined holes fail with typed-hole errors; infer-position holes need annotations. |
| `fail_hole_subtyping.sig` | Creation-context hole checking blocks `* : *`, `Type0 : Type0`, second-order spine smuggling, path lifting, and closed Hurkens `Void`. |
| `fail_hole_universe.sig` | Unchecked hole solutions against universe levels rejected. |
| `fail_hurkens_star.sig` | Consistency gate: Hurkens' `V` in `*` rejected (must stay `Type0`). |
| `fail_k_conv.sig` | Non-convertible branches rejected. |
| `fail_leib_lift.sig` | Small-to-large proof ascriptions (`liftPath`) rejected. |
| `fail_levels.sig`, `fail_pi_level.sig`, `fail_typetype.sig` | `Type0 : Type0`-style stratification enforced. |
| `fail_proj.sig`, `fail_sigma.sig` | Term projections as types, bad Sigma formation rejected. |
| `fail_rewrite_comm.sig`, `fail_rewrite_unused_void.sig`, `fail_rewrite_iota_cp.sig`, `fail_rewrite_overlap.sig` | Rewrite admission gates: unorientable commutativity, vacuous `Void` binder escape, non-joinable $\iota$-critical pairs, and non-joinable rule-vs-rule overlaps rejected. |
| `fail_rewrite_untyped_var.sig`, `fail_rewrite_forced_dot.sig` | Rewrite soundness gates: unforced binder type in strictly linear `fst (g ())` (`UnforcedBinderType`) and circular `Pat::Wild` forcing via theorem-telescope types rejected. |
| `fail_subsumes_pmct.sig` | Contravariant Pi subsumption cannot leak small-predicate PMCT eta onto large predicates (`P : T -> Type0`). |
| `fail_tele.sig` | Bad telescope binders rejected. |
| `fail_quot*.sig` | Bad carrier/relation shape, stuck non-reflexive `quot_sound` eliminations rejected. |
| `fail_unit.sig`, `fail_void.sig`, `fail_w.sig` | `() : Void`, `Unit : Unit`, bad `W` shapes rejected. |

Run the whole tour:

```sh
cargo run -- check examples/prelude.sig  # 0
cargo run -- check examples/nat.sig       # 0
cargo run -- check examples/afsnat.sig    # 0
cargo run -- check examples/afsw.sig      # 0
cargo run -- check examples/afsm.sig      # 0
cargo run -- check examples/fail_either.sig  # 1
cargo run -- check examples/fail_levels.sig  # 1
```
