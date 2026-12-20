-- Must FAIL, each attack independently.
-- Metavariable solutions must be inverted back into and typechecked in the
-- hole's creation context (not the unification site's context): otherwise a
-- hole parameterized by a large sort (`Type0`) unified at a small variable
-- (`*`) can smuggle `* : *`, `Type0 : Type0`, large-motive path lifting,
-- second-order spine mismatches, and a closed proof of `Void` via Hurkens.

def path : (T:Type1) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);

def id_path : (T:Type1) -> (v:T) -> path T v v =
  \T v P h. h;

-- Attack 1: `* : *` via a hole of type `(A : Type0) -> *` unified at `X : *`.
def bad_star_in_star : * =
  let lower : (A:Type0) -> * = \A. _ in
  let solve : (X:*) -> path * (lower X) X = \X. id_path * X in
  lower *;

-- Attack 2: `Type0 : Type0` via `(A : Type1) -> Type0` unified at `X : Type0`.
def bad_type0_in_type0 : Type0 =
  let lower0 : (A:Type1) -> Type0 = \A. _ in
  let solve : (X:Type0) -> path Type0 (lower0 X) X = \X. id_path Type0 X in
  lower0 Type0;

-- Attack 3: second-order hole-spine smuggling (`?0` under `B : Type0` solved to
-- `Unit -> ?1[B]` where `?1` expects `A : *`).
def bad_second_order_spine : * =
  let f : (A:*) -> * = \A. _ in
  let g : (B:Type0) -> * = \B. _ in
  let link : (X:*) -> path * (g X) (Unit -> f X) = \X. id_path * (Unit -> f X) in
  let solve_f : (X:*) -> path * (f X) X = \X. id_path * X in
  g *;

-- Attack 4: bypass `fail_leib_lift.sig` via a hole under `P : T -> Type0`
-- unified at `Q : T -> *` (distinct endpoints `a, b` so `eq` is non-reflexive).
def bad_lift_path : (T:*) -> (a:T) -> (b:T) -> path T a b -> (P:(T -> Type0)) -> P a -> P b =
  \T a b eq.
    let lift : (P:(T -> Type0)) -> P a -> P b = \P x. _ in
    let solve : (Q:(T -> *)) -> (x:Q a) -> path (Q b) (lift Q x) (eq Q x) =
      \Q x. id_path (Q b) (eq Q x) in
    lift;

-- Attack 5: closed `def bad_boom : Void` via Hurkens' paradox parameterized
-- over a lowered universe `U : *` isomorphic to `((A : *) -> ((A -> *) -> A -> *) -> A -> *)`.
def U_big : Type0 = (X:*) -> ((((X -> *) -> *) -> X) -> ((X -> *) -> *) -> *);
def lower_U : * =
  let lower : (A:Type0) -> * = \A. _ in
  let solve : (X:*) -> path * (lower X) X = \X. id_path * X in
  lower U_big;
def bad_boom : Void =
  let lower : (A:Type0) -> * = \A. _ in
  let solve : (X:*) -> path * (lower X) X = \X. id_path * X in
  let U : * = lower U_big in
  let tau : ((U -> *) -> *) -> U = \t X f p. t (\x. p (f (x X f))) in
  let sigma : U -> ((U -> *) -> *) = \s. s U tau in
  let delta : U -> * = \y. ((p:U -> *) -> sigma y p -> p (tau (sigma y))) -> Void in
  let omega : U = tau (\p. (x:U) -> sigma x p -> p x) in
  let lem1 : (p:U -> *) -> ((x:U) -> sigma x p -> p x) -> p omega =
    \p H1. H1 omega (\x. H1 (tau (sigma x))) in
  let lem2 : ((p:U -> *) -> ((x:U) -> sigma x p -> p x) -> p (tau (sigma omega))) -> Void =
    \H. H delta (\x H2 H3. H3 delta H2 (\p. H3 (\y. p (tau (sigma y)))))
      (\p. H (\y. p (tau (sigma y)))) in
  let lem3 : (p:U -> *) -> ((x:U) -> sigma x p -> p x) -> p (tau (sigma omega)) =
    \p. lem1 (\y. p (tau (sigma y))) in
  lem2 lem3;
