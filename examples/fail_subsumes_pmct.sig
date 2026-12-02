-- Must FAIL.
-- Contravariant Pi subsumption `Pi(x:d1, c1) <: Pi(x:d2, c2)` must bind `x` at
-- the subtype `d2` (not the supertype `d1`) when comparing codomains. Binding
-- `d1 = (Q : T -> *) -> Q v -> Q v` instead of `d2 = (Q : T -> Type0) -> Q v -> Q v`
-- lets PMCT eta fire on a large-predicate function `p` and prove `p P x = x`
-- for arbitrary `P : T -> Type0`.

def path : (T:Type0) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);

def id_path : (T:Type0) -> (v:T) -> path T v v =
  \T v P h. h;

def bad_large_pmct :
  (T:*) -> (v:T) -> (P:(T -> Type0)) -> (x:P v)
  -> (p:(Q:(T -> Type0)) -> Q v -> Q v)
  -> path (P v) (p P x) x =
  \T v P x.
    let f : (p:(Q:(T -> *)) -> Q v -> Q v) -> path (P v) x x =
      \p. id_path (P v) x in
    f;
