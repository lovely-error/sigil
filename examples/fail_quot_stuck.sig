-- Must FAIL, each independently.
-- Computation gets stuck on the `quot_sound` axiom (it has no iota): a fully
-- applied `quot_sound` with distinct canonical endpoints (`inl ()` vs `inr ()`)
-- is well-typed but neutral, so anything that must reduce through it fails to
-- convert definitionally. (Reflexive `quot_sound` with `a ≡ b` reduces by
-- uniform PMCT eta, whereas non-reflexive `quot_sound` never does. Contrast
-- `squashBeta` in quot.sig, where `quot_lift` DOES reduce on a canonical
-- `quot_mk`, and Unit-eta which collapses any Unit-typed stuck chain.)
def path : (T:*) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);
def id_path : (T:*) -> (v:T) -> path T v v =
  \T v P h. h;
def Bool : * = Unit or Unit;
-- A non-reflexive `quot_sound` transport into `Bool` does not reduce to `inl ()`.
def bad1 : path Bool (quot_sound Bool (\_ _. Unit) (inl () : Bool) (inr () : Bool) () (\_. Bool) (inl () : Bool)) (inl () : Bool)
  = id_path Bool (inl () : Bool);
-- Stuckness propagates through application: transporting a function and
-- applying it still does not reduce (stuck on the axiom, not on beta).
def bad2 : path Bool ((quot_sound Bool (\_ _. Unit) (inl () : Bool) (inr () : Bool) () (\_. Unit -> Bool) (\_. (inl () : Bool))) ()) (inl () : Bool)
  = id_path Bool (inl () : Bool);
