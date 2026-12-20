-- Must FAIL (each `bad_*` independently, plus `rewrite happly_fext_prop`).
-- Demonstrates where `happly (fext p) a = p a` (and single-point funext-beta
-- more broadly) fails definitionally in Sigil:
--   1. Non-reflexive `fext` is derived from `quot_sound`, which is stuck-neutral.
--   2. Even with a primitive `happly (fext p) a = p a` rule, motives that are
--      constant, multi-point, bind `h` under a binder, or place `h` inside a
--      constructor (like `WNat`'s `inlTransport`) cannot reduce via single-point
--      application.
--   3. Registering the proved proposition `happly_fext_prop` as a `rewrite`
--      rule is rejected as unorientable.

-- Helpers (must all typecheck cleanly).
def path : (T:*) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);

def path_subst : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b =
  \T a b p M v. p M v;

def id_path : (T:*) -> (v:T) -> path T v v =
  \T v P h. h;

def path_symm : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);

def pmct_eta_1 : (T:*) -> (v:T) ->
  (p:(P:(T -> *)) -> P v -> P v) ->
  path ((P:(T -> *)) -> P v -> P v) p (\P x. x) =
  \T v p. id_path ((P:(T -> *)) -> P v -> P v) p;

-- Large-domain quotient funext (verbatim from examples/path.sig).
def PEq : (A:Type) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
  \A B f g. (x:A) -> path (B x) (f x) (g x);
def ExtEqFun : (A:Type) -> (B:(A -> *)) -> * =
  \A B. Quot ((x:A) -> B x) (PEq A B);
def ext_fun_app : (A:Type) -> (B:(A -> *)) -> (q:ExtEqFun A B) -> (x:A) -> B x =
  \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;
def fext : (A:Type) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g
  = \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B) (quot_sound ((x:A) -> B x) (PEq A B) f g p) (\c. path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c)) (id_path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));

-- PMCT eta 2 (UIP for Leibniz `path`, verbatim from examples/path.sig).
def pmct_q1 : (T:*) -> (a:T) -> (b:T) ->
  (p1:(P:(T -> *)) -> P a -> P b) ->
  (Q:(T -> *)) -> Q b -> Q a =
  \T a b p1 Q qb. p1 (\t. Q t -> Q a) (\qa. qa) qb;

def pmct_eta_2 : (T:*) -> (a:T) -> (b:T) ->
  (p1:(P:(T -> *)) -> P a -> P b) ->
  (p2:(P:(T -> *)) -> P a -> P b) ->
  path ((P:(T -> *)) -> P a -> P b) p1 p2 =
  \T a b p1 p2.
    fext (T -> *) (\P. P a -> P b) p1 p2
      (\P. fext (P a) (\x. P b) (p1 P) (p2 P)
        (\x.
          let f1 : (Q:(T -> *)) -> Q a -> Q a = \Q y. pmct_q1 T a b p1 Q (p1 Q y) in
          let f2 : (Q:(T -> *)) -> Q b -> Q b = \Q y. p2 Q (pmct_q1 T a b p1 Q y) in
          let h_a : path (P a) (pmct_q1 T a b p1 P (p1 P x)) x =
            path_subst ((Q:(T -> *)) -> Q a -> Q a) (\Q y. y) f1
              (path_symm ((Q:(T -> *)) -> Q a -> Q a) f1 (\Q y. y) (pmct_eta_1 T a f1))
              (\g. path (P a) (g P x) x) (id_path (P a) x) in
          let h_b : path (P b) (p2 P (pmct_q1 T a b p1 P (p1 P x))) (p1 P x) =
            path_subst ((Q:(T -> *)) -> Q b -> Q b) (\Q y. y) f2
              (path_symm ((Q:(T -> *)) -> Q b -> Q b) f2 (\Q y. y) (pmct_eta_1 T b f2))
              (\g. path (P b) (g P (p1 P x)) (p1 P x)) (id_path (P b) (p1 P x)) in
          path_symm (P b) (p2 P x) (p1 P x)
            (path_subst (P a) (pmct_q1 T a b p1 P (p1 P x)) x h_a
              (\z. path (P b) (p2 P z) (p1 P x)) h_b)));

def happly : (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> path ((x:A) -> B x) f g -> (a:A) -> path (B a) (f a) (g a)
  = \A B f g eq a. eq (\h. path (B a) (f a) (h a)) (id_path (B a) (f a));

-- Concrete Booleans without `rewrite bnot_bnot;`.
def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;
def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
  \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
        (\u. id_path Bool (inl u))
        (\u. id_path Bool (inr u))
        b;

-- WNat and `inlTransport` (from examples/funext.sig) plus `isZero`.
def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
def WNat : * = W Bool Bf;
def wzero : WNat = sup Bool Bf (inl () : Unit or Unit) (\x. absurd WNat x);
def inlTransport : (P:(WNat -> *)) -> (z:P wzero) -> (f:(Void -> WNat)) -> P (sup Bool Bf (inl () : Unit or Unit) f)
  = \P z f. path_subst (Void -> WNat) (\x. absurd WNat x) f (path_symm (Void -> WNat) f (\x. absurd WNat x) (fext Void (\_. WNat) f (\x. absurd WNat x) (\x. absurd (path WNat (f x) (absurd WNat x)) x))) (\g. P (sup Bool Bf (inl () : Unit or Unit) g)) z;
def isZero : WNat -> Bool =
  \w. w_rect Bool Bf (\_. Bool)
        (\a f ih. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. bfalse) a)
        w;

-- Propositionally, `happly (fext p) a = p a` IS provable via `pmct_eta_2` (UIP).
def happly_fext_prop :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
  -> path (path (B a) (f a) (g a)) (happly A B f g (fext A B f g p) a) (p a)
  = \A B f g p a.
      pmct_eta_2 (B a) (f a) (g a) (happly A B f g (fext A B f g p) a) (p a);

-- 1. Generic open `happly (fext p) a = p a` fails definitionally.
def bad_happly_fext_generic :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
  -> path (path (B a) (f a) (g a)) (happly A B f g (fext A B f g p) a) (p a)
  = \A B f g p a. id_path (path (B a) (f a) (g a)) (p a);

-- 2. Concrete `\x. bnot (bnot x)` vs `\x. x` with closed proof `bnot_bnot` at open `b : Bool`.
--    Contrast closed `btrue`, where `f btrue ≡ g btrue ≡ btrue` lets PMCT eta collapse both sides.
def bad_happly_fext_open_bool :
  (b:Bool)
  -> path (path Bool (bnot (bnot b)) b)
       (happly Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x)
          (fext Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) bnot_bnot) b)
       (bnot_bnot b)
  = \b. id_path (path Bool (bnot (bnot b)) b) (bnot_bnot b);

-- 3. Transporting `x : P (bnot (bnot b))` along `happly (fext bnot_bnot) b` vs `bnot_bnot b`.
def bad_happly_fext_open_bool_transport :
  (b:Bool) -> (P:(Bool -> *)) -> (x:P (bnot (bnot b)))
  -> path (P b)
       (happly Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x)
          (fext Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) bnot_bnot) b P x)
       (bnot_bnot b P x)
  = \b P x. id_path (P b) (bnot_bnot b P x);

-- 4. Direct Leibniz transport form of `happly (fext p) a = p a`.
def bad_fext_single_point_transport :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A) -> (Q:(B a -> *)) -> (x:Q (f a))
  -> path (Q (g a))
       (path_subst ((x:A) -> B x) f g (fext A B f g p) (\h. Q (h a)) x)
       (path_subst (B a) (f a) (g a) (p a) Q x)
  = \A B f g p a Q x. id_path (Q (g a)) (path_subst (B a) (f a) (g a) (p a) Q x);

-- 5. Constant motive `\_. Bool`: there is no evaluation point `a : A` in scope.
def bad_fext_const_motive :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x))
  -> path Bool (path_subst ((x:A) -> B x) f g (fext A B f g p) (\_. Bool) btrue) btrue
  = \A B f g p. id_path Bool btrue;

-- 6. Multi-point motive `\h. R (h a) (h b)`: cannot reduce to a single evaluation point `h a`.
def bad_fext_multi_point :
  (A:*) -> (B:*) -> (f:A -> B) -> (g:A -> B)
  -> (p:(x:A) -> path B (f x) (g x)) -> (a:A) -> (b:A)
  -> (R:(B -> B -> *)) -> (x:R (f a) (f b))
  -> path (R (g a) (g b))
       (path_subst (A -> B) f g (fext A (\_. B) f g p) (\h. R (h a) (h b)) x)
       (path_subst B (f b) (g b) (p b) (\y. R (g a) y)
         (path_subst B (f a) (g a) (p a) (\z. R z (f b)) x))
  = \A B f g p a b R x.
      id_path (R (g a) (g b))
        (path_subst B (f b) (g b) (p b) (\y. R (g a) y)
          (path_subst B (f a) (g a) (p a) (\z. R z (f b)) x));

-- 7. Quantified/binder motive `\h. (x:A) -> Q x (h x)`: needs structural Pi coercion,
--    not single-point `happly`.
def bad_fext_under_binder :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x))
  -> (Q:(x:A) -> B x -> *) -> (k:(x:A) -> Q x (f x))
  -> path ((x:A) -> Q x (g x))
       (path_subst ((x:A) -> B x) f g (fext A B f g p) (\h. (x:A) -> Q x (h x)) k)
       (\x. path_subst (B x) (f x) (g x) (p x) (Q x) (k x))
  = \A B f g p Q k.
      id_path ((x:A) -> Q x (g x)) (\x. path_subst (B x) (f x) (g x) (p x) (Q x) (k x));

-- 8. Constructor/eliminator motive on `WNat`: `f : Void -> WNat` sits inside `sup`
--    without ever being applied to an argument (and `Void` has no closed `a`).
def bad_fext_ctor_motive :
  (Q:(Bool -> *)) -> (z:Q btrue) -> (f:(Void -> WNat))
  -> path (Q btrue) (inlTransport (\w. Q (isZero w)) z f) z
  = \Q z f. id_path (Q btrue) z;

-- Proof-gated `rewrite` rejects orienting `happly_fext_prop` as a reduction rule.
rewrite happly_fext_prop;
