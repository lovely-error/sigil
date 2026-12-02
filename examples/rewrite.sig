-- Proof-gated rewrite rules in conversion (`rewrite <name>;`).
-- Every rule must be backed by a closed, kernel-checked Leibniz theorem,
-- normalized to full βδιR normal form, oriented by LPO, and verified
-- confluent against all ι- and rule-vs-rule critical pairs.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def path_symm : (T:*) -> (a:T) -> (b:T) -> path T a b -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);
def path_subst : (T:*) -> (a:T) -> (b:T) -> path T a b -> (M:(T -> *)) -> M a -> M b =
  \T a b p M v. p M v;

def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;

-- 1. Pointwise involution becomes definitional function equality via typed Pi-eta
--    (no funext axiom needed for `fg_eq`).
def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
  \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
        (\u. id_path Bool (inl u))
        (\u. id_path Bool (inr u))
        b;
rewrite bnot_bnot;

def f : Bool -> Bool = \b. bnot (bnot b);
def g : Bool -> Bool = \b. b;
def fg_eq : path (Bool -> Bool) f g = id_path (Bool -> Bool) f;

-- 2. Projection-headed neutral (`Fst(either_rect ...)`), proved reversed and auto-oriented.
def pair_branch : Bool -> Bool and Bool =
  \b. either_rect Unit Unit (\_. Bool and Bool) (\_. (btrue, bfalse)) (\_. (btrue, btrue)) b;
def fst_pair_branch_rev : (b:Bool) -> path Bool btrue (fst (pair_branch b)) =
  \b. either_rect Unit Unit (\x. path Bool btrue (fst (pair_branch x)))
        (\_. id_path Bool btrue) (\_. id_path Bool btrue) b;
rewrite fst_pair_branch_rev;

def fst_fun_eq : path (Bool -> Bool) (\b. fst (pair_branch b)) (\_. btrue) =
  id_path (Bool -> Bool) (\_. btrue);

-- 3. `w_rect` identity on a concrete W-type: ι-critical pair on `sup` joins via
--    the rule itself + Pi-eta.
def PEq : (A:*) -> (B:*) -> ((A -> B) -> (A -> B) -> *) =
  \A B f g. (x:A) -> path B (f x) (g x);
def ExtEqFun : (A:*) -> (B:*) -> * = \A B. Quot (A -> B) (PEq A B);
def ext_fun_app : (A:*) -> (B:*) -> ExtEqFun A B -> A -> B =
  \A B q x. quot_lift (A -> B) (PEq A B) B (\f. f x) (\f g pw. pw x) q;
def fext : (A:*) -> (B:*) -> (f:A -> B) -> (g:A -> B) -> ((x:A) -> path B (f x) (g x)) -> path (A -> B) f g =
  \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B)
    (quot_sound (A -> B) (PEq A B) f g p)
    (\c. path (A -> B) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c))
    (id_path (A -> B) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));

def WTree : * = W Bool (\_. Unit);
def w_id : WTree -> WTree =
  \w. w_rect Bool (\_. Unit) (\_. WTree) (\a f ih. sup Bool (\_. Unit) a ih) w;
def w_id_eq : (w:WTree) -> path WTree (w_id w) w =
  \w. w_rect Bool (\_. Unit) (\x. path WTree (w_id x) x)
    (\a f ih. path_subst (Unit -> WTree) (\b. w_id (f b)) f
      (fext Unit WTree (\b. w_id (f b)) f ih)
      (\g. path WTree (sup Bool (\_. Unit) a (\b. w_id (f b))) (sup Bool (\_. Unit) a g))
      (id_path WTree (sup Bool (\_. Unit) a (\b. w_id (f b)))))
    w;
rewrite w_id_eq;

def w_id_fun_eq : path (WTree -> WTree) w_id (\w. w) =
  id_path (WTree -> WTree) (\w. w);
