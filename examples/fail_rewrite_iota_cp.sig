-- Must FAIL: non-joinable ι-critical pair on `WNat = W Bool Bf`.
-- `w_rect` ι-reduces on `sup Bool Bf a f` for abstract `a : Bool` into a stuck
-- `either_rect ... a ...`, which does not join with `sup Bool Bf a f`.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def path_symm : (T:*) -> (a:T) -> (b:T) -> path T a b -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);
def path_subst : (T:*) -> (a:T) -> (b:T) -> path T a b -> (M:(T -> *)) -> M a -> M b =
  \T a b p M v. p M v;
def Bool : * = Unit or Unit;
def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
def WNat : * = W Bool Bf;
def wzero : WNat = sup Bool Bf (inl ()) (\x. absurd WNat x);
def wsucc : WNat -> WNat = \n. sup Bool Bf (inr ()) (\_. n);
def copy : WNat -> WNat =
  \w. w_rect Bool Bf (\_. WNat)
        (\a f ih. either_rect Unit Unit (\a2. ((b:Bf a2) -> WNat) -> WNat)
                    (\u ih2. wzero)
                    (\u ih2. wsucc (ih2 ()))
                    a ih)
        w;
def ueta : (u:Unit) -> path Unit u () = \u. id_path Unit u;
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
def inlT : (P:WNat -> *) -> P wzero -> (f:Void -> WNat) -> (u:Unit) -> P (sup Bool Bf (inl u) f) =
  \P z f u. path_subst Unit () u (path_symm Unit u () (ueta u)) (\u2. P (sup Bool Bf (inl u2) f))
    (path_subst (Void -> WNat) (\x. absurd WNat x) f
      (path_symm (Void -> WNat) f (\x. absurd WNat x)
        (fext Void WNat f (\x. absurd WNat x) (\x. absurd (path WNat (f x) (absurd WNat x)) x)))
      (\g. P (sup Bool Bf (inl () : Bool) g)) z);
def inrT : (P:WNat -> *) -> ((n:WNat) -> P n -> P (wsucc n)) -> (f:Unit -> WNat) -> ((u:Unit) -> P (f u)) -> (u:Unit) -> P (sup Bool Bf (inr u) f) =
  \P st f ih u. path_subst Unit () u (path_symm Unit u () (ueta u)) (\u2. P (sup Bool Bf (inr u2) f))
    (path_subst (Unit -> WNat) (\_. f ()) f
      (fext Unit WNat (\_. f ()) f (\u2. path_symm WNat (f ()) (f u2)
        (path_subst Unit u2 () (ueta u2) (\u3. path WNat (f u3) (f ())) (id_path WNat (f ())))))
      (\g. P (sup Bool Bf (inr () : Bool) g)) (st (f ()) (ih ())));
def congr_succ : (a:WNat) -> (b:WNat) -> path WNat a b -> path WNat (wsucc a) (wsucc b) =
  \a b p P h. p (\x. P (wsucc x)) h;
def copy_id : (w:WNat) -> path WNat (copy w) w =
  \w. w_rect Bool Bf (\x. path WNat (copy x) x)
        (\a f ih. either_rect Unit Unit
          (\a2. (f2:Bf a2 -> WNat) -> ((b:Bf a2) -> path WNat (copy (f2 b)) (f2 b)) -> path WNat (copy (sup Bool Bf a2 f2)) (sup Bool Bf a2 f2))
          (\u f2 ih2. inlT (\x. path WNat (copy x) x) (id_path WNat wzero) f2 u)
          (\u f2 ih2. inrT (\x. path WNat (copy x) x) (\n ih3. congr_succ (copy n) n ih3) f2 ih2 u)
          a f ih)
        w;
rewrite copy_id;
