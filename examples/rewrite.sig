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

-- 4. Polymorphic `either_eta`: type-forced dot-patterns eliminate repeated `A`, `B`.
def either_eta : (A:*) -> (B:*) -> (e:A or B) ->
  path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) e =
  \A B e. either_rect A B
    (\x. path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) x) x)
    (\a. id_path (A or B) (inl a))
    (\b. id_path (A or B) (inr b))
    e;
rewrite either_eta;

def either_eta_poly_check : (A:*) -> (B:*) -> (e:A or B) ->
  path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) e =
  \A B e. id_path (A or B) e;

-- 5. Higher-order variadic `either_rect_app`: admitted by CPO (`λ-right`, `@-right`, variadic `EitherRect`).
def either_rect_app :
  (A:*) -> (B:*) -> (C:*) -> (D:*) ->
  (f:A -> C -> D) -> (g:B -> C -> D) -> (e:A or B) -> (x:C) ->
  path D (either_rect A B (\_. C -> D) f g e x)
         (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e) =
  \A B C D f g e x. either_rect A B
    (\s. path D (either_rect A B (\_. C -> D) f g s x)
                (either_rect A B (\_. D) (\a. f a x) (\b. g b x) s))
    (\a. id_path D (f a x))
    (\b. id_path D (g b x))
    e;
rewrite either_rect_app;

def either_rect_app_check :
  (A:*) -> (B:*) -> (C:*) -> (D:*) ->
  (f:A -> C -> D) -> (g:B -> C -> D) -> (e:A or B) -> (x:C) ->
  path D (either_rect A B (\_. C -> D) f g e x)
         (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e) =
  \A B C D f g e x. id_path D (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e);

-- 6. `rewrite happly_fext_prop;`: forced dot-patterns + relaxed structural CPO + Miller codomain capture.
def pmct_eta_1 : (T:*) -> (v:T) ->
  (p:(P:(T -> *)) -> P v -> P v) ->
  path ((P:(T -> *)) -> P v -> P v) p (\P x. x) =
  \T v p. id_path ((P:(T -> *)) -> P v -> P v) p;

def PEqL : (A:Type) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
  \A B f g. (x:A) -> path (B x) (f x) (g x);
def ExtEqFunL : (A:Type) -> (B:(A -> *)) -> * =
  \A B. Quot ((x:A) -> B x) (PEqL A B);
def ext_fun_appL : (A:Type) -> (B:(A -> *)) -> (q:ExtEqFunL A B) -> (x:A) -> B x =
  \A B q x. quot_lift ((x:A) -> B x) (PEqL A B) (B x) (\f. f x) (\f g pw. pw x) q;
def fextL : (A:Type) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g
  = \A B f g p. path_subst (ExtEqFunL A B) (quot_mk f : ExtEqFunL A B) (quot_mk g : ExtEqFunL A B) (quot_sound ((x:A) -> B x) (PEqL A B) f g p) (\c. path ((x:A) -> B x) (ext_fun_appL A B (quot_mk f : ExtEqFunL A B)) (ext_fun_appL A B c)) (id_path ((x:A) -> B x) (ext_fun_appL A B (quot_mk f : ExtEqFunL A B)));

def pmct_q1 : (T:*) -> (a:T) -> (b:T) ->
  (p1:(P:(T -> *)) -> P a -> P b) ->
  (Q:(T -> *)) -> Q b -> Q a =
  \T a b p1 Q qb. p1 (\t. Q t -> Q a) (\qa. qa) qb;

def pmct_eta_2 : (T:*) -> (a:T) -> (b:T) ->
  (p1:(P:(T -> *)) -> P a -> P b) ->
  (p2:(P:(T -> *)) -> P a -> P b) ->
  path ((P:(T -> *)) -> P a -> P b) p1 p2 =
  \T a b p1 p2.
    fextL (T -> *) (\P. P a -> P b) p1 p2
      (\P. fextL (P a) (\x. P b) (p1 P) (p2 P)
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

def happly_fext_prop :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
  -> path (path (B a) (f a) (g a)) (happly A B f g (fextL A B f g p) a) (p a)
  = \A B f g p a.
      pmct_eta_2 (B a) (f a) (g a) (happly A B f g (fextL A B f g p) a) (p a);
rewrite happly_fext_prop;

-- Generic open `happly (fext p) a ≡ p a` now holds definitionally!
def happly_fext_generic_ok :
  (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
  -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
  -> path (path (B a) (f a) (g a)) (happly A B f g (fextL A B f g p) a) (p a)
  = \A B f g p a. id_path (path (B a) (f a) (g a)) (p a);

-- Non-rewritten involution on `Tri` verifies concrete open `happly (fext flip3_flip3) t ≡ flip3_flip3 t`.
def Tri : * = Unit or (Unit or Unit);
def t0 : Tri = inl ();
def t1 : Tri = inr (inl ());
def t2 : Tri = inr (inr ());
def flip3 : Tri -> Tri =
  \t. either_rect Unit (Unit or Unit) (\_. Tri)
        (\_. t1)
        (\rest. either_rect Unit Unit (\_. Tri) (\_. t0) (\_. t2) rest)
        t;
def flip3_flip3 : (t:Tri) -> path Tri (flip3 (flip3 t)) t =
  \t. either_rect Unit (Unit or Unit) (\x. path Tri (flip3 (flip3 x)) x)
        (\u. id_path Tri (inl u))
        (\rest. either_rect Unit Unit (\r. path Tri (flip3 (flip3 (inr r))) (inr r))
                  (\u. id_path Tri (inr (inl u)))
                  (\u. id_path Tri (inr (inr u)))
                  rest)
        t;
def happly_fext_open_tri_ok :
  (t:Tri)
  -> path (path Tri (flip3 (flip3 t)) t)
       (happly Tri (\_. Tri) (\x. flip3 (flip3 x)) (\x. x)
          (fextL Tri (\_. Tri) (\x. flip3 (flip3 x)) (\x. x) flip3_flip3) t)
       (flip3_flip3 t)
  = \t. id_path (path Tri (flip3 (flip3 t)) t) (flip3_flip3 t);
def happly_fext_open_tri_transport_ok :
  (t:Tri) -> (P:(Tri -> *)) -> (x:P (flip3 (flip3 t)))
  -> path (P t)
       (happly Tri (\_. Tri) (\x. flip3 (flip3 x)) (\x. x)
          (fextL Tri (\_. Tri) (\x. flip3 (flip3 x)) (\x. x) flip3_flip3) t P x)
       (flip3_flip3 t P x)
  = \t P x. id_path (P t) (flip3_flip3 t P x);
