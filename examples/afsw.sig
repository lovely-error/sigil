-- Impredicative encoding of W-types following Steven Bronsveld's thesis
-- "Impredicative Encodings of Inductive and Coinductive Types"
-- (arXiv:2505.13495v1, Chapter 8), generalizing Awodey-Frey-Speight
-- (arXiv:1802.02820).
--
-- Does NOT use Sigil's primitive `W`, `sup`, or `w_rect` anywhere.
-- Uses only: impredicative `*`, dependent Pi, predicative Sigma (with
-- definitional pair-eta), Leibniz `path` with Sigil's PMCT eta (deriving
-- UIP, Bronsveld Axiom 3.2.6), and `Quot` + `quot_sound` (deriving FunExt,
-- Bronsveld Axiom 3.2.5).
--
-- Parameters and motives live in `*` (`A : *`, `B : A -> *`, `P : WImp A B -> *`),
-- matching Bronsveld's impredicative bottom universe `U`. Because `WStar`
-- quantifies over `X : *` and Sigma is predicative, large elimination into
-- `Type0` is not supported on impredicatively encoded W-types (as in AFS18
-- and Bronsveld 2025).
--
-- Performance notes:
--   - `limW_prop` proves `LimW A B w` is a mere proposition in a single
--     `Quot (LimW A B w) (\_ _. Unit)` step via pointwise `uip_pt`, avoiding
--     six nested `fext` layers.
--   - `indW_section_eq` instantiates `snd w : LimW (fst w)` directly on
--     `indW_fst_morph` (Lemma 8.5.4) + `recW_id_pt`, avoiding a duplicate
--     `recW_id_pt` traversal while still proving `morphW_comp` and `etaW`
--     (Theorem 8.4.8) explicitly.
--   - Concrete numeral checks verify definitional equality on the underlying
--     `WStar` carrier (`fst`) and lift to full `NatW` equality via `sigma_inj`.

-- =============================================================================
-- 1. Leibniz equality, quotient FunExt, PMCT UIP, and Sigma injection
-- =============================================================================

def path : (T:*) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);

def id_path : (T:*) -> (v:T) -> path T v v =
  \T v P h. h;

def path_subst : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b =
  \T a b p M v. p M v;

def path_symm : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);

def path_trans : (T:*) -> (a:T) -> (b:T) -> (c:T) -> path T a b -> path T b c -> path T a c =
  \T a b c p q P h. q P (p P h);

def map_on_paths : (A:*) -> (B:*) -> (f:A -> B) -> (a:A) -> (b:A) -> path A a b -> path B (f a) (f b) =
  \A B f a b p P h. p (\i. P (f i)) h;

-- Function extensionality over arbitrary domain `A : Type` and small codomain `B : A -> *`
-- (derived from `Quot` + `quot_sound`, replacing Bronsveld Axiom 3.2.5).
def PEq : (A:Type) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
  \A B f g. (x:A) -> path (B x) (f x) (g x);

def ExtEqFun : (A:Type) -> (B:(A -> *)) -> * =
  \A B. Quot ((x:A) -> B x) (PEq A B);

def ext_fun_app : (A:Type) -> (B:(A -> *)) -> (q:ExtEqFun A B) -> (x:A) -> B x =
  \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;

def fext : (A:Type) -> (B:(A -> *)) ->
  (f:(x:A) -> B x) -> (g:(x:A) -> B x) ->
  ((x:A) -> path (B x) (f x) (g x)) ->
  path ((x:A) -> B x) f g =
  \A B f g p P h.
    quot_sound ((x:A) -> B x) (PEq A B) f g p
      (\c. P (ext_fun_app A B c))
      h;

-- UIP (Bronsveld Axiom 3.2.6), derived from Sigil's PMCT eta + `Quot`.
def pmct_eta_1 : (T:*) -> (v:T) ->
  (p:(P:(T -> *)) -> P v -> P v) ->
  path ((P:(T -> *)) -> P v -> P v) p (\P x. x) =
  \T v p. id_path ((P:(T -> *)) -> P v -> P v) p;

def pmct_q1 : (T:*) -> (a:T) -> (b:T) ->
  (p1:(P:(T -> *)) -> P a -> P b) ->
  (Q:(T -> *)) -> Q b -> Q a =
  \T a b p1 Q qb. p1 (\t. Q t -> Q a) (\qa. qa) qb;

def uip_pt : (T:*) -> (a:T) -> (b:T) ->
  (p1:path T a b) -> (p2:path T a b) ->
  (P:(T -> *)) -> (x:P a) ->
  path (P b) (p1 P x) (p2 P x) =
  \T a b p1 p2 P x.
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
        (\z. path (P b) (p2 P z) (p1 P x)) h_b);

def path_eval : (T:*) -> (a:T) -> (b:T) ->
  Quot (path T a b) (\_ _. Unit) -> path T a b =
  \T a b q P x.
    quot_lift (path T a b) (\_ _. Unit) (P b)
      (\p. p P x)
      (\p1 p2 _. uip_pt T a b p1 p2 P x)
      q;

def uip : (T:*) -> (a:T) -> (b:T) ->
  (p1:path T a b) -> (p2:path T a b) ->
  path (path T a b) p1 p2 =
  \T a b p1 p2 Q h.
    quot_sound (path T a b) (\_ _. Unit) p1 p2 ()
      (\q. Q (path_eval T a b q))
      h;

-- Sigma injection principle (Lemma 3.2.3) for proposition-valued fibers `P : X -> *`.
def is_prop : (T:*) -> * = \T. (x:T) -> (y:T) -> path T x y;

def sigma_inj : (X:*) -> (P:(X -> *)) ->
  (hp:(x:X) -> is_prop (P x)) ->
  (u:((x:X) and P x)) -> (v:((x:X) and P x)) ->
  path X (fst u) (fst v) ->
  path ((x:X) and P x) u v =
  \X P hp u v eq.
    path_subst X (fst u) (fst v) eq
      (\x. (px:P x) -> path ((z:X) and P z) u (x, px))
      (\px. path_subst (P (fst u)) (snd u) px (hp (fst u) (snd u) px)
              (\q. path ((z:X) and P z) u (fst u, q))
              (id_path ((z:X) and P z) u))
      (snd v);

-- =============================================================================
-- 2. Section 8.2: Impredicative W-type W*, sup*, rec*_W, and its beta rule
-- =============================================================================

-- W-algebra operation type for carrier X: `(a : A) -> (B a -> X) -> X`.
def WAlg : (A:*) -> (B:(A -> *)) -> (X:*) -> * =
  \A B X. (a:A) -> (B a -> X) -> X;

-- Definition 8.2.2: W*(a:A). B(a)
def WStar : (A:*) -> (B:(A -> *)) -> * =
  \A B. (X:*) -> WAlg A B X -> X;

-- Definition 8.2.2: sup*
def supStar : (A:*) -> (B:(A -> *)) -> (a:A) -> (r:(B a -> WStar A B)) -> WStar A B =
  \A B a r X g. g a (\b. r b X g);

-- Definition 8.2.4: rec*_W
def recWStar : (A:*) -> (B:(A -> *)) -> (X:*) -> WAlg A B X -> WStar A B -> X =
  \A B X g w. w X g;

-- Lemma 8.2.5: beta-rule for W* (holds definitionally)
def betaWStar : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  (a:A) -> (r:(B a -> WStar A B)) ->
  path X (recWStar A B X g (supStar A B a r)) (g a (\b. recWStar A B X g (r b))) =
  \A B X g a r. id_path X (g a (\b. recWStar A B X g (r b)));

-- =============================================================================
-- 3. Section 8.4: Refined impredicative W-type (W, LimW, sup, recW, beta, eta)
-- =============================================================================

-- Definition 8.4.1: MorphW (W-algebra morphism predicate)
def MorphW : (A:*) -> (B:(A -> *)) ->
  (X:*) -> (g:WAlg A B X) ->
  (Y:*) -> (g':WAlg A B Y) ->
  (f:(X -> Y)) -> * =
  \A B X g Y g' f.
    (a:A) -> (t:(B a -> X)) ->
    path Y (f (g a t)) (g' a (\b. f (t b)));

-- Lemmas 2.2.3 & 2.2.4 instantiated for W-algebras
def morphW_id : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  MorphW A B X g X g (\x. x) =
  \A B X g a t. id_path X (g a t);

def morphW_comp : (A:*) -> (B:(A -> *)) ->
  (X:*) -> (gX:WAlg A B X) ->
  (Y:*) -> (gY:WAlg A B Y) ->
  (Z:*) -> (gZ:WAlg A B Z) ->
  (f:(X -> Y)) -> (k:(Y -> Z)) ->
  MorphW A B X gX Y gY f ->
  MorphW A B Y gY Z gZ k ->
  MorphW A B X gX Z gZ (\x. k (f x)) =
  \A B X gX Y gY Z gZ f k hf hk a t P h.
    hk a (\b. f (t b)) P (hf a t (\y. P (k y)) h);

-- Definition 8.4.2: LimW and refined W-type
def LimW : (A:*) -> (B:(A -> *)) -> (w:WStar A B) -> * =
  \A B w.
    (X:*) -> (Y:*) ->
    (g:WAlg A B X) -> (g':WAlg A B Y) ->
    (f:(X -> Y)) ->
    MorphW A B X g Y g' f ->
    path Y (f (recWStar A B X g w)) (recWStar A B Y g' w);

def WImp : (A:*) -> (B:(A -> *)) -> * =
  \A B. (w:WStar A B) and LimW A B w;

-- Proof that `LimW A B w` is a mere proposition (justifying Lemma 3.2.3),
-- using a single `Quot (LimW A B w) (\_ _. Unit)` + pointwise `uip_pt`.
def limW_eval : (A:*) -> (B:(A -> *)) -> (w:WStar A B) ->
  Quot (LimW A B w) (\_ _. Unit) -> LimW A B w =
  \A B w q X Y g g' f m P x.
    quot_lift (LimW A B w) (\_ _. Unit) (P (recWStar A B Y g' w))
      (\p. p X Y g g' f m P x)
      (\p1 p2 _. uip_pt Y (f (recWStar A B X g w)) (recWStar A B Y g' w)
                   (p1 X Y g g' f m) (p2 X Y g g' f m) P x)
      q;

def limW_prop : (A:*) -> (B:(A -> *)) -> (w:WStar A B) -> is_prop (LimW A B w) =
  \A B w p1 p2 Q h.
    quot_sound (LimW A B w) (\_ _. Unit) p1 p2 ()
      (\q. Q (limW_eval A B w q))
      h;

-- Definition 8.4.2: recW
def recW : (A:*) -> (B:(A -> *)) -> (X:*) -> WAlg A B X -> WImp A B -> X =
  \A B X g w. recWStar A B X g (fst w);

-- Lemma 8.4.3: LimWSup (single-transport quot_sound for the child function equality)
def LimWSup : (A:*) -> (B:(A -> *)) -> (a:A) -> (r:(B a -> WImp A B)) ->
  LimW A B (supStar A B a (\b. fst (r b))) =
  \A B a r X Y g g' f m P h.
    quot_sound (B a -> Y) (PEq (B a) (\_. Y))
      (\b. f (recWStar A B X g (fst (r b))))
      (\b. recWStar A B Y g' (fst (r b)))
      (\b. (snd (r b) : LimW A B (fst (r b))) X Y g g' f m)
      (\c. P (g' a (ext_fun_app (B a) (\_. Y) c)))
      (m a (\b. recWStar A B X g (fst (r b))) P h);

-- Definition 8.4.4: sup
def supW : (A:*) -> (B:(A -> *)) -> (a:A) -> (r:(B a -> WImp A B)) -> WImp A B =
  \A B a r. (supStar A B a (\b. fst (r b)), LimWSup A B a r);

-- Lemma 8.4.5: beta-rule for refined W (holds definitionally)
def betaW : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  (a:A) -> (r:(B a -> WImp A B)) ->
  path X (recW A B X g (supW A B a r)) (g a (\b. recW A B X g (r b))) =
  \A B X g a r. id_path X (g a (\b. recW A B X g (r b)));

-- Lemma 8.4.6: `recW X g` is a W-algebra morphism from `(WImp A B, supW)` to `(X, g)`
def recW_morph : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  MorphW A B (WImp A B) (supW A B) X g (recW A B X g) =
  \A B X g a r. betaW A B X g a r;

-- Lemma 8.4.7 (pointwise): recW W sup w = w
def recW_id_pt : (A:*) -> (B:(A -> *)) -> (w:WImp A B) ->
  path (WImp A B) (recW A B (WImp A B) (supW A B) w) w =
  \A B w.
    sigma_inj (WStar A B) (LimW A B) (limW_prop A B)
      (recW A B (WImp A B) (supW A B) w) w
      (fext * (\X. WAlg A B X -> X)
        (fst (recW A B (WImp A B) (supW A B) w))
        (fst w)
        (\X. fext (WAlg A B X) (\_. X)
          (fst (recW A B (WImp A B) (supW A B) w) X)
          (fst w X)
          (\g. (snd w : LimW A B (fst w))
                 (WImp A B) X (supW A B) g (recW A B X g) (recW_morph A B X g))));

-- Lemma 8.4.7 (RecWId): recW W sup = id_W
def RecWId : (A:*) -> (B:(A -> *)) ->
  path (WImp A B -> WImp A B) (recW A B (WImp A B) (supW A B)) (\w. w) =
  \A B. fext (WImp A B) (\_. WImp A B) (recW A B (WImp A B) (supW A B)) (\w. w) (recW_id_pt A B);

-- Theorem 8.4.8 (pointwise): eta-rule for W
def etaW_pt : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  (f:(WImp A B -> X)) ->
  MorphW A B (WImp A B) (supW A B) X g f ->
  (w:WImp A B) -> path X (f w) (recW A B X g w) =
  \A B X g f hm w P h.
    (snd w : LimW A B (fst w)) (WImp A B) X (supW A B) g f hm P
      (path_symm (WImp A B) (recW A B (WImp A B) (supW A B) w) w (recW_id_pt A B w)
        (\z. P (f z)) h);

-- Theorem 8.4.8: eta-rule (uniqueness of recW)
def etaW : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:WAlg A B X) ->
  (f:(WImp A B -> X)) ->
  MorphW A B (WImp A B) (supW A B) X g f ->
  path (WImp A B -> X) f (recW A B X g) =
  \A B X g f hm.
    fext (WImp A B) (\_. X) f (recW A B X g) (etaW_pt A B X g f hm);

-- =============================================================================
-- 4. Section 8.5: W-induction principle (Theorem 8.5.5)
-- =============================================================================

-- Definition 8.5.1: HypW
def HypW : (A:*) -> (B:(A -> *)) -> (P:(WImp A B -> *)) ->
  (a:A) -> (r:(B a -> WImp A B)) -> * =
  \A B P a r. ((b:B a) -> P (r b)) -> P (supW A B a r);

-- Lemma 8.5.3: Sigma (w:W). P w carries a W-algebra structure
def indW_alg : (A:*) -> (B:(A -> *)) -> (P:(WImp A B -> *)) ->
  (H:(a:A) -> (r:(B a -> WImp A B)) -> HypW A B P a r) ->
  WAlg A B ((w:WImp A B) and P w) =
  \A B P H a r. (supW A B a (\b. fst (r b)), H a (\b. fst (r b)) (\b. snd (r b)));

-- Lemma 8.5.4: fst is a W-morphism from (Sigma (w:W). P w, indW_alg) to (W, sup)
def indW_fst_morph : (A:*) -> (B:(A -> *)) -> (P:(WImp A B -> *)) ->
  (H:(a:A) -> (r:(B a -> WImp A B)) -> HypW A B P a r) ->
  MorphW A B ((w:WImp A B) and P w) (indW_alg A B P H) (WImp A B) (supW A B) (\t. fst t) =
  \A B P H a r. id_path (WImp A B) (supW A B a (\b. fst (r b)));

-- Steps 3-6 of Theorem 8.5.5: fst (recW T h w) = w.
-- Instantiating `snd w : LimW (fst w)` directly with `indW_fst_morph` gives
-- `fst (recW T h w) = recW W sup w`, and `recW_id_pt` closes the path to `w`.
def indW_section_eq : (A:*) -> (B:(A -> *)) -> (P:(WImp A B -> *)) ->
  (H:(a:A) -> (r:(B a -> WImp A B)) -> HypW A B P a r) ->
  (w:WImp A B) ->
  path (WImp A B) (fst (recW A B ((z:WImp A B) and P z) (indW_alg A B P H) w)) w =
  \A B P H w P2 h2.
    recW_id_pt A B w P2
      ((snd w : LimW A B (fst w))
        ((z:WImp A B) and P z) (WImp A B)
        (indW_alg A B P H) (supW A B)
        (\t. fst t) (indW_fst_morph A B P H) P2 h2);

-- Theorem 8.5.5: W-induction principle (IndW)
def indW : (A:*) -> (B:(A -> *)) -> (P:(WImp A B -> *)) ->
  (H:(a:A) -> (r:(B a -> WImp A B)) -> HypW A B P a r) ->
  (w:WImp A B) -> P w =
  \A B P H w.
    indW_section_eq A B P H w P
      (snd (recW A B ((z:WImp A B) and P z) (indW_alg A B P H) w));

-- =============================================================================
-- 5. Examples from Chapter 8: NatW, doubleW, natW_ind, addW, and ListW
-- =============================================================================

-- Example 8.1.2: Natural numbers as a derived W-type
def Bool : * = Unit or Unit;
def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
def NatW : * = WImp Bool Bf;

def zeroW : NatW = supW Bool Bf (inl ()) (\x. absurd NatW x);
def succW : NatW -> NatW = \n. supW Bool Bf (inr ()) (\_. n);
def oneW : NatW = succW zeroW;
def twoW : NatW = succW oneW;

-- Example 8.2.6: doubleW on NatW
def doubleW_alg : WAlg Bool Bf NatW =
  \a. either_rect Unit Unit
        (\a2. (Bf a2 -> NatW) -> NatW)
        (\_ _. zeroW)
        (\_ t. succW (succW (t ())))
        a;

def doubleW : NatW -> NatW = recW Bool Bf NatW doubleW_alg;

-- Definitional check on the underlying WStar carrier (`fst`).
def doubleW_one_star : path (WStar Bool Bf) (fst (doubleW oneW)) (fst twoW) =
  id_path (WStar Bool Bf) (fst twoW);

-- Dependent induction for NatW derived from `indW`
-- (`inr` branch closes directly by Unit-eta + Pi-eta, no `fext Unit` needed).
def natW_ind : (P:(NatW -> *)) ->
  P zeroW ->
  ((n:NatW) -> P n -> P (succW n)) ->
  (n:NatW) -> P n =
  \P pz ps n.
    indW Bool Bf P
      (\a. either_rect Unit Unit
             (\a2. (r:(Bf a2 -> NatW)) -> ((b:Bf a2) -> P (r b)) -> P (supW Bool Bf a2 r))
             (\u r ih.
               fext Void (\_. NatW) (\x. absurd NatW x) r
                 (\x. absurd (path NatW (absurd NatW x) (r x)) x)
                 (\g. P (supW Bool Bf (inl u) g))
                 pz)
             (\u r ih. ps (r ()) (ih ()))
             a)
      n;

-- Exercising `natW_ind`: addition and right-identity (`n + 0 = n`).
def addW : NatW -> NatW -> NatW =
  \m n. recW Bool Bf NatW
          (\a. either_rect Unit Unit
                 (\a2. (Bf a2 -> NatW) -> NatW)
                 (\_ _. n)
                 (\_ t. succW (t ()))
                 a)
          m;

def addW_zero_right_star : (n:NatW) -> path (WStar Bool Bf) (fst (addW n zeroW)) (fst n) =
  \n. natW_ind (\k. path (WStar Bool Bf) (fst (addW k zeroW)) (fst k))
        (id_path (WStar Bool Bf) (fst zeroW))
        (\k ih. map_on_paths (WStar Bool Bf) (WStar Bool Bf)
                  (\w. supStar Bool Bf (inr ()) (\_. w))
                  (fst (addW k zeroW)) (fst k) ih)
        n;

def addW_zero_right : (n:NatW) -> path NatW (addW n zeroW) n =
  \n. sigma_inj (WStar Bool Bf) (LimW Bool Bf) (limW_prop Bool Bf)
        (addW n zeroW) n (addW_zero_right_star n);

-- Example 8.1.3: Lists over E as a derived W-type
def ListLabel : (E:*) -> * = \E. Unit or E;
def ListArity : (E:*) -> ListLabel E -> * =
  \E a. either_rect Unit E (\_. *) (\_. Void) (\_. Unit) a;
def ListW : (E:*) -> * = \E. WImp (ListLabel E) (ListArity E);

def nilW : (E:*) -> ListW E =
  \E. supW (ListLabel E) (ListArity E) (inl ()) (\x. absurd (ListW E) x);

def consW : (E:*) -> E -> ListW E -> ListW E =
  \E e xs. supW (ListLabel E) (ListArity E) (inr e) (\_. xs);

def lengthW : (E:*) -> ListW E -> NatW =
  \E. recW (ListLabel E) (ListArity E) NatW
        (\a. either_rect Unit E
               (\a2. (ListArity E a2 -> NatW) -> NatW)
               (\_ _. zeroW)
               (\_ t. succW (t ()))
               a);

-- Definitional check on the underlying WStar carrier (`fst`).
def length_two_star : path (WStar Bool Bf)
  (fst (lengthW NatW (consW NatW oneW (consW NatW twoW (nilW NatW)))))
  (fst twoW) =
  id_path (WStar Bool Bf) (fst twoW);
