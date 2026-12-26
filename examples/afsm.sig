-- Impredicative encoding of M-types following Steven Bronsveld's thesis
-- "Impredicative Encodings of Inductive and Coinductive Types"
-- (arXiv:2505.13495v1, Chapter 9), dualizing Awodey-Frey-Speight
-- (arXiv:1802.02820).
--
-- Uses ZERO new primitives and ZERO new axioms beyond Sigil's core:
--   - `FunExt` (Bronsveld Axiom 3.2.5) is derived via `Quot` + `quot_sound`.
--   - `UIP` (Bronsveld Axiom 3.2.6) is derived via Sigil's PMCT eta + `Quot`.
--   - `ExistsId` (Bronsveld Axiom 6.1.4) is eliminated here without any axiom
--     by refining the System F existential `ExStar P` with the 2-quantifier
--     induction predicate `IndEx P` (Bronsveld Section 7.3), giving direct
--     elimination on `MStar A B` in Lemma 9.4.12 (`colim_raw_self`/`fst_morph`).
--
-- Dependent-typing & universe adjustments from Bronsveld Ch. 9:
--   - `MorphM` uses the single Sigma equation from Bronsveld eq. (9.2) so it
--     is well-typed for dependent arities `B : A -> *`.
--   - `CoLimM` and `BiSimM` use impredicative existentials into `*` rather
--     than predicative Sigma, keeping `MImp A B` and `Quot (MImp A B) (BiSimM A B)`
--     in `*` so `corecM` accepts the bisimulation quotient as a coalgebra carrier.
--   - `IsBisimM` transports child indices `b : B (fst (em' m))` along
--     `fst (em' m) = fst (em' n)` via `path_subst` (which collapses
--     definitionally on reflexive endpoints by PMCT eta), and quantifies over
--     `em' = elimM A B` (equivalent by `id_path`/`path_subst`) so `elimM`
--     appears only once in bisimulation types.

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

-- Function extensionality over arbitrary domain `A : Type` and small codomain `B : A -> *`.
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

-- UIP from Sigil's PMCT eta + single-quotient lift.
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
-- 2. Section 6.1 (refined): Inductive Existential `Ex P` (eliminating Axiom 6.1.4)
-- =============================================================================

-- Raw System F existential `∃*(X:*). P X`.
def ExStar : (P:(* -> *)) -> * =
  \P. (Y:*) -> ((X:*) -> P X -> Y) -> Y;

def packStar : (P:(* -> *)) -> (X:*) -> P X -> ExStar P =
  \P X p Y k. k X p;

-- 2-quantifier induction predicate `IndEx` (Bronsveld Section 7.3):
-- keeps `Ex P` compact under conversion while eliminating Axiom 6.1.4 (`ExistsId`).
def IndEx : (P:(* -> *)) -> ExStar P -> * =
  \P e. (Q:(ExStar P -> *)) -> ((X:*) -> (p:P X) -> Q (packStar P X p)) -> Q e;

def Ex : (P:(* -> *)) -> * =
  \P. (e:ExStar P) and IndEx P e;

def pack : (P:(* -> *)) -> (X:*) -> P X -> Ex P =
  \P X p. (packStar P X p, \Q H. H X p);

def recEx : (P:(* -> *)) -> (Y:*) -> ((X:*) -> P X -> Y) -> Ex P -> Y =
  \P Y k e. fst e Y k;

-- Carrier-level `ExistsId` (Bronsveld Axiom 6.1.4) follows in one line from `snd e`:
def exists_id_raw : (P:(* -> *)) -> (e:Ex P) ->
  path (ExStar P) (fst (recEx P (Ex P) (pack P) e)) (fst e) =
  \P e. (snd e : IndEx P (fst e))
          (\z. path (ExStar P) (fst (z (Ex P) (pack P))) z)
          (\X p. id_path (ExStar P) (packStar P X p));

-- Generic quotient equality helpers (checked once on abstract variables).
def quot_eq_symm : (A:*) -> (R:(A -> A -> *)) -> (a:A) -> (b:A) -> R a b ->
  path (Quot A R) (quot_mk b : Quot A R) (quot_mk a : Quot A R) =
  \A R a b r. path_symm (Quot A R) (quot_mk a : Quot A R) (quot_mk b : Quot A R) (quot_sound A R a b r);

def quot_ind_path : (A:*) -> (R:(A -> A -> *)) ->
  (f:(Quot A R -> Quot A R)) -> (g:(Quot A R -> Quot A R)) ->
  ((a:A) -> path (Quot A R) (f (quot_mk a : Quot A R)) (g (quot_mk a : Quot A R))) ->
  (q:Quot A R) -> path (Quot A R) (f q) (g q) =
  \A R f g base q.
    quot_ind A R
      (\z. path (Quot A R) (f z) (g z))
      base
      (\a b r.
        uip (Quot A R) (f (quot_mk b : Quot A R)) (g (quot_mk b : Quot A R))
          (quot_sound A R a b r (\z. path (Quot A R) (f z) (g z)) (base a))
          (base b))
      q;

-- =============================================================================
-- 3. Section 9.2: Impredicative M-type M*, corec*_M, elimM*, and betaM*
-- =============================================================================

-- Polynomial endofunctor M(X) := Sigma (a:A). (B a -> X).
def MStep : (A:*) -> (B:(A -> *)) -> (X:*) -> * =
  \A B X. (a:A) and (B a -> X);

-- M-coalgebra structure on carrier X: `X -> MStep A B X`.
def MCoalg : (A:*) -> (B:(A -> *)) -> (X:*) -> * =
  \A B X. X -> MStep A B X;

-- Existential payload `X and MCoalg A B X`.
def MPayload : (A:*) -> (B:(A -> *)) -> (X:*) -> * =
  \A B X. X and MCoalg A B X;

-- Definition 9.2.2: M*(a:A). B(a)
def MStarRaw : (A:*) -> (B:(A -> *)) -> * =
  \A B. ExStar (MPayload A B);

def MStar : (A:*) -> (B:(A -> *)) -> * =
  \A B. Ex (MPayload A B);

-- Definition 9.2.2: corec*_M
def corecMStar : (A:*) -> (B:(A -> *)) -> (X:*) -> MCoalg A B X -> X -> MStar A B =
  \A B X r x. pack (MPayload A B) X (x, r);

-- Definition 9.2.3: elimM* (factors cleanly through `MStarRaw = fst m`)
def elimMStarRaw : (A:*) -> (B:(A -> *)) -> MStarRaw A B -> MStep A B (MStar A B) =
  \A B e.
    e (MStep A B (MStar A B))
      (\X pr. (fst (snd pr (fst pr)), \b. corecMStar A B X (snd pr) (snd (snd pr (fst pr)) b)));

def elimMStar : (A:*) -> (B:(A -> *)) -> MCoalg A B (MStar A B) =
  \A B m. elimMStarRaw A B (fst m);

-- Lemma 9.2.4: beta-rule for M* (holds definitionally)
def betaMStar : (A:*) -> (B:(A -> *)) -> (X:*) -> (r:MCoalg A B X) -> (x:X) ->
  path (MStep A B (MStar A B))
    (elimMStar A B (corecMStar A B X r x))
    (fst (r x), \b. corecMStar A B X r (snd (r x) b)) =
  \A B X r x. id_path (MStep A B (MStar A B)) (fst (r x), \b. corecMStar A B X r (snd (r x) b));

-- =============================================================================
-- 4. Section 9.4: Coinductive M-type MImp, elimM, betaM, corecM_id, and etaM
-- =============================================================================

-- Definition 9.4.1 (eq. (9.2)): M-coalgebra morphism predicate
def MorphM : (A:*) -> (B:(A -> *)) ->
  (X:*) -> (g:MCoalg A B X) ->
  (Y:*) -> (g':MCoalg A B Y) ->
  (f:(X -> Y)) -> * =
  \A B X g Y g' f.
    (x:X) -> path (MStep A B Y) (fst (g x), \b. f (snd (g x) b)) (g' (f x));

-- Definition 9.4.2: CoLimM relation (impredicative existential in `*`).
-- Equalities are stated on the `MStarRaw` (`fst`) projection (equivalent to
-- `MStar` equality without repeating `IndEx` inside `CoLimM`), and the second
-- equality is oriented forward so `elimM_resp` needs no `path_symm`.
def CoLimM : (A:*) -> (B:(A -> *)) -> MStar A B -> MStar A B -> * =
  \A B m n.
    (Q:*) ->
    ((X:*) -> (Y:*) ->
     (g:MCoalg A B X) -> (g':MCoalg A B Y) ->
     (f:(X -> Y)) -> (x:X) ->
     MorphM A B X g Y g' f ->
     path (MStarRaw A B) (fst m) (packStar (MPayload A B) X (x, g)) ->
     path (MStarRaw A B) (packStar (MPayload A B) Y (f x, g')) (fst n) ->
     Q) -> Q;

-- Definition 9.4.4: Coinductive M-type M(a:A). B(a) and corecM
def MImp : (A:*) -> (B:(A -> *)) -> * =
  \A B. Quot (MStar A B) (CoLimM A B);

def corecM : (A:*) -> (B:(A -> *)) -> (X:*) -> MCoalg A B X -> X -> MImp A B =
  \A B X r x. (quot_mk (corecMStar A B X r x) : MImp A B);

-- Lemmas 9.4.5 & 9.4.6 (combined Sigma respectfulness) and Definition 9.4.7 (`elimM`).
-- Defining `elimM_raw` via `elimMStar` avoids unfolding `MImp` inside `e (...)`
-- and makes `cls_morph` (Lemma 9.4.10) hold definitionally.
def elimM_raw : (A:*) -> (B:(A -> *)) -> MStar A B -> MStep A B (MImp A B) =
  \A B m. (fst (elimMStar A B m), \b. (quot_mk (snd (elimMStar A B m) b) : MImp A B));

def elimM_resp : (A:*) -> (B:(A -> *)) -> (m:MStar A B) -> (n:MStar A B) ->
  CoLimM A B m n ->
  path (MStep A B (MImp A B)) (elimM_raw A B m) (elimM_raw A B n) =
  \A B m n rel P h.
    rel (P (elimM_raw A B n))
      (\X Y g g' f x hm eqm eqn.
        eqn (\e. P (fst (elimMStarRaw A B e), \b. quot_mk (snd (elimMStarRaw A B e) b)))
          (hm x (\p. P (fst p, \b. quot_mk (corecMStar A B Y g' (snd p b))))
            (quot_sound
              (B (fst (g x)) -> MStar A B)
              (\f1 f2. (b:B (fst (g x))) -> CoLimM A B (f1 b) (f2 b))
              (\b. corecMStar A B X g (snd (g x) b))
              (\b. corecMStar A B Y g' (f (snd (g x) b)))
              (\b Q k. k X Y g g' f (snd (g x) b) hm (\P2 h2. h2) (\P2 h2. h2))
              (\c. P (fst (g x),
                      \b. quot_lift
                            (B (fst (g x)) -> MStar A B)
                            (\f1 f2. (b2:B (fst (g x))) -> CoLimM A B (f1 b2) (f2 b2))
                            (MImp A B)
                            (\fn. (quot_mk (fn b) : MImp A B))
                            (\f1 f2 r. quot_sound (MStar A B) (CoLimM A B) (f1 b) (f2 b) (r b))
                            c))
              (eqm (\e. P (fst (elimMStarRaw A B e), \b. quot_mk (snd (elimMStarRaw A B e) b))) h))));

-- Definition 9.4.7: lifted eliminator `elimM`
def elimM : (A:*) -> (B:(A -> *)) -> MCoalg A B (MImp A B) =
  \A B q.
    quot_lift (MStar A B) (CoLimM A B) (MStep A B (MImp A B))
      (elimM_raw A B) (elimM_resp A B) q;

-- Proposition 9.4.8: beta-rule for refined M (holds definitionally!)
def betaM : (A:*) -> (B:(A -> *)) -> (X:*) -> (r:MCoalg A B X) -> (x:X) ->
  path (MStep A B (MImp A B))
    (elimM A B (corecM A B X r x))
    (fst (r x), \b. corecM A B X r (snd (r x) b)) =
  \A B X r x. id_path (MStep A B (MImp A B)) (fst (r x), \b. corecM A B X r (snd (r x) b));

-- Lemma 9.4.9: `corecMStar X g` is an M-morphism (definitionally!)
def corecMStar_morph : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:MCoalg A B X) ->
  MorphM A B X g (MStar A B) (elimMStar A B) (corecMStar A B X g) =
  \A B X g x. id_path (MStep A B (MStar A B)) (fst (g x), \b. corecMStar A B X g (snd (g x) b));

-- Lemma 9.4.10: `quot_mk : MStar A B -> MImp A B` is an M-morphism (definitionally!)
def cls_morph : (A:*) -> (B:(A -> *)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) (elimM A B)
    (\m. (quot_mk m : MImp A B)) =
  \A B m. id_path (MStep A B (MImp A B)) (elimM_raw A B m);

-- Lemmas 9.4.11-9.4.13 & Theorem 9.4.14 parameterized over any lifted coalgebra
-- `em : MCoalg A B (MImp A B)` satisfying `cls_morph` (so `quot_sound`/`quot_ind`/`uip`
-- check on an abstract variable `em` without repeatedly unfolding `elimM_resp`).
def colim_cls_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  (m:MStar A B) ->
  CoLimM A B
    (corecMStar A B (MStar A B) (elimMStar A B) m)
    (corecMStar A B (MImp A B) em (quot_mk m : MImp A B)) =
  \A B em hcls m Q k.
    k (MStar A B) (MImp A B)
      (elimMStar A B) em
      (\z. (quot_mk z : MImp A B)) m
      hcls
      (\P2 h2. h2)
      (\P2 h2. h2);

-- Lemma 9.4.12 (via `IndEx`, no Axiom 6.1.4):
-- `MStarRaw A B` itself carries an M-coalgebra `elimMStarRaw0`; `snd m` relates
-- both `m` and `corecMStar M* elimM* m` to `corecMStar MStarRaw elimMStarRaw0 (fst m)`.
def elimMStarRaw0 : (A:*) -> (B:(A -> *)) -> MCoalg A B (MStarRaw A B) =
  \A B e.
    e (MStep A B (MStarRaw A B))
      (\X pr. (fst (snd pr (fst pr)), \b. packStar (MPayload A B) X (snd (snd pr (fst pr)) b, snd pr)));

def colim_raw_self : (A:*) -> (B:(A -> *)) -> (m:MStar A B) ->
  CoLimM A B m (corecMStar A B (MStarRaw A B) (elimMStarRaw0 A B) (fst m)) =
  \A B m.
    (snd m : IndEx (MPayload A B) (fst m))
      (\e. (Q:*) ->
           ((X:*) -> (Y:*) ->
            (g:MCoalg A B X) -> (g':MCoalg A B Y) ->
            (f:(X -> Y)) -> (x:X) ->
            MorphM A B X g Y g' f ->
            path (MStarRaw A B) e (packStar (MPayload A B) X (x, g)) ->
            path (MStarRaw A B) (packStar (MPayload A B) Y (f x, g')) (packStar (MPayload A B) (MStarRaw A B) (e, elimMStarRaw0 A B)) ->
            Q) -> Q)
      (\X pr Q k.
        k X (MStarRaw A B)
          (snd pr) (elimMStarRaw0 A B)
          (\x. packStar (MPayload A B) X (x, snd pr)) (fst pr)
          (\x P2 h2. h2)
          (\P2 h2. h2)
          (\P2 h2. h2));

def fst_morph : (A:*) -> (B:(A -> *)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MStarRaw A B) (elimMStarRaw0 A B) (\z. fst z) =
  \A B m.
    (snd m : IndEx (MPayload A B) (fst m))
      (\e. path (MStep A B (MStarRaw A B))
             (fst (elimMStarRaw A B e), \b. fst (snd (elimMStarRaw A B e) b))
             (elimMStarRaw0 A B e))
      (\X pr P2 h2. h2);

def colim_fst : (A:*) -> (B:(A -> *)) -> (m:MStar A B) ->
  CoLimM A B
    (corecMStar A B (MStar A B) (elimMStar A B) m)
    (corecMStar A B (MStarRaw A B) (elimMStarRaw0 A B) (fst m)) =
  \A B m Q k.
    k (MStar A B) (MStarRaw A B)
      (elimMStar A B) (elimMStarRaw0 A B)
      (\z. fst z) m
      (fst_morph A B)
      (\P2 h2. h2)
      (\P2 h2. h2);

def corecM_id_cls_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  (m:MStar A B) ->
  path (MImp A B)
    (corecM A B (MImp A B) em (quot_mk m : MImp A B))
    (quot_mk m : MImp A B) =
  \A B em hcls m P h.
    quot_eq_symm (MStar A B) (CoLimM A B)
      m
      (corecMStar A B (MStarRaw A B) (elimMStarRaw0 A B) (fst m))
      (colim_raw_self A B m) P
      (quot_sound (MStar A B) (CoLimM A B)
        (corecMStar A B (MStar A B) (elimMStar A B) m)
        (corecMStar A B (MStarRaw A B) (elimMStarRaw0 A B) (fst m))
        (colim_fst A B m) P
        (quot_eq_symm (MStar A B) (CoLimM A B)
          (corecMStar A B (MStar A B) (elimMStar A B) m)
          (corecMStar A B (MImp A B) em (quot_mk m : MImp A B))
          (colim_cls_gen A B em hcls m) P h));

def corecM_id_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  (q:MImp A B) ->
  path (MImp A B) (corecM A B (MImp A B) em q) q =
  \A B em hcls.
    quot_ind_path (MStar A B) (CoLimM A B)
      (corecM A B (MImp A B) em) (\z. z)
      (corecM_id_cls_gen A B em hcls);

def corecM_id_fun_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  path (MImp A B -> MImp A B) (corecM A B (MImp A B) em) (\q. q) =
  \A B em hcls.
    fext (MImp A B) (\_. MImp A B) (corecM A B (MImp A B) em) (\q. q)
      (corecM_id_gen A B em hcls);

def etaM_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  (X:*) -> (g:MCoalg A B X) ->
  (f:(X -> MImp A B)) ->
  MorphM A B X g (MImp A B) em f ->
  (x:X) -> path (MImp A B) (f x) (corecM A B X g x) =
  \A B em hcls X g f hm x P h.
    quot_eq_symm (MStar A B) (CoLimM A B)
      (corecMStar A B X g x)
      (corecMStar A B (MImp A B) em (f x))
      (\Q k. k X (MImp A B) g em f x hm (\P2 h2. h2) (\P2 h2. h2)) P
      (path_symm (MImp A B)
        (corecM A B (MImp A B) em (f x))
        (f x)
        (corecM_id_gen A B em hcls (f x)) P h);

def etaM_fun_gen : (A:*) -> (B:(A -> *)) ->
  (em:MCoalg A B (MImp A B)) ->
  MorphM A B (MStar A B) (elimMStar A B) (MImp A B) em (\z. (quot_mk z : MImp A B)) ->
  (X:*) -> (g:MCoalg A B X) ->
  (f:(X -> MImp A B)) ->
  MorphM A B X g (MImp A B) em f ->
  path (X -> MImp A B) f (corecM A B X g) =
  \A B em hcls X g f hm.
    fext X (\_. MImp A B) f (corecM A B X g)
      (etaM_gen A B em hcls X g f hm);

-- Lemma 9.4.13: `corecM M elimM = id`
def corecM_id : (A:*) -> (B:(A -> *)) ->
  path (MImp A B -> MImp A B) (corecM A B (MImp A B) (elimM A B)) (\q. q) =
  \A B. corecM_id_fun_gen A B (elimM A B) (cls_morph A B);

-- Theorem 9.4.14: eta-rule (uniqueness of `corecM`)
def etaM : (A:*) -> (B:(A -> *)) -> (X:*) -> (g:MCoalg A B X) ->
  (f:(X -> MImp A B)) ->
  MorphM A B X g (MImp A B) (elimM A B) f ->
  path (X -> MImp A B) f (corecM A B X g) =
  \A B. etaM_fun_gen A B (elimM A B) (cls_morph A B);

-- =============================================================================
-- 5. Section 9.5: Bisimulation and Coinduction (`BiSimM` and `CoIndM`)
-- =============================================================================
-- Proved once for any abstract final coalgebra `(M:*, em:MCoalg A B M, corec)`
-- so quotienting `M` by `BiSimM_abs` never unfolds `MImp` or `elimM`, then
-- instantiated at `(MImp A B, elimM A B, corecM A B)`.

def StepRel : (A:*) -> (B:(A -> *)) -> (X:*) -> (R:(X -> X -> *)) ->
  MStep A B X -> MStep A B X -> * =
  \A B X R p1 p2.
    (eq_a : path A (fst p1) (fst p2)) and
    ((b : B (fst p1)) -> R (snd p1 b) (snd p2 (path_subst A (fst p1) (fst p2) eq_a B b)));

def IsBisimM_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  (R:(M -> M -> *)) -> * =
  \A B M em R.
    (em':MCoalg A B M) -> path (MCoalg A B M) em em' ->
    (m:M) -> (n:M) -> R m n ->
    StepRel A B M R (em' m) (em' n);

def BiSimM_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  M -> M -> * =
  \A B M em m n.
    (Q:*) -> ((R:(M -> M -> *)) -> IsBisimM_abs A B M em R -> R m n -> Q) -> Q;

def path_is_bisim_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  IsBisimM_abs A B M em (path M) =
  \A B M em em' _ m n p.
    path_subst M m n p
      (\z. StepRel A B M (path M) (em' m) (em' z))
      (id_path A (fst (em' m)), \b. id_path M (snd (em' m) b));

def MQuot_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) -> * =
  \A B M em. Quot M (BiSimM_abs A B M em);

def elimX_raw_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  M -> MStep A B (MQuot_abs A B M em) =
  \A B M em m. (fst (em m), \b. (quot_mk (snd (em m) b) : MQuot_abs A B M em));

def elimX_resp_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  (m:M) -> (n:M) ->
  BiSimM_abs A B M em m n ->
  path (MStep A B (MQuot_abs A B M em)) (elimX_raw_abs A B M em m) (elimX_raw_abs A B M em n) =
  \A B M em m n bs P h.
    bs (P (elimX_raw_abs A B M em n))
      (\R hR rmn.
        let pr : StepRel A B M R (em m) (em n) =
          hR em (id_path (MCoalg A B M) em) m n rmn in
        fst pr
          (\a2. (f2 : B a2 -> M) ->
                (eq : path A (fst (em m)) a2) ->
                ((b : B (fst (em m))) ->
                   R (snd (em m) b) (f2 (path_subst A (fst (em m)) a2 eq B b))) ->
                P (a2, \b. (quot_mk (f2 b) : MQuot_abs A B M em)))
          (\f2 eq hsub.
            quot_sound (B (fst (em m)) -> MQuot_abs A B M em) (PEq (B (fst (em m))) (\_. MQuot_abs A B M em))
              (\b. (quot_mk (snd (em m) b) : MQuot_abs A B M em))
              (\b. (quot_mk (f2 b) : MQuot_abs A B M em))
              (\b. quot_sound M (BiSimM_abs A B M em)
                     (snd (em m) b) (f2 b)
                     (\Q k. k R hR (hsub b)))
              (\c. P (fst (em m), ext_fun_app (B (fst (em m))) (\_. MQuot_abs A B M em) c))
              h)
          (snd (em n))
          (fst pr)
          (snd pr));

def elimX_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  MCoalg A B (MQuot_abs A B M em) =
  \A B M em q.
    quot_lift M (BiSimM_abs A B M em) (MStep A B (MQuot_abs A B M em))
      (elimX_raw_abs A B M em) (elimX_resp_abs A B M em) q;

def CoIndM_step : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  (corec : (X:*) -> MCoalg A B X -> X -> M) ->
  ((X:*) -> (r:MCoalg A B X) -> (x:X) ->
    path (MStep A B M) (fst (r x), \b. corec X r (snd (r x) b)) (em (corec X r x))) ->
  ((X:*) -> (g:MCoalg A B X) -> (f:(X -> M)) ->
    MorphM A B X g M em f -> (x:X) -> path M (f x) (corec X g x)) ->
  (Q:*) -> (mk:M -> Q) -> (ex:MCoalg A B Q) ->
  ((z:M) -> path (MStep A B Q) (fst (em z), \b. mk (snd (em z) b)) (ex (mk z))) ->
  (m:M) -> (n:M) -> path Q (mk m) (mk n) ->
  path M m n =
  \A B M em corec hbeta heta Q mk ex hstep m n heq.
    let bf : M -> M = \z. corec Q ex (mk z) in
    let bf_morph : MorphM A B M em M em bf =
      \z. path_trans (MStep A B M)
            (fst (em z), \b. bf (snd (em z) b))
            (fst (ex (mk z)), \b. corec Q ex (snd (ex (mk z)) b))
            (em (bf z))
            (map_on_paths (MStep A B Q) (MStep A B M)
              (\p. (fst p, \b. corec Q ex (snd p b)))
              (fst (em z), \b. mk (snd (em z) b))
              (ex (mk z))
              (hstep z))
            (hbeta Q ex (mk z)) in
    let id_eq : (z:M) -> path M z (corec M em z) =
      heta M em (\z. z) (\z. id_path (MStep A B M) (em z)) in
    let bf_id : (z:M) -> path M (bf z) z =
      \z. path_trans M (bf z) (corec M em z) z
            (heta M em bf bf_morph z)
            (path_symm M z (corec M em z) (id_eq z)) in
    path_trans M m (bf m) n
      (path_symm M (bf m) m (bf_id m))
      (path_trans M (bf m) (bf n) n
        (map_on_paths Q M (corec Q ex) (mk m) (mk n) heq)
        (bf_id n));

def CoIndM_abs : (A:*) -> (B:(A -> *)) -> (M:*) -> (em:MCoalg A B M) ->
  (corec : (X:*) -> MCoalg A B X -> X -> M) ->
  ((X:*) -> (r:MCoalg A B X) -> (x:X) ->
    path (MStep A B M) (fst (r x), \b. corec X r (snd (r x) b)) (em (corec X r x))) ->
  ((X:*) -> (g:MCoalg A B X) -> (f:(X -> M)) ->
    MorphM A B X g M em f -> (x:X) -> path M (f x) (corec X g x)) ->
  (m:M) -> (n:M) -> BiSimM_abs A B M em m n ->
  path M m n =
  \A B M em corec hbeta heta m n bs.
    CoIndM_step A B M em corec hbeta heta
      (MQuot_abs A B M em)
      (\z. (quot_mk z : MQuot_abs A B M em))
      (elimX_abs A B M em)
      (\z. id_path (MStep A B (MQuot_abs A B M em)) (elimX_raw_abs A B M em z))
      m n
      (quot_sound M (BiSimM_abs A B M em) m n bs);

-- Definition 9.5.1, Lemma 9.5.3, and Theorem 9.5.4 instantiated at `(MImp A B, elimM A B)`
def IsBisimM : (A:*) -> (B:(A -> *)) -> (R:(MImp A B -> MImp A B -> *)) -> * =
  \A B. IsBisimM_abs A B (MImp A B) (elimM A B);

def BiSimM : (A:*) -> (B:(A -> *)) -> MImp A B -> MImp A B -> * =
  \A B. BiSimM_abs A B (MImp A B) (elimM A B);

def path_to_bisim : (A:*) -> (B:(A -> *)) -> (m:MImp A B) -> (n:MImp A B) ->
  path (MImp A B) m n -> BiSimM A B m n =
  \A B m n p Q k. k (path (MImp A B)) (path_is_bisim_abs A B (MImp A B) (elimM A B)) p;

def CoIndM : (A:*) -> (B:(A -> *)) -> (m:MImp A B) -> (n:MImp A B) ->
  BiSimM A B m n -> path (MImp A B) m n =
  \A B. CoIndM_abs A B (MImp A B) (elimM A B) (corecM A B)
          (\X r x. id_path (MStep A B (MImp A B)) (fst (r x), \b. corecM A B X r (snd (r x) b)))
          (etaM_gen A B (elimM A B) (cls_morph A B));

-- =============================================================================
-- 6. Examples from Chapter 9: StreamM (with bisimulation proof) and PIListM
-- =============================================================================

-- Example 9.1.2: Infinite streams `StreamM E := M(e:E). Unit`
def StreamM : (E:*) -> * = \E. MImp E (\_. Unit);

def hd : (E:*) -> StreamM E -> E =
  \E s. fst (elimM E (\_. Unit) s);

def tl : (E:*) -> StreamM E -> StreamM E =
  \E s. snd (elimM E (\_. Unit) s) ();

def corecStream : (E:*) -> (X:*) -> (X -> E) -> (X -> X) -> X -> StreamM E =
  \E X h t x. corecM E (\_. Unit) X (\s. (h s, \_. t s)) x;

-- Definitional beta-rules for streams (`hd` and `tl` compute by conversion alone!)
def hd_beta : (E:*) -> (X:*) -> (h:X -> E) -> (t:X -> X) -> (x:X) ->
  path E (hd E (corecStream E X h t x)) (h x) =
  \E X h t x. id_path E (h x);

def tl_beta : (E:*) -> (X:*) -> (h:X -> E) -> (t:X -> X) -> (x:X) ->
  path (StreamM E) (tl E (corecStream E X h t x)) (corecStream E X h t (t x)) =
  \E X h t x. id_path (StreamM E) (corecStream E X h t (t x));

-- Non-trivial coinduction demo: a 1-state constant stream of `btrue` equals a
-- 2-state alternating-state stream that always emits `btrue`, proved by `CoIndM`.
def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;

def trues_1 : StreamM Bool =
  corecStream Bool Unit (\_. btrue) (\_. ()) ();

def trues_2_at : Bool -> StreamM Bool =
  \b. corecStream Bool Bool (\_. btrue) bnot b;

def trues_2 : StreamM Bool = trues_2_at btrue;

def TruesRel_abs : (S:*) -> (t1:S) -> (t2T:S) -> (t2F:S) -> S -> S -> * =
  \S t1 t2T t2F s1 s2.
    (path S s1 t1) and ((path S s2 t2T) or (path S s2 t2F));

def trues_is_bisim_abs : (S:*) -> (em:MCoalg Bool (\_. Unit) S) ->
  (t1:S) -> (t2T:S) -> (t2F:S) ->
  path (MStep Bool (\_. Unit) S) (em t1) (btrue, \_. t1) ->
  path (MStep Bool (\_. Unit) S) (em t2T) (btrue, \_. t2F) ->
  path (MStep Bool (\_. Unit) S) (em t2F) (btrue, \_. t2T) ->
  IsBisimM_abs Bool (\_. Unit) S em (TruesRel_abs S t1 t2T t2F) =
  \S em t1 t2T t2F h1 h2T h2F em' eqem s1 s2 r.
    path_subst (MCoalg Bool (\_. Unit) S) em em' eqem
      (\e. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (e s1) (e s2))
      (path_subst S t1 s1 (path_symm S s1 t1 (fst r))
        (\z1. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (em z1) (em s2))
        (path_subst (MStep Bool (\_. Unit) S) (btrue, \_. t1) (em t1)
          (path_symm (MStep Bool (\_. Unit) S) (em t1) (btrue, \_. t1) h1)
          (\p1. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) p1 (em s2))
          (either_rect
            (path S s2 t2T) (path S s2 t2F)
            (\_. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (btrue, \_. t1) (em s2))
            (\pT.
              path_subst S t2T s2 (path_symm S s2 t2T pT)
                (\z2. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (btrue, \_. t1) (em z2))
                (path_subst (MStep Bool (\_. Unit) S) (btrue, \_. t2F) (em t2T)
                  (path_symm (MStep Bool (\_. Unit) S) (em t2T) (btrue, \_. t2F) h2T)
                  (\p2. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (btrue, \_. t1) p2)
                  (id_path Bool btrue, \_. (id_path S t1, inr (id_path S t2F)))))
            (\pF.
              path_subst S t2F s2 (path_symm S s2 t2F pF)
                (\z2. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (btrue, \_. t1) (em z2))
                (path_subst (MStep Bool (\_. Unit) S) (btrue, \_. t2T) (em t2F)
                  (path_symm (MStep Bool (\_. Unit) S) (em t2F) (btrue, \_. t2T) h2F)
                  (\p2. StepRel Bool (\_. Unit) S (TruesRel_abs S t1 t2T t2F) (btrue, \_. t1) p2)
                  (id_path Bool btrue, \_. (id_path S t1, inl (id_path S t2T)))))
            (snd r))));

def trues_eq : path (StreamM Bool) trues_1 trues_2 =
  CoIndM Bool (\_. Unit) trues_1 trues_2
    (\Q k. k (TruesRel_abs (StreamM Bool) trues_1 (trues_2_at btrue) (trues_2_at bfalse))
      (trues_is_bisim_abs (StreamM Bool) (elimM Bool (\_. Unit))
        trues_1 (trues_2_at btrue) (trues_2_at bfalse)
        (id_path (MStep Bool (\_. Unit) (StreamM Bool)) (btrue, \_. trues_1))
        (id_path (MStep Bool (\_. Unit) (StreamM Bool)) (btrue, \_. trues_2_at bfalse))
        (id_path (MStep Bool (\_. Unit) (StreamM Bool)) (btrue, \_. trues_2_at btrue)))
      (id_path (StreamM Bool) trues_1, inl (id_path (StreamM Bool) (trues_2_at btrue))));

-- Example 9.1.3: Possibly infinite lists `PIListM E := M(a : E or Unit). [Unit, Void] a`
def PILabel : (E:*) -> * = \E. E or Unit;
def PIArity : (E:*) -> PILabel E -> * =
  \E a. either_rect E Unit (\_. *) (\_. Unit) (\_. Void) a;
def PIListM : (E:*) -> * = \E. MImp (PILabel E) (PIArity E);

def pinil : (E:*) -> PIListM E =
  \E. corecM (PILabel E) (PIArity E) Unit (\_. (inr (), \v. absurd Unit v)) ();

def pirepeat : (E:*) -> E -> PIListM E =
  \E e. corecM (PILabel E) (PIArity E) Unit (\_. (inl e, \_. ())) ();

-- Definitional destructor checks on `pinil` and `pirepeat`
def pinil_label : (E:*) -> path (PILabel E) (fst (elimM (PILabel E) (PIArity E) (pinil E))) (inr ()) =
  \E. id_path (PILabel E) (inr ());

def pirepeat_label : (E:*) -> (e:E) -> path (PILabel E) (fst (elimM (PILabel E) (PIArity E) (pirepeat E e))) (inl e) =
  \E e. id_path (PILabel E) (inl e);
