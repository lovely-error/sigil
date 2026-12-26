-- AFS refinement of the Church Nat, complete through eq. (4.7), full eta,
-- and dependent `nat_ind` using Sigil's PMCT eta (which derives UIP) and
-- quotient-derived `fext`.
-- Construction: Awodey-Frey-Speight, "Impredicative Encodings of (Higher)
-- Inductive Types" (arXiv:1802.02820), section 4, eqs. (4.6)-(4.7). The
-- W-level generalization is Bronsveld's thesis (arXiv:2505.13495v1, ch. 8;
-- see `examples/afsw.sig`).
--
-- The impredicative Church encoding of Nat (nat.sig section B) has fold
-- computation but no dependent induction (Geuvers 2001). AFS recovers it
-- by carving out the subtype of encodings that behave correctly in every
-- algebra:
--
--   Nat := Sigma (nu : Church Nat). Lim'(nu)
--
-- where Lim' says "nu commutes with every algebra homomorphism". The fold
-- rec := first projection applied to the algebra keeps definitional beta
-- rules, and the Lim' certificate supplies the pointwise core of eta.
--
-- This file proves the full AFS Nat pipeline without primitive `W`:
--   1. Lim' certificates for zero and succ (closed under succ);
--   2. the refined type Nat with zero/succ/rec all checking;
--   3. definitional beta for rec on zero and succ (rfl via conversion);
--   4. numeral computation of rec by conversion alone;
--   5. etaMid, the pointwise engine of eta;
--   6. UIP via Sigil's PMCT eta + Quot (`nlim_prop` + `sigma_inj`), closing
--      eq. (4.7) (`rec Nat zero succ = id`), full `eta` (`f = rec X x h`),
--      full dependent induction `nat_ind` (exercised on `plus_zero_right`),
--      and decidability of equality (`decEq`, via `isZero` through `Bool`,
--      Kleene-pair `pred`, `zero_ne_succ`, and `succ_inj`).
--
-- Leibniz path boilerplate (same as nat.sig / funext.sig).
def path : (T:*) -> (a:T) -> (b:T) -> * =
  \T a b. (P:(T -> *)) -> (P a) -> (P b);
def id_path : (T:*) -> (v:T) -> path T v v =
  \T v P h. h;
def path_subst : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b
  = \T a b p M v. p M v;
def path_symm : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);
def path_trans : (T:*) -> (a:T) -> (b:T) -> (c:T) -> path T a b -> path T b c -> path T a c =
  \T a b c p q P h. q P (p P h);

-- Church core (seed before step, as in nat.sig section B); quantifies
-- over all of *, i.e. the impredicative bottom universe does the work.
def NatStar : * = (T:*) -> T -> (T -> T) -> T;
def zeroStar : NatStar = \T z s. z;
def succStar : NatStar -> NatStar = \n T z s. s (n T z s);

-- Lim' (AFS eq. (4.6)): nu commutes with every algebra morphism
-- g : source (T, seed x, step s) -> target (U, seed y, step k).
def nlim : (nu:NatStar) -> * =
  \nu. (T:*) -> (U:*) -> (x:T) -> (y:U) -> (s:T -> T) -> (k:U -> U) -> (g:T -> U)
    -> (path U (g x) y)
    -> ((u:T) -> path U (g (s u)) (k (g u)))
    -> path U (g (nu T x s)) (nu U y k);

-- zero* is already a lim element: g (zero* T x s) is g x by beta, so the
-- seed premise is the conclusion itself. Conversion closes it.
def limZero : nlim zeroStar = \T U x y s k g hp hs. hp;

-- succ* preserves lim: the step premise lands at the intermediate element
-- g (nu T x s), and nu's own certificate (moved under k) finishes. Pure
-- Leibniz bookkeeping: no funext, no uip.
def limSucc : (nu:NatStar) -> nlim nu -> nlim (succStar nu) =
  \nu c T U x y s k g hp hs.
    path_trans U (g (s (nu T x s))) (k (g (nu T x s))) (k (nu U y k))
      (hs (nu T x s))
      (c T U x y s k g hp hs
        (\w. path U (k (g (nu T x s))) (k w))
        (id_path U (k (g (nu T x s)))));
-- Certificates for numerals: Lim' is closed under succ* all the way up.
def limTwo : nlim (succStar (succStar zeroStar)) =
  limSucc (succStar zeroStar) (limSucc zeroStar limZero);

-- The refined type: encodings that commute with every algebra morphism.
def Nat : * = (nu:NatStar) and nlim nu;
def zero : Nat = (zeroStar, limZero);
def succ : Nat -> Nat = \m. (succStar (fst m), limSucc (fst m) (snd m));
def one : Nat = succ zero;
def two : Nat = succ one;

-- The fold: first projection applied to the algebra. beta is definitional.
def rec : (X:*) -> X -> (X -> X) -> Nat -> X =
  \X x h m. fst m X x h;

-- beta on zero: rec's pair field plus zero*'s beta reduce to x; one rfl
-- path accepted by conversion.
def beta_zero : (X:*) -> (x:X) -> (h:X -> X) -> path X (rec X x h zero) x =
  \X x h. id_path X x;

-- beta on succ: rec X x h (succ m) reduces to h (rec X x h m).
def beta_succ : (X:*) -> (x:X) -> (h:X -> X) -> (m:Nat) ->
  path X (rec X x h (succ m)) (h (rec X x h m)) =
  \X x h m. id_path X (h (fst m X x h));

-- Numerals compute through rec by conversion alone (no casing, no
-- funext): rec Nat zero succ ((succStar z*, c) ...) unwinds fst/snd of
-- checked pairs down to zero*, then iterates succ*definitional.
def recTwo : path Nat (rec Nat zero succ two) two = id_path Nat two;

-- etaMid, the pointwise engine of eta (this is the goal AFS reach inside
-- the eq. (4.7) proof, "pr1(n Nat succ 0) X f x = n X f x"): given f with
-- the algebra-morphism premises exactly as Lim' wants them, m's own
-- certificate, applied at source (Nat, zero, succ) and target (X, x, h),
-- IS the statement. fst-definitional side reduces back to rec.
def etaMid : (X:*) -> (x:X) -> (h:X -> X) -> (f:Nat -> X) ->
  (path X (f zero) x) ->
  ((u:Nat) -> path X (f (succ u)) (h (f u))) ->
  (m:Nat) -> path X (f (rec Nat zero succ m)) (rec X x h m) =
  \X x h f hp hs m. (snd m : nlim (fst m)) Nat X zero x succ h f hp hs;

-- =============================================================================
-- Closing AFS eq. (4.7), full eta, and `nat_ind` via PMCT UIP + quotient funext
-- =============================================================================

-- Quotient-derived function extensionality (large domain `A : Type`, small `B : A -> *`).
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

-- Pointwise UIP from Sigil's PMCT eta (same derivation as `examples/path.sig`).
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

-- `nlim nu` is a mere proposition (single-quotient lift using `uip_pt`).
def is_prop : (T:*) -> * = \T. (x:T) -> (y:T) -> path T x y;

def nlim_eval : (nu:NatStar) -> Quot (nlim nu) (\_ _. Unit) -> nlim nu =
  \nu q T U x y s k g hp hs P h.
    quot_lift (nlim nu) (\_ _. Unit) (P (nu U y k))
      (\c. c T U x y s k g hp hs P h)
      (\c1 c2 _. uip_pt U (g (nu T x s)) (nu U y k)
                   (c1 T U x y s k g hp hs) (c2 T U x y s k g hp hs) P h)
      q;

def nlim_prop : (nu:NatStar) -> is_prop (nlim nu) =
  \nu c1 c2 Q h.
    quot_sound (nlim nu) (\_ _. Unit) c1 c2 ()
      (\q. Q (nlim_eval nu q))
      h;

-- Sigma injection principle for proposition-valued fibers.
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

-- First-projection equality: `fst (rec Nat zero succ m) = fst m` (via `etaMid` + `fext`).
def rec_id_fst : (m:Nat) -> path NatStar (fst (rec Nat zero succ m)) (fst m) =
  \m. fext * (\X. X -> (X -> X) -> X)
        (fst (rec Nat zero succ m)) (fst m)
        (\X. fext X (\_. (X -> X) -> X)
          (fst (rec Nat zero succ m) X) (fst m X)
          (\x. fext (X -> X) (\_. X)
            (fst (rec Nat zero succ m) X x) (fst m X x)
            (\h. etaMid X x h (rec X x h) (beta_zero X x h) (beta_succ X x h) m)));

-- AFS eq. (4.7): pointwise and function-level `rec Nat zero succ = id`.
def rec_id_pt : (m:Nat) -> path Nat (rec Nat zero succ m) m =
  \m. sigma_inj NatStar nlim nlim_prop (rec Nat zero succ m) m (rec_id_fst m);

def rec_id : path (Nat -> Nat) (rec Nat zero succ) (\m. m) =
  fext Nat (\_. Nat) (rec Nat zero succ) (\m. m) rec_id_pt;

-- Full eta: every algebra morphism `f : Nat -> X` equals `rec X x h`.
def eta_pt : (X:*) -> (x:X) -> (h:X -> X) -> (f:Nat -> X) ->
  (path X (f zero) x) ->
  ((u:Nat) -> path X (f (succ u)) (h (f u))) ->
  (m:Nat) -> path X (f m) (rec X x h m) =
  \X x h f hp hs m P v.
    etaMid X x h f hp hs m P
      (path_symm Nat (rec Nat zero succ m) m (rec_id_pt m) (\z. P (f z)) v);

def eta : (X:*) -> (x:X) -> (h:X -> X) -> (f:Nat -> X) ->
  (path X (f zero) x) ->
  ((u:Nat) -> path X (f (succ u)) (h (f u))) ->
  path (Nat -> X) f (rec X x h) =
  \X x h f hp hs. fext Nat (\_. X) f (rec X x h) (eta_pt X x h f hp hs);

-- Dependent induction (`nat_ind`) via the Sigma algebra `Sigma (n:Nat). P n`.
def nat_ind_section_eq : (P:(Nat -> *)) ->
  (pz:P zero) ->
  (ps:(n:Nat) -> P n -> P (succ n)) ->
  (m:Nat) ->
  path Nat (fst (rec ((n:Nat) and P n) (zero, pz) (\t. (succ (fst t), ps (fst t) (snd t))) m)) m =
  \P pz ps m P2 h2.
    rec_id_pt m P2
      ((snd m : nlim (fst m))
        ((n:Nat) and P n) Nat
        (zero, pz) zero
        (\t. (succ (fst t), ps (fst t) (snd t))) succ
        (\t. fst t)
        (id_path Nat zero)
        (\t. id_path Nat (succ (fst t)))
        P2 h2);

def nat_ind : (P:(Nat -> *)) ->
  P zero ->
  ((n:Nat) -> P n -> P (succ n)) ->
  (m:Nat) -> P m =
  \P pz ps m.
    nat_ind_section_eq P pz ps m P
      (snd (rec ((n:Nat) and P n) (zero, pz) (\t. (succ (fst t), ps (fst t) (snd t))) m));

-- Exercising `nat_ind`: addition and right-identity (`n + 0 = n`).
def plus : Nat -> Nat -> Nat = \m n. rec Nat n succ m;

def plus_zero_right_star : (n:Nat) -> path NatStar (fst (plus n zero)) (fst n) =
  \n. nat_ind (\k. path NatStar (fst (plus k zero)) (fst k))
        (id_path NatStar zeroStar)
        (\k ih P h. ih (\w. P (succStar w)) h)
        n;

def plus_zero_right : (n:Nat) -> path Nat (plus n zero) n =
  \n. sigma_inj NatStar nlim nlim_prop (plus n zero) n (plus_zero_right_star n);

-- =============================================================================
-- Decidability of equality on AFS `Nat` (`decEq`)
-- =============================================================================
-- Unlike primitive `WNat`, `rec` on impredicative `Nat` targets `*` only (no
-- direct large elimination into `Type0`). Disjointness still goes through cleanly
-- by mapping `Nat -> Bool` via `rec` and applying `either_rect` into `*`.

def Dec : (A:*) -> * = \A. A or (A -> Void);
def Bool : * = Unit or Unit;

def isZeroBool : Nat -> Bool =
  rec Bool (inl () : Bool) (\_. (inr () : Bool));

def isZero : Nat -> * =
  \n. either_rect Unit Unit (\_. *) (\_. Unit) (\_. Void) (isZeroBool n);

-- 1. Disjointness: `zero != succ n`.
def zero_ne_succ : (n:Nat) -> path Nat zero (succ n) -> Void =
  \n p. p isZero ();

-- 2. Predecessor (Kleene pair iteration) and successor injectivity.
def pred_pair : Nat -> (Nat and Nat) =
  rec (Nat and Nat) (zero, zero) (\p. (snd p, succ (snd p)));

def pred : Nat -> Nat = \n. fst (pred_pair n);

def pred_pair_snd_star : (n:Nat) -> path NatStar (fst (snd (pred_pair n))) (fst n) =
  \n. nat_ind (\k. path NatStar (fst (snd (pred_pair k))) (fst k))
        (id_path NatStar zeroStar)
        (\k ih P h. ih (\w. P (succStar w)) h)
        n;

def pred_succ : (n:Nat) -> path Nat (pred (succ n)) n =
  \n. sigma_inj NatStar nlim nlim_prop (pred (succ n)) n (pred_pair_snd_star n);

def congr_succ : (a:Nat) -> (b:Nat) -> path Nat a b -> path Nat (succ a) (succ b) =
  \a b p P h. p (\x. P (succ x)) h;

def succ_inj : (n:Nat) -> (m:Nat) -> path Nat (succ n) (succ m) -> path Nat n m =
  \n m p.
    path_trans Nat n (pred (succ n)) m
      (path_symm Nat (pred (succ n)) n (pred_succ n))
      (path_trans Nat (pred (succ n)) (pred (succ m)) m
        (\P h. p (\x. P (pred x)) h)
        (pred_succ m));

-- 3. Decision procedure: decide on `NatStar` via double `nat_ind` (avoiding
--    `limSucc` unfolding inside the `Dec` motive), then lift to `path Nat`
--    via `sigma_inj` and `fst`-congruence.
def decEq_zero_star : (n:Nat) -> Dec (path NatStar zeroStar (fst n)) =
  \n. nat_ind (\n2. Dec (path NatStar zeroStar (fst n2)))
        (inl (id_path NatStar zeroStar))
        (\k ih. inr (\p. zero_ne_succ k (sigma_inj NatStar nlim nlim_prop zero (succ k) p)))
        n;

def decEq_succ_star : (m2:Nat) ->
  ((n:Nat) -> Dec (path NatStar (fst m2) (fst n))) ->
  (n:Nat) -> Dec (path NatStar (succStar (fst m2)) (fst n)) =
  \m2 ih n. nat_ind (\n2. Dec (path NatStar (succStar (fst m2)) (fst n2)))
    (inr (\p. zero_ne_succ m2
                (path_symm Nat (succ m2) zero
                  (sigma_inj NatStar nlim nlim_prop (succ m2) zero p))))
    (\k ih2. either_rect (path NatStar (fst m2) (fst k)) (path NatStar (fst m2) (fst k) -> Void)
               (\_. Dec (path NatStar (succStar (fst m2)) (succStar (fst k))))
               (\e. inl (\P h. e (\w. P (succStar w)) h))
               (\ne. inr (\h. ne (\P v. succ_inj m2 k
                                          (sigma_inj NatStar nlim nlim_prop (succ m2) (succ k) h)
                                          (\x. P (fst x)) v)))
               (ih k))
    n;

def decEq_star : (m:Nat) -> (n:Nat) -> Dec (path NatStar (fst m) (fst n)) =
  \m. nat_ind (\m2. (n:Nat) -> Dec (path NatStar (fst m2) (fst n)))
        decEq_zero_star
        decEq_succ_star
        m;

def decEq : (m:Nat) -> (n:Nat) -> Dec (path Nat m n) =
  \m n. either_rect (path NatStar (fst m) (fst n)) (path NatStar (fst m) (fst n) -> Void)
          (\_. Dec (path Nat m n))
          (\e. inl (sigma_inj NatStar nlim nlim_prop m n e))
          (\ne. inr (\p. ne (\P h. p (\x. P (fst x)) h)))
          (decEq_star m n);
