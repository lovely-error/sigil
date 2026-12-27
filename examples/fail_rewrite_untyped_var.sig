-- Must FAIL: soundness gate — untyped runtime matching on `Pat::Var` + missed
-- ι-site on non-variable scrutinee `fst (g ())`.
--
-- `lin_fst` is strictly linear (no `Pat::Wild`, no `Quot`, no `PMCT eta`) and
-- proves `path Bool (fst (g ())) btrue` for `g : Unit -> ((b : Bool) and T b)`
-- where `T btrue = Unit` and `T bfalse = Void`. If admitted as an untyped
-- rewrite rule `fst (g ()) ~> btrue`, it fires on `g : Unit -> (Bool and Unit)`
-- under `\g`, equating `fn1` and `fn2`, while beta+iota on `\_. (bfalse, ())`
-- reduces `fn1` to `bfalse` and yields a closed term of `Void`.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def path_symm : (T:*) -> (a:T) -> (b:T) -> path T a b -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);

def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def T : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Unit) (\_. Void) b;

def lin_fst : (g : Unit -> ((b : Bool) and T b)) -> path Bool (fst (g ())) btrue =
  \g. sig_rect Bool T (\p. path Bool (fst p) btrue)
        (\b t. either_rect Unit Unit
                 (\b'. T b' -> path Bool b' btrue)
                 (\_ _. id_path Bool btrue)
                 (\_ v. absurd (path Bool bfalse btrue) v)
                 b t)
        (g ());

rewrite lin_fst;

def fn1 : (Unit -> (Bool and Unit)) -> Bool = \g. fst (g ());
def fn2 : (Unit -> (Bool and Unit)) -> Bool = \g. btrue;

def eq_fn : path ((Unit -> (Bool and Unit)) -> Bool) fn1 fn2 =
  id_path ((Unit -> (Bool and Unit)) -> Bool) fn1;

def btrue_eq_bfalse : path Bool btrue bfalse =
  path_symm ((Unit -> (Bool and Unit)) -> Bool) fn1 fn2 eq_fn
    (\f. path Bool btrue (f (\_. (bfalse, ()))))
    (id_path Bool btrue);

def boom : Void = btrue_eq_bfalse T ();
