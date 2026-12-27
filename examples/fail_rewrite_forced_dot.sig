-- Must FAIL: soundness gate — forced dot-patterns (`Pat::Wild`) justified by
-- theorem-telescope types (`base_ctx`) that runtime matching never checks.
--
-- In `exploit_thm`, the duplicated `x` inside `quot_lift`'s function body
-- `(\_ _. x)` is solved during speculative inference solely from the telescope
-- type of `h : (a b : Unit) -> Unit -> path (Bool -> Bool) (\_. x) (\_. x)`,
-- turning it into `Pat::Wild`. The sole eliminator scrutinee `q` is a bare
-- variable whose ι-critical pair joins (because `Pat::to_core` restores `orig`).
-- At runtime, `match_pat_node` checks neither `h`'s type nor `Pat::Wild`, so
-- `(\_ _. bfalse)` with `bad_h` matches while binding `x := btrue`, yielding a
-- closed term of `Void`.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def path_symm : (T:*) -> (a:T) -> (b:T) -> path T a b -> path T b a =
  \T a b p. p (\i. path T i a) (id_path T a);

def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def QUnit : * = Quot Unit (\_ _. Unit);

def exploit_thm :
  (x : Bool) ->
  (h : (a : Unit) -> (b : Unit) -> Unit -> path (Bool -> Bool) (\_. x) (\_. x)) ->
  (q : QUnit) ->
  path Bool
    (quot_lift Unit (\_ _. Unit) (Bool -> Bool) (\_ _. x) h q x)
    x =
  \x h q.
    quot_ind Unit (\_ _. Unit)
      (\q'. path Bool (quot_lift Unit (\_ _. Unit) (Bool -> Bool) (\_ _. x) h q' x) x)
      (\a. id_path Bool x)
      (\a b r. id_path (path Bool x x) (id_path Bool x))
      q;

rewrite exploit_thm;

def bad_h : (a : Unit) -> (b : Unit) -> Unit -> path (Bool -> Bool) (\_. bfalse) (\_. bfalse) =
  \a b _. id_path (Bool -> Bool) (\_. bfalse);

def fn1 : QUnit -> Bool =
  \q. quot_lift Unit (\_ _. Unit) (Bool -> Bool) (\_ _. bfalse) bad_h q btrue;

def fn2 : QUnit -> Bool =
  \q. btrue;

def eq_fn : path (QUnit -> Bool) fn1 fn2 =
  id_path (QUnit -> Bool) fn1;

def btrue_eq_bfalse : path Bool btrue bfalse =
  path_symm (QUnit -> Bool) fn1 fn2 eq_fn
    (\f. path Bool btrue (f (quot_mk () : QUnit)))
    (id_path Bool btrue);

def boom : Void =
  btrue_eq_bfalse
    (\b. either_rect Unit Unit (\_. *) (\_. Unit) (\_. Void) b)
    ();
