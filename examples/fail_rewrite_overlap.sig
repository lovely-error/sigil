-- Must FAIL: non-joinable rule-vs-rule critical pair.
-- `bid_bnot_bnot` (`bid (bnot (bnot b)) ~> b`) and `bnot_bnot` (`bnot (bnot b) ~> b`)
-- overlap on `bid (bnot (bnot b))` into `b` vs `bid b`, which do not join.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;
def bid : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. bfalse) b;
def bid_bnot_bnot : (b:Bool) -> path Bool (bid (bnot (bnot b))) b =
  \b. either_rect Unit Unit (\x. path Bool (bid (bnot (bnot x))) x)
        (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
  \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
        (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
rewrite bid_bnot_bnot;
rewrite bnot_bnot;
