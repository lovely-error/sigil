-- Must FAIL: commutativity is unorientable (neither direction decreases under LPO).
-- The theorem `bor_comm` itself stays valid, while `rewrite bor_comm;` is rejected.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bor : Bool -> Bool -> Bool =
  \a b. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. b) a;
def bor_comm : (a:Bool) -> (b:Bool) -> path Bool (bor a b) (bor b a) =
  \a b. either_rect Unit Unit (\x. path Bool (bor x b) (bor b x))
    (\_. either_rect Unit Unit (\y. path Bool btrue (bor y btrue))
           (\_. id_path Bool btrue) (\_. id_path Bool btrue) b)
    (\_. either_rect Unit Unit (\y. path Bool y (bor y bfalse))
           (\_. id_path Bool btrue) (\_. id_path Bool bfalse) b)
    a;
rewrite bor_comm;
