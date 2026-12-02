-- Must FAIL: soundness gate — a vacuous theorem with an unused `v : Void`
-- binder must NEVER become an unconditional rewrite rule.

def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
def Bool : * = Unit or Unit;
def btrue : Bool = inl ();
def bfalse : Bool = inr ();
def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;
def vacuous : (v:Void) -> (b:Bool) -> path Bool (bnot (bnot b)) (bnot b) =
  \v b. absurd (path Bool (bnot (bnot b)) (bnot b)) v;
rewrite vacuous;
