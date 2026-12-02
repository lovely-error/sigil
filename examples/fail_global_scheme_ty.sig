-- Must FAIL, each attack independently.
-- Bare global references in type positions (`check_ty`) must instantiate the
-- global's retained universe constraints (`scheme.constraints`) before `whnf`
-- unfolds the alias. Otherwise a universe-polymorphic type alias whose body
-- depends on `?a < ?b` or `1 <= ?u` can be instantiated at invalid levels.

def ReqLt : Type =
  let A : Type = Type in
  let U : Type = Type in
  let witness : U = A in
  A -> U;

def ReqGt0 : Type =
  let U : Type = Type in
  let witness : U = Type0 in
  U -> Type0;

-- Bare global in Pi domain (`0 <= ?a` and `?b <= 0` contradicts `?a < ?b`):
def bad_pi_dom : ReqLt -> (Type0 -> Type0) = \x. x;

-- Bare global as top-level annotation (`?u <= 0` contradicts `1 <= ?u`):
def bad_top_ann : ReqGt0 = (\x. x : Type0 -> Type0);

-- Bare global in Sigma domain:
def bad_sigma_dom : ((x : ReqLt) and Unit) -> (Type0 -> Type0) = \p. fst p;

-- Bare global in Either side:
def bad_either : (ReqLt or Unit) -> ((Type0 -> Type0) or Unit) =
  \e. either_rect ReqLt Unit (\_. (Type0 -> Type0) or Unit) (\f. inl f) (\u. inr u) e;

-- Bare global in let type annotation:
def bad_let_ann : Unit =
  let x : ReqGt0 = (\y. y : Type0 -> Type0) in ();

-- Bare global in explicit ascription type:
def bad_ann : Unit =
  let x = ((\y. y : Type0 -> Type0) : ReqGt0) in ();
