use super::*;
use crate::core::{eval, ConvCtx, Prim};

fn conv_type_closed(a: &Value, b: &Value, globals: &GlobalVals) -> Result<bool, EvalError> {
    let mut fuel = FUEL_LIMIT;
    let mut ucs = Vec::new();
    ConvCtx::closed(globals, &mut fuel, &mut ucs, true).conv_type(0, a, b, &mut Vec::new(), 0)
}

fn ok(src: &str) -> Checker {
    let c = check_program(src).expect("parse failed");
    assert!(!c.has_errors(), "expected OK, got:\n{}", c.report());
    c
}

fn fails(src: &str) -> Checker {
    let c = check_program(src).expect("parse failed");
    assert!(c.has_errors(), "expected failure, got OK:\n{}", c.report());
    c
}

#[test]
fn identity_checks() {
    ok("def id : (T : *) -> T -> T = \\T x. x;");
}

#[test]
fn const_checks() {
    ok("def const : (A : *) -> (B : *) -> A -> B -> A = \\A B x y. x;");
}

#[test]
fn sorts_stratified() {
    // Axioms: `* : Type0`, `Type0 : Type1` ...
    ok("def a : Type0 = *;");
    ok("def b : Type0 = * -> *;");
    ok("def c : Type1 = Type0;");
    // ... but no level contains itself (Girard-analog, checked directly)
    // ...
    fails("def bad : Type0 = Type0;");
    // ... and `*` lives in `Type0`, not in `*` (no `* : *`).
    fails("def bad : * = *;");
    // Typical ambiguity: bare `Type` elaborates and generalizes.
    ok("def t : Type = Type;");
    ok("def up : Type1 = Type0 -> Type0;");
}

#[test]
fn impredicative_pi() {
    // Large domain, `*`-codomain: accepted (impredicative into `*` at any
    // domain level). Here `P` ranges over type constructors, yet the
    // result stays small.
    ok("def polyid : (P : * -> *) -> (u : *) -> P u -> P u = \\P u x. x;");
    // But `T -> *` (small domain, `*`-as-codomain-term) lives in `Type0`,
    // not `*` (predicative above `*` — the codomain *term* `*` is itself
    // large).
    fails("def f : * = (T : *) -> T -> *;");
    ok("def f : Type0 = (T : *) -> T -> *;");
    // Quantifying over a sort is well-formed (every level has a successor)
    // and lands one level up.
    ok("def f : Type1 = (A : Type0) -> A -> A;");
    fails("def f : Type0 = (A : Type0) -> A -> A;");
}

#[test]
fn hurkens_v_stays_large() {
    // Hurkens' V needs `A -> *` at small level to close in `*`; here that
    // arrow lives in `Type0`, so V lands in `Type0` — the paradox's
    // self-membership switch (`V : *`) is rejected. (If this `fails` ever
    // flips to `ok`, the design is inconsistent — see the header gate.)
    fails("def v : * = (A:*) -> ((A -> *) -> (A -> *)) -> A -> *;");
    ok("def v : Type0 = (A:*) -> ((A -> *) -> (A -> *)) -> A -> *;");
}

#[test]
fn universe_polymorphic_reuse() {
    // One `id` serves two pinned levels: each reference mints a fresh
    // instance, so the `? = 0` and `? = 5` requirements never meet.
    // (With shared/floating levels this cycles and fails.)
    ok("def id : (A:Type) -> A -> A = \\A x. x;");
    ok("def id : (A:Type) -> A -> A = \\A x. x; \
        def f : (X:Type0) -> X -> X = id; \
        def g : (X:Type5) -> X -> X = id;");
}

#[test]
fn user_case_analysis_reused_at_two_levels() {
    // A user-written eliminator over ambiguous levels, used on `*`-data
    // with a `*`-motive AND on `Type0`-data with a `Type1`-motive.
    ok("def mycase : (A:Type) -> (B:Type) -> (P:((A or B) -> Type)) -> (f:(a:A) -> P (inl a)) -> (g:(b:B) -> P (inr b)) -> (e:A or B) -> P e = \\A B P f g e. either_rect A B (\\x. P x) (\\a. f a) (\\b. g b) e; \
        def u1 : Unit = mycase Unit Unit (\\_. Unit) (\\_. ()) (\\_. ()) (inl () : Unit or Unit); \
        def u2 : Type1 = mycase Type0 Type0 (\\_. Type1) (\\_. Type0) (\\_. Type0) (inl Unit : Type0 or Type0);");
}

#[test]
fn leibniz_path_suite() {
    // Definitional Leibniz equality, living in `*`, eliminating
    // definitionally (motive domains are `(T -> *)`-typed = `#`-domains
    // with `*`-codomains, so `(#,*)` keeps every step small).
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);");
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def path_subst : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b = \\T a b p M v. p M v;");
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h;",
    );
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
        def path_symm : (T:*) -> (a:T) -> (b:T) -> (p:path T a b) -> path T b a = \\T a b p. p (\\i. path T i a) (id_path T a);");
}

#[test]
fn path_sig_checks_end_to_end() {
    let src = include_str!("../../examples/path.sig");
    let checker = check_program(src).expect("path.sig must parse");
    assert!(
        !checker.has_errors(),
        "path.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn bad_application_rejected() {
    // `f` takes one arg; the second application hits non-function `Type0`.
    fails("def f : * -> Type0 = \\x. x; def b : Type0 = f * *;");
}

#[test]
fn argument_is_checked_despite_reduction() {
    // `k` ignores its 2nd arg; a bad 2nd arg (`Type0` never fits in `Unit`)
    // must still fail even though the application would reduce past it.
    fails("def k : (T : *) -> T -> Type0 = \\T x. *; def b : Type0 = k Unit Type0;");
}

#[test]
fn annotated_let_checks() {
    // `* : Type0`, so a let-bound `*` needs a `Type0` annotation (or inference).
    ok("def a : Type0 = let X : Type0 = * in X;");
    ok("def a : Type0 = let X = * in X;");
}

#[test]
fn eta_holds() {
    // `\\x. f x` checks against the same Pi as `f`.
    ok("def e : ((T : *) -> T -> T) -> (T : *) -> T -> T = \\f. \\T x. f T x;");
}

#[test]
fn forward_ref_rejected() {
    fails("def a : Type0 = b; def b : Type0 = *;");
}

#[test]
fn self_ref_rejected() {
    fails("def a : Type0 = a;");
}

#[test]
fn unbound_rejected() {
    fails("def a : Type0 = nope;");
}

#[test]
fn duplicate_rejected() {
    fails("def a : Type0 = *; def a : Type0 = *;");
}

#[test]
fn dependent_codomain_substitutes() {
    // `\\T x. x` against `(T : *) -> (x : T) -> T`: 2nd binder type is `T`.
    ok("def id : (T : *) -> (x : T) -> T = \\T x. x;");
    fails("def id : (T : *) -> (x : T) -> Unit = \\T x. x;");
}

#[test]
fn void_is_empty_but_wellformed() {
    // `Void : *`, and `absurd` eliminates into any small type.
    ok("def v : * = Void;");
    ok("def exfalso : (A:*) -> Void -> A = \\A v. absurd A v;");
    ok("def absurdVoid : (v:Void) -> Void = \\v. absurd Void v;");
}

#[test]
fn void_has_no_intro() {
    // No lambda fits `Void`, sorts aren't its inhabitants ...
    fails("def bad : Void = \\x. x;");
    fails("def bad : Void = *;");
    // ... and `absurd`'s arguments are still checked (soundness-critical:
    // `*` fits nowhere near `Void`, even in scrutinee position).
    fails("def b : * = absurd * *;");
    fails("def b : (A:*) -> A = \\A. absurd A *;");
}

#[test]
fn shadowing_ok() {
    ok("def a : Type0 = let x : Type0 = * in let x : Type0 = x in x;");
    ok("def a : Type0 = let x = * in let x = x in x;");
}

#[test]
fn sigma_formation_predicative() {
    // Small parts: small Sigma. (`Void` is the only closed small type.)
    ok("def s : * = (x : Void) and Void;");
    ok("def s : * = Void and Void;");
    // `(a, b)` is values only — never a type spelling.
    fails("def s : * = (Void, Void);");
    // Any `Type0` part forces `Type0` — impredicative-Sigma would claim `*`.
    fails("def bad : * = Void and *;");
    ok("def good : Type0 = Void and *;");
    fails("def bad : * = (u:*) -> ((A : * -> *) and A u);");
    ok("def good : Type0 = (u:*) -> ((A : * -> *) and A u);");
}

#[test]
fn pair_intro_projections() {
    ok("def p : (v:Void) -> ((x:Void) and Void) = \\v. (absurd Void v, absurd Void v);");
    ok("def f : (p:(x:Void) and Void) -> Void = \\p. fst p;");
    ok("def s : (A:*) -> (B:A -> *) -> (p:(x:A) and B x) -> B (fst p) = \\A B p. snd p;");
    // Iota computes: `fst`/`snd` of a literal reduce in conversion.
    ok("def t : (v:Void) -> Void = \\v. fst ((absurd Void v), (absurd Void v));");
    // `fst f x` is `(fst f) x`, not `fst (f x)` (needs no annotation
    // since every part is neutral — lambdas as parts would, see below).
    ok("def t : (f:Void -> Void) -> (v:Void) -> Void = \\f v. fst (f, (absurd Void v)) (absurd Void v);");
    // The ignored component is still checked: projections cannot hide
    // ill-typed pair halves.
    fails("def bad : Unit = fst ((), (() : Void));");
    fails("def bad : Unit = snd (((() : Void)), ());");
    // Nested pairs are still accepted: their components are inferable.
    ok("def t : Unit = fst ((), ((), ()));");
    ok("def t : Unit = snd ((((), ()), ()));");
}

#[test]
fn diverging_term_is_checked_error_not_crash() {
    // Totality: fuel/depth-bounded evaluation turns divergence into a
    // clean per-def error — even in annotation position (this used to
    // overflow the host stack).
    fails("def bad : (\\x. x x) (\\x. x x) = *;");
}

#[test]
fn w_types_match_surface_spellings() {
    // The hand-built W types must convert with the elaborated surface
    // spellings (catches de Bruijn index slips loudly — this caught three
    // across the other eliminators). The spellings use ambiguous `Type`
    // (fresh variables), matching the primitives' level-generality:
    // conversion is equality, so `*`-pinned spellings would (correctly)
    // fail against the general hand types — `*`-usability is covered by
    // the `ok(...)` tests below instead.
    fn cross(src: &str, prim: &Core) {
        let sexpr = crate::parser::parse_expr(src).expect("parse W type");
        let mut checker = Checker::new();
        let gmap = std::collections::HashMap::new();
        let mut locals = Vec::new();
        let core = checker
            .scope_in(&mut locals, &gmap, &sexpr)
            .expect("scope W type");
        let ctx = Ctx::default();
        checker.infer_sort(&core, &ctx).expect("W type well-formed");
        let empty = Env::new();
        let surface_val = eval(&core, &empty, &checker.gvals).expect("eval W type");
        let prim_val = checker.infer(prim, &ctx).expect("infer W primitive");
        let eq = conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv W type");
        if !eq {
            let ps = crate::core::pretty_value(&surface_val, 0, &checker.gvals, &[]);
            let qs = crate::core::pretty_value(&prim_val, 0, &checker.gvals, &[]);
            panic!("hand-built W type differs from surface spelling: {src}\n surface: {ps}\n prim:    {qs}");
        }
    }
    cross("(A:Type) -> (B:(A -> Type)) -> Type", &Core::Prim(Prim::W));
    cross(
        "(A:Type) -> (B:(A -> Type)) -> (a:A) -> (f:(B a) -> W A B) -> W A B",
        &Core::Prim(Prim::Sup),
    );
    cross(
        "(A:Type) -> (B:(A -> Type)) -> (P:((W A B) -> Type)) -> (s:(a:A) -> (f:(B a) -> W A B) -> ((b:B a) -> P (f b)) -> P (sup A B a f)) -> (w:W A B) -> P w",
        &Core::Prim(Prim::WRect),
    );
}

#[test]
fn w_formation_intro_elim() {
    // Formation over small families.
    ok("def t : * = W Void (\\_. Void);");
    // Introduction: label plus child-function.
    ok("def t : (v:Void) -> W Void (\\_. Void) = \\v. sup Void (\\_. Void) v (\\x. absurd (W Void (\\_. Void)) x);");
    // Full eliminator checks with all explicit args.
    ok("def r : (A:*) -> (B:(A -> *)) -> (P:((w:W A B) -> *)) -> (s:(a:A) -> (f:(B a) -> W A B) -> ((b:B a) -> P (f b)) -> P (sup A B a f)) -> (w:W A B) -> P w = \\A B P s w. w_rect A B P s w;");
}

#[test]
fn w_rect_iota_concrete() {
    // Closed computation through the IH machinery: quoting, IH-lambda
    // building, and nested application all run (result would stay stuck
    // if any stage failed to fire).
    ok("def t : (v:Void) -> Void = \\v. w_rect Void (\\_. Void) (\\_. Void) (\\a f ih. absurd Void a) (sup Void (\\_. Void) v (\\x. absurd (W Void (\\_. Void)) x));");
}

#[test]
fn w_rect_iota_pinned_neutral() {
    // With neutral `P`/`s`, only iota closes this gap: the goal mentions
    // the reduced `s v f0 ih0` while the body infers the stuck chain.
    // Fails without `w_rect_env_redex`. (`f0` is a binder — an inline
    // `((\x. ...) b)` redex would hit the unrelated pre-existing limit
    // that head-lambda applications never infer; binders stay neutral.)
    ok("def t : (v:Void) -> (P:((w:W Void (\\_. Void)) -> *)) -> (s:(a:Void) -> (f:(Void -> W Void (\\_. Void))) -> ((b:Void) -> P (f b)) -> P (sup Void (\\_. Void) a f)) -> (f0:(Void -> W Void (\\_. Void))) -> (H:P (sup Void (\\_. Void) v f0) -> *) -> H (s v f0 (\\b. w_rect Void (\\_. Void) P s (f0 b))) -> H (w_rect Void (\\_. Void) P s (sup Void (\\_. Void) v f0)) = \\v P s f0 H h. h;");
}

#[test]
fn w_rejects_nonsense() {
    // Scrutinee must be a W-tree (`v : Void` is not one).
    fails("def bad : (v:Void) -> Void = \\v. w_rect Void (\\_. Void) (\\_. Void) (\\a f ih. absurd Void a) v;");
    // ...and motives are `*`-valued.
    fails("def bad : (v:Void) -> Void = \\v. w_rect Void (\\_. Void) (\\_. *) (\\a f ih. absurd Void a) (sup Void (\\_. Void) v (\\x. absurd (W Void (\\_. Void)) x));");
    // `W` needs small families (`*` itself never fits).
    fails("def bad : * = W * (\\_. *);");
    // The W-spine level shortcut must not skip checking its function
    // part: this reduces to `W Unit` while hiding `(() : Void)`.
    fails("def bad : Type0 = ((\\x. W Unit) (() : Void)) (\\_. Unit);");
}

#[test]
fn wnat_recursion_derives_bare_transport_stalls() {
    // Non-dependent `nat_rec` goes through (split family + convoy step),
    // and full `nat_ind` with explicit transports checks in `nat.sig`;
    // but a BARE `z` cannot cross the `inl`-branch (the child functions
    // differ — transport, now derived, is genuinely required). So this
    // shape must keep failing.
    ok("def Bf : (Unit or Unit) -> * = \\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b; \
        def nat_rec : (P:*) -> P -> (P -> P) -> W (Unit or Unit) Bf -> P = \\P z st w. w_rect (Unit or Unit) Bf (\\_. P) \
              (\\a f ih. either_rect Unit Unit (\\a2. ((b:Bf a2) -> P) -> P) \
                          (\\u ih2. z) \
                          (\\u ih2. st (ih2 ())) \
                          a ih) w;");
    fails("def Bf : (Unit or Unit) -> * = \\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b; \
        def WNat : * = W (Unit or Unit) Bf; \
        def wzero : WNat = sup (Unit or Unit) Bf (inl () : Unit or Unit) (\\x. absurd WNat x); \
        def inlCase : (P:(WNat -> *)) -> (z:P wzero) -> (f:(Void -> WNat)) -> P (sup (Unit or Unit) Bf (inl () : Unit or Unit) f) = \\P z f. z;");
}

#[test]
fn nat_ind_stuck_at_sound() {
    // With uniform PMCT eta, reflexive `quot_sound` transports (whose
    // endpoints are definitionally equal, as in `funext` on equal child
    // functions) reduce definitionally, so `nat_ind` computes on closed
    // numerals (`wtwo`) even into `Bool`!
    let base = include_str!("../../examples/nat.sig");
    let comp_src = format!(
        "{base}\ndef indBool : WNat -> Bool = nat_ind (\\_. Bool) (inl () : Bool) (\\_ _. (inr () : Bool));\ndef bnot : Bool -> Bool = \\b. either_rect Unit Unit (\\_. Bool) (\\_. inr ()) (\\_. inl ()) b;\ndef indBoolComp : path Bool (indBool wtwo) (inr () : Bool) = id_path Bool (inr () : Bool);\ndef indBoolBnotComp : path Bool (bnot (indBool wtwo)) (inl () : Bool) = id_path Bool (inl () : Bool);"
    );
    let checker = check_program(&comp_src).expect("must parse");
    assert!(
        !checker.has_errors(),
        "uniform PMCT eta must let `nat_ind` compute on closed `wtwo`:\n{}",
        checker.report()
    );
    // Non-reflexive `quot_sound` (distinct endpoints `inl ()` vs `inr ()`)
    // does NOT satisfy PMCT eta and stays genuinely stuck on `Bool`.
    let stuck_src = format!(
        "{base}\ndef stuck : path Bool (quot_sound Bool (\\_ _. Unit) (inl () : Bool) (inr () : Bool) () (\\_. Bool) (inl () : Bool)) (inl () : Bool) = id_path Bool (inl () : Bool);"
    );
    let checker = check_program(&stuck_src).expect("must parse");
    assert!(
        checker.has_errors(),
        "non-reflexive `quot_sound` into Bool must stay stuck"
    );
    // Control: non-reflexive `quot_sound` into `Unit` still converts via
    // Unit-eta (no reduction needed).
    let ok_src = format!(
        "{base}\ndef unitOk : path Unit (quot_sound Bool (\\_ _. Unit) (inl () : Bool) (inr () : Bool) () (\\_. Unit) ()) () = id_path Unit ();"
    );
    let checker = check_program(&ok_src).expect("must parse");
    assert!(
        !checker.has_errors(),
        "non-reflexive `quot_sound` into Unit must convert by Unit-eta:\n{}",
        checker.report()
    );
}

#[test]
fn assigned_hole_rechecks_against_expected_type() {
    let mut c = Checker::new();
    let ctx = Ctx::default();
    let sol = |body| MetaSolution {
        params: vec![],
        body,
    };
    c.ensure_meta(0, Span::empty(0), Some(Value::Prim(Prim::Unit)), 0, &ctx)
        .unwrap();
    c.assign_meta(0, sol(Value::Prim(Prim::Pt)));
    c.check_hole(0, Span::empty(0), &Value::Prim(Prim::Unit), &ctx)
        .unwrap();
    c.ensure_meta(1, Span::empty(0), Some(Value::Prim(Prim::Unit)), 0, &ctx)
        .unwrap();
    c.assign_meta(1, sol(Value::Prim(Prim::Pt)));
    assert!(c
        .check_hole(1, Span::empty(0), &Value::Prim(Prim::Void), &ctx)
        .is_err());
    c.ensure_meta(2, Span::empty(0), None, 0, &ctx).unwrap();
    c.assign_meta(2, sol(Value::Prim(Prim::Pt)));
    c.ensure_meta(2, Span::empty(0), Some(Value::Prim(Prim::Unit)), 0, &ctx)
        .unwrap();
    c.ensure_meta(3, Span::empty(0), None, 0, &ctx).unwrap();
    c.assign_meta(3, sol(Value::Prim(Prim::Pt)));
    assert!(c
        .ensure_meta(3, Span::empty(0), Some(Value::Prim(Prim::Void)), 0, &ctx)
        .is_err());
}

#[test]
fn rigid_pi_domain_mismatch_not_masked_by_meta() {
    // A meta in the codomain must not hide an incompatible domain.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(
        0,
        Span::empty(0),
        Some(Value::Sort(Sort::Type(Level::Const(0)))),
        0,
        &ctx,
    )
    .unwrap();
    let pi1 = Value::Pi {
        name: "_".to_string(),
        dom: std::sync::Arc::new(Value::Prim(Prim::Unit)),
        cod: Closure::new(Env::new(), Core::Sort(Sort::Star)),
    };
    let pi2 = Value::Pi {
        name: "_".to_string(),
        dom: std::sync::Arc::new(Value::Prim(Prim::Void)),
        cod: Closure::new(
            Env::new(),
            Core::Hole {
                id: 0,
                span: Span::empty(0),
                spine: None,
            },
        ),
    };
    let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
    assert_eq!(
        c.unify_inner(&pi1, &pi2, Some(&sort_ty), &ctx, 0).unwrap(),
        UOut::Mismatch
    );
}

#[test]
fn hole_occurs_rejected() {
    // `?0[] := ?0[] ()` would build an infinite term: occurs violation
    // is a mismatch, never an assignment (and never a hang).
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), None, 0, &ctx).unwrap();
    let m = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![],
    };
    let rhs = Value::App(
        std::sync::Arc::new(m.clone()),
        std::sync::Arc::new(Value::Prim(Prim::Pt)),
    );
    assert_eq!(
        c.unify_inner(&m, &rhs, None, &ctx, 0).unwrap(),
        UOut::Mismatch
    );
}

#[test]
fn hole_level_bound_rejected() {
    // Solutions may only mention levels older than the hole's oldest
    // occurrence (`?0` from the empty context cannot see level 5).
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(1, Span::empty(0), None, 0, &ctx).unwrap();
    let m = Value::Meta {
        id: 1,
        span: Span::empty(0),
        spine: vec![],
    };
    assert_eq!(
        c.unify_inner(&m, &Value::Var(5), None, &ctx, 0).unwrap(),
        UOut::Mismatch
    );
}

#[test]
fn hole_postpone_makes_progress() {
    // Flex-flex postpones; solving one side elsewhere unblocks the
    // queued pair on drain (no progress → drain simply stops).
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), None, 0, &ctx).unwrap();
    c.ensure_meta(1, Span::empty(0), None, 0, &ctx).unwrap();
    let m0 = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![],
    };
    let m1 = Value::Meta {
        id: 1,
        span: Span::empty(0),
        spine: vec![],
    };
    assert_eq!(
        c.unify_inner(&m0, &m1, Some(&Value::Prim(Prim::Unit)), &ctx, 0)
            .unwrap(),
        UOut::Defer
    );
    assert_eq!(c.postponed.len(), 1);
    assert_eq!(
        c.unify_inner(
            &m1,
            &Value::Prim(Prim::Pt),
            Some(&Value::Prim(Prim::Unit)),
            &ctx,
            0
        )
        .unwrap(),
        UOut::Eq
    );
    c.drain_postponed().unwrap();
    assert!(c.postponed.is_empty());
}

#[test]
fn hole_same_id_equal() {
    // One unknown is itself, whatever the occurrence spines (a single
    // assignment, valid in every occurrence context, decides all uses).
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), None, 0, &ctx).unwrap();
    let l = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![Value::Var(0)],
    };
    let r = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![Value::Var(1)],
    };
    assert_eq!(c.unify_inner(&l, &r, None, &ctx, 1).unwrap(), UOut::Eq);
    assert!(c.postponed.is_empty());
}

#[test]
fn hole_nonpattern_postpones_then_errors() {
    // A non-variable spine cannot invert (Miller pattern required), so
    // the equation waits — and the end-of-def sweep reports the hole
    // instead of accepting silently.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), None, 0, &ctx).unwrap();
    let m = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![Value::Prim(Prim::Pt)],
    };
    assert_eq!(
        c.unify_inner(&m, &Value::Prim(Prim::Unit), None, &ctx, 0)
            .unwrap(),
        UOut::Defer
    );
    c.drain_postponed().unwrap();
    let err = c.unsolved_holes().expect_err("must report the hole");
    assert!(format!("{err}").contains("unsolved hole"), "got: {err}");
}

#[test]
fn hole_zonk_follows_chains() {
    // Assignments compose transitively through the store.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), None, 0, &ctx).unwrap();
    c.ensure_meta(1, Span::empty(0), None, 0, &ctx).unwrap();
    let m0 = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![],
    };
    let m1 = Value::Meta {
        id: 1,
        span: Span::empty(0),
        spine: vec![],
    };
    c.assign_meta(
        0,
        MetaSolution {
            params: vec![],
            body: m1.clone(),
        },
    );
    assert_eq!(
        format!("{:?}", c.zonk_value(&m0).unwrap()),
        format!("{m1:?}")
    );
    c.assign_meta(
        1,
        MetaSolution {
            params: vec![],
            body: Value::Prim(Prim::Pt),
        },
    );
    assert_eq!(c.zonk_value(&m0).unwrap(), Value::Prim(Prim::Pt));
}

#[test]
fn hole_unit_and_eta_synth() {
    // Determined shape fills directly: `()` for `Unit`; bare function-typed
    // holes stay unsolved without silently introducing binders.
    ok("def u : Unit = _;");
    ok("def e : (x:Unit) -> Unit = \\x. _;");
    ok("def t : _ = ();");
    let k = fails("def k : Unit -> Unit = _;");
    assert!(k.report().contains("unsolved hole"), "got:\n{}", k.report());
}

#[test]
fn hole_miller_through_app() {
    // The type hole in `id_path _ zero` is solved by the later argument
    // (`zero : ?T` forces `?T := Nat`) — synthesis through application.
    let base = include_str!("../../examples/nat.sig");
    let src = format!("{base}\ndef e2 : path Nat zero zero = id_path _ zero;");
    let checker = check_program(&src).expect("must parse");
    assert!(
        !checker.has_errors(),
        "type hole must solve:\n{}",
        checker.report()
    );
}

#[test]
fn hole_ambiguous_errors() {
    // Nothing determines these: each fails with a located typed-hole
    // error (never a guess, never silence).
    let c = fails("def p : (A:*) -> A -> A = \\A x. _;");
    assert!(c.report().contains("unsolved hole"), "got:\n{}", c.report());
    let c2 = fails("def t : Unit = _ ();");
    assert!(
        c2.report().contains("cannot infer"),
        "got:\n{}",
        c2.report()
    );
}

#[test]
fn telescope_sugar_matches_plain() {
    // `def f (x:A) : B = b` elaborates exactly like the Pi/Lam form
    // (same Core after scoping): both accept, and both apply alike.
    let sugared = check_program("def const (A : *) (x : A) : A = x; def t : Unit = const Unit ();")
        .expect("must parse");
    assert!(
        !sugared.has_errors(),
        "sugar must check:\n{}",
        sugared.report()
    );
    let plain = check_program(
        "def const : (A : *) -> (x : A) -> A = \\A x. x; def t : Unit = const Unit ();",
    )
    .expect("must parse");
    assert!(!plain.has_errors(), "plain must check:\n{}", plain.report());
}

#[test]
fn codomain_inference_aliases() {
    // App-headed family bodies elaborate (their types inferred) and
    // unfold transparently at use sites — including in type position,
    // where the plain form cannot even be written.
    let src = "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);\
        def is_center (T : *) (v : T) (i : T) = path T i v;\
        def t : (T:*) -> (v:T) -> (i:T) -> * = \\T v i. is_center T v i;";
    let checker = check_program(src).expect("must parse");
    assert!(
        !checker.has_errors(),
        "aliases must check:\n{}",
        checker.report()
    );
    // A term body is not a type (the inference gate, not just scoping).
    let bad = check_program("def bad (A : *) = ();").expect("must parse");
    assert!(bad.has_errors(), "term body must fail");
    assert!(
        bad.report().contains("not a type"),
        "got:\n{}",
        bad.report()
    );
}

#[test]
fn formation_fallback_alias() {
    // Applied aliases denoting types check in formation position
    // (neutral infer gives a type, not a sort — formation validates
    // instead of converting), while large ones still respect
    // cumulativity and aliases-as-terms still fail.
    let src = "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);\
        def is_center (T : *) (v : T) (i : T) = path T i v;\
        def t : * = is_center Unit () ();";
    let checker = check_program(src).expect("must parse");
    assert!(
        !checker.has_errors(),
        "alias in formation must check:\n{}",
        checker.report()
    );
    let bad = check_program(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);\
        def is_center (T : *) (v : T) (i : T) = path T i v;\
        def bad : Unit = is_center Unit () ();",
    );
    let checker = bad.expect("must parse");
    assert!(checker.has_errors(), "alias as term must fail");
}

#[test]
fn alias_saturated_term_rejected_partial_usable() {
    // A saturated family application denotes a type and is rejected as a
    // term (inference produces the codomain type, so conversion refuses
    // it); partial applications stay usable (genuine closures);
    // formation positions are unaffected.
    // (Partial applications get the recorded codomain — coarse `*`, not
    // the body — so ascribing a more precise Pi to one fails, exactly as
    // for any family: `Type` is not `nat -> Prop`.)
    let base = "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);\
        def is_center (T : *) (v : T) (i : T) = path T i v;";
    let bad = check_program(&format!(
        "{base} def bad : path Unit () () = is_center Unit () ();"
    ))
    .expect("must parse");
    assert!(bad.has_errors(), "saturated alias as term must fail");
    let precise = check_program(&format!(
        "{base} def pap : ((i:Unit) -> path Unit i i) = is_center Unit ();"
    ))
    .expect("must parse");
    assert!(
        precise.has_errors(),
        "over-precise ascription of a partial alias must fail"
    );
    let ok = check_program(&format!(
        "{base}\
        def pap : ((i:Unit) -> *) = is_center Unit ();\
        def t : * = is_center Unit () ();"
    ))
    .expect("must parse");
    assert!(
        !ok.has_errors(),
        "partial alias and formation use must check:\n{}",
        ok.report()
    );
}

#[test]
fn scheme_constraints_generalized() {
    // Universe constraints mentioning only internal level variables must
    // still be freshened per use: `use2` passes with and without `use1`
    // (order-independent — previously the second failed spuriously).
    let mk = |tail: &str| {
        check_program(&format!(
            "def foo (A : Type) (B : Type) : Type = (A and B);{tail}"
        ))
        .expect("must parse")
    };
    let both = mk("def use1 : Type0 = foo Unit Unit; def use2 : Type1 = foo Type0 Type0;");
    assert!(
        !both.has_errors(),
        "combined uses must check:\n{}",
        both.report()
    );
    let late = mk("def use2 : Type1 = foo Type0 Type0;");
    assert!(
        !late.has_errors(),
        "lone use must check:\n{}",
        late.report()
    );
}

#[test]
fn sorts_not_terms() {
    // Stratification holds: sorts cannot inhabit each other as terms, so
    // the Leibniz-over-sorts route to `* == Type0` cannot even be stated
    // (the second argument fails: `Type0 : Type1`, not `Type0`).
    let src = "def path1 : (a:Type0) -> (b:Type0) -> * = \\a b. (P:(Type0 -> *)) -> P a -> P b;\
        def r1 : (a:Type0) -> path1 a a = \\a P h. h;\
        def p : path1 * Type0 = r1 *;";
    let checker = check_program(src).expect("must parse");
    assert!(checker.has_errors(), "sort equation must fail");
    assert!(
        checker.report().contains("large type"),
        "got:\n{}",
        checker.report()
    );
}

#[test]
fn fail_alias_rejects() {
    // Soundness gate: saturated families denote types and must never
    // check as terms — `bigalias Void` proving `Void` would make the
    // logic inconsistent. (Inference produces types, so conversion
    // rejects them: `Type(?n) :! Void`.)
    let src = include_str!("../../examples/fail_alias.sig");
    let checker = check_program(src).expect("fail_alias.sig must parse");
    assert!(checker.has_errors(), "fail_alias.sig must fail");
}

#[test]
fn audit_gates_reject() {
    // Soundness gates from the type-checker audit: each file's base defs
    // check while the attacks fail (smuggled families via `let`/pair
    // projection, unchecked ascriptions, unchecked `let`s in types,
    // unchecked hole solutions against universe levels, small-to-large
    // proof ascriptions).
    for (name, src) in [
        (
            "fail_alias_let",
            include_str!("../../examples/fail_alias_let.sig"),
        ),
        (
            "fail_alias_fst",
            include_str!("../../examples/fail_alias_fst.sig"),
        ),
        ("fail_ann", include_str!("../../examples/fail_ann.sig")),
        (
            "fail_letann",
            include_str!("../../examples/fail_letann.sig"),
        ),
        (
            "fail_hole_universe",
            include_str!("../../examples/fail_hole_universe.sig"),
        ),
        (
            "fail_hole_subtyping",
            include_str!("../../examples/fail_hole_subtyping.sig"),
        ),
        (
            "fail_subsumes_pmct",
            include_str!("../../examples/fail_subsumes_pmct.sig"),
        ),
        (
            "fail_global_scheme_ty",
            include_str!("../../examples/fail_global_scheme_ty.sig"),
        ),
        (
            "fail_leib_lift",
            include_str!("../../examples/fail_leib_lift.sig"),
        ),
        (
            "fail_quot_stuck",
            include_str!("../../examples/fail_quot_stuck.sig"),
        ),
        (
            "fail_funext_beta",
            include_str!("../../examples/fail_funext_beta.sig"),
        ),
    ] {
        let checker = check_program(src).unwrap_or_else(|e| panic!("{name}.sig must parse: {e}"));
        assert!(checker.has_errors(), "{name}.sig must fail");
    }
}

#[test]
fn formation_validates_nested_types() {
    // `let`s with false bindings are rejected wherever they hide inside
    // types (domains, sum sides, carrier positions) — evaluation alone
    // would silently unfold them. True bindings still elaborate.
    fails("def bad : ((let X : Void = () in Unit) -> Unit) = \\x. x;");
    fails("def bad : (Unit or (let X : Void = () in Unit)) = inl ();");
    fails("def bad : (let X : Void = () in Unit) -> Unit = \\x. x;");
    fails("def bad : Quot (let X : Void = () in Unit) (\\_ _. Unit) = quot_mk ();");
    // Type expressions are checked before evaluation, so reducible
    // applications/projections cannot discard ill-typed arguments.
    fails("def k : (A:*) -> A -> * = \\A x. A; def bad (v:Void) : k Unit (() : Void) = absurd Unit v;");
    fails("def bad (v:Void) : fst (Void, (() : Void)) = absurd Void v;");
    ok("def good : ((let X : Unit = () in Unit) -> Unit) = \\x. x;");
    ok("def good : (Unit or (let X : Unit = () in Unit)) = inl ();");
}

#[test]
fn duplicate_def_keeps_first() {
    // A duplicate definition fails without poisoning later references to
    // the original (fail-closed: the error stays on the duplicate).
    let src = "def a : Type0 = *; def a : Type0 = *; def c : Type0 = a;";
    let checker = check_program(src).expect("must parse");
    assert!(checker.has_errors(), "the duplicate must fail");
    assert_eq!(checker.decls.len(), 3, "every declaration is recorded");
    assert!(checker.decls[0].ok, "first `a` must check");
    assert!(!checker.decls[1].ok, "the duplicate must fail");
    assert!(
        checker.decls[1]
            .error
            .as_deref()
            .unwrap_or("")
            .contains("duplicate definition 'a'"),
        "the error must blame the duplicate: {:?}",
        checker.decls[1].error
    );
    assert!(
        checker.decls[2].ok,
        "later refs must resolve to the original"
    );
}

#[test]
fn wmap_sig_checks_end_to_end() {
    // Weak maps, fibers, and quotient splicing ported from Lean (all
    // args explicit): definitions plus the computational proofs
    // (transports, both quotient maps, canonical roundtrip equation).
    // The full coherence proofs need `quot_ind` + `exists_rep` work
    // documented in the file — this test pins the ported prefix.
    let src = include_str!("../../examples/wmap.sig");
    let checker = check_program(src).expect("wmap.sig must parse");
    assert!(
        !checker.has_errors(),
        "wmap.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn holes_sig_checks_end_to_end() {
    // Elaborated holes: determined shapes fill (Unit, eta), the rest
    // solves through unification or errors — one file so the behavior
    // cannot drift from the core.
    let src = include_str!("../../examples/holes.sig");
    let checker = check_program(src).expect("holes.sig must parse");
    assert!(
        !checker.has_errors(),
        "holes.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn fail_hole_rejects() {
    // Undetermined holes fail the def (located typed-hole errors), and
    // infer-position holes ask for annotations.
    let src = include_str!("../../examples/fail_hole.sig");
    let checker = check_program(src).expect("fail_hole.sig must parse");
    assert!(checker.has_errors(), "fail_hole.sig must fail");
    let report = checker.report();
    assert!(report.contains("unsolved hole"), "got:\n{report}");
    assert!(report.contains("cannot infer"), "got:\n{report}");
}

#[test]
fn nat_sig_checks_end_to_end() {
    // The full Nat development (W-derived formation plus Church numerals
    // with computation) lives in one file so it cannot drift from the
    // core: `include_str!` (compile-time, no cwd fragility).
    let src = include_str!("../../examples/nat.sig");
    let checker = check_program(src).expect("nat.sig must parse");
    assert!(
        !checker.has_errors(),
        "nat.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn funext_sig_checks_end_to_end() {
    // Derived funext (quotient classes + transport + iota-under-eta) plus
    // its first use (the `inl`-case transport of WNat induction): one file
    // so it cannot drift from the core.
    let src = include_str!("../../examples/funext.sig");
    let checker = check_program(src).expect("funext.sig must parse");
    assert!(
        !checker.has_errors(),
        "funext.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn afsnat_sig_checks_end_to_end() {
    // AFS refinement Nat (subtype `Σ(ν:NatStar) Lim(ν)` + Lim′
    // certificates, `rec` as `pr₁`-application, definitional β, `etaMid`,
    // and PMCT-UIP-closed eq. (4.7), full `eta`, `nat_ind`, and `decEq`):
    // one file so it cannot drift from the core.
    let src = include_str!("../../examples/afsnat.sig");
    let checker = check_program(src).expect("afsnat.sig must parse");
    assert!(
        !checker.has_errors(),
        "afsnat.sig must check:\n{}",
        checker.report()
    );
}

#[test]
fn unit_eta_holds() {
    // Definitional uniqueness of `()`: any `u : Unit` is convertible with
    // `()` (conversion-level Unit-eta, no axiom).
    ok("def ueta : (u:Unit) -> (P:(Unit -> *)) -> P u -> P () = \\u P x. x;");
    // The `inr`-case of WNat induction goes through on Unit-eta alone
    // (`f` vs `\\_. f ()` and `u` vs `()` both convert now).
    ok("def Bf : (Unit or Unit) -> * = \\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b; \
        def WNat : * = W (Unit or Unit) Bf; \
        def wzero : WNat = sup (Unit or Unit) Bf (inl () : Unit or Unit) (\\x. absurd WNat x); \
        def wsucc : WNat -> WNat = \\n. sup (Unit or Unit) Bf (inr () : Unit or Unit) (\\_. n); \
        def inrCase : (P:(WNat -> *)) -> (st:(n:WNat) -> P n -> P (wsucc n)) -> (f:(Unit -> WNat)) -> (ih:(u:Unit) -> P (f u)) -> P (sup (Unit or Unit) Bf (inr () : Unit or Unit) f) = \\P st f ih. st (f ()) (ih ());");
}

#[test]
fn sigma_eta_holds() {
    // Definitional `p ≡ (fst p, snd p)` (conversion-level Sigma-eta,
    // no axiom): transport along it checks by `\\x. x`.
    ok("def peta : (A:*) -> (B:A -> *) -> (p:(x:A) and B x) -> (P:(((x:A) and B x) -> *)) -> P p -> P (fst p, snd p) = \\A B p P x. x;");
    // Eta does not over-identify: distinct neutrals stay unequal.
    fails("def bad : (A:*) -> (p:(x:A) and A) -> (q:(x:A) and A) -> (P:(((x:A) and A) -> *)) -> P p -> P q = \\A p q P x. x;");
}

#[test]
fn pmct_eta_holds() {
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
        def pmct_eta_1 : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P v -> P v) -> path ((P:(T -> *)) -> P v -> P v) p (\\P x. x) = \\T v p. id_path ((P:(T -> *)) -> P v -> P v) p; \
        def pmct_beta : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P v -> P v) -> (P:(T -> *)) -> (x:P v) -> path (P v) (p P x) x = \\T v p P x. id_path (P v) x; \
        def pmct_eq : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P v -> P v) -> (q:(P:(T -> *)) -> P v -> P v) -> path ((P:(T -> *)) -> P v -> P v) p q = \\T v p q. id_path ((P:(T -> *)) -> P v -> P v) p;");
    fails(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
           def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
           def bad : (A:*) -> (f:A -> A) -> (x:A) -> path A (f x) x = \\A f x. id_path A x;",
    );
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
        def constPmct : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P (((\\Q. v) : ((T -> *) -> T)) P) -> P (((\\Q. v) : ((T -> *) -> T)) P)) -> path ((P:(T -> *)) -> P (((\\Q. v) : ((T -> *) -> T)) P) -> P (((\\Q. v) : ((T -> *) -> T)) P)) p (\\P x. x) = \\T v p. id_path ((P:(T -> *)) -> P (((\\Q. v) : ((T -> *) -> T)) P) -> P (((\\Q. v) : ((T -> *) -> T)) P)) p;");
    fails("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
           def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
           def large : (T:*) -> (v:T) -> (p:(P:(T -> Type)) -> P v -> P v) -> path ((P:(T -> Type)) -> P v -> P v) p (\\P x. x) = \\T v p. id_path ((P:(T -> Type)) -> P v -> P v) p;");
    fails("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
           def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
           def dependentIndex : (T:*) -> (f:(T -> *) -> T) -> (p:(P:(T -> *)) -> P (f P) -> P (f P)) -> (P:(T -> *)) -> (x:P (f P)) -> path (P (f P)) (p P x) x = \\T f p P x. id_path (P (f P)) x;");
}

#[test]
fn unit_rect_type_matches_surface_spelling() {
    // The hand-built `unit_rect_type` must convert with the elaborated
    // surface spelling (catches de Bruijn index slips loudly).
    // Ambiguous `Type` (not `*`): the hand type is level-general, and
    // conversion is equality — a `*`-pinned spelling would (correctly)
    // fail against it.
    let src = "(P:(Unit -> Type)) -> (b:P ()) -> (u:Unit) -> P u";
    let sexpr = crate::parser::parse_expr(src).expect("parse unit_rect type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope unit_rect type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("unit_rect type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval unit_rect type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::UnitRect), &ctx)
        .expect("infer unit_rect");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv unit_rect type"),
        "hand-built unit_rect type differs from surface spelling"
    );
}

#[test]
fn unit_intro_elim() {
    // `Unit : *` with sole value `()`, eliminated by `unit_rect`.
    ok("def u : Unit = ();");
    ok("def t : * = Unit;");
    ok("def r : (P:(Unit -> *)) -> (b:P ()) -> (u:Unit) -> P u = \\P b u. unit_rect P b u;");
    // Closed inhabitants of sums at last: `inl ()`, `inr ()`.
    ok("def t1 : Unit or Unit = inl ();");
    ok("def t2 : Unit or Unit = inr ();");
    ok("def f : (Unit or Unit) -> Unit = \\e. either_rect Unit Unit (\\_. Unit) (\\_. ()) (\\_. ()) e;");
}

#[test]
fn unit_rect_iota_pinned() {
    // With neutral `P`, only iota closes this gap: the goal mentions the
    // reduced `b` while the body infers the stuck chain.
    ok("def t : (P:(Unit -> *)) -> (b:P ()) -> (H:P () -> *) -> H b -> H (unit_rect P b ()) = \\P b H h. h;");
}

#[test]
fn unit_rejects_nonsense() {
    // `()` fits `Unit` only (not `Void`, not sorts-as-terms).
    fails("def bad : Void = ();");
    fails("def bad : Unit = Void;");
    // Motives are `*`-valued.
    fails("def bad : (u:Unit) -> * = \\u. unit_rect (\\_. *) * ();");
    // `Unit` the type is not a term of itself... (`Unit : *`, not `Unit`).
    fails("def bad : Unit = Unit;");
}

#[test]
fn either_rect_type_matches_surface_spelling() {
    // The hand-built `either_rect_type` must convert with the elaborated
    // surface spelling (catches de Bruijn index slips loudly). NOTE the
    // double parens around the motive domain: `(P:(A or B -> *))` would
    // misparse (`or`-operands don't extend over `->`). Ambiguous `Type`
    // (not `*`): the hand type is level-general, and conversion is
    // equality.
    let src = "(A:Type) -> (B:Type) -> (P:((A or B) -> Type)) -> (f:(a:A) -> P (inl a)) -> (g:(b:B) -> P (inr b)) -> (e:A or B) -> P e";
    let sexpr = crate::parser::parse_expr(src).expect("parse either_rect type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope either_rect type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("either_rect type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval either_rect type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::EitherRect), &ctx)
        .expect("infer either_rect");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv either_rect type"),
        "hand-built either_rect type differs from surface spelling"
    );
}

#[test]
fn either_formation_predicative() {
    // Small sides: small sum.
    ok("def s : * = Void or Void;");
    // Any `Type0` side forces `Type0` — an impredicative sum would claim `*`.
    fails("def bad : * = Void or *;");
    ok("def good : Type0 = Void or *;");
    fails("def bad : * = (* -> *) or Void;");
    ok("def good : Type0 = (* -> *) or Void;");
}

#[test]
fn injections_check_against_sums() {
    ok("def t : (v:Void) -> (Void or Void) = \\v. inl (absurd Void v);");
    ok("def t : (v:Void) -> (Void or Void) = \\v. inr (absurd Void v);");
    // Full case analysis.
    ok("def c : (A:*) -> (B:*) -> (P:((A or B) -> *)) -> (f:(a:A) -> P (inl a)) -> (g:(b:B) -> P (inr b)) -> (e:A or B) -> P e = \\A B P f g e. either_rect A B P f g e;");
}

#[test]
fn either_rect_iota_pinned() {
    // With neutral `P`/`f`/`g`, only iota closes this gap: the goal
    // mentions the reduced `f x` while the body infers the stuck chain.
    // Fails without the `elim_redex` branch, passes with it. (`g` stays
    // abstract: no closed body inhabits `P (inr b)` for abstract `P`.)
    ok("def t : (v:Void) -> (P:((Void or Void) -> *)) -> (f:(a:Void) -> P (inl a)) -> (g:(b:Void) -> P (inr b)) -> (H:P (inl (absurd Void v)) -> *) -> H (f (absurd Void v)) -> H (either_rect Void Void P f g (inl (absurd Void v))) = \\v P f g H h. h;");
}

#[test]
fn either_rejects_nonsense() {
    // Scrutinee must be a sum (neutral of non-sum type rejected).
    fails("def bad : (A:*) -> A = \\A. either_rect A A (\\_. A) (\\a. a) (\\b. b) A;");
    // Motives are `*`-valued.
    fails("def bad : (v:Void) -> Void = \\v. either_rect Void Void (\\_. *) (\\a. absurd Void a) (\\b. b) (inl (absurd Void v));");
    // Bare `inl`/`inr` don't infer (which side? annotate).
    fails("def b : (v:Void) -> * = \\v. (let X = inl (absurd Void v) in X);");
}

#[test]
fn quot_lift_type_matches_surface_spelling() {
    // The hand-built `quot_lift_type` must convert with the elaborated
    // surface spelling (catches de Bruijn index slips loudly).
    let src = "(A:Type) -> (R:(A -> A -> Type)) -> (B:Type) -> (f:(A -> B)) -> (h:(a:A) -> (b:A) -> (R a b) -> (Q2:(B -> *)) -> Q2 (f a) -> Q2 (f b)) -> (q:Quot A R) -> B";
    let sexpr = crate::parser::parse_expr(src).expect("parse quot_lift type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope quot_lift type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("quot_lift type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval quot_lift type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::QuotLift), &ctx)
        .expect("infer quot_lift");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv quot_lift type"),
        "hand-built quot_lift type differs from surface spelling"
    );
}

#[test]
fn quot_sound_type_matches_surface_spelling() {
    // Same cross-check for the soundness axiom (inlined Leibniz shape).
    let src = "(A:Type) -> (R:(A -> A -> Type)) -> (a:A) -> (b:A) -> (R a b) -> (Q2:((Quot A R) -> *)) -> Q2 (quot_mk a) -> Q2 (quot_mk b)";
    let sexpr = crate::parser::parse_expr(src).expect("parse quot_sound type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope quot_sound type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("quot_sound type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval quot_sound type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::QuotSound), &ctx)
        .expect("infer quot_sound");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv quot_sound type"),
        "hand-built quot_sound type differs from surface spelling"
    );
}

#[test]
fn quotient_formation_predicative() {
    // Carrier + relation codomain levels max out (here all small).
    ok("def q : * = Quot (Unit or Unit) (\\_ _. Unit or Unit);");
    // A `Type0` part forces `Type0` (here the relation's codomain).
    ok("def q : Type0 = Quot * (\\_ _. *);");
    fails("def bad : * = Quot * (\\_ _. *);");
    // Non-relations rejected: `R` must be a binary family on `A`.
    fails("def bad : * = Quot Void Void;");
    fails("def bad : * = Quot Void (\\x. x);");
}

#[test]
fn quot_mk_intro() {
    // `quot_mk` checks against a known quotient, infers nothing bare.
    ok("def c : Quot (Unit or Unit) (\\_ _. Unit or Unit) = quot_mk (inl () : Unit or Unit);");
    // Payload must fit the carrier.
    fails("def bad : Quot (Unit or Unit) (\\_ _. Unit or Unit) = quot_mk ();");
    // Bare `quot_mk` doesn't infer (which quotient? annotate).
    fails("def b : (u:Unit) -> * = \\u. (let X = quot_mk u in X);");
}

#[test]
fn quot_lift_iota_pinned() {
    // With neutral `B`/`f`, only iota closes this gap: the goal mentions
    // the reduced `f (inl ())` while the body infers the stuck chain.
    // Fails without the `elim_redex` branch, passes with it.
    ok("def t : (B:*) -> (f:(Unit or Unit) -> B) -> (h:(a:(Unit or Unit)) -> (b:(Unit or Unit)) -> Unit -> (Q2:(B -> *)) -> Q2 (f a) -> Q2 (f b)) -> (H:(B -> *)) -> H (f (inl ())) -> H (quot_lift (Unit or Unit) (\\_ _. Unit) B f h (quot_mk (inl () : Unit or Unit) : Quot (Unit or Unit) (\\_ _. Unit))) = \\B f h H x. x;");
}

#[test]
fn quot_sound_feeds_path() {
    // `quot_sound` proofs check against `path` (delta+beta interop with
    // the inlined Leibniz shape — no `path` primitive needed).
    ok("def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b); \
        def rel : (a:(Unit or Unit)) -> (b:(Unit or Unit)) -> Unit -> path (Quot (Unit or Unit) (\\_ _. Unit)) (quot_mk a) (quot_mk b) = \\a b h. quot_sound (Unit or Unit) (\\_ _. Unit) a b h;");
}

#[test]
fn quot_rejects_nonsense() {
    // Relation must be binary on the carrier (a bare type is not one).
    fails("def bad : * = Quot Void Void;");
    // Respectfulness is checked: an `h` proving the wrong statement fails
    // (`h : Unit` is not a Leibniz proof between `f`-values).
    fails("def bad : (e:Quot (Unit or Unit) (\\_ _. Unit)) -> Unit = \\e. quot_lift (Unit or Unit) (\\_ _. Unit) Unit (\\_. ()) (\\a b h. h) e;");
    // `quot_mk` against a non-quotient.
    fails("def bad : Unit = quot_mk ();");
}

#[test]
fn quot_ind_type_matches_surface_spelling() {
    // Same cross-check for dependent elimination (transport-coherence
    // stated with `quot_sound` applied — surface-expressible since the
    // motive is `*`-valued).
    let src = "(A:Type) -> (R:(A -> A -> Type)) -> (P:((Quot A R) -> *)) -> (f:(a:A) -> P (quot_mk a)) -> (coh:(a:A) -> (b:A) -> (h:R a b) -> (Q2:(P (quot_mk b) -> *)) -> Q2 (quot_sound A R a b h P (f a)) -> Q2 (f b)) -> (q:Quot A R) -> P q";
    let sexpr = crate::parser::parse_expr(src).expect("parse quot_ind type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope quot_ind type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("quot_ind type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval quot_ind type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::QuotInd), &ctx)
        .expect("infer quot_ind");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv quot_ind type"),
        "hand-built quot_ind type differs from surface spelling"
    );
}

#[test]
fn quot_ind_iota_pinned() {
    // With neutral `P`/`f`, only iota closes this gap: the goal mentions
    // the reduced `f`-application while the body infers the stuck chain.
    // Fails without the `elim_redex` branch, passes with it.
    ok("def t : (P:((Quot (Unit or Unit) (\\_ _. Unit)) -> *)) -> (f:(a:(Unit or Unit)) -> P (quot_mk a)) -> (coh:(a:(Unit or Unit)) -> (b:(Unit or Unit)) -> (hh:Unit) -> (Q2:(P (quot_mk b) -> *)) -> Q2 (quot_sound (Unit or Unit) (\\_ _. Unit) a b hh P (f a)) -> Q2 (f b)) -> (H:P (quot_mk (inl () : Unit or Unit)) -> *) -> H (f (inl () : Unit or Unit)) -> H (quot_ind (Unit or Unit) (\\_ _. Unit) P f coh (quot_mk (inl () : Unit or Unit) : Quot (Unit or Unit) (\\_ _. Unit))) = \\P f coh H x. x;");
}

#[test]
fn sig_rect_type_matches_surface_spelling() {
    // The hand-built `sig_rect_type` must convert with the elaborated
    // surface spelling (catches de Bruijn index slips loudly).
    // NOTE the triple parens around P's domain: `(P:((x:A) and B x -> *))`
    // would misparse — the named-`and` rule swallows the `->` into the
    // Sigma's codomain. `(((x:A) and B x) -> *)` groups first.
    // Ambiguous `Type` throughout (not `*`): the hand type is
    // level-general, and conversion is equality.
    let src = "(A:Type) -> (B:(A -> Type)) -> (P:(((x:A) and B x) -> Type)) -> (f:(a:A) -> (b:B a) -> P (a, b)) -> (p:(x:A) and B x) -> P p";
    let sexpr = crate::parser::parse_expr(src).expect("parse sig_rect type");
    let mut checker = Checker::new();
    let gmap = std::collections::HashMap::new();
    let mut locals = Vec::new();
    let core = checker
        .scope_in(&mut locals, &gmap, &sexpr)
        .expect("scope sig_rect type");
    let ctx = Ctx::default();
    checker
        .infer_sort(&core, &ctx)
        .expect("sig_rect type well-formed");
    let empty = Env::new();
    let surface_val = eval(&core, &empty, &checker.gvals).expect("eval sig_rect type");
    let prim_val = checker
        .infer(&Core::Prim(Prim::SigRect), &ctx)
        .expect("infer sig_rect");
    assert!(
        conv_type_closed(&surface_val, &prim_val, &checker.gvals).expect("conv sig_rect type"),
        "hand-built sig_rect type differs from surface spelling"
    );
}

#[test]
fn eliminator_subsumes_projections() {
    // `fst`/`snd` are definable from `sig_rect` (the eliminator is the
    // stronger primitive). `snd2`'s motive forces `fst`-iota during
    // checking: its `f`-case goal `B (fst (a, b))` reduces to `B a`.
    ok("def fst2 : (A:*) -> (B:A -> *) -> (p:(x:A) and B x) -> A = \\A B p. sig_rect A B (\\_. A) (\\a b. a) p;");
    ok("def snd2 : (A:*) -> (B:A -> *) -> (p:(x:A) and B x) -> B (fst p) = \\A B p. sig_rect A B (\\p. B (fst p)) (\\a b. b) p;");
}

#[test]
fn sig_rect_iota_pinned() {
    // With neutral `P`/`f`, only iota closes this gap: the goal mentions
    // the reduced `f a b` while the body infers the stuck chain. Fails
    // without the `do_apply` iota branch, passes with it.
    ok("def t : (v:Void) -> (P:((x:Void) and Void) -> *) -> (f:(a:Void) -> (b:Void) -> P (a, b)) -> (H:P ((absurd Void v), (absurd Void v)) -> *) -> H (f (absurd Void v) (absurd Void v)) -> H (sig_rect Void (\\_. Void) P f ((absurd Void v), (absurd Void v))) = \\v P f H h. h;");
}

#[test]
fn sig_rect_rejects_nonsense() {
    // Scrutinee must be a pair (neutral of non-Sigma type rejected).
    fails("def bad : Void = \\v. sig_rect Void (\\_. Void) (\\_. Void) (\\a b. a) v;");
    // Branch must fit the motive at the pattern (`a : Void` is not a
    // type in `*`, though the `Type0`-motive itself is now legal).
    fails("def bad : (v:Void) -> Void = \\v. sig_rect Void (\\_. Void) (\\_. *) (\\a b. a) ((absurd Void v), (absurd Void v));");
}

#[test]
fn sigma_rejects_nonsense() {
    // `fst` of a non-pair (neutral whose type is not Sigma).
    fails("def bad : (A:*) -> A = \\A. fst A;");
    fails("def bad : * = fst *;");
    // Bare `(a, b)` never forms a type (values only — use `and`).
    fails("def bad : * = (Void, Void);");
    // Bare `(a, b)` in inference position is ambiguous (needs Sigma).
    fails("def b : * = (let X = (Void, Void) in X);");
    // Lambdas as components need annotations (bidirectional limit).
    fails("def t : (v:Void) -> Void = \\v. fst ((\\w. w), (absurd Void v)) (absurd Void v);");
    ok("def t : (v:Void) -> Void = \\v. fst (((\\w. w) : Void -> Void), (absurd Void v)) (absurd Void v);");
}

#[test]
fn pmct_eta_preserves_extra_args() {
    // Exploit #1 regression: `pmct_eta_normalize` must apply `args[2..]`
    // when normalising an over-applied PMCT witness `p P x a2 ...`.
    fails(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def T_false : Bool -> * = \\b. either_rect Unit Unit (\\_. *) (\\_. Unit) (\\_. Void) b; \
         def eq_fn : (p:(P:(Unit -> *)) -> P () -> P ()) -> path Bool (p (\\_. Bool -> Bool) (\\b. b) (inl () : Bool)) (p (\\_. Bool -> Bool) (\\b. b) (inr () : Bool)) = \
             \\p. id_path Bool (p (\\_. Bool -> Bool) (\\b. b) (inl () : Bool)); \
         def boom : Void = eq_fn (\\P x. x) T_false ();",
    );
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def good : (p:(P:(Unit -> *)) -> P () -> P ()) -> path Bool (p (\\_. Bool -> Bool) (\\b. b) (inl () : Bool)) (inl () : Bool) = \
             \\p. id_path Bool (inl () : Bool);",
    );
    fails(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def bad : (p:(P:(Unit -> *)) -> P () -> P ()) -> path Bool (p (\\_. Bool -> Bool) (\\b. b) (inl () : Bool)) (inr () : Bool) = \
             \\p. id_path Bool (inr () : Bool);",
    );
}

#[test]
fn hole_spine_capture_and_closure_zonk_rejected() {
    // Exploit #2 regression: solving `?m[x] := x` abstracts `params` and
    // applies occurrence spines instead of substituting raw levels.
    fails(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def boom : Void = \
           (let k : * -> * = \\x. _ in \
            let eq : (z:*) -> path * (k z) z = \\z. id_path * z in \
            ((\\a. (id_path * (k Void) : path * a (k Void))) : (a:*) -> path * a (k Void)) Unit) \
           (\\X. X) ();",
    );
    // Solved internal holes inside nested closures must reduce cleanly at
    // distinct arguments without variable capture.
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def ok_inst : Unit = \
           (let inner : * -> * = \\w. _ in \
            let k : * -> * = \\z. inner z in \
            let eq : (z:*) -> path * (k z) z = \\z. id_path * z in \
            (id_path * (k Unit) : path * (k Unit) Unit) (\\X. X) ());",
    );
    fails(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def boom : Void = \
           (let inner : * -> * = \\w. _ in \
            let k : * -> * = \\z. inner z in \
            let eq : (z:*) -> path * (k z) z = \\z. id_path * z in \
            (id_path * (k Void) : path * (k Void) Unit) (\\X. X) ());",
    );
}

#[test]
fn w_rect_outer_binder_no_capture() {
    // Exploit #3 regression: `w_rect_env_redex` must quote above all free
    // levels in `w_f`/`w_p`/`w_s` rather than aliasing outer binders against
    // `w_s.env` (`Void` at slot 0 must not capture outer variable `x`).
    fails(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def A : Type0 = Bool or *; \
         def B : A -> * = \\a. either_rect Bool * (\\_. *) (\\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b) (\\_. Void) a; \
         def WA : Type0 = W A B; \
         def bad : Void = \
           (((\\x. \
              let step : (a:A) -> (f:(B a -> WA)) -> ((b:B a) -> *) -> * = \
                (\\d a f ih. either_rect Bool * (\\a2. ((b:B a2) -> *) -> *) (\\b2 ih2. either_rect Unit Unit (\\b3. ((u:B (inl b3)) -> *) -> *) (\\_ _. Unit) (\\_ ih3. ih3 ()) b2 ih2) (\\X _. X) a ih) Void in \
              (id_path * Void : path * (w_rect A B (\\_. *) step (sup A B (inl (inr ()) : A) (\\_. sup A B (inr x : A) (\\v. absurd WA v)))) x)) \
             : (x:*) -> path * Void x) Unit) \
           (\\X. X) ();",
    );
    // W-iota under 2 outer binders with short `w_s.env` reduces cleanly to `x`
    // (no stuck-level error and no variable capture).
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def A : Type0 = Bool or *; \
         def B : A -> * = \\a. either_rect Bool * (\\_. *) (\\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b) (\\_. Void) a; \
         def WA : Type0 = W A B; \
         def good : (u:*) -> (x:*) -> path * (w_rect A B (\\_. *) (\\a f ih. either_rect Bool * (\\a2. ((b:B a2) -> *) -> *) (\\b2 ih2. either_rect Unit Unit (\\b3. ((u:B (inl b3)) -> *) -> *) (\\_ _. Unit) (\\_ ih3. ih3 ()) b2 ih2) (\\X _. X) a ih) (sup A B (inl (inr ()) : A) (\\_. sup A B (inr x : A) (\\v. absurd WA v)))) x = \
           \\u x. id_path * x;",
    );
}

#[test]
fn quot_relation_checks_ann_and_let() {
    fails("def bad : Type0 = Quot Unit (\\x y. let z : Void = () in Unit);");
    fails("def bad : Type0 = Quot Unit (\\x y. (Unit : Void));");
}

#[test]
fn let_wildcard_annotation_supported() {
    ok("def u : Unit = let x : _ = () in x;");
    ok("def id : (A:*) -> A -> A = \\A a. let x : _ = a in x;");
    fails("def bad : Void = let x : _ = () in x;");
}

#[test]
fn unit_and_sigma_neutral_transitivity() {
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def u_trans : (x:Unit) -> (y:Unit) -> path Unit x y = \\x y. id_path Unit x; \
         def s_trans : (x:(a:Unit) and Unit) -> (y:(a:Unit) and Unit) -> path ((a:Unit) and Unit) x y = \\x y. id_path ((a:Unit) and Unit) x;",
    );
}

#[test]
fn hole_subtyping_and_second_order_rejected() {
    // Every attack in `fail_hole_subtyping.sig` must fail individually
    // while the helper definitions (`path`, `id_path`, `U_big`) succeed.
    let src = include_str!("../../examples/fail_hole_subtyping.sig");
    let checker = check_program(src).expect("fail_hole_subtyping.sig must parse");
    for d in &checker.decls {
        if d.name.starts_with("bad_") || d.name == "lower_U" {
            assert!(
                !d.ok,
                "attack '{}' must be rejected, but checked OK!",
                d.name
            );
        } else {
            assert!(
                d.ok,
                "helper '{}' must check OK, got: {:?}",
                d.name, d.error
            );
        }
    }
}

#[test]
fn subsumes_binds_subtype_domain_and_allows_small_congruence() {
    // Large-predicate PMCT bypass via contravariant Pi subsumption fails.
    let src = include_str!("../../examples/fail_subsumes_pmct.sig");
    let checker = check_program(src).expect("fail_subsumes_pmct.sig must parse");
    let bad = checker
        .decls
        .iter()
        .find(|d| d.name == "bad_large_pmct")
        .expect("decl present");
    assert!(!bad.ok, "bad_large_pmct must be rejected");
    // Conversely, congruence at a small-PMCT argument position succeeds
    // even when the passed function `q` has a larger domain `(Q : T -> Type0)`.
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def cong : (T:*) -> (v:T) -> (R:*) -> (f:(((Q:(T -> *)) -> Q v -> Q v) -> R)) \
           -> (q:(Q:(T -> Type0)) -> Q v -> Q v) -> path R (f q) (f (\\P x. x)) = \
           \\T v R f q. id_path R (f (\\P x. x));",
    );
}

#[test]
fn pmct_eta_lambda_transitivity_and_reflexive_sound() {
    // Type-directed Lam/Lam conversion pushes `Some(dom)` so PMCT eta
    // is transitive across lambda abstractions.
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def trans1 : (T:*) -> (v:T) -> (R:*) -> (f:(((P:(T -> *)) -> P v -> P v) -> R)) \
           -> path (((P:(T -> *)) -> P v -> P v) -> R) (\\p. f p) f = \
           \\T v R f. id_path (((P:(T -> *)) -> P v -> P v) -> R) f; \
         def trans2 : (T:*) -> (v:T) -> (R:*) -> (f:(((P:(T -> *)) -> P v -> P v) -> R)) \
           -> path (((P:(T -> *)) -> P v -> P v) -> R) f (\\p. f (\\P x. x)) = \
           \\T v R f. id_path (((P:(T -> *)) -> P v -> P v) -> R) f; \
         def trans3 : (T:*) -> (v:T) -> (R:*) -> (f:(((P:(T -> *)) -> P v -> P v) -> R)) \
           -> path (((P:(T -> *)) -> P v -> P v) -> R) (\\p. f p) (\\p. f (\\P x. x)) = \
           \\T v R f. id_path (((P:(T -> *)) -> P v -> P v) -> R) (\\p. f (\\P x. x));",
    );
    // Reflexive `quot_sound` (equal endpoints) obeys uniform PMCT eta
    // both directly and under eta-expansion `\P x. e P x`.
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def Q : * = Quot Unit (\\_ _. Unit); \
         def e : path Q (quot_mk () : Q) (quot_mk () : Q) = quot_sound Unit (\\_ _. Unit) () () (); \
         def refl_direct : path Bool (e (\\_. Bool) (inl () : Bool)) (inl () : Bool) = id_path Bool (inl () : Bool); \
         def refl_eta : path (path Q (quot_mk () : Q) (quot_mk () : Q)) e (\\P x. x) = id_path (path Q (quot_mk () : Q) (quot_mk () : Q)) (\\P x. x); \
         def refl_wrap : path (path Q (quot_mk () : Q) (quot_mk () : Q)) (\\P x. e P x) (\\P x. x) = id_path (path Q (quot_mk () : Q) (quot_mk () : Q)) (\\P x. x);",
    );
}

#[test]
fn dependent_hole_shifted_levels_accepted() {
    // A dependent hole whose binders appear at shifted levels at the
    // unification site must succeed after inverting back into `origin_ctx`.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def ok_dep : (d:Unit) -> (A:*) -> A -> A = \
           let k : (d:Unit) -> (A:*) -> A -> A = \\d A x. _ in \
           let solve : (d:Unit) -> (A:*) -> (x:A) -> path A (k d A x) x = \
             \\d A x. id_path A x in \
           k;",
    );
}

#[test]
fn zonk_closure_binder_depth_ok() {
    // A hole inside nested lambdas produces nested closures whose bodies sit
    // at `env.len() + 1` (not `env.len()`).
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def id_via_hole : (A:*) -> A -> A = \
           let f : (A:*) -> A -> A = \\A x. _ in \
           let solve : (A:*) -> (x:A) -> path A (f A x) x = \\A x. id_path A x in \
           f;",
    );
}

#[test]
fn whnf_loops_through_iota_redexes() {
    // `whnf` must keep normalizing after an eliminator iota reduction so
    // checking a lambda against `myF (inl ())` sees the resulting `Pi`.
    ok(
        "def myF : (Unit or Unit) -> * = \\e. either_rect Unit Unit (\\_. *) (\\_. Unit -> Unit) (\\_. Void) e; \
         def ok_fn : myF (inl () : Unit or Unit) = \\x. x;",
    );
}

#[test]
fn w_rect_iota_fires_after_either_rect() {
    // `w_rect` iota fires uniformly via `elim_redex`/`whnf`, even when
    // its `sup` scrutinee only appears after an `either_rect` reduction.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def T : * = W Unit (\\_. Void); \
         def leaf : T = sup Unit (\\_. Void) () (\\v. absurd T v); \
         def pick : (Unit or Unit) -> T = \\e. either_rect Unit Unit (\\_. T) (\\_. leaf) (\\_. leaf) e; \
         def via_either : path (Unit or Unit) \
           (w_rect Unit (\\_. Void) (\\_. Unit or Unit) (\\_ _ _. (inl () : Unit or Unit)) (pick (inl () : Unit or Unit))) \
           (inl () : Unit or Unit) = id_path (Unit or Unit) (inl () : Unit or Unit);",
    );
}

#[test]
fn infer_sort_value_accepts_pair_type_projections() {
    // Neutral `fst p` / `snd p` denoting types must sort-check cleanly,
    // while non-type pair projections are still rejected.
    ok("def proj_fst_ty : (p:(T:*) and T) -> fst p = \\p. snd p;");
    ok("def proj_snd_ty : (p:(u:Unit) and *) -> snd p -> snd p = \\p x. x;");
    fails("def bad_proj_ty : (p:Unit and Unit) -> fst p = \\p. ();");
}

#[test]
fn fast_sort_inference_preserves_cumulativity_and_aliased_w() {
    // A small type annotated at a larger sort (`Type0`) must still unfold
    // to `*` when checked in `*` (bottom-sort fast path only fires on `*`).
    ok("def SmallInBig : Type0 = Unit; def ok_small : * = SmallInBig;");
    // An aliased `W` whose Pi codomain is `Type(?m)` still computes tight
    // `W A B` sorts (accepting `*` for small args, rejecting `*` for `* : Type0`).
    ok("def MyW : (A:Type) -> (A -> Type) -> Type = W; def ok_myw : * = MyW Unit (\\_. Void);");
    fails("def MyW : (A:Type) -> (A -> Type) -> Type = W; def bad_myw : * = MyW * (\\_. Void);");
}

#[test]
fn delta_lazy_conv_preserves_const_fallback_and_value_levels() {
    // Same-global mismatch on an ignored argument must roll back and unfold.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def Bool : * = Unit or Unit; \
         def k : (A:*) -> (B:*) -> A -> B -> A = \\A B x y. x; \
         def ok_const : path Bool (k Bool Bool (inl () : Bool) (inl () : Bool)) \
                                  (k Bool Bool (inl () : Bool) (inr () : Bool)) \
           = id_path Bool (inl () : Bool);",
    );
    // A global whose value genuinely contains a universe level variable must
    // still equate those instance positions when matched without unfolding.
    fails(
        "def Wrap : Type = Type; \
         def path2 : (T:Type2) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id2 : (T:Type2) -> (v:T) -> path2 T v v = \\T v P h. h; \
         def bad_wrap : path2 Type2 Type0 Type1 = \
           let p : path2 Type2 Wrap Wrap = id2 Type2 Wrap in p;",
    );
}

#[test]
fn unit_eta_no_spurious_universe_cycle() {
    // Failed structural conversion before Unit-eta must roll back any
    // universe constraints pushed on the failed branch.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def no_cycle1 : (k:(A:Type) -> Unit) -> path Unit (k Type0) (k Type1) = \
           \\k. id_path Unit (k Type0); \
         def no_cycle2 : (A:Type) -> (k:(X:Type) -> (Y:Type) -> Unit) \
           -> path Unit (k A Type0) (k Type0 Type1) \
           -> path Unit (k A Type1) (k Type1 Type0) = \
           \\A k _. id_path Unit (k A Type1);",
    );
}

#[test]
fn universe_level_overflow_rejected_in_type_annotation() {
    // `Type4294967295` has no representable successor level and must fail
    // even in bare type annotation position (`is_type_value`).
    fails("def huge : Type4294967295 = Unit;");
}

#[test]
fn check_ty_typed_holes() {
    // Bare `_` in `check_ty` elaborates as a typed hole of sort `Type(?l)`:
    // valid types solve it; unsolved holes error; non-types and cycles fail.
    ok("def good_ty_hole : (x:_) -> (let y : Unit = x in Unit) = \\x. ();");
    ok("def good_sort_hole : (A:_) -> (let B : Type0 = A in Unit) = \\A. ();");
    fails("def unsolved_ty_hole : (x:_) -> Unit = \\x. ();");
    fails("def bad_nontype_hole : (A:_) -> (x:A) -> Unit = \\A x. ();");
}

#[test]
fn drain_postponed_preserves_newly_pushed_and_rejects_unresolved() {
    // Unresolved postponed equations must be rejected by `unresolved_postponed`,
    // and `drain_postponed` must never discard constraints pushed during solving.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), Some(Value::Prim(Prim::Unit)), 0, &ctx)
        .unwrap();
    let m0 = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![Value::Prim(Prim::Pt)],
    };
    assert_eq!(
        c.unify_inner(
            &m0,
            &Value::Prim(Prim::Pt),
            Some(&Value::Prim(Prim::Unit)),
            &ctx,
            0
        )
        .unwrap(),
        UOut::Defer
    );
    c.drain_postponed().unwrap();
    assert_eq!(c.postponed.len(), 1);
    assert!(c.unresolved_postponed().is_err());
}

#[test]
fn urollback_restores_preexisting_meta_assignments() {
    // Rolling back to a checkpoint must undo mutations (`assigned`/`ty`) on
    // metavariables that already existed before the checkpoint.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), Some(Value::Prim(Prim::Unit)), 0, &ctx)
        .unwrap();
    let ckpt = c.ucheckpoint();
    c.assign_meta(
        0,
        MetaSolution {
            params: vec![],
            body: Value::Prim(Prim::Pt),
        },
    );
    assert!(c.metas.get(&0).unwrap().assigned.is_some());
    c.urollback(&ckpt);
    assert!(c.metas.get(&0).unwrap().assigned.is_none());
}

#[test]
fn codomain_inference_quantifies_body_level_vars() {
    // Level variables occurring only inside a codomain-inferred body (like
    // `Type` in the impredicative domain of a `*`-valued Pi, where the
    // inferred type `Unit -> *` mentions no level vars) must be quantified
    // in the recorded scheme so distinct uses stay independent.
    ok(
        "def path : (T:Type0) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:Type0) -> (v:T) -> path T v v = \\T v P h. h; \
         def PolyProp (u:Unit) = (A:Type) -> A -> Unit; \
         def use0 : path * (PolyProp ()) ((A:Type0) -> A -> Unit) = \
           id_path * ((A:Type0) -> A -> Unit); \
         def use1 : path * (PolyProp ()) ((A:Type1) -> A -> Unit) = \
           id_path * ((A:Type1) -> A -> Unit);",
    );
}

#[test]
fn global_scheme_constraints_enforced_in_type_position() {
    // Every attack in `fail_global_scheme_ty.sig` must fail with a
    // universe inconsistency while the helper defs (`ReqLt`, `ReqGt0`) check.
    let src = include_str!("../../examples/fail_global_scheme_ty.sig");
    let checker = check_program(src).expect("fail_global_scheme_ty.sig must parse");
    for d in &checker.decls {
        if d.name.starts_with("bad_") {
            assert!(
                !d.ok,
                "attack '{}' must be rejected, but checked OK!",
                d.name
            );
            let err = d.error.as_deref().unwrap_or("");
            assert!(
                err.contains("universe inconsistency"),
                "attack '{}' must fail with universe inconsistency, got: {err}",
                d.name
            );
        } else {
            assert!(
                d.ok,
                "helper '{}' must check OK, got: {:?}",
                d.name, d.error
            );
        }
    }
}

#[test]
fn pmct_eta_deep_chain_reduces_beyond_eight() {
    // `norm_for_conv` is bounded by shared fuel rather than a hardcoded
    // 8-step cap, so a 10-step nested PMCT transport chain normalizes cleanly.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def chain10 : (T:*) -> (v:T) -> (p:path T v v) -> (P:(T -> *)) -> (x:P v) \
           -> path (P v) (p P (p P (p P (p P (p P (p P (p P (p P (p P (p P x)))))))))) x = \
           \\T v p P x. id_path (P v) x;",
    );
}

#[test]
fn unify_rigid_pi_defers_cleanly_until_domain_solves() {
    // When `Pi` domain unification returns `UOut::Defer` (non-pattern meta
    // `?0[()]` vs `Unit`), `unify_rigid` must postpone the whole `Pi`
    // rather than checking codomains under the un-unified flex domain.
    let mut c = Checker::new();
    let ctx = Ctx::default();
    c.ensure_meta(0, Span::empty(0), Some(Value::Sort(Sort::Star)), 0, &ctx)
        .unwrap();
    let flex_dom = Value::Meta {
        id: 0,
        span: Span::empty(0),
        spine: vec![Value::Prim(Prim::Pt)],
    };
    // `Pi(x : ?0[()], x)` vs `Pi(x : Unit, ())` (Unit-eta on `x` vs `()`
    // only succeeds once `?0` resolves to `Unit`; before then it must Defer,
    // NOT Mismatch!).
    let pi1 = Value::Pi {
        name: "x".to_string(),
        dom: std::sync::Arc::new(flex_dom),
        cod: Closure::new(Env::new(), Core::Bound(0)),
    };
    let pi2 = Value::Pi {
        name: "x".to_string(),
        dom: std::sync::Arc::new(Value::Prim(Prim::Unit)),
        cod: Closure::new(Env::new(), Core::Prim(Prim::Pt)),
    };
    let sort_ty = Value::Sort(Sort::Type(Level::Const(0)));
    assert_eq!(
        c.unify_inner(&pi1, &pi2, Some(&sort_ty), &ctx, 0).unwrap(),
        UOut::Defer
    );
}

#[test]
fn w_rect_reduces_with_solved_eta_hole_in_step() {
    // A solved hole inside `w_rect`'s step lambda (`\_. _ : Unit -> Unit` ->
    // `\_. ()`) must NOT keep `w_rect` iota stuck.
    ok(
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> P a -> P b; \
         def id_path : (T:*) -> (v:T) -> path T v v = \\T v P h. h; \
         def T : * = W Unit (\\_. Void); \
         def leaf : T = sup Unit (\\_. Void) () (\\v. absurd T v); \
         def step_with_hole : path Unit \
           (w_rect Unit (\\_. Void) (\\_. Unit) (\\a f ih. ((\\_. _ : Unit -> Unit) a)) leaf) \
           () = id_path Unit (); \
         def Bool : * = Unit or Unit; \
         def step_bool : path Bool \
           (w_rect Unit (\\_. Void) (\\_. Bool) \
             (\\a f ih. unit_rect (\\_. Bool) (inl () : Bool) ((\\_. _ : Unit -> Unit) a)) leaf) \
           (inl () : Bool) = id_path Bool (inl () : Bool);",
    );
}

#[test]
fn bare_type_mints_distinct_level_vars_on_scope() {
    let mut checker = Checker::new();
    let gmap = HashMap::new();
    let mut locals = Vec::new();
    let e = crate::parser::parse_expr("Type -> Type").expect("parse");
    let c = checker.scope_in(&mut locals, &gmap, &e).expect("scope");
    match c {
        Core::Pi { dom, cod, .. } => match (*dom, cod.as_ref().clone()) {
            (Core::Sort(Sort::Type(Level::Var(a))), Core::Sort(Sort::Type(Level::Var(b)))) => {
                assert_ne!(
                    a, b,
                    "two bare Type occurrences must mint distinct level vars"
                );
            }
            other => panic!("expected two fresh level vars, got {other:?}"),
        },
        other => panic!("expected Pi, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Proof-gated rewrite rules (`rewrite <name>;`)
// ---------------------------------------------------------------------------

const RW_PRELUDE: &str = r#"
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
"#;

#[test]
fn rewrite_bnot_bnot_yields_definitional_funext() {
    let src = format!(
        r#"{RW_PRELUDE}
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u))
                (\u. id_path Bool (inr u))
                b;
        rewrite bnot_bnot;
        -- Pointwise definitional equality on open variable:
        def open_eq : (b:Bool) -> path Bool (bnot (bnot b)) b = \b. id_path Bool b;
        -- Definitional function equality via typed Pi-eta + rewrite under binder (no funext axiom):
        def f : Bool -> Bool = \b. bnot (bnot b);
        def g : Bool -> Bool = \b. b;
        def fg_eq : path (Bool -> Bool) f g = id_path (Bool -> Bool) f;
        -- Chained rewrites (`bnot (bnot (bnot (bnot b)))` -> `b`):
        def quad_eq : (b:Bool) -> path Bool (bnot (bnot (bnot (bnot b)))) b = \b. id_path Bool b;
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 1);
    assert_eq!(c.rewrite_rules()[0].proof_name, "bnot_bnot");
}

#[test]
fn rewrite_auto_orients_reversed_equation() {
    let src = format!(
        r#"{RW_PRELUDE}
        def bnot_bnot_rev : (b:Bool) -> path Bool b (bnot (bnot b)) =
          \b. either_rect Unit Unit (\x. path Bool x (bnot (bnot x)))
                (\u. id_path Bool (inl u))
                (\u. id_path Bool (inr u))
                b;
        rewrite bnot_bnot_rev;
        def fg_eq : path (Bool -> Bool) (\b. bnot (bnot b)) (\b. b) =
          id_path (Bool -> Bool) (\b. b);
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 1);
}

#[test]
fn rewrite_w_id_eq_joins_w_rect_iota_cp() {
    // Monomorphic W-type `WUnit := W Unit (\_. Unit)` keeps `w_id_eq` strictly left-linear
    // (1 variable `w`) while exercising `w_rect` ι-critical-pair joinability via `w_id_eq` + Pi-eta.
    let src = format!(
        r#"{RW_PRELUDE}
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
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 1);
}

#[test]
fn rewrite_quot_lift_id_joins_iota_cp() {
    // Concrete quotient `Q := Quot Bool (\_ _. Unit)` keeps `ql_id_eq` strictly left-linear
    // while exercising `quot_lift` ι-critical-pair joinability on `quot_mk a`.
    let clean_src = format!(
        r#"{RW_PRELUDE}
        def PEq : (A:Type) -> (B:A -> *) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
          \A B f g. (x:A) -> path (B x) (f x) (g x);
        def ExtEqFun : (A:Type) -> (B:A -> *) -> * = \A B. Quot ((x:A) -> B x) (PEq A B);
        def ext_fun_app : (A:Type) -> (B:A -> *) -> ExtEqFun A B -> (x:A) -> B x =
          \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;
        def fext : (A:Type) -> (B:A -> *) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g =
          \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B)
            (quot_sound ((x:A) -> B x) (PEq A B) f g p)
            (\c. path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c))
            (id_path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));
        def pmct_q1 : (T:*) -> (a:T) -> (b:T) -> path T a b -> (Q:T -> *) -> Q b -> Q a =
          \T a b p1 Q qb. p1 (\t. Q t -> Q a) (\qa. qa) qb;
        def pmct_eta_1 : (T:*) -> (v:T) -> (p:path T v v) -> path (path T v v) p (\P x. x) =
          \T v p. id_path (path T v v) p;
        def uip : (T:*) -> (a:T) -> (b:T) -> (p1:path T a b) -> (p2:path T a b) -> path (path T a b) p1 p2 =
          \T a b p1 p2.
            fext (T -> *) (\P. P a -> P b) p1 p2
              (\P. fext (P a) (\_. P b) (p1 P) (p2 P)
                (\x.
                  let f1 : path T a a = \Q y. pmct_q1 T a b p1 Q (p1 Q y) in
                  let f2 : path T b b = \Q y. p2 Q (pmct_q1 T a b p1 Q y) in
                  let h_a : path (P a) (pmct_q1 T a b p1 P (p1 P x)) x =
                    path_subst (path T a a) (\Q y. y) f1
                      (path_symm (path T a a) f1 (\Q y. y) (pmct_eta_1 T a f1))
                      (\g. path (P a) (g P x) x) (id_path (P a) x) in
                  let h_b : path (P b) (p2 P (pmct_q1 T a b p1 P (p1 P x))) (p1 P x) =
                    path_subst (path T b b) (\Q y. y) f2
                      (path_symm (path T b b) f2 (\Q y. y) (pmct_eta_1 T b f2))
                      (\g. path (P b) (g P (p1 P x)) (p1 P x)) (id_path (P b) (p1 P x)) in
                  path_symm (P b) (p2 P x) (p1 P x)
                    (path_subst (P a) (pmct_q1 T a b p1 P (p1 P x)) x h_a
                      (\z. path (P b) (p2 P z) (p1 P x)) h_b)));
        def Q : * = Quot Bool (\_ _. Unit);
        def ql_id : Q -> Q =
          \q. quot_lift Bool (\_ _. Unit) Q (\a. quot_mk a) (\a b r. quot_sound Bool (\_ _. Unit) a b r) q;
        def ql_id_eq : (q:Q) -> path Q (ql_id q) q =
          \q. quot_ind Bool (\_ _. Unit) (\x. path Q (ql_id x) x)
            (\a. id_path Q (quot_mk a))
            (\a b r. uip Q (quot_mk b) (quot_mk b)
              (quot_sound Bool (\_ _. Unit) a b r (\x. path Q (ql_id x) x) (id_path Q (quot_mk a)))
              (id_path Q (quot_mk b)))
            q;
        rewrite ql_id_eq;
        def ql_id_fun : path (Q -> Q) ql_id (\q. q) =
          id_path (Q -> Q) (\q. q);
        "#
    );
    let c = ok(&clean_src);
    assert_eq!(c.rewrite_rules().len(), 1);
}

#[test]
fn rewrite_rejects_commutativity_and_keeps_theorem_valid() {
    let src = format!(
        r#"{RW_PRELUDE}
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
        -- Rejected theorem stays valid and usable as an ordinary theorem:
        def still_usable : (x:Bool) -> (y:Bool) -> path Bool (bor x y) (bor y x) =
          \x y. bor_comm x y;
        "#
    );
    let c = fails(&src);
    assert!(c.rewrite_rules().is_empty());
    assert_eq!(c.rewrites.len(), 1);
    assert!(matches!(
        c.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: crate::core::DirectionReject::NotDecreasing,
            rev: crate::core::DirectionReject::NotDecreasing,
        })
    ));
    // Verify `still_usable` checked OK!
    assert!(
        c.decls.last().unwrap().ok,
        "theorem after rejected rewrite should check OK"
    );
}

#[test]
fn rewrite_rejects_redundant_unused_void_nonlinear_and_bad_heads() {
    use crate::core::DirectionReject;

    // 1. Redundant (already holds by conversion).
    let c1 = fails(&format!(
        r#"{RW_PRELUDE}
        def refl_b : (b:Bool) -> path Bool b b = \b. id_path Bool b;
        rewrite refl_b;
        "#
    ));
    assert!(matches!(
        c1.rewrites[0].outcome,
        Err(RewriteReject::AlreadyConvertible)
    ));

    // 2. Vacuous theorem with unused `v : Void` binder — MUST be rejected for soundness!
    let c2 = fails(&format!(
        r#"{RW_PRELUDE}
        def vacuous : (v:Void) -> (b:Bool) -> path Bool (bnot (bnot b)) (bnot b) =
          \v b. absurd (path Bool (bnot (bnot b)) (bnot b)) v;
        rewrite vacuous;
        "#
    ));
    assert!(matches!(
        c2.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::UnusedBinder(0),
            ..
        })
    ));

    // 3. Non-linear LHS (`band b b = b`, where `band` uses `b` twice).
    let c3 = fails(&format!(
        r#"{RW_PRELUDE}
        def band : Bool -> Bool -> Bool =
          \a b. either_rect Unit Unit (\_. Bool) (\_. b) (\_. bfalse) a;
        def band_idem : (b:Bool) -> path Bool (band b b) b =
          \b. either_rect Unit Unit (\x. path Bool (band x x) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite band_idem;
        "#
    ));
    assert!(matches!(
        c3.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::NonLinearVar(0),
            ..
        })
    ));

    // 4. Constructor head (`quot_mk (inl ()) = quot_mk (inr ())`).
    let c4 = fails(&format!(
        r#"{RW_PRELUDE}
        def Q : * = Quot Bool (\_ _. Unit);
        def cls_eq : path Q (quot_mk btrue : Q) (quot_mk bfalse : Q) =
          quot_sound Bool (\_ _. Unit) btrue bfalse ();
        rewrite cls_eq;
        "#
    ));
    assert!(matches!(
        c4.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::InvalidHead,
            rev: DirectionReject::InvalidHead,
        })
    ));

    // 5. Variable head (`f (absurd Bool v) = absurd Bool v`).
    let c5 = fails(&format!(
        r#"{RW_PRELUDE}
        def var_head : (f:Bool -> Bool) -> (v:Void) -> path Bool (f (absurd Bool v)) (absurd Bool v) =
          \f v. absurd (path Bool (f (absurd Bool v)) (absurd Bool v)) v;
        rewrite var_head;
        "#
    ));
    assert!(matches!(
        c5.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::InvalidHead,
            rev: DirectionReject::UnusedBinder(0),
        })
    ));
}

#[test]
fn rewrite_rejects_non_joinable_iota_cp() {
    // On `WNat = W Bool Bf`, `copy w = w` (`nat_rec WNat wzero wsucc w = w`) is provable
    // by `nat_ind`, but `w_rect` ι-reduces on `sup Bool Bf a f` for abstract `a : Bool`
    // into a stuck `either_rect ... a ...` that does NOT join with `sup Bool Bf a f`.
    let src = format!(
        r#"{RW_PRELUDE}
        def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
        def WNat : * = W Bool Bf;
        def wzero : WNat = sup Bool Bf (inl ()) (\x. absurd WNat x);
        def wsucc : WNat -> WNat = \n. sup Bool Bf (inr ()) (\_. n);
        def copy : WNat -> WNat =
          \w. w_rect Bool Bf (\_. WNat)
                (\a f ih. either_rect Unit Unit (\a2. ((b:Bf a2) -> WNat) -> WNat)
                            (\u ih2. wzero)
                            (\u ih2. wsucc (ih2 ()))
                            a ih)
                w;
        def ueta : (u:Unit) -> path Unit u () = \u. id_path Unit u;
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
        def inlT : (P:WNat -> *) -> P wzero -> (f:Void -> WNat) -> (u:Unit) -> P (sup Bool Bf (inl u) f) =
          \P z f u. path_subst Unit () u (path_symm Unit u () (ueta u)) (\u2. P (sup Bool Bf (inl u2) f))
            (path_subst (Void -> WNat) (\x. absurd WNat x) f
              (path_symm (Void -> WNat) f (\x. absurd WNat x)
                (fext Void WNat f (\x. absurd WNat x) (\x. absurd (path WNat (f x) (absurd WNat x)) x)))
              (\g. P (sup Bool Bf (inl () : Bool) g)) z);
        def inrT : (P:WNat -> *) -> ((n:WNat) -> P n -> P (wsucc n)) -> (f:Unit -> WNat) -> ((u:Unit) -> P (f u)) -> (u:Unit) -> P (sup Bool Bf (inr u) f) =
          \P st f ih u. path_subst Unit () u (path_symm Unit u () (ueta u)) (\u2. P (sup Bool Bf (inr u2) f))
            (path_subst (Unit -> WNat) (\_. f ()) f
              (fext Unit WNat (\_. f ()) f (\u2. path_symm WNat (f ()) (f u2)
                (path_subst Unit u2 () (ueta u2) (\u3. path WNat (f u3) (f ())) (id_path WNat (f ())))))
              (\g. P (sup Bool Bf (inr () : Bool) g)) (st (f ()) (ih ())));
        def congr_succ : (a:WNat) -> (b:WNat) -> path WNat a b -> path WNat (wsucc a) (wsucc b) =
          \a b p P h. p (\x. P (wsucc x)) h;
        def copy_id : (w:WNat) -> path WNat (copy w) w =
          \w. w_rect Bool Bf (\x. path WNat (copy x) x)
                (\a f ih. either_rect Unit Unit
                  (\a2. (f2:Bf a2 -> WNat) -> ((b:Bf a2) -> path WNat (copy (f2 b)) (f2 b)) -> path WNat (copy (sup Bool Bf a2 f2)) (sup Bool Bf a2 f2))
                  (\u f2 ih2. inlT (\x. path WNat (copy x) x) (id_path WNat wzero) f2 u)
                  (\u f2 ih2. inrT (\x. path WNat (copy x) x) (\n ih3. congr_succ (copy n) n ih3) f2 ih2 u)
                  a f ih)
                w;
        rewrite copy_id;
        "#
    );
    let c = fails(&src);
    assert!(c.rewrite_rules().is_empty());
    assert!(matches!(
        c.rewrites[0].outcome,
        Err(RewriteReject::NonJoinableIotaCp {
            scrutinee_var: 0,
            ctor: "sup"
        })
    ));
}

#[test]
fn rewrite_rule_vs_rule_joinable_and_non_joinable_overlaps() {
    // 1. Joinable overlap: `bnot (bnot b) ~> b` AND `bnot (bnot (bnot b)) ~> bnot b`?
    // Even better: `fst_either` + `bnot_bnot` on `either_rect`!
    // Or `bnot_bnot` + `bnot_const`: `bor_true_r : bor b btrue ~> btrue` and `bnot_bnot : bnot (bnot b) ~> b`
    // overlap on `bor (bnot (bnot b)) btrue` (trivially disjoint? No, nested: `bnot (bnot (bor b btrue))`!).
    // Better: two rules with overlapping `EitherRect` patterns:
    //   R1: `bnot (bnot b) ~> b`
    //   R2: `bid (bnot (bnot b)) ~> b` where `bid b = either_rect ... (\_. btrue) (\_. bfalse) b`
    //   Overlap: R1 fires inside R2 -> `bid b` vs `b`, which do NOT join unless `bid b ~> b` is also registered!
    let non_joinable = format!(
        r#"{RW_PRELUDE}
        def bid : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. bfalse) b;
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        def bid_bnot_bnot : (b:Bool) -> path Bool (bid (bnot (bnot b))) b =
          \b. either_rect Unit Unit (\x. path Bool (bid (bnot (bnot x))) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bnot_bnot;
        rewrite bid_bnot_bnot;
        "#
    );
    // Note: `bid_bnot_bnot` reduces to `bid b = b` during Gate 1 normalization because `bnot_bnot`
    // is already active! That tests normalization against active rules too.
    // To produce an actual *unnormalized* overlap between R1 and R2, register `bid_bnot_bnot` FIRST,
    // and THEN register `bnot_bnot`:
    let _ = non_joinable;
    let non_joinable_ordered = format!(
        r#"{RW_PRELUDE}
        def bid : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. bfalse) b;
        def bid_bnot_bnot : (b:Bool) -> path Bool (bid (bnot (bnot b))) b =
          \b. either_rect Unit Unit (\x. path Bool (bid (bnot (bnot x))) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bid_bnot_bnot;
        rewrite bnot_bnot;
        "#
    );
    let c_bad = fails(&non_joinable_ordered);
    assert_eq!(c_bad.rewrite_rules().len(), 1);
    assert!(c_bad.rewrites[0].outcome.is_ok());
    assert!(matches!(
        &c_bad.rewrites[1].outcome,
        Err(RewriteReject::NonJoinableRuleCp { other_rule }) if other_rule == "bid_bnot_bnot"
    ));

    // 2. Joinable overlap: register `bid_id : bid b ~> b` FIRST, then `bid_bnot_bnot`? No,
    // register `bnot_bnot` (which overlaps itself at `bnot (bnot (bnot b))` and joins!)
    // AND register `bid_id : bid b ~> b`, then `bnot_bnot` (disjoint/joinable):
    // Better: R1 = `bid (bnot (bnot b)) ~> b`? Wait: if R1 = `bid b ~> b` is registered AFTER
    // `bid_bnot_bnot`, check overlap of `bid b ~> b` at root of `bid (bnot (bnot b)) ~> b`:
    //   Branch 1 (outer `bid_bnot_bnot`): `b`
    //   Branch 2 (inner `bid_id` at root): `bnot (bnot b)` -> does NOT join without `bnot_bnot`!
    // What DOES join? `bnot_bid : bnot (bid b) ~> bnot b` and `bid_id : bid b ~> b`!
    //   Register `bnot_bid` first, then `bid_id`:
    //   Overlap at inner `bid b` inside `bnot (bid b)`:
    //   Branch 1 (outer `bnot_bid`): `bnot b`
    //   Branch 2 (inner `bid_id`): `bnot b` -> JOINS!!
    let joinable = format!(
        r#"{RW_PRELUDE}
        def bid : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. btrue) (\_. bfalse) b;
        def bnot_bid : (b:Bool) -> path Bool (bnot (bid b)) (bnot b) =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bid x)) (bnot x))
                (\_. id_path Bool bfalse) (\_. id_path Bool btrue) b;
        def bid_id : (b:Bool) -> path Bool (bid b) b =
          \b. either_rect Unit Unit (\x. path Bool (bid x) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bnot_bid;
        rewrite bid_id;
        def test_both : (b:Bool) -> path Bool (bnot (bid b)) (bnot b) = \b. id_path Bool (bnot b);
        def test_bid : path (Bool -> Bool) bid (\b. b) = id_path (Bool -> Bool) bid;
        "#
    );
    let c_ok = ok(&joinable);
    assert_eq!(c_ok.rewrite_rules().len(), 2);
}

#[test]
fn rewrite_local_hypothesis_rejected_and_holes_work() {
    // 1. Unknown/local name in `rewrite` fails with `UnknownGlobal`, and local hypotheses never rewrite.
    let c_local = fails(&format!(
        r#"{RW_PRELUDE}
        def use_hyp : (p:(b:Bool) -> path Bool (bnot (bnot b)) b) -> (b:Bool) -> path Bool (bnot (bnot b)) b =
          \p b. id_path Bool b;
        "#
    ));
    assert!(c_local.has_errors());

    let c_unknown = fails(&format!(
        r#"{RW_PRELUDE}
        rewrite nonexistent_local;
        "#
    ));
    assert!(matches!(
        c_unknown.rewrites[0].outcome,
        Err(RewriteReject::UnknownGlobal)
    ));

    // 2. Holes `_` unify cleanly under active rewrite rules.
    ok(&format!(
        r#"{RW_PRELUDE}
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bnot_bnot;
        def id_bool : Bool -> Bool = \b. b;
        def hole_rw : (b:Bool) -> path Bool (bnot (bnot b)) b = \b. id_path _ b;
        def hole_fun : path (Bool -> Bool) (\b. bnot (bnot b)) id_bool = id_path _ id_bool;
        "#
    ));
}

#[test]
fn rewrite_fst_projection_neutral_head() {
    let src = format!(
        r#"{RW_PRELUDE}
        def pair_branch : Bool -> Bool and Bool =
          \b. either_rect Unit Unit (\_. Bool and Bool) (\_. (btrue, bfalse)) (\_. (btrue, btrue)) b;
        def fst_pair_branch : (b:Bool) -> path Bool (fst (pair_branch b)) btrue =
          \b. either_rect Unit Unit (\x. path Bool (fst (pair_branch x)) btrue)
                (\_. id_path Bool btrue) (\_. id_path Bool btrue) b;
        rewrite fst_pair_branch;
        def fst_fun_eq : path (Bool -> Bool) (\b. fst (pair_branch b)) (\_. btrue) =
          id_path (Bool -> Bool) (\_. btrue);
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 1);
    assert_eq!(c.rewrite_rules()[0].head, crate::core::RewriteHead::Fst);
}

#[test]
fn incremental_truncate_matches_fresh_check() {
    let items_before = [
        RW_PRELUDE,
        "def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b = \
           \\b. either_rect Unit Unit (\\x. path Bool (bnot (bnot x)) x) \
                 (\\u. id_path Bool (inl u)) (\\u. id_path Bool (inr u)) b;",
        "rewrite bnot_bnot;",
        "def fg_eq : path (Bool -> Bool) (\\b. bnot (bnot b)) (\\b. b) = id_path (Bool -> Bool) (\\b. b);",
        "def bad : Void = ();",
    ];
    let mut prefix_items = crate::parser::parse_program(items_before[0]).unwrap();
    let tail_items: Vec<(String, crate::parser::SItem)> = items_before[1..]
        .iter()
        .map(|s| ((*s).to_string(), crate::parser::parse_item(s).unwrap()))
        .collect();

    let mut inc = Checker::new();
    let mut ckpts = Vec::new();
    for it in prefix_items.drain(..) {
        inc.check_item(it, items_before[0]);
    }
    for (src, it) in &tail_items {
        ckpts.push(inc.item_checkpoint());
        inc.check_item(it.clone(), src);
    }
    assert!(inc.has_errors()); // `bad` failed

    // Truncate back before `rewrite bnot_bnot;` (index 1 in tail_items), drop the rewrite,
    // fix `bad` to `good_unit`, and recheck.
    inc.truncate_to(ckpts[1]);
    let edited_tail = [
        "def good_unit : Unit = ();",
        "def uses_good : Unit = good_unit;",
    ];
    for s in edited_tail {
        let it = crate::parser::parse_item(s).unwrap();
        let rep = inc.check_item(it, s);
        assert!(matches!(rep.status, super::ItemStatus::Ok { .. }));
    }
    assert!(!inc.has_errors());
    assert!(inc.rewrite_rules().is_empty());

    // Compare against a fresh full program check.
    let full_src = format!(
        "{}\n{}\n{}\n{}",
        items_before[0], items_before[1], edited_tail[0], edited_tail[1]
    );
    let fresh = crate::check::check_program(&full_src).unwrap();
    assert_eq!(inc.has_errors(), fresh.has_errors());
    assert_eq!(inc.gnames, fresh.gnames);
    assert_eq!(inc.decls.len(), fresh.decls.len());
    assert_eq!(inc.rewrite_rules().len(), fresh.rewrite_rules().len());
    for (a, b) in inc.decls.iter().zip(fresh.decls.iter()) {
        assert_eq!(a.name, b.name);
        assert_eq!(a.ok, b.ok);
    }
}

#[test]
fn hole_reports_include_named_context_and_eta_binders() {
    let mut checker = Checker::new();

    // 1. Plain def with lambda binders
    let s1 = "def plain_hole : (alpha : *) -> (x : alpha) -> alpha = \\alpha x. _;";
    let rep1 = checker.check_item(crate::parser::parse_item(s1).unwrap(), s1);
    match rep1.status {
        super::ItemStatus::HasHoles { holes, .. } => {
            assert_eq!(holes.len(), 1);
            assert_eq!(holes[0].context.len(), 2);
            assert_eq!(holes[0].context[0].name, "alpha");
            assert_eq!(holes[0].context[0].ty, "*");
            assert_eq!(holes[0].context[1].name, "x");
            assert_eq!(holes[0].context[1].ty, "alpha");
            assert_eq!(holes[0].expected_ty, "alpha");
        }
        other => panic!("expected HasHoles, got {other:?}"),
    }

    // 2. Telescope def with `_`
    let s2 = "def tele_hole (T : *) (v : T) : T = _;";
    let rep2 = checker.check_item(crate::parser::parse_item(s2).unwrap(), s2);
    match rep2.status {
        super::ItemStatus::HasHoles { holes, .. } => {
            assert_eq!(holes.len(), 1);
            assert_eq!(holes[0].context.len(), 2);
            assert_eq!(holes[0].context[0].name, "T");
            assert_eq!(holes[0].context[1].name, "v");
            assert_eq!(holes[0].expected_ty, "T");
        }
        other => panic!("expected HasHoles, got {other:?}"),
    }

    // 3. Bare Pi-typed hole preserves true local scope without phantom eta binders
    let s3 = "def eta_hole : (u : Unit) -> (T : *) -> T = _;";
    let rep3 = checker.check_item(crate::parser::parse_item(s3).unwrap(), s3);
    match rep3.status {
        super::ItemStatus::HasHoles { holes, .. } => {
            assert_eq!(holes.len(), 1);
            assert!(holes[0].context.is_empty());
            assert_eq!(holes[0].expected_ty, "(u : Unit) -> (T : *) -> T");
        }
        other => panic!("expected HasHoles, got {other:?}"),
    }
}

#[test]
fn scratchpad_queries_and_hole_context_preserve_state() {
    let prog = format!(
        r#"{RW_PRELUDE}
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bnot_bnot;
        "#
    );
    let mut checker = ok(&prog);
    let snap_ckpt = checker.item_checkpoint();
    let snap_holes = checker.hole_supply;

    // 1. TypeOf
    let t_res = checker
        .eval_scratchpad(&super::ScratchpadQuery::TypeOf("bnot btrue".to_string()))
        .expect("TypeOf");
    assert_eq!(t_res.ty.as_deref(), Some("(Unit or Unit)"));

    // 2. Norm reduces beta/iota + active rewrite rule
    let n_res = checker
        .eval_scratchpad(&super::ScratchpadQuery::Norm(
            "((\\b. bnot (bnot b)) : Bool -> Bool)".to_string(),
        ))
        .expect("Norm");
    assert!(n_res
        .value
        .as_deref()
        .is_some_and(|v| v.contains("\\b") && !v.contains("bnot")));

    // 3. Whnf
    let w_res = checker
        .eval_scratchpad(&super::ScratchpadQuery::Whnf("bnot btrue".to_string()))
        .expect("Whnf");
    assert_eq!(w_res.value.as_deref(), Some("(inr ())"));

    // 4. Conv (true and false)
    let c_true = checker
        .eval_scratchpad(&super::ScratchpadQuery::Conv {
            lhs: "((\\b. bnot (bnot b)) : Bool -> Bool)".to_string(),
            rhs: "((\\b. b) : Bool -> Bool)".to_string(),
        })
        .expect("Conv true");
    assert_eq!(c_true.convertible, Some(true));

    let c_false = checker
        .eval_scratchpad(&super::ScratchpadQuery::Conv {
            lhs: "btrue".to_string(),
            rhs: "bfalse".to_string(),
        })
        .expect("Conv false");
    assert_eq!(c_false.convertible, Some(false));

    // 5. Failing query leaves state untouched
    assert!(checker
        .eval_scratchpad(&super::ScratchpadQuery::TypeOf("unknown_sym".to_string()))
        .is_err());
    assert_eq!(checker.item_checkpoint(), snap_ckpt);

    // 6. Hole-context probe resolves local binder and checks fit
    let hole_src = "def test_hole (b : Bool) : Bool = _;";
    let hole_item = crate::parser::parse_item(hole_src).unwrap();
    let h_good = checker
        .eval_scratchpad_in_item_hole(
            hole_item.clone(),
            hole_src,
            0,
            &super::ScratchpadQuery::TypeOf("bnot b".to_string()),
        )
        .expect("hole TypeOf");
    assert_eq!(h_good.ty.as_deref(), Some("(Unit or Unit)"));
    assert_eq!(h_good.detail.as_deref(), Some("fits hole expected type"));

    let h_bad = checker
        .eval_scratchpad_in_item_hole(
            hole_item,
            hole_src,
            0,
            &super::ScratchpadQuery::TypeOf("()".to_string()),
        )
        .expect("hole TypeOf mismatch");
    assert_eq!(h_bad.ty.as_deref(), Some("Unit"));
    assert!(h_bad
        .detail
        .as_deref()
        .is_some_and(|d| d.starts_with("does not fit hole")));

    // State checkpoint strictly preserved after hole probing too.
    assert_eq!(checker.item_checkpoint(), snap_ckpt);
    let _ = snap_holes;
}

#[test]
fn solved_holes_reported_for_holes_sig() {
    let src = include_str!("../../examples/holes.sig");
    let items = crate::parser::parse_program(src).unwrap();
    let mut checker = Checker::new();
    let mut by_name = std::collections::HashMap::new();
    for it in items {
        let rep = checker.check_item(it, src);
        by_name.insert(rep.name.clone(), rep.status);
    }

    match by_name.get("u").expect("u") {
        super::ItemStatus::Ok { solved_holes, .. } => {
            assert_eq!(solved_holes.len(), 1);
            assert_eq!(solved_holes[0].ty, "Unit");
            assert_eq!(solved_holes[0].solution, "()");
        }
        other => panic!("expected Ok for u, got {other:?}"),
    }

    match by_name.get("k").expect("k") {
        super::ItemStatus::Ok { solved_holes, .. } => {
            assert_eq!(solved_holes.len(), 1);
            assert_eq!(solved_holes[0].ty, "Unit");
            assert_eq!(solved_holes[0].solution, "()");
        }
        other => panic!("expected Ok for k, got {other:?}"),
    }

    match by_name.get("m").expect("m") {
        super::ItemStatus::Ok { solved_holes, .. } => {
            assert_eq!(solved_holes.len(), 1);
            assert_eq!(solved_holes[0].solution, "Unit");
        }
        other => panic!("expected Ok for m, got {other:?}"),
    }
}

#[test]
fn deps_distinguish_type_only_vs_body_unfold() {
    let mut checker = Checker::new();
    let s0 = "def f : Unit -> Unit = \\x. x;";
    let s1 = "def g : Unit -> Unit = \\x. f x;";
    let s2 = "def h : Unit = f ();";
    let s3 = "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);";
    let s4 = "def id_path : (T:*) -> (v:T) -> path T v v = \\T v P x. x;";
    let s5 = "def p : path Unit (f ()) () = id_path Unit ();";

    let r0 = checker.check_item(crate::parser::parse_item(s0).unwrap(), s0);
    let r1 = checker.check_item(crate::parser::parse_item(s1).unwrap(), s1);
    let r2 = checker.check_item(crate::parser::parse_item(s2).unwrap(), s2);
    let _r3 = checker.check_item(crate::parser::parse_item(s3).unwrap(), s3);
    let _r4 = checker.check_item(crate::parser::parse_item(s4).unwrap(), s4);
    let r5 = checker.check_item(crate::parser::parse_item(s5).unwrap(), s5);

    assert!(matches!(r0.status, super::ItemStatus::Ok { .. }));
    assert!(r1.deps.type_deps.contains(&0));
    assert!(!r1.deps.body_deps.contains(&0));

    assert!(r2.deps.type_deps.contains(&0));
    assert!(!r2.deps.body_deps.contains(&0));

    assert!(r5.deps.body_deps.contains(&0));
}

#[test]
fn in_place_check_def_at_matches_fresh_program() {
    fn assert_send<T: Send>() {}
    assert_send::<Checker>();

    let defs = [
        "def Bool : * = Unit or Unit;",
        "def btrue : Bool = inl ();",
        "def bfalse : Bool = inr ();",
        "def f : Bool -> Bool = \\x. btrue;",
        "def g : Bool -> Bool = \\x. f x;",
        "def path : (T:*) -> (a:T) -> (b:T) -> * = \\T a b. (P:(T -> *)) -> (P a) -> (P b);",
        "def id_path : (T:*) -> (v:T) -> path T v v = \\T v P x. x;",
        "def h : path (Bool -> Bool) f (\\x. btrue) = id_path (Bool -> Bool) (\\x. btrue);",
    ];
    let mut c = Checker::new();
    for s in defs {
        let rep = c.check_item(crate::parser::parse_item(s).unwrap(), s);
        assert!(matches!(rep.status, super::ItemStatus::Ok { .. }));
    }
    let fp_before = c.def_fingerprint(3).unwrap();
    let empty_rules = crate::core::RewriteTable::new();

    // Body-only change on slot 3 (`\x. bfalse` vs `\x. btrue`): interface stays
    // identical, body fingerprint changes, `g` keeps checking, `h` fails when
    // rechecked in-place.
    let new_f = "def f : Bool -> Bool = \\x. bfalse;";
    let d_f = match crate::parser::parse_item(new_f).unwrap() {
        crate::parser::SItem::Def(d) => d,
        _ => unreachable!(),
    };
    let rep_f = c.check_def_at(3, d_f, new_f, &empty_rules);
    assert!(matches!(rep_f.status, super::ItemStatus::Ok { .. }));
    let fp_after = c.def_fingerprint(3).unwrap();
    assert!(fp_before.interface_eq(&fp_after));
    assert!(!fp_before.body_eq(&fp_after));

    let d_h = match crate::parser::parse_item(defs[7]).unwrap() {
        crate::parser::SItem::Def(d) => d,
        _ => unreachable!(),
    };
    let rep_h = c.check_def_at(7, d_h, defs[7], &empty_rules);
    assert!(matches!(rep_h.status, super::ItemStatus::Failed { .. }));

    // Compare entire state against a fresh check_program
    let full = format!(
        "{}\n{}\n{}\n{new_f}\n{}\n{}\n{}\n{}",
        defs[0], defs[1], defs[2], defs[4], defs[5], defs[6], defs[7]
    );
    let fresh = crate::check::check_program(&full).unwrap();
    assert_eq!(c.gnames, fresh.gnames);
    for (a, b) in c.decls.iter().zip(fresh.decls.iter()) {
        assert_eq!(a.name, b.name);
        assert_eq!(a.ok, b.ok);
    }
}

#[test]
fn hole_reports_keep_folded_alias_names() {
    let nat_src = include_str!("../../examples/nat.sig");
    let mut checker = Checker::new();
    for item in crate::parser::parse_program(nat_src).unwrap() {
        let _ = checker.check_item(item, nat_src);
    }
    // Check a `succ_inj`-shaped definition with a `_` hole at the end.
    let probe_src = "def succ_inj_probe : (n:WNat) -> (m:WNat) -> path WNat (wsucc n) (wsucc m) -> path WNat n m = \
                     \\n m p. p (\\x. path _ n (copy x)) _;";
    let rep = checker.check_item(crate::parser::parse_item(probe_src).unwrap(), probe_src);
    match rep.status {
        super::ItemStatus::HasHoles { holes, .. } => {
            assert!(!holes.is_empty());
            let h = &holes[0];
            assert_eq!(h.context.len(), 3);
            assert_eq!(h.context[0].name, "n");
            assert_eq!(h.context[0].ty, "WNat");
            assert!(h.context[0].ty_norm.contains("W (Unit or Unit)"));
            assert_eq!(h.context[2].name, "p");
            assert_eq!(h.context[2].ty, "path WNat (wsucc n) (wsucc m)");
            assert!(
                h.expected_ty.starts_with("path "),
                "expected folded path goal, got: {}",
                h.expected_ty
            );
        }
        other => panic!("expected HasHoles, got {other:?}"),
    }
}

#[test]
fn error_diagnostics_are_folded_and_context_named() {
    let nat_src = include_str!("../../examples/nat.sig");
    let mut checker = Checker::new();
    for item in crate::parser::parse_program(nat_src).unwrap() {
        let _ = checker.check_item(item, nat_src);
    }

    // 1. Mismatch against `path WNat n m` under binders prints folded alias & local names.
    let mismatch_src = "def err_path : (n:WNat) -> (m:WNat) -> path WNat (wsucc n) (wsucc m) -> path WNat n m = \\n m p. ();";
    let rep1 = checker.check_item(
        crate::parser::parse_item(mismatch_src).unwrap(),
        mismatch_src,
    );
    match &rep1.status {
        super::ItemStatus::Failed { error, .. } => {
            assert!(
                error.contains("() : Unit :! path WNat n m"),
                "unexpected error: {error}"
            );
            assert!(!error.contains("?b"), "raw de Bruijn leaked: {error}");
            assert!(
                !error.contains("either_rect"),
                "unfolded alias leaked: {error}"
            );
        }
        other => panic!("expected Failed, got {other:?}"),
    }

    // 2. Application return type mismatch keeps both sides folded with local names.
    let app_src = "def err_app : (n:WNat) -> (m:WNat) -> path WNat n m = \\n m. id_path WNat n;";
    let rep2 = checker.check_item(crate::parser::parse_item(app_src).unwrap(), app_src);
    match &rep2.status {
        super::ItemStatus::Failed { error, .. } => {
            assert!(
                error.contains("id_path WNat n : path WNat n n :! path WNat n m"),
                "unexpected error: {error}"
            );
            assert!(!error.contains("?b"), "raw de Bruijn leaked: {error}");
        }
        other => panic!("expected Failed, got {other:?}"),
    }

    // 3. Lambda against non-function folded alias and non-function head in app.
    let lam_src = "def err_lam : (n:WNat) -> WNat = \\n. \\x. x;";
    let rep3 = checker.check_item(crate::parser::parse_item(lam_src).unwrap(), lam_src);
    match &rep3.status {
        super::ItemStatus::Failed { error, .. } => {
            assert!(
                error.contains("does not fit non-function type WNat"),
                "unexpected error: {error}"
            );
            assert!(
                !error.contains("either_rect"),
                "unfolded alias leaked: {error}"
            );
        }
        other => panic!("expected Failed, got {other:?}"),
    }

    let head_src = "def err_head : (n:WNat) -> WNat = \\n. n n;";
    let rep4 = checker.check_item(crate::parser::parse_item(head_src).unwrap(), head_src);
    match &rep4.status {
        super::ItemStatus::Failed { error, .. } => {
            assert!(
                error.contains("head n has non-function type WNat (in application n n)"),
                "unexpected error: {error}"
            );
        }
        other => panic!("expected Failed, got {other:?}"),
    }
}

#[test]
fn error_mismatch_falls_back_to_normalized_when_folded_prints_identically() {
    let src = "\
        def T : * = Unit;\n\
        def makeT : T = ();\n\
        def bad : (T : *) -> T -> T = \\T x. makeT;\n";
    let checker = crate::check::check_program(src).unwrap();
    let bad = checker.decls.last().unwrap();
    assert!(!bad.ok);
    let err = bad.error.as_deref().unwrap();
    assert!(
        err.contains("makeT : Unit :! T"),
        "expected normalized fallback distinguishing global T and local T, got: {err}"
    );
}

#[test]
fn pmct_eta_eliminator_scrutinees_and_congruence() {
    let prelude = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def path_subst : (T:Type) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b = \T a b p M v. p M v;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def bfalse : Bool = inr ();
        def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. bfalse) (\_. btrue) b;
        def Q : * = Quot Unit (\_ _. Unit);
        def e_refl : path Q (quot_mk () : Q) (quot_mk () : Q) = quot_sound Unit (\_ _. Unit) () () ();
        def PEq : (A:*) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
          \A B f g. (x:A) -> path (B x) (f x) (g x);
        def ExtEqFun : (A:*) -> (B:(A -> *)) -> * = \A B. Quot ((x:A) -> B x) (PEq A B);
        def ext_fun_app : (A:*) -> (B:(A -> *)) -> (q:ExtEqFun A B) -> (x:A) -> B x =
          \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;
        def fext : (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g
          = \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B)
              (quot_sound ((x:A) -> B x) (PEq A B) f g p)
              (\c. path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c))
              (id_path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));
        def f_id : Bool -> Bool = \b. b;
        def fe_refl : path (Bool -> Bool) f_id f_id = fext Bool (\_. Bool) f_id f_id (\b. id_path Bool b);
        def WUnit : * = W Unit (\_. Void);
        def leaf : WUnit = sup Unit (\_. Void) () (\v. absurd WUnit v);
    "#;
    ok(&format!(
        r#"{prelude}
        def ok_either : path Bool (bnot (e_refl (\_. Bool) btrue)) bfalse = id_path Bool bfalse;
        def ok_either_nested : path Bool (bnot (bnot (e_refl (\_. Bool) btrue))) btrue = id_path Bool btrue;
        def ok_fext_either : path Bool (bnot (fe_refl (\_. Bool) btrue)) bfalse = id_path Bool bfalse;
        def ok_unit : path Bool (unit_rect (\_. Bool) btrue (e_refl (\_. Unit) ())) btrue = id_path Bool btrue;
        def ok_sig : path Bool (sig_rect Bool (\_. Unit) (\_. Bool) (\a _. a) (e_refl (\_. Bool and Unit) (btrue, ()))) btrue = id_path Bool btrue;
        def ok_qlift : path Bool (quot_lift Unit (\_ _. Unit) Bool (\_. btrue) (\_ _ _ _ x. x) (e_refl (\_. Q) (quot_mk () : Q))) btrue = id_path Bool btrue;
        def ok_qind : path Bool (quot_ind Unit (\_ _. Unit) (\_. Bool) (\_. btrue) (\a b h Q2 x. x) (e_refl (\_. Q) (quot_mk () : Q))) btrue = id_path Bool btrue;
        def ok_wrect : path Bool (w_rect Unit (\_. Void) (\_. Bool) (\_ _ _. btrue) (e_refl (\_. WUnit) leaf)) btrue = id_path Bool btrue;
        def ok_abs_cong : (f : Bool -> Bool) -> path Bool (f (e_refl (\_. Bool) btrue)) (f btrue) = \f. id_path Bool (f btrue);
        def ok_bnot_cong : path Bool (bnot (e_refl (\_. Bool) btrue)) (bnot btrue) = id_path Bool (bnot btrue);
        "#
    ));
    // Negative control: non-reflexive `quot_sound` inside `either_rect` stays stuck.
    fails(&format!(
        r#"{prelude}
        def bad_nonrefl_either : path Bool (bnot (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) btrue)) bfalse = id_path Bool bfalse;
        "#
    ));
}

#[test]
fn pmct_eta_proj_headed_applications() {
    ok(r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def Q : * = Quot Unit (\_ _. Unit);
        def e_refl : path Q (quot_mk () : Q) (quot_mk () : Q) = quot_sound Unit (\_ _. Unit) () () ();
        def ok_fst_app : path Bool ((fst (e_refl (\_. (Bool -> Bool) and Unit) ((\x. x), ()))) btrue) btrue = id_path Bool btrue;
        def ok_snd_app : path Bool ((snd (e_refl (\_. Unit and (Bool -> Bool)) ((), (\x. x)))) btrue) btrue = id_path Bool btrue;
        def ok_nested_fst_app : path Bool ((fst (fst (e_refl (\_. ((Bool -> Bool) and Unit) and Unit) (((\x. x), ()), ())))) btrue) btrue = id_path Bool btrue;
    "#);
}

#[test]
fn pmct_eta_type_head_normalization() {
    ok(r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def Bool : * = Unit or Unit;
        def bfalse : Bool = inr ();
        def Q : * = Quot Unit (\_ _. Unit);
        def e_refl : path Q (quot_mk () : Q) (quot_mk () : Q) = quot_sound Unit (\_ _. Unit) () () ();
        def Bf : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit) b;
        def F_pi : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit -> Unit) b;
        def F_sig : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit and Unit) b;
        def F_sum : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Unit or Void) b;
        def F_quot : Bool -> * = \b. either_rect Unit Unit (\_. *) (\_. Void) (\_. Q) b;
        def ok_unit_ty : Bf (e_refl (\_. Bool) bfalse) = ();
        def ok_hole_unit : Bf (e_refl (\_. Bool) bfalse) = _;
        def ok_pi_intro : F_pi (e_refl (\_. Bool) bfalse) = \x. x;
        def ok_pi_elim : (g : F_pi (e_refl (\_. Bool) bfalse)) -> Unit = \g. g ();
        def ok_sig_intro : F_sig (e_refl (\_. Bool) bfalse) = ((), ());
        def ok_sig_elim : (p : F_sig (e_refl (\_. Bool) bfalse)) -> Unit = \p. fst p;
        def ok_sum_intro : F_sum (e_refl (\_. Bool) bfalse) = inl ();
        def ok_quot_intro : F_quot (e_refl (\_. Bool) bfalse) = quot_mk ();
    "#);
}

#[test]
fn pmct_eta_nested_endpoints() {
    let prelude = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def path_subst : (T:Type) -> (a:T) -> (b:T) -> (p:path T a b) -> (M:(T -> *)) -> (v:M a) -> M b = \T a b p M v. p M v;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def bfalse : Bool = inr ();
        def PEq : (A:*) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) =
          \A B f g. (x:A) -> path (B x) (f x) (g x);
        def ExtEqFun : (A:*) -> (B:(A -> *)) -> * = \A B. Quot ((x:A) -> B x) (PEq A B);
        def ext_fun_app : (A:*) -> (B:(A -> *)) -> (q:ExtEqFun A B) -> (x:A) -> B x =
          \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;
        def fext : (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g
          = \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B)
              (quot_sound ((x:A) -> B x) (PEq A B) f g p)
              (\c. path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c))
              (id_path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));
    "#;
    ok(&format!(
        r#"{prelude}
        def ok_nested_qs : (p : path Bool btrue btrue) -> path Bool (quot_sound Bool (\_ _. Unit) (p (\_. Bool) btrue) btrue () (\_. Bool) btrue) btrue =
          \p. id_path Bool btrue;
        def ok_nested_fext : (q : path Bool btrue btrue) -> path Bool (fext Unit (\_. Bool) (\_. q (\_. Bool) btrue) (\_. btrue) (\_. id_path Bool btrue) (\_. Bool) btrue) btrue =
          \q. id_path Bool btrue;
        "#
    ));
    // Negative control: `p : path Bool btrue bfalse` does not collapse endpoints.
    fails(&format!(
        r#"{prelude}
        def bad_nested_qs : (p : path Bool btrue bfalse) -> path Bool (quot_sound Bool (\_ _. Unit) (p (\_. Bool) btrue) btrue () (\_. Bool) btrue) btrue =
          \p. id_path Bool btrue;
        "#
    ));
}

#[test]
fn pmct_eta_unification_with_holes() {
    let prelude = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def Q : * = Quot Unit (\_ _. Unit);
        def e_refl : path Q (quot_mk () : Q) (quot_mk () : Q) = quot_sound Unit (\_ _. Unit) () () ();
    "#;
    ok(&format!(
        r#"{prelude}
        def ok_hole_ctor : Bool =
          let x : Bool = _ in
          let eq : path (Bool or Unit) (e_refl (\_. Bool or Unit) (inl btrue)) (inl x) =
            id_path (Bool or Unit) (e_refl (\_. Bool or Unit) (inl btrue)) in
          x;
        def ok_hole_payload : Bool =
          let x : Bool = _ in
          let eq : path Bool (e_refl (\_. Bool) x) btrue = id_path Bool btrue in
          x;
        def ok_hole_flex_rhs : Bool =
          let x : Bool = _ in
          let eq : path Bool (e_refl (\_. Bool) btrue) x =
            id_path Bool (e_refl (\_. Bool) btrue) in
          x;
        "#
    ));
    // Negative control: unsolved hole in endpoint prevents PMCT eta reduction.
    fails(&format!(
        r#"{prelude}
        def bad_hole_endpoint : Bool =
          let x : Bool = _ in
          let eq : path Bool (quot_sound Bool (\_ _. Unit) x btrue () (\_. Bool) btrue) btrue =
            id_path Bool btrue in
          x;
        "#
    ));
}

#[test]
fn void_irrelevance_holds() {
    let prelude = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> (P a) -> (P b);
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
    "#;
    ok(&format!(
        r#"{prelude}
        def vu : (u:Void) -> (v:Void) -> path Void u v = \u v. id_path Void u;
        def vabs : (v:Void) -> path Void v (absurd Void v) = \v. id_path Void v;
        def vabsA : (A:*) -> (u:Void) -> (v:Void) -> path A (absurd A u) (absurd A v) =
          \A u v. id_path A (absurd A u);
        def vf : (A:*) -> (f:Void -> A) -> (u:Void) -> (v:Void) -> path A (f u) (f v) =
          \A f u v. id_path A (f u);
        def vpair : (p:Void and Void) -> (q:Void and Void) -> path (Void and Void) p q =
          \p q. id_path (Void and Void) p;
        def vpmct : (u:Void) -> (v:Void) -> (p:path Void u v) -> (P:Void -> *) -> (x:P u) -> path (P v) (p P x) x =
          \u v p P x. id_path (P v) x;
        "#
    ));
    // Canonical values of other types remain rejected at `Void`.
    fails("def bad : Void = ();");
    // No `Void`-domain function eta rule is added.
    fails(&format!(
        r#"{prelude}
        def bad : (f:Void -> (Unit or Unit)) -> (g:Void -> (Unit or Unit)) -> path (Void -> (Unit or Unit)) f g =
          \f g. id_path (Void -> (Unit or Unit)) f;
        "#
    ));
    // Irrelevance at `Void` does not collapse distinct canonicals of other types.
    fails(&format!(
        r#"{prelude}
        def bad : (v:Void) -> path (Unit or Unit) (inl () : Unit or Unit) (inr () : Unit or Unit) =
          \v. id_path (Unit or Unit) (inl () : Unit or Unit);
        "#
    ));
}

#[test]
fn funext_beta_examples_rejected_individually() {
    let src = include_str!("../../examples/fail_funext_beta.sig");
    let checker = check_program(src).expect("fail_funext_beta.sig must parse");
    let mut bad_count = 0;
    for d in &checker.decls {
        if d.name.starts_with("bad_") {
            bad_count += 1;
            assert!(
                !d.ok,
                "case '{}' must fail conversion, but checked OK!",
                d.name
            );
            let err = d.error.as_deref().unwrap_or("");
            assert!(
                err.contains(":!"),
                "case '{}' should fail with a conversion mismatch (':!'), got: {err}",
                d.name
            );
        } else {
            assert!(
                d.ok,
                "helper '{}' must check OK, got: {:?}",
                d.name, d.error
            );
        }
    }
    assert_eq!(bad_count, 6, "expected all 6 bad_* cases");
    assert_eq!(checker.rewrites.len(), 1);
    assert!(
        checker.rewrites[0].outcome.is_ok(),
        "expected rewrite happly_fext_prop to be admitted, got: {:?}",
        checker.rewrites[0].outcome
    );
    assert_eq!(checker.rewrite_rules().len(), 1);
}

#[test]
fn rewrite_cpo_higher_order_either_rect_app() {
    let src = format!(
        r#"{RW_PRELUDE}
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
        def ok_app :
          (A:*) -> (B:*) -> (C:*) -> (D:*) ->
          (f:A -> C -> D) -> (g:B -> C -> D) -> (e:A or B) -> (x:C) ->
          path D (either_rect A B (\_. C -> D) f g e x)
                 (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e) =
          \A B C D f g e x. id_path D (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e);
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 1);
    assert_eq!(c.rewrite_rules()[0].proof_name, "either_rect_app");
}

#[test]
fn rewrite_forced_dots_polymorphic_either_eta_and_w_id() {
    let src = format!(
        r#"{RW_PRELUDE}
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
        def either_eta : (A:*) -> (B:*) -> (e:A or B) ->
          path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) e =
          \A B e. either_rect A B
            (\x. path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) x) x)
            (\a. id_path (A or B) (inl a))
            (\b. id_path (A or B) (inr b))
            e;
        rewrite either_eta;
        def ok_either_eta : (A:*) -> (B:*) -> (e:A or B) ->
          path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) e =
          \A B e. id_path (A or B) e;
        def w_id_poly : (A:*) -> (B:A -> *) -> W A B -> W A B =
          \A B w. w_rect A B (\_. W A B) (\a f ih. sup A B a ih) w;
        def w_id_poly_eq : (A:*) -> (B:A -> *) -> (w:W A B) -> path (W A B) (w_id_poly A B w) w =
          \A B w. w_rect A B (\x. path (W A B) (w_id_poly A B x) x)
            (\a f ih. path_subst (B a -> W A B) (\b. w_id_poly A B (f b)) f
              (fext (B a) (W A B) (\b. w_id_poly A B (f b)) f ih)
              (\g. path (W A B) (sup A B a (\b. w_id_poly A B (f b))) (sup A B a g))
              (id_path (W A B) (sup A B a (\b. w_id_poly A B (f b)))))
            w;
        rewrite w_id_poly_eq;
        def ok_w_id_poly : (A:*) -> (B:A -> *) -> (w:W A B) -> path (W A B) (w_id_poly A B w) w =
          \A B w. id_path (W A B) w;
        "#
    );
    let c = ok(&src);
    assert_eq!(c.rewrite_rules().len(), 2);
}

#[test]
fn rewrite_happly_fext_prop_admitted_and_scope_sound() {
    let prelude = r#"
        def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
        def path_subst : (T:*) -> (a:T) -> (b:T) -> path T a b -> (M:(T -> *)) -> M a -> M b = \T a b p M v. p M v;
        def path_symm : (T:*) -> (a:T) -> (b:T) -> path T a b -> path T b a = \T a b p. p (\i. path T i a) (id_path T a);
        def pmct_eta_1 : (T:*) -> (v:T) -> (p:(P:(T -> *)) -> P v -> P v) -> path ((P:(T -> *)) -> P v -> P v) p (\P x. x) = \T v p. id_path ((P:(T -> *)) -> P v -> P v) p;
        def PEq : (A:Type) -> (B:(A -> *)) -> ((f:(x:A) -> B x) -> (g:(x:A) -> B x) -> *) = \A B f g. (x:A) -> path (B x) (f x) (g x);
        def ExtEqFun : (A:Type) -> (B:(A -> *)) -> * = \A B. Quot ((x:A) -> B x) (PEq A B);
        def ext_fun_app : (A:Type) -> (B:(A -> *)) -> (q:ExtEqFun A B) -> (x:A) -> B x = \A B q x. quot_lift ((x:A) -> B x) (PEq A B) (B x) (\f. f x) (\f g pw. pw x) q;
        def fext : (A:Type) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> ((x:A) -> path (B x) (f x) (g x)) -> path ((x:A) -> B x) f g
          = \A B f g p. path_subst (ExtEqFun A B) (quot_mk f : ExtEqFun A B) (quot_mk g : ExtEqFun A B) (quot_sound ((x:A) -> B x) (PEq A B) f g p) (\c. path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)) (ext_fun_app A B c)) (id_path ((x:A) -> B x) (ext_fun_app A B (quot_mk f : ExtEqFun A B)));
        def pmct_q1 : (T:*) -> (a:T) -> (b:T) -> (p1:(P:(T -> *)) -> P a -> P b) -> (Q:(T -> *)) -> Q b -> Q a = \T a b p1 Q qb. p1 (\t. Q t -> Q a) (\qa. qa) qb;
        def pmct_eta_2 : (T:*) -> (a:T) -> (b:T) -> (p1:(P:(T -> *)) -> P a -> P b) -> (p2:(P:(T -> *)) -> P a -> P b) -> path ((P:(T -> *)) -> P a -> P b) p1 p2 =
          \T a b p1 p2.
            fext (T -> *) (\P. P a -> P b) p1 p2
              (\P. fext (P a) (\x. P b) (p1 P) (p2 P)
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
        def happly : (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x) -> path ((x:A) -> B x) f g -> (a:A) -> path (B a) (f a) (g a)
          = \A B f g eq a. eq (\h. path (B a) (f a) (h a)) (id_path (B a) (f a));
        def happly_fext_prop :
          (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
          -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
          -> path (path (B a) (f a) (g a)) (happly A B f g (fext A B f g p) a) (p a)
          = \A B f g p a. pmct_eta_2 (B a) (f a) (g a) (happly A B f g (fext A B f g p) a) (p a);
        rewrite happly_fext_prop;
    "#;
    let c = ok(&format!(
        r#"{prelude}
        def ok_gen :
          (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
          -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
          -> path (path (B a) (f a) (g a)) (happly A B f g (fext A B f g p) a) (p a)
          = \A B f g p a. id_path (path (B a) (f a) (g a)) (p a);
        def Bool : * = Unit or Unit;
        def bnot : Bool -> Bool = \b. either_rect Unit Unit (\_. Bool) (\_. inr ()) (\_. inl ()) b;
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x) (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        def ok_bool_open :
          (b:Bool) -> path (path Bool (bnot (bnot b)) b)
            (happly Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) (fext Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) bnot_bnot) b)
            (bnot_bnot b)
          = \b. id_path (path Bool (bnot (bnot b)) b) (bnot_bnot b);
        def ok_transport :
          (b:Bool) -> (P:(Bool -> *)) -> (x:P (bnot (bnot b)))
          -> path (P b)
               (happly Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) (fext Bool (\_. Bool) (\x. bnot (bnot x)) (\x. x) bnot_bnot) b P x)
               (bnot_bnot b P x)
          = \b P x. id_path (P b) (bnot_bnot b P x);
        "#
    ));
    assert_eq!(c.rewrite_rules().len(), 1);
    // Negative control: wrong motive `\h. path (B a) (h a) (h a)` does NOT falsely rewrite to `p a`.
    fails(&format!(
        r#"{prelude}
        def bad_wrong_motive :
          (A:*) -> (B:(A -> *)) -> (f:(x:A) -> B x) -> (g:(x:A) -> B x)
          -> (p:(x:A) -> path (B x) (f x) (g x)) -> (a:A)
          -> path (B a) (f a) (g a)
          = \A B f g p a.
              path_subst ((x:A) -> B x) f g (fext A B f g p)
                (\h. path (B a) (h a) (h a))
                (id_path (B a) (f a));
        "#
    ));
}

#[test]
fn scheme_projection_preserves_hidden_strict_gap_two() {
    // Hidden intermediate `B` enforces `A < B < C` (i.e. `a + 2 <= c`).
    // Using `A or C` (`Value::Either`, no closure env) ensures `B` does not
    // appear in `ty_v` or `val_v`, so exact projection eliminates `B` from
    // `scheme.vars` while preserving `Rel::Plus(2)`.
    let base = "
        def ReqLt2 : Type =
          let A : Type = Type in
          let B : Type = Type in
          let C : Type = Type in
          let w1 : B = A in
          let w2 : C = B in
          A or C;
    ";
    let c_ok = ok(&format!(
        "{base} def good : ReqLt2 -> (Type0 or Type2) = \\x. x;"
    ));
    // `ReqLt2` has only 3 visible level vars (`ty` sort, `A`, `C`) — `B` is gone!
    assert_eq!(c_ok.gschemes[0].vars.len(), 3, "scheme: {:?}", c_ok.gschemes[0]);
    assert!(
        c_ok.gschemes[0]
            .constraints
            .iter()
            .any(|c| c.rel == crate::levels::Rel::Plus(2)),
        "expected Rel::Plus(2) in projected scheme, got {:?}",
        c_ok.gschemes[0].constraints
    );
    assert!(c_ok.ucons.is_empty(), "ucons must be cleared after def commit");

    // `Type1 or Type2` satisfies `1 < 2` and `2 <= 2`, so ONLY `a + 2 <= c` rejects it!
    for bad_ty in ["Type0 or Type1", "Type1 or Type2"] {
        let c_bad = check_program(&format!(
            "{base} def bad : ReqLt2 -> ({bad_ty}) = \\x. x;"
        ))
        .expect("must parse");
        assert!(!c_bad.decls[1].ok, "{bad_ty} must violate a + 2 <= c");
        assert!(
            c_bad.decls[1]
                .error
                .as_deref()
                .unwrap_or("")
                .contains("universe inconsistency"),
            "expected universe inconsistency for {bad_ty}, got: {:?}",
            c_bad.decls[1].error
        );
    }
}

#[test]
fn scheme_projection_eliminates_dead_vars_and_scales_type_poly_chain() {
    let c = ok("
        def Bool : * = Unit or Unit;
        def Bf : Bool -> * = \\b. either_rect Unit Unit (\\_. *) (\\_. Void) (\\_. Unit) b;
        def WNat : * = W Bool Bf;
        def id (A : Type) (x : A) : A = x;
        def path (T : Type) (a : T) (b : T) : * = (P : T -> *) -> P a -> P b;
        def id_path (T : Type) (x : T) : path T x x = \\P h. h;
        def path_symm (T : Type) (a : T) (b : T) (p : path T a b) : path T b a =
          p (\\z. path T z a) (id_path T a);
        def path_trans (T : Type) (a : T) (b : T) (c : T)
          (p : path T a b) (q : path T b c) : path T a c =
          q (\\z. path T a z) p;
        def comp (A : Type) (B : Type) (C : Type) (g : B -> C) (f : A -> B) (x : A) : C =
          g (f x);
        def use_chain : path Type1 (comp Type0 Type0 Type0 (id Type0) (id Type0) Unit) Unit =
          path_trans Type1
            (comp Type0 Type0 Type0 (id Type0) (id Type0) Unit)
            (id Type0 Unit)
            Unit
            (id_path Type1 Unit)
            (path_symm Type1 Unit Unit (id_path Type1 Unit));
    ");
    // Concrete `*`-only defs have zero scheme vars and zero constraints even after using `W`/`either_rect`.
    for i in 0..3 {
        assert!(
            c.gschemes[i].vars.is_empty() && c.gschemes[i].constraints.is_empty(),
            "def {} should have empty scheme, got {:?}",
            c.gnames[i],
            c.gschemes[i]
        );
    }
    // `id` and `path` have strictly 1 visible var and 0 constraints.
    assert_eq!(c.gschemes[3].vars.len(), 1);
    assert!(c.gschemes[3].constraints.is_empty());
    assert_eq!(c.gschemes[4].vars.len(), 1);
    assert!(c.gschemes[4].constraints.is_empty());
    // `comp` has strictly 3 visible vars (A, B, C) and 0 constraints.
    assert_eq!(c.gschemes[8].vars.len(), 3);
    assert!(c.gschemes[8].constraints.is_empty());
    assert!(c.ucons.is_empty());
}

#[test]
fn rewrite_soundness_rejects_untyped_var_and_circular_forced_dot() {
    use crate::core::{DirectionReject, RewriteReject};

    // 1. Strictly linear `fst (g ())` exploit (`fail_rewrite_untyped_var.sig`):
    //    `g`'s theorem type `Unit -> ((b : Bool) and T b)` is not determined by LHS syntax.
    let c_untyped = check_program(include_str!("../../examples/fail_rewrite_untyped_var.sig"))
        .expect("fail_rewrite_untyped_var.sig must parse");
    assert!(c_untyped.rewrite_rules().is_empty());
    assert_eq!(c_untyped.rewrites.len(), 1);
    assert!(
        matches!(
            c_untyped.rewrites[0].outcome,
            Err(RewriteReject::Unorientable {
                fwd: DirectionReject::UnforcedBinderType(0),
                ..
            })
        ),
        "expected UnforcedBinderType(0), got: {:?}",
        c_untyped.rewrites[0].outcome
    );
    assert!(c_untyped
        .decls
        .iter()
        .find(|d| d.name == "lin_fst")
        .unwrap()
        .ok);
    assert!(!c_untyped
        .decls
        .iter()
        .find(|d| d.name == "eq_fn")
        .unwrap()
        .ok);
    assert!(!c_untyped
        .decls
        .iter()
        .find(|d| d.name == "boom")
        .unwrap()
        .ok);

    // 2. Circular `Pat::Wild` exploit (`fail_rewrite_forced_dot.sig`):
    //    `(\_ _. x)` is no longer forced once `base_ctx` theorem types are removed.
    let c_dot = check_program(include_str!("../../examples/fail_rewrite_forced_dot.sig"))
        .expect("fail_rewrite_forced_dot.sig must parse");
    assert!(c_dot.rewrite_rules().is_empty());
    assert_eq!(c_dot.rewrites.len(), 1);
    assert!(
        matches!(
            c_dot.rewrites[0].outcome,
            Err(RewriteReject::Unorientable {
                fwd: DirectionReject::NonLinearVar(0),
                ..
            })
        ),
        "expected NonLinearVar(0), got: {:?}",
        c_dot.rewrites[0].outcome
    );
    assert!(c_dot
        .decls
        .iter()
        .find(|d| d.name == "exploit_thm")
        .unwrap()
        .ok);
    assert!(!c_dot.decls.iter().find(|d| d.name == "eq_fn").unwrap().ok);
    assert!(!c_dot.decls.iter().find(|d| d.name == "boom").unwrap().ok);
}

#[test]
fn rewrite_wild_eq_guard_blocks_either_eta_subject_reduction_widening() {
    let base_poly = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def either_eta_poly : (A:Type) -> (B:Type) -> (e:A or B) ->
          (P:(A or B) -> *) ->
          P (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) -> P e =
          \A B e. either_rect A B
            (\x. (P:(A or B) -> *) ->
              P (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) x) -> P x)
            (\a P h. h)
            (\b P h. h)
            e;
        rewrite either_eta_poly;
    "#;
    let mut c_poly = ok(&format!(
        r#"{base_poly}
        def ok_star_match : (e : * or *) ->
          path (* or *) (either_rect * * (\_. * or *) (\a. inl a) (\b. inr b) e) e =
          \e. id_path (* or *) e;
        "#
    ));
    assert_eq!(c_poly.rewrite_rules().len(), 1);
    let poly_rule = &c_poly.rewrite_rules()[0];
    assert!(poly_rule.sort_guards.is_empty());
    assert!(!poly_rule.wild_guards.is_empty());
    assert!(!poly_rule.is_unconditional());

    // Widened motive `(\_. Type0 or Type0)` on `e : * or *` is well-typed (since `* <: Type0`),
    // so ONLY `WildEqGuard` stops `either_eta_poly` from reducing it to `e : * or *`.
    let widened_norm = c_poly
        .eval_scratchpad(&super::ScratchpadQuery::Norm(
            "((\\e. either_rect * * (\\_. Type0 or Type0) (\\a. inl a) (\\b. inr b) e) : (* or *) -> (Type0 or Type0))"
                .to_string(),
        ))
        .expect("Norm widened");
    assert!(
        widened_norm
            .value
            .as_deref()
            .is_some_and(|v| v.contains("either_rect")),
        "WildEqGuard must keep widened motive stuck, got: {:?}",
        widened_norm.value
    );

    // If `either_eta_poly` falsely fired on widened motives, both `Type0 or Type0`
    // and `Type1 or Type1` would reduce to `e` and become convertible.
    fails(&format!(
        r#"{base_poly}
        def bad_widened_conv : (e : * or *) ->
          path (Type1 or Type1)
            (either_rect * * (\_. Type0 or Type0) (\a. inl a) (\b. inr b) e)
            (either_rect * * (\_. Type1 or Type1) (\a. inl a) (\b. inr b) e) =
          \e. id_path (Type1 or Type1)
            (either_rect * * (\_. Type0 or Type0) (\a. inl a) (\b. inr b) e);
        "#
    ));

    // Same check for `*`-restricted `either_eta`: carries both `SortFamilyGuard` and `WildEqGuard`.
    let base_star = r#"
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def either_eta : (A:*) -> (B:*) -> (e:A or B) ->
          path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) e) e =
          \A B e. either_rect A B
            (\x. path (A or B) (either_rect A B (\_. A or B) (\a. inl a) (\b. inr b) x) x)
            (\a. id_path (A or B) (inl a))
            (\b. id_path (A or B) (inr b))
            e;
        rewrite either_eta;
    "#;
    let c_star = ok(base_star);
    let star_rule = &c_star.rewrite_rules()[0];
    assert_eq!(star_rule.sort_guards.len(), 2);
    assert!(!star_rule.wild_guards.is_empty());
    assert!(!star_rule.is_unconditional());
    fails(&format!(
        r#"{base_star}
        def bad_star_widened : (e : * or *) ->
          path (Type1 or Type1)
            (either_rect * * (\_. Type0 or Type0) (\a. inl a) (\b. inr b) e)
            (either_rect * * (\_. Type1 or Type1) (\a. inl a) (\b. inr b) e) =
          \e. id_path (Type1 or Type1)
            (either_rect * * (\_. Type0 or Type0) (\a. inl a) (\b. inr b) e);
        "#
    ));
}

#[test]
fn rewrite_sort_family_guard_and_unconditional_classification() {
    // 1. `*`-restricted `either_rect_app` emits 4 `SortFamilyGuard`s and must NOT fire at `Type0`.
    let star_src = r#"
        def Bool : * = Unit or Unit;
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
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
    "#;
    let c_star = ok(&format!(
        r#"{star_src}
        def ok_small :
          (f:Unit -> Unit -> Bool) -> (g:Unit -> Unit -> Bool) -> (e:Unit or Unit) -> (x:Unit) ->
          path Bool (either_rect Unit Unit (\_. Unit -> Bool) f g e x)
                    (either_rect Unit Unit (\_. Bool) (\a. f a x) (\b. g b x) e) =
          \f g e x. id_path Bool (either_rect Unit Unit (\_. Bool) (\a. f a x) (\b. g b x) e);
        "#
    ));
    let r_star = &c_star.rewrite_rules()[0];
    assert_eq!(r_star.sort_guards.len(), 4);
    assert!(r_star.wild_guards.is_empty());
    assert!(!r_star.is_unconditional());

    fails(&format!(
        r#"{star_src}
        def blocked_large_A :
          (f:Type0 -> Unit -> Bool) -> (g:Unit -> Unit -> Bool) -> (e:Type0 or Unit) -> (x:Unit) ->
          path Bool (either_rect Type0 Unit (\_. Unit -> Bool) f g e x)
                    (either_rect Type0 Unit (\_. Bool) (\a. f a x) (\b. g b x) e) =
          \f g e x. id_path Bool (either_rect Type0 Unit (\_. Bool) (\a. f a x) (\b. g b x) e);
        "#
    ));

    // 2. Universe-polymorphic `either_rect_app_poly` (inline Leibniz goal to avoid
    //    `path`'s extra `?p` constraint) has zero guards (unconditional fast path)
    //    and fires at `Type0`.
    let poly_src = r#"
        def Bool : * = Unit or Unit;
        def path : (T:Type) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:Type) -> (v:T) -> path T v v = \T v P h. h;
        def either_rect_app_poly :
          (A:Type) -> (B:Type) -> (C:Type) -> (D:Type) ->
          (f:A -> C -> D) -> (g:B -> C -> D) -> (e:A or B) -> (x:C) ->
          (P:D -> *) ->
          P (either_rect A B (\_. C -> D) f g e x) ->
          P (either_rect A B (\_. D) (\a. f a x) (\b. g b x) e) =
          \A B C D f g e x. either_rect A B
            (\s. (P:D -> *) ->
              P (either_rect A B (\_. C -> D) f g s x) ->
              P (either_rect A B (\_. D) (\a. f a x) (\b. g b x) s))
            (\a P h. h)
            (\b P h. h)
            e;
        rewrite either_rect_app_poly;
        def ok_large_A :
          (f:Type0 -> Unit -> Bool) -> (g:Unit -> Unit -> Bool) -> (e:Type0 or Unit) -> (x:Unit) ->
          path Bool (either_rect Type0 Unit (\_. Unit -> Bool) f g e x)
                    (either_rect Type0 Unit (\_. Bool) (\a. f a x) (\b. g b x) e) =
          \f g e x. id_path Bool (either_rect Type0 Unit (\_. Bool) (\a. f a x) (\b. g b x) e);
    "#;
    let c_poly = ok(poly_src);
    assert_eq!(c_poly.rewrite_rules().len(), 1);
    assert!(c_poly.rewrite_rules()[0].is_unconditional());

    // 3. Monomorphic ground rules (`bnot_bnot`) are unconditional (zero runtime guard overhead).
    let c_mono = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot_bnot : (b:Bool) -> path Bool (bnot (bnot b)) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot (bnot x)) x)
                (\u. id_path Bool (inl u)) (\u. id_path Bool (inr u)) b;
        rewrite bnot_bnot;
        "#
    ));
    assert_eq!(c_mono.rewrite_rules().len(), 1);
    assert!(c_mono.rewrite_rules()[0].is_unconditional());
}

#[test]
fn w_app_respects_declared_domain_codomain_and_ascriptions() {
    // Direct syntactic `W A B` still computes exact `predicative_max` sorts.
    ok(r#"
        def w_small_ok : * = W Unit (\_. Unit);
        def w_large_ok : Type6 = W Unit (\_. Type5);
        def w_nested_ok : * = W (W Unit (\_. Unit)) (\_. Unit);
    "#);

    // Global alias with narrowed domain `Unit -> *` must reject `\_. Type5`.
    fails(
        r#"
        def w_small : (Unit -> *) -> Type0 = W Unit;
        def bad_w_app : Type6 = w_small (\_. Type5);
        "#,
    );

    // Explicit type ascription on `W Unit` must not be discarded by `infer_w_app`.
    fails(r#"def bad_w_ann : Type6 = ((W Unit) : (Unit -> *) -> Type0) (\_. Type5);"#);

    // Annotated `let` binding must enforce its declared domain just like lambda abstraction.
    fails(
        r#"
        def bad_w_let : Type6 = let f : (Unit -> *) -> Type0 = W Unit in f (\_. Type5);
        "#,
    );

    // Contravariant `Pi` domain `(Type5 -> *) -> Type1` on `W *` must reject `* -> *`.
    fails(
        r#"
        def w_sub : (Type5 -> *) -> Type1 = W *;
        def impred : * -> * = \A. (X : *) -> (A -> X) -> X;
        def bad_dom_app : Type1 = w_sub impred;
        "#,
    );

    // Definitionally equal `w1 = W Unit` and `w2 = \b. W Unit b` behave uniformly:
    // neither can accept `\_. Type5` at `(Unit -> *) -> Type0`, and both accept `\_. Unit`.
    ok(r#"
        def path : (A : Type) -> A -> A -> * = \A x y. (P : A -> *) -> P x -> P y;
        def id_path : (A : Type) -> (x : A) -> path A x x = \A x P px. px;
        def w1 : (Unit -> *) -> Type0 = W Unit;
        def w2 : (Unit -> *) -> Type0 = \b. W Unit b;
        def eq_w1_w2 : path ((Unit -> *) -> Type0) w1 w2 = id_path ((Unit -> *) -> Type0) w1;
        def ok1 : Type0 = w1 (\_. Unit);
        def ok2 : Type0 = w2 (\_. Unit);
    "#);
}

#[test]
fn rewrite_rejects_partial_eliminator_lhs_head() {
    use crate::core::DirectionReject;

    let fext_prelude = format!(
        r#"{RW_PRELUDE}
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
        "#
    );

    // 1. Partial `unit_rect` (2 args < 3) theorem typechecks cleanly, but
    //    `rewrite` must reject it as an invalid (under-applied) head rather than
    //    skipping Gate 3A iota-critical-pair checking.
    let c_unit = check_program(&format!(
        r#"{fext_prelude}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot2_id : (b:Bool) -> path Bool (bnot2 b) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot2 x) x)
                (\_. id_path Bool btrue) (\_. id_path Bool bfalse) b;
        def u_partial : path (Unit -> Bool -> Bool) (unit_rect (\_. Bool -> Bool) bnot2) (\_ b. b) =
          fext Unit (Bool -> Bool) (unit_rect (\_. Bool -> Bool) bnot2) (\_ b. b)
            (\u. unit_rect (\x. path (Bool -> Bool) (unit_rect (\_. Bool -> Bool) bnot2 x) (\b. b))
              (fext Bool Bool bnot2 (\b. b) bnot2_id)
              u);
        rewrite u_partial;
        "#
    ))
    .expect("must parse");
    assert!(
        c_unit.decls.iter().all(|d| d.ok),
        "theorem itself must check: {:?}",
        c_unit.decls.iter().filter(|d| !d.ok).collect::<Vec<_>>()
    );
    assert!(matches!(
        c_unit.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::InvalidHead,
            ..
        })
    ));

    // 2. Partial `w_rect` (4 args < 5) theorem also typechecks cleanly, and
    //    `rewrite` must reject it with `InvalidHead` (closing the partial-spine
    //    bypass of `examples/fail_rewrite_iota_cp.sig`).
    let c_w = check_program(&format!(
        r#"{fext_prelude}
        def WTree : * = W Bool (\_. Unit);
        def w_step : (a:Bool) -> (Unit -> WTree) -> (Unit -> WTree) -> WTree =
          \a f ih. sup Bool (\_. Unit) a ih;
        def w_partial : WTree -> WTree = w_rect Bool (\_. Unit) (\_. WTree) w_step;
        def w_id_eq : (w:WTree) -> path WTree (w_partial w) w =
          \w. w_rect Bool (\_. Unit) (\x. path WTree (w_partial x) x)
            (\a f ih. path_subst (Unit -> WTree) (\b. w_partial (f b)) f
              (fext Unit WTree (\b. w_partial (f b)) f ih)
              (\g. path WTree (sup Bool (\_. Unit) a (\b. w_partial (f b))) (sup Bool (\_. Unit) a g))
              (id_path WTree (sup Bool (\_. Unit) a (\b. w_partial (f b)))))
            w;
        def w_partial_eq : path (WTree -> WTree) w_partial (\w. w) =
          fext WTree WTree w_partial (\w. w) w_id_eq;
        rewrite w_partial_eq;
        "#
    ))
    .expect("must parse");
    assert!(
        c_w.decls.iter().all(|d| d.ok),
        "theorem itself must check: {:?}",
        c_w.decls.iter().filter(|d| !d.ok).collect::<Vec<_>>()
    );
    assert!(matches!(
        c_w.rewrites[0].outcome,
        Err(RewriteReject::Unorientable {
            fwd: DirectionReject::InvalidHead,
            ..
        })
    ));
}

#[test]
fn rewrite_gate3b_catches_unary_miller_vs_var_overlap() {
    // Regression for Issue #1: `r1` matches `\_. x` (`Pat::Lam(Pat::Var(x))`) and
    // `r2` matches `\u. f u` (`Pat::Lam(App(Var(f), Local(0)))`) on the same
    // `either_rect` head with non-joinable RHSs (`bnot2` vs `b`). Gate 3B must
    // detect the overlap (`f := \_. x`) and reject `r2` with `NonJoinableRuleCp`.
    let base = format!(
        r#"{RW_PRELUDE}
        def UB : * = Unit or Bool;
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);

        def r1 : (x : UB) -> (g : Unit -> UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\_. x) g (bnot4 b))
            (either_rect Unit Unit (\_. UB) (\_. x) g (bnot2 b)) =
          \x g b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\_. x) g (bnot4 c))
              (either_rect Unit Unit (\_. UB) (\_. x) g (bnot2 c)))
            (\_. id_path UB x)
            (\_. id_path UB (g ()))
            b;

        def r2 : (f : Unit -> UB) -> (g : Unit -> UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\u. f u) g (bnot4 b))
            (either_rect Unit Unit (\_. UB) (\u. f u) g b) =
          \f g b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\u. f u) g (bnot4 c))
              (either_rect Unit Unit (\_. UB) (\u. f u) g c))
            (\_. id_path UB (f ()))
            (\_. id_path UB (g ()))
            b;
        "#
    );

    // Order `r1` then `r2`: `r2` must be rejected by Gate 3B (`f := \_. x`).
    let c12 = check_program(&format!("{base}\nrewrite r1;\nrewrite r2;")).expect("must parse");
    assert!(c12.decls.iter().all(|d| d.ok));
    assert!(c12.rewrites[0].outcome.is_ok());
    assert!(matches!(
        c12.rewrites[1].outcome,
        Err(RewriteReject::NonJoinableRuleCp { .. })
    ));

    // Symmetric non-instance overlap: `s1` has `(\_. x)` left / `(\u. g u)` right,
    // `s2` has `(\u. f u)` left / `(\_. y)` right. Neither rewrites the other's LHS
    // during normalization, yet they overlap at `f := \_. x, g := \_. y` in BOTH orders.
    let sym = format!(
        r#"{RW_PRELUDE}
        def UB : * = Unit or Bool;
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);

        def s1 : (x : UB) -> (g : Unit -> UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\_. x) (\u. g u) (bnot4 b))
            (either_rect Unit Unit (\_. UB) (\_. x) (\u. g u) (bnot2 b)) =
          \x g b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\_. x) (\u. g u) (bnot4 c))
              (either_rect Unit Unit (\_. UB) (\_. x) (\u. g u) (bnot2 c)))
            (\_. id_path UB x)
            (\_. id_path UB (g ()))
            b;

        def s2 : (f : Unit -> UB) -> (y : UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\u. f u) (\_. y) (bnot4 b))
            (either_rect Unit Unit (\_. UB) (\u. f u) (\_. y) b) =
          \f y b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\u. f u) (\_. y) (bnot4 c))
              (either_rect Unit Unit (\_. UB) (\u. f u) (\_. y) c))
            (\_. id_path UB (f ()))
            (\_. id_path UB y)
            b;
        "#
    );
    for order in ["rewrite s1;\nrewrite s2;", "rewrite s2;\nrewrite s1;"] {
        let cs = check_program(&format!("{sym}\n{order}")).expect("must parse");
        assert!(cs.decls.iter().all(|d| d.ok));
        assert!(cs.rewrites[0].outcome.is_ok());
        assert!(
            matches!(
                cs.rewrites[1].outcome,
                Err(RewriteReject::NonJoinableRuleCp { .. })
            ),
            "expected NonJoinableRuleCp for order {order}, got {:?}",
            cs.rewrites[1].outcome
        );
    }

    // Control: when `r1` reduces `bnot2 ~> b` and `r2` reduces `bnot4 ~> b`,
    // the overlap (`f := \_. x`) IS joinable (both reach `... b`), so both pass!
    let c_join = ok(&format!(
        r#"{RW_PRELUDE}
        def UB : * = Unit or Bool;
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);

        def r_small : (x : UB) -> (g : Unit -> UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\_. x) g (bnot2 b))
            (either_rect Unit Unit (\_. UB) (\_. x) g b) =
          \x g b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\_. x) g (bnot2 c))
              (either_rect Unit Unit (\_. UB) (\_. x) g c))
            (\_. id_path UB x)
            (\_. id_path UB (g ()))
            b;

        def r_big : (f : Unit -> UB) -> (g : Unit -> UB) -> (b : Bool) ->
          path UB
            (either_rect Unit Unit (\_. UB) (\u. f u) g (bnot4 b))
            (either_rect Unit Unit (\_. UB) (\u. f u) g b) =
          \f g b. either_rect Unit Unit
            (\c. path UB
              (either_rect Unit Unit (\_. UB) (\u. f u) g (bnot4 c))
              (either_rect Unit Unit (\_. UB) (\u. f u) g c))
            (\_. id_path UB (f ()))
            (\_. id_path UB (g ()))
            b;

        rewrite r_small;
        rewrite r_big;
        "#
    ));
    assert_eq!(c_join.rewrite_rules().len(), 2);
}

#[test]
fn rewrite_gate3b_binder_aware_overlaps_under_pat_local() {
    // Regression for Issue #3 (Option 3B): `r_outer` contains `bnot4 y` under a
    // lambda binder (`Pat::Local(0)`), while `r_inner` rewrites `bnot4 y ~> bnot2 y`.
    // Previously Gate 3B returned `NoOverlap` on `Pat::Local(0)`, letting `r_inner`
    // silently shadow `r_outer` and break δ-subject-reduction.
    let base = format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);

        def r_inner : (y : Bool) -> path Bool (bnot4 y) (bnot2 y) =
          \y. either_rect Unit Unit (\b. path Bool (bnot4 b) (bnot2 b))
            (\_. id_path Bool btrue) (\_. id_path Bool bfalse) y;

        def r_outer : (g : Unit -> Bool -> Bool) -> (b : Bool) ->
          path (Bool -> Bool)
            (either_rect Unit Unit (\_. Bool -> Bool) (\_ y. bnot4 y) g (bnot2 b))
            (either_rect Unit Unit (\_. Bool -> Bool) (\_ y. bnot4 y) g b) =
          \g b. either_rect Unit Unit
            (\x. path (Bool -> Bool)
              (either_rect Unit Unit (\_. Bool -> Bool) (\_ y. bnot4 y) g (bnot2 x))
              (either_rect Unit Unit (\_. Bool -> Bool) (\_ y. bnot4 y) g x))
            (\_. id_path (Bool -> Bool) (\y. bnot4 y))
            (\_. id_path (Bool -> Bool) (g ()))
            b;
        "#
    );

    // Non-joinable binder-nested overlap: `r_inner` must be rejected by Gate 3B.
    let c_rej =
        check_program(&format!("{base}\nrewrite r_outer;\nrewrite r_inner;")).expect("must parse");
    assert!(c_rej.decls.iter().all(|d| d.ok));
    assert!(c_rej.rewrites[0].outcome.is_ok());
    assert!(
        matches!(
            c_rej.rewrites[1].outcome,
            Err(RewriteReject::NonJoinableRuleCp { .. })
        ),
        "expected NonJoinableRuleCp for binder-nested overlap, got {:?}",
        c_rej.rewrites[1].outcome
    );

    // Joinable binder-nested overlap (Option 3B precision): when `r_join` reduces
    // `bnot2 y ~> y`, both branches (`r_outer` at root vs `r_join` inside `\y. bnot4 y`)
    // normalize to `either_rect ... (\_ y. y) g b`, so both rules are cleanly admitted!
    let c_join = ok(&format!(
        r#"{base}
        def r_join : (y : Bool) -> path Bool (bnot2 y) y =
          \y. either_rect Unit Unit (\b. path Bool (bnot2 b) b)
            (\_. id_path Bool btrue) (\_. id_path Bool bfalse) y;
        rewrite r_outer;
        rewrite r_join;
        "#
    ));
    assert_eq!(c_join.rewrite_rules().len(), 2);
}

#[test]
fn rewrite_gate3b_catches_definitional_wild_eq_guard_overlap() {
    // Regression for Issue #6 (Option 6A): `r1` has a forced `Pat::Wild { orig: B }`
    // inside `sup Unit B () h` (matched definitionally via `WildEqGuard`), while `r2`
    // matches `W Unit B1` + `sup Unit B2 () h` where `B1 = \u. path Unit u ()` and
    // `B2 = \u. path Unit () ()` (`B1 ≡ B2` by Unit-eta, but syntactically non-unifiable).
    // Gate 3B must NOT return `NoOverlap` from syntactic unification of `Wild::orig`.
    let c = check_program(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);
        def B1 : Unit -> * = \u. path Unit u ();
        def B2 : Unit -> * = \u. path Unit () ();

        def r2 :
          (f : Unit -> W Unit B1 -> Bool) ->
          (g : Unit -> W Unit B1 -> Bool) ->
          (b : Bool) -> (h : B1 () -> W Unit B1) ->
          path Bool
            (either_rect Unit Unit (\_. W Unit B1 -> Bool) f g (bnot4 b) (sup Unit B2 () h))
            (either_rect Unit Unit (\_. W Unit B1 -> Bool) f g b (sup Unit B2 () h)) =
          \f g b h. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. W Unit B1 -> Bool) f g (bnot4 c) (sup Unit B2 () h))
              (either_rect Unit Unit (\_. W Unit B1 -> Bool) f g c (sup Unit B2 () h)))
            (\_. id_path Bool (f () (sup Unit B2 () h)))
            (\_. id_path Bool (g () (sup Unit B2 () h)))
            b;

        def r1 : (B : Unit -> *) ->
          (f : Unit -> W Unit B -> Bool) ->
          (g : Unit -> W Unit B -> Bool) ->
          (b : Bool) -> (h : B () -> W Unit B) ->
          path Bool
            (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot4 b) (sup Unit B () h))
            (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot2 b) (sup Unit B () h)) =
          \B f g b h. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot4 c) (sup Unit B () h))
              (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot2 c) (sup Unit B () h)))
            (\_. id_path Bool (f () (sup Unit B () h)))
            (\_. id_path Bool (g () (sup Unit B () h)))
            b;

        rewrite r2;
        rewrite r1;
        "#
    ))
    .expect("must parse");
    assert!(c.decls.iter().all(|d| d.ok));
    assert!(c.rewrites[0].outcome.is_ok());
    assert!(
        matches!(
            c.rewrites[1].outcome,
            Err(RewriteReject::NonJoinableRuleCp { .. })
        ),
        "expected NonJoinableRuleCp for definitional WildEqGuard overlap, got {:?}",
        c.rewrites[1].outcome
    );

    // Control: disjoint non-wild heads (`W Unit B` vs `W Bool B`) with forced
    // `Pat::Wild` still separate cleanly as `NoOverlap`.
    let c_disjoint = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);

        def r_u : (B : Unit -> *) ->
          (f : Unit -> W Unit B -> Bool) ->
          (g : Unit -> W Unit B -> Bool) ->
          (b : Bool) -> (h : B () -> W Unit B) ->
          path Bool
            (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot4 b) (sup Unit B () h))
            (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot2 b) (sup Unit B () h)) =
          \B f g b h. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot4 c) (sup Unit B () h))
              (either_rect Unit Unit (\_. W Unit B -> Bool) f g (bnot2 c) (sup Unit B () h)))
            (\_. id_path Bool (f () (sup Unit B () h)))
            (\_. id_path Bool (g () (sup Unit B () h)))
            b;

        def r_b : (B : Bool -> *) ->
          (f : Unit -> W Bool B -> Bool) ->
          (g : Unit -> W Bool B -> Bool) ->
          (b : Bool) -> (a : Bool) -> (h : B a -> W Bool B) ->
          path Bool
            (either_rect Unit Unit (\_. W Bool B -> Bool) f g (bnot4 b) (sup Bool B a h))
            (either_rect Unit Unit (\_. W Bool B -> Bool) f g b (sup Bool B a h)) =
          \B f g b a h. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. W Bool B -> Bool) f g (bnot4 c) (sup Bool B a h))
              (either_rect Unit Unit (\_. W Bool B -> Bool) f g c (sup Bool B a h)))
            (\_. id_path Bool (f () (sup Bool B a h)))
            (\_. id_path Bool (g () (sup Bool B a h)))
            b;

        rewrite r_u;
        rewrite r_b;
        "#
    ));
    assert_eq!(c_disjoint.rewrite_rules().len(), 2);
}

#[test]
fn rewrite_preserves_congruence_under_unit_sigma_void_and_pmct_eta() {
    // 4A. Unit-eta: single unconditional rule matching `()` also matches neutral `u : Unit`,
    //     preserving β/δ subject reduction while keeping the rule unconditional.
    let c4a = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def r_unit : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) -> (b : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 b) ())
            (either_rect Unit Unit (\_. Unit -> Bool) f g b ()) =
          \f g b. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 x) ())
              (either_rect Unit Unit (\_. Unit -> Bool) f g x ()))
            (\_. id_path Bool (f () ()))
            (\_. id_path Bool (g () ()))
            b;
        rewrite r_unit;

        def F : (Unit -> Unit -> Bool) -> (Unit -> Unit -> Bool) -> Bool -> Unit -> Bool =
          \f g b u. either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 b) u;
        def G : (Unit -> Unit -> Bool) -> (Unit -> Unit -> Bool) -> Bool -> Unit -> Bool =
          \f g b u. either_rect Unit Unit (\_. Unit -> Bool) f g b u;
        def sr4a_reduct : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) ->
          (b : Bool) -> (u : Unit) -> path Bool (F f g b u) (G f g b u) =
          \f g b u. id_path Bool (G f g b ());
        "#
    ));
    assert_eq!(c4a.rewrite_rules().len(), 1);
    assert!(c4a.rewrite_rules()[0].is_unconditional());

    // 4B. Sigma-eta: single rule matching `(x, y)` also matches neutral `p : Bool and Bool`,
    //     preserving β/δ subject reduction while keeping the rule unconditional.
    let c4b = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def P2 : * = Bool and Bool;
        def r_pair : (f : Unit -> P2 -> Bool) -> (g : Unit -> P2 -> Bool) ->
          (b : Bool) -> (x : Bool) -> (y : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot2 b) (x, y))
            (either_rect Unit Unit (\_. P2 -> Bool) f g b (x, y)) =
          \f g b x y. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot2 c) (x, y))
              (either_rect Unit Unit (\_. P2 -> Bool) f g c (x, y)))
            (\_. id_path Bool (f () (x, y)))
            (\_. id_path Bool (g () (x, y)))
            b;
        rewrite r_pair;

        def F : (Unit -> P2 -> Bool) -> (Unit -> P2 -> Bool) -> Bool -> P2 -> Bool =
          \f g b p. either_rect Unit Unit (\_. P2 -> Bool) f g (bnot2 b) p;
        def G : (Unit -> P2 -> Bool) -> (Unit -> P2 -> Bool) -> Bool -> P2 -> Bool =
          \f g b p. either_rect Unit Unit (\_. P2 -> Bool) f g b p;
        def sr4b_reduct : (f : Unit -> P2 -> Bool) -> (g : Unit -> P2 -> Bool) ->
          (b : Bool) -> (p : P2) -> path Bool (F f g b p) (G f g b p) =
          \f g b p. id_path Bool (G f g b (fst p, snd p));
        "#
    ));
    assert_eq!(c4b.rewrite_rules().len(), 1);
    assert!(c4b.rewrite_rules()[0].is_unconditional());

    // 4C. Void-irrelevance: single rule matching `absurd Void v` is lifted into a
    //     guarded `WildEqGuard` with `EtaBind::MatchedVal`, so it matches neutral `v : Void`
    //     and preserves β/δ subject reduction.
    let c4c = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def r_void : (f : Unit -> Void -> Bool) -> (g : Unit -> Void -> Bool) ->
          (b : Bool) -> (v : Void) ->
          path Bool
            (either_rect Unit Unit (\_. Void -> Bool) f g (bnot2 b) (absurd Void v))
            (either_rect Unit Unit (\_. Void -> Bool) f g b (absurd Void v)) =
          \f g b v. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. Void -> Bool) f g (bnot2 x) (absurd Void v))
              (either_rect Unit Unit (\_. Void -> Bool) f g x (absurd Void v)))
            (\_. id_path Bool (f () (absurd Void v)))
            (\_. id_path Bool (g () (absurd Void v)))
            b;
        rewrite r_void;

        def F : (Unit -> Void -> Bool) -> (Unit -> Void -> Bool) -> Bool -> Void -> Bool =
          \f g b v. either_rect Unit Unit (\_. Void -> Bool) f g (bnot2 b) v;
        def G : (Unit -> Void -> Bool) -> (Unit -> Void -> Bool) -> Bool -> Void -> Bool =
          \f g b v. either_rect Unit Unit (\_. Void -> Bool) f g b v;
        def sr4c_reduct : (f : Unit -> Void -> Bool) -> (g : Unit -> Void -> Bool) ->
          (b : Bool) -> (v : Void) -> path Bool (F f g b v) (G f g b v) =
          \f g b v. id_path Bool (G f g b (absurd Void v));
        "#
    ));
    assert_eq!(c4c.rewrite_rules().len(), 1);
    assert!(!c4c.rewrite_rules()[0].is_unconditional());

    // 4D. PMCT-eta: single rule matching `\P x. x` at `IdU` is lifted into a guarded
    //     `WildEqGuard`, so it matches neutral `p : IdU` and preserves β/δ subject reduction.
    let c4d = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def IdU : * = (P : Unit -> *) -> P () -> P ();
        def r_pmct : (f : Unit -> IdU -> Bool) -> (g : Unit -> IdU -> Bool) -> (b : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. IdU -> Bool) f g (bnot2 b) (\P x. x))
            (either_rect Unit Unit (\_. IdU -> Bool) f g b (\P x. x)) =
          \f g b. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. IdU -> Bool) f g (bnot2 x) (\P x. x))
              (either_rect Unit Unit (\_. IdU -> Bool) f g x (\P x. x)))
            (\_. id_path Bool (f () (\P x. x)))
            (\_. id_path Bool (g () (\P x. x)))
            b;
        rewrite r_pmct;

        def F : (Unit -> IdU -> Bool) -> (Unit -> IdU -> Bool) -> Bool -> IdU -> Bool =
          \f g b p. either_rect Unit Unit (\_. IdU -> Bool) f g (bnot2 b) p;
        def G : (Unit -> IdU -> Bool) -> (Unit -> IdU -> Bool) -> Bool -> IdU -> Bool =
          \f g b p. either_rect Unit Unit (\_. IdU -> Bool) f g b p;
        def sr4d_reduct : (f : Unit -> IdU -> Bool) -> (g : Unit -> IdU -> Bool) ->
          (b : Bool) -> (p : IdU) -> path Bool (F f g b p) (G f g b p) =
          \f g b p. id_path Bool (G f g b (\P x. x));
        "#
    ));
    assert_eq!(c4d.rewrite_rules().len(), 1);
    assert!(!c4d.rewrite_rules()[0].is_unconditional());

    // 4E. Non-recoverable variable trapped inside an irrelevant `Unit` subpattern
    //     (`c : Bool` inside `either_rect ... (\_. Unit) ... c`) must be rejected.
    let c_unrec = check_program(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def r_bad_unit : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) ->
          (b : Bool) -> (c : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 b)
              (either_rect Unit Unit (\_. Unit) (\_. ()) (\_. ()) c))
            (either_rect Unit Unit (\_. Unit -> Bool) f g b
              (either_rect Unit Unit (\_. Unit) (\_. ()) (\_. ()) c)) =
          \f g b c. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 x)
                (either_rect Unit Unit (\_. Unit) (\_. ()) (\_. ()) c))
              (either_rect Unit Unit (\_. Unit -> Bool) f g x
                (either_rect Unit Unit (\_. Unit) (\_. ()) (\_. ()) c)))
            (\_. id_path Bool (f () ()))
            (\_. id_path Bool (g () ()))
            b;
        rewrite r_bad_unit;
        "#
    ))
    .expect("must parse");
    assert!(c_unrec.decls.iter().all(|d| d.ok));
    assert!(c_unrec.rewrites[0].outcome.is_err());

    // 4F. Gate 3B overlap between `Pat::Pair` and a forced `Sigma`-typed neutral
    //     (`absurd P2 v` has type `P2`, zero iota CPs, and doesn't rewrite `(x, y)`,
    //     yet `r_pair` matches `absurd P2 v` via Sigma-eta) is caught as `NonJoinableRuleCp`.
    let c_pair_cp = check_program(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot4 : Bool -> Bool = \b. bnot2 (bnot2 b);
        def P2 : * = Bool and Bool;
        def r_neutral : (f : Unit -> P2 -> Bool) -> (g : Unit -> P2 -> Bool) ->
          (b : Bool) -> (v : Void) ->
          path Bool
            (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot4 b) (absurd P2 v))
            (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot2 b) (absurd P2 v)) =
          \f g b v. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot4 x) (absurd P2 v))
              (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot2 x) (absurd P2 v)))
            (\_. id_path Bool (f () (absurd P2 v)))
            (\_. id_path Bool (g () (absurd P2 v)))
            b;
        def r_pair : (f : Unit -> P2 -> Bool) -> (g : Unit -> P2 -> Bool) ->
          (b : Bool) -> (x : Bool) -> (y : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot4 b) (x, y))
            (either_rect Unit Unit (\_. P2 -> Bool) f g b (x, y)) =
          \f g b x y. either_rect Unit Unit
            (\c. path Bool
              (either_rect Unit Unit (\_. P2 -> Bool) f g (bnot4 c) (x, y))
              (either_rect Unit Unit (\_. P2 -> Bool) f g c (x, y)))
            (\_. id_path Bool (f () (x, y)))
            (\_. id_path Bool (g () (x, y)))
            b;
        rewrite r_neutral;
        rewrite r_pair;
        "#
    ))
    .expect("must parse");
    assert!(c_pair_cp.decls.iter().all(|d| d.ok));
    assert!(c_pair_cp.rewrites[0].outcome.is_ok());
    assert!(
        matches!(
            c_pair_cp.rewrites[1].outcome,
            Err(RewriteReject::NonJoinableRuleCp { .. })
        ),
        "expected NonJoinableRuleCp for Pair vs Sigma neutral overlap, got {:?}",
        c_pair_cp.rewrites[1].outcome
    );

    // 4G. Stuck PMCT-eta redex `p (\_. Bool) btrue` inside a non-irrelevant LHS
    //     position must be rejected (`ContainsRedex`) instead of breaking congruence
    //     against `btrue`.
    let c_pmct_redex = check_program(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def IdU : * = (P : Unit -> *) -> P () -> P ();
        def r_pmct_redex : (f : Unit -> Bool -> Bool) -> (g : Unit -> Bool -> Bool) ->
          (b : Bool) -> (p : IdU) ->
          path Bool
            (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 b) (p (\_. Bool) btrue))
            (either_rect Unit Unit (\_. Bool -> Bool) f g b (p (\_. Bool) btrue)) =
          \f g b p. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 x) (p (\_. Bool) btrue))
              (either_rect Unit Unit (\_. Bool -> Bool) f g x (p (\_. Bool) btrue)))
            (\_. id_path Bool (f () btrue))
            (\_. id_path Bool (g () btrue))
            b;
        rewrite r_pmct_redex;
        "#
    ))
    .expect("must parse");
    assert!(c_pmct_redex.decls.iter().all(|d| d.ok));
    assert!(c_pmct_redex.rewrites[0].outcome.is_err());

    // 4H. Compound `Unit`-typed subterm (`unit_rect (\_. Unit) () u`) is lifted
    //     into a guarded `WildEqGuard` with `EtaBind::UnitPt`, matching both `()`
    //     and neutral `u : Unit` congruently.
    let c_unit_compound = ok(&format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def r_unit_c : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) ->
          (b : Bool) -> (u : Unit) ->
          path Bool
            (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 b) (unit_rect (\_. Unit) () u))
            (either_rect Unit Unit (\_. Unit -> Bool) f g b (unit_rect (\_. Unit) () u)) =
          \f g b u. either_rect Unit Unit
            (\x. path Bool
              (either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 x) (unit_rect (\_. Unit) () u))
              (either_rect Unit Unit (\_. Unit -> Bool) f g x (unit_rect (\_. Unit) () u)))
            (\_. id_path Bool (f () ()))
            (\_. id_path Bool (g () ()))
            b;
        rewrite r_unit_c;

        def F : (Unit -> Unit -> Bool) -> (Unit -> Unit -> Bool) -> Bool -> Unit -> Bool =
          \f g b u. either_rect Unit Unit (\_. Unit -> Bool) f g (bnot2 b) u;
        def G : (Unit -> Unit -> Bool) -> (Unit -> Unit -> Bool) -> Bool -> Unit -> Bool =
          \f g b u. either_rect Unit Unit (\_. Unit -> Bool) f g b u;
        def sr4h_pt : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) -> (b : Bool) ->
          path Bool (F f g b ()) (G f g b ()) =
          \f g b. id_path Bool (G f g b ());
        def sr4h_var : (f : Unit -> Unit -> Bool) -> (g : Unit -> Unit -> Bool) ->
          (b : Bool) -> (u : Unit) -> path Bool (F f g b u) (G f g b u) =
          \f g b u. id_path Bool (G f g b u);
        "#
    ));
    assert_eq!(c_unit_compound.rewrite_rules().len(), 1);
    assert!(!c_unit_compound.rewrite_rules()[0].is_unconditional());
}

#[test]
fn unify_none_type_requires_compatible_head_types() {
    // Regression: `unify_inner_body`'s `ty = None` arm previously synthesized only
    // `wa`'s type and passed it to `conv_at`, letting PMCT eta (or Unit/Void
    // irrelevance) equate rigid heads of incompatible types and derive `Void`.
    fails(
        r#"
        def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;

        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def bfalse : Bool = inr ();

        def exploit :
          (g1 : (b : Bool) -> (P : Bool -> *) -> P b -> P b) ->
          (g2 : (b : Bool) -> (P : Bool -> *) -> Bool -> Bool) ->
          path Bool (g1 btrue (\_. Bool) btrue) (g2 btrue (\_. Bool) btrue) =
          \g1 g2.
            let x : Bool = _ in
            (id_path Bool (g1 x (\_. Bool) btrue)
              : path Bool (g1 x (\_. Bool) btrue) (g2 btrue (\_. Bool) btrue));

        def btrue_eq_bfalse : path Bool btrue bfalse =
          exploit (\b P x. x) (\b P x. bfalse);

        def boom : Void =
          btrue_eq_bfalse (\b. either_rect Unit Unit (\_. *) (\_. Unit) (\_. Void) b) ();
        "#,
    );

    // Symmetric order (non-PMCT `g2` on LHS, PMCT `g1` on RHS) must also fail.
    fails(
        r#"
        def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();

        def exploit_rev :
          (g1 : (b : Bool) -> (P : Bool -> *) -> P b -> P b) ->
          (g2 : (b : Bool) -> (P : Bool -> *) -> Bool -> Bool) ->
          path Bool (g2 btrue (\_. Bool) btrue) (g1 btrue (\_. Bool) btrue) =
          \g1 g2.
            let x : Bool = _ in
            (id_path Bool (g2 btrue (\_. Bool) btrue)
              : path Bool (g2 btrue (\_. Bool) btrue) (g1 x (\_. Bool) btrue));
        "#,
    );

    // Same untyped `None` path through `Snd` projection of mismatched Sigma types.
    fails(
        r#"
        def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();

        def exploit_snd :
          (p1 : Unit and ((b : Bool) -> (P : Bool -> *) -> P b -> P b)) ->
          (p2 : Unit and ((b : Bool) -> (P : Bool -> *) -> Bool -> Bool)) ->
          path Bool (snd p1 btrue (\_. Bool) btrue) (snd p2 btrue (\_. Bool) btrue) =
          \p1 p2.
            let x : Bool = _ in
            (id_path Bool (snd p1 x (\_. Bool) btrue)
              : path Bool (snd p1 x (\_. Bool) btrue) (snd p2 btrue (\_. Bool) btrue));
        "#,
    );

    // Direct `unify_inner(..., None)` check: `u : Unit` and `b : Bool` (or `f1 : Bool -> Unit`
    // and `f2 : Bool -> Bool`) must never unify via Unit-eta without matching types.
    let mut c = Checker::new();
    let mut ctx = Ctx::default();
    let bool_ty = Value::Either(
        std::sync::Arc::new(Value::Prim(Prim::Unit)),
        std::sync::Arc::new(Value::Prim(Prim::Unit)),
    );
    let f1_ty = Value::Pi {
        name: "_".to_string(),
        dom: std::sync::Arc::new(bool_ty.clone()),
        cod: Closure::new(crate::core::Env::new(), Core::Prim(Prim::Unit)),
    };
    let f2_ty = Value::Pi {
        name: "_".to_string(),
        dom: std::sync::Arc::new(bool_ty.clone()),
        cod: Closure::new(
            crate::core::Env::new(),
            Core::Either(
                Box::new(Core::Prim(Prim::Unit)),
                Box::new(Core::Prim(Prim::Unit)),
            ),
        ),
    };
    ctx.push_named("f1", f1_ty, Value::Var(0));
    ctx.push_named("f2", f2_ty, Value::Var(1));
    assert_eq!(
        c.unify_inner(&Value::Var(0), &Value::Var(1), None, &ctx, 2)
            .unwrap(),
        UOut::Mismatch
    );

    // Positive control: two distinct neutrals that genuinely share the same PMCT type
    // still unify cleanly through `unify_inner(..., None)` when a hole appears in a
    // trailing argument position.
    ok(r#"
        def path : (T:*) -> (a:T) -> (b:T) -> * = \T a b. (P:(T -> *)) -> P a -> P b;
        def id_path : (T:*) -> (v:T) -> path T v v = \T v P h. h;
        def Bool : * = Unit or Unit;
        def btrue : Bool = inl ();
        def IdT : * = (P : Bool -> *) -> P btrue -> P btrue;

        def same_pmct_ok :
          (h : IdT -> Bool -> Bool) ->
          (g1 : IdT) ->
          (g2 : IdT) ->
          path Bool (h g1 btrue) (h g2 btrue) =
          \h g1 g2.
            let x : Bool = _ in
            (id_path Bool (h g1 x) : path Bool (h g1 x) (h g2 btrue));
    "#);
}

#[test]
fn rewrite_gate3a_checks_quot_sound_scrutinee_and_pmct_critical_pairs() {
    let base = format!(
        r#"{RW_PRELUDE}
        def bnot2 : Bool -> Bool = \b. bnot (bnot b);
        def bnot2_id : (b:Bool) -> path Bool (bnot2 b) b =
          \b. either_rect Unit Unit (\x. path Bool (bnot2 x) x)
                (\_. id_path Bool btrue) (\_. id_path Bool bfalse) b;
        "#
    );

    // 1. `quot_sound` transport used as an `either_rect` scrutinee: collapses to `btrue`
    //    via PMCT-eta when `a := b`, reducing the LHS to `bnot2 c` (!≡ `c`). Must fail Gate 3A.
    let c_scrut = check_program(&format!(
        r#"{base}
        def r_qs_iota :
          (A : *) -> (R : A -> A -> *) -> (a : A) -> (b : A) -> (h : R a b) -> (c : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. Bool -> Bool) (\_. bnot2) (\_. bnot2)
              (quot_sound A R a b h (\_. Bool) btrue) c)
            c =
          \A R a b h c.
            either_rect Unit Unit
              (\z. path Bool (either_rect Unit Unit (\_. Bool -> Bool) (\_. bnot2) (\_. bnot2) z c) c)
              (\_. bnot2_id c)
              (\_. bnot2_id c)
              (quot_sound A R a b h (\_. Bool) btrue);
        rewrite r_qs_iota;
        "#
    ))
    .expect("must parse");
    assert!(c_scrut.decls.iter().all(|d| d.ok));
    assert!(
        matches!(
            c_scrut.rewrites[0].outcome,
            Err(RewriteReject::NonJoinableIotaCp { .. })
        ),
        "expected NonJoinableIotaCp for quot_sound scrutinee, got {:?}",
        c_scrut.rewrites[0].outcome
    );

    // 2. Non-scrutinee `quot_sound` transport in LHS: when `a := b`, `quot_sound A R a a h (\_. Bool) x`
    //    collapses to `x` via PMCT-eta so the rule stops matching `either_rect ... (bnot2 c) x`,
    //    failing to join with `either_rect ... c x`. Must fail Gate 3A.
    let c_arg = check_program(&format!(
        r#"{base}
        def r_qs_arg :
          (f : Unit -> Bool -> Bool) -> (g : Unit -> Bool -> Bool) ->
          (A : *) -> (R : A -> A -> *) -> (a : A) -> (b : A) -> (h : R a b) ->
          (x : Bool) -> (c : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 c)
              (quot_sound A R a b h (\_. Bool) x))
            (either_rect Unit Unit (\_. Bool -> Bool) f g c
              (quot_sound A R a b h (\_. Bool) x)) =
          \f g A R a b h x c.
            either_rect Unit Unit
              (\z. path Bool
                (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 z)
                  (quot_sound A R a b h (\_. Bool) x))
                (either_rect Unit Unit (\_. Bool -> Bool) f g z
                  (quot_sound A R a b h (\_. Bool) x)))
              (\_. id_path Bool (f () (quot_sound A R a b h (\_. Bool) x)))
              (\_. id_path Bool (g () (quot_sound A R a b h (\_. Bool) x)))
              c;
        rewrite r_qs_arg;
        "#
    ))
    .expect("must parse");
    assert!(c_arg.decls.iter().all(|d| d.ok));
    assert!(
        matches!(
            c_arg.rewrites[0].outcome,
            Err(RewriteReject::NonJoinableIotaCp { .. })
        ),
        "expected NonJoinableIotaCp for non-joinable quot_sound PMCT CP, got {:?}",
        c_arg.rewrites[0].outcome
    );

    // 3. Positive control: `quot_sound` with provably-apart endpoints (`btrue` vs `bfalse`)
    //    can never trigger PMCT-eta, so a rule matching it in a non-scrutinee arg is admitted.
    let c_apart = ok(&format!(
        r#"{base}
        def r_qs_apart :
          (f : Unit -> Bool -> Bool) -> (g : Unit -> Bool -> Bool) ->
          (x : Bool) -> (c : Bool) ->
          path Bool
            (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 c)
              (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x))
            (either_rect Unit Unit (\_. Bool -> Bool) f g c
              (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x)) =
          \f g x c.
            either_rect Unit Unit
              (\z. path Bool
                (either_rect Unit Unit (\_. Bool -> Bool) f g (bnot2 z)
                  (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x))
                (either_rect Unit Unit (\_. Bool -> Bool) f g z
                  (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x)))
              (\_. id_path Bool (f () (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x)))
              (\_. id_path Bool (g () (quot_sound Bool (\_ _. Unit) btrue bfalse () (\_. Bool) x)))
              c;
        rewrite r_qs_apart;
        "#
    ));
    assert_eq!(c_apart.rewrite_rules().len(), 1);
}
