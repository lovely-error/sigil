use super::*;
use crate::levels::Level;
use std::collections::HashMap;
use std::sync::Arc;

fn conv_type_closed(
    level: usize,
    a: &Value,
    b: &Value,
    var_types: &mut Vec<Option<Value>>,
    globals: &GlobalVals,
) -> bool {
    let mut fuel = FUEL_LIMIT;
    let mut ucs = Vec::new();
    ConvCtx::closed(globals, &mut fuel, &mut ucs, true)
        .conv_type(level, a, b, var_types, 0)
        .unwrap()
}

fn conv_at_closed(
    level: usize,
    a: &Value,
    b: &Value,
    ty: &Value,
    var_types: &mut Vec<Option<Value>>,
    globals: &GlobalVals,
) -> bool {
    let mut fuel = FUEL_LIMIT;
    let mut ucs = Vec::new();
    ConvCtx::closed(globals, &mut fuel, &mut ucs, true)
        .conv_at(level, a, b, ty, var_types, 0)
        .unwrap()
}

fn elim_redex_closed(
    fun: &Value,
    arg: &Value,
    globals: &GlobalVals,
    fuel: &mut u32,
) -> Result<Option<Value>, EvalError> {
    EvalCtx::new(globals, &no_metas, fuel).elim_redex(fun, arg, EVAL_DEPTH_LIMIT)
}

fn beta_reduces() {
    // (\x. x) * == *
    let globals = GlobalVals::new();
    let lam = Core::Lam {
        name: "x".into(),
        body: Arc::new(Core::Bound(0)),
    };
    let app = Core::app(lam, Core::Sort(Sort::Star));
    let empty = Env::new();
    let v = eval(&app, &empty, &globals).unwrap();
    let mut fuel = FUEL_LIMIT;
    let w = whnf(&v, &globals, &mut fuel).unwrap();
    assert!(matches!(w, Value::Sort(Sort::Star)));
}

#[test]
fn beta() {
    beta_reduces();
}

#[test]
fn eta_conv_holds() {
    // \x. f x === f  (eta, type-directed at `Void -> Void`)
    let globals = GlobalVals::new();
    let f = Env::from(vec![Value::Var(0)]);
    let lam_core = Core::Lam {
        name: "x".into(),
        body: Arc::new(Core::App(
            Box::new(Core::Bound(1)),
            Box::new(Core::Bound(0)),
        )),
    };
    let lam_v = eval(&lam_core, &f, &globals).unwrap();
    let f_v = Value::Var(0);
    let fn_ty = Value::Pi {
        name: "_".into(),
        dom: Arc::new(Value::Prim(Prim::Void)),
        cod: Closure::new(Env::new(), Core::Prim(Prim::Void)),
    };
    let mut var_types = vec![Some(fn_ty.clone())];
    assert!(conv_at_closed(
        1,
        &lam_v,
        &f_v,
        &fn_ty,
        &mut var_types,
        &globals
    ));
}

#[test]
fn level_subst_renames_vars() {
    // `Type(?3)` under `[?3 := Type(?7)]` becomes `Type(?7)`; concrete
    // levels and `*` are untouched; instance entries map too.
    let mut m = HashMap::new();
    m.insert(3u32, Level::Var(7));
    let v = Value::Pi {
        name: "A".to_string(),
        dom: Arc::new(Value::Sort(Sort::Type(Level::Var(3)))),
        cod: Closure::new(
            Env::from(vec![Value::Sort(Sort::Star)]),
            Core::Sort(Sort::Type(Level::Var(3))),
        ),
    };
    let out = subst_level_value(&v, &m);
    match out {
        Value::Pi { dom, cod, .. } => {
            assert!(matches!(*dom, Value::Sort(Sort::Type(Level::Var(7)))));
            assert!(matches!(*cod.term, Core::Sort(Sort::Type(Level::Var(7)))));
            // Closure env walked as well (`*` untouched).
            assert!(matches!(cod.env.get(0), Some(Value::Sort(Sort::Star))));
        }
        _ => panic!("expected Pi"),
    }
    let g = Value::Global(2, vec![Level::Var(3), Level::Const(1)]);
    match subst_level_value(&g, &m) {
        Value::Global(2, inst) => {
            assert_eq!(inst, vec![Level::Var(7), Level::Const(1)]);
        }
        _ => panic!("expected Global"),
    }
}

#[test]
fn level_vars_collected_once() {
    // Collector finds variables in types, closure envs, and instances —
    // deduplicated, in first-seen order.
    let v = Value::App(
        Arc::new(Value::Global(0, vec![Level::Var(9)])),
        Arc::new(Value::Sort(Sort::Type(Level::Var(4)))),
    );
    let mut out = Vec::new();
    level_vars_value(&v, &mut out);
    assert_eq!(out, vec![9, 4]);
    let mut out2 = Vec::new();
    level_vars_core(&Core::Sort(Sort::Star), &mut out2);
    assert!(out2.is_empty());
}

#[test]
fn unit_eta_conv() {
    // Definitional uniqueness of `()` at type `Unit`: converts with
    // neutrals, never with canonical intros of other types, sorts, or
    // type formers; and lambdas never convert with non-functions.
    let globals = GlobalVals::new();
    let t = |a: &Value, b: &Value| {
        conv_at_closed(0, a, b, &Value::Prim(Prim::Unit), &mut Vec::new(), &globals)
    };
    let pt = Value::Prim(Prim::Pt);
    // Neutrals: equal (both directions) at type `Unit`.
    assert!(t(&pt, &Value::Var(0)));
    assert!(t(&Value::Var(0), &pt));
    assert!(t(
        &pt,
        &Value::App(Arc::new(Value::Var(0)), Arc::new(Value::Var(1)))
    ));
    assert!(t(&pt, &Value::Global(3, vec![])));
    // Canonical others: unequal.
    assert!(!t(&pt, &Value::Inl(Arc::new(Value::Var(0)))));
    assert!(!t(
        &pt,
        &Value::Pair(
            Arc::new(Value::Prim(Prim::Pt)),
            Arc::new(Value::Prim(Prim::Pt))
        )
    ));
    assert!(!t(&pt, &Value::Sort(Sort::Star)));
    assert!(!t(&pt, &Value::Prim(Prim::Void)));
    assert!(!t(&pt, &Value::Prim(Prim::Unit)));
    // Previously over-identified untyped `Lam` vs `Void`/`Pt`: now rejected at every type.
    let lam_pt = eval(
        &Core::Lam {
            name: "_".into(),
            body: Arc::new(Core::Prim(Prim::Pt)),
        },
        &Env::new(),
        &globals,
    )
    .unwrap();
    let pi_unit = Value::Pi {
        name: "_".into(),
        dom: Arc::new(Value::Prim(Prim::Unit)),
        cod: Closure::new(Env::new(), Core::Prim(Prim::Unit)),
    };
    assert!(!t(&lam_pt, &Value::Prim(Prim::Void)));
    assert!(!t(&lam_pt, &Value::Prim(Prim::Pt)));
    assert!(!conv_at_closed(
        0,
        &lam_pt,
        &Value::Prim(Prim::Void),
        &pi_unit,
        &mut Vec::new(),
        &globals
    ));
    assert!(!conv_at_closed(
        0,
        &lam_pt,
        &Value::Prim(Prim::Pt),
        &pi_unit,
        &mut Vec::new(),
        &globals
    ));
    assert!(!conv_type_closed(
        0,
        &lam_pt,
        &Value::Prim(Prim::Void),
        &mut Vec::new(),
        &globals
    ));
}

#[test]
fn sorts_not_equal() {
    let globals = GlobalVals::new();
    // Distinct concrete levels never convert ...
    assert!(!conv_type_closed(
        0,
        &Value::Sort(Sort::Type(Level::Const(0))),
        &Value::Sort(Sort::Type(Level::Const(1))),
        &mut Vec::new(),
        &globals,
    ));
    // ... and nothing lifts down into `*` ...
    assert!(!conv_type_closed(
        0,
        &Value::Sort(Sort::Type(Level::Const(0))),
        &Value::Sort(Sort::Star),
        &mut Vec::new(),
        &globals,
    ));
    // ... and `*` does NOT convert into `Type` (conversion is equality;
    // the `*`-into-`Type` direction is subsumption, which lives in the
    // checker's `require_sort_le`, not here — equating them inside
    // conversion collapses small and large motive families and smuggles
    // large elimination through small proofs).
    assert!(!conv_type_closed(
        0,
        &Value::Sort(Sort::Star),
        &Value::Sort(Sort::Type(Level::Const(0))),
        &mut Vec::new(),
        &globals,
    ));
    assert!(!conv_type_closed(
        0,
        &Value::Sort(Sort::Star),
        &Value::Sort(Sort::Type(Level::Var(7))),
        &mut Vec::new(),
        &globals,
    ));
}

#[test]
fn w_rect_env_redex_fires_and_discriminates() {
    // Direct helper test (shape-only — no typing here): a complete
    // `w_rect` chain over a canonical `sup` chain reduces to `s a f ih`
    // (here `s` returns its first arg, so the result is `a`); partial
    // chains, neutral scrutinees, and non-W heads stay stuck (None).
    let globals = GlobalVals::new();
    let empty = Env::new();
    let mut fuel = FUEL_LIMIT;
    let a_ty = Core::Prim(Prim::Void);
    let b_fam = Core::Lam {
        name: "_".to_string(),
        body: Arc::new(Core::Prim(Prim::Void)),
    };
    let p_mot = Core::Lam {
        name: "_".to_string(),
        body: Arc::new(Core::Prim(Prim::Void)),
    };
    // s := \a f ih. a
    let s_lam = Core::Lam {
        name: "a".to_string(),
        body: Arc::new(Core::Lam {
            name: "f".to_string(),
            body: Arc::new(Core::Lam {
                name: "ih".to_string(),
                body: Arc::new(Core::Bound(2)),
            }),
        }),
    };
    let chain = |f: Core, a: Core| Core::app(f, a);
    let wre = chain(
        chain(
            chain(
                chain(chain(Core::Prim(Prim::WRect), a_ty.clone()), b_fam.clone()),
                p_mot.clone(),
            ),
            s_lam.clone(),
        ),
        chain(
            chain(
                chain(chain(Core::Prim(Prim::Sup), a_ty.clone()), b_fam.clone()),
                a_ty.clone(),
            ),
            b_fam.clone(),
        ),
    );
    let v = eval(&wre, &empty, &globals).unwrap();
    // `s a f ih` with `s` returning `a` (here `a` is `Void` itself).
    assert!(matches!(v, Value::Prim(Prim::Void)));
    // Partial chain (4 args, missing scrutinee): stuck, not iota.
    let partial = chain(
        chain(
            chain(chain(Core::Prim(Prim::WRect), a_ty.clone()), b_fam.clone()),
            p_mot.clone(),
        ),
        s_lam.clone(),
    );
    let pv = eval(&partial, &empty, &globals).unwrap();
    let r = elim_redex_closed(&pv, &Value::Prim(Prim::Pt), &globals, &mut fuel).unwrap();
    assert!(r.is_none());
    // Neutral scrutinee (unknown global): stuck.
    let nv = eval(&partial, &empty, &globals).unwrap();
    let r2 = elim_redex_closed(&nv, &Value::Global(7, Vec::new()), &globals, &mut fuel).unwrap();
    assert!(r2.is_none());
    // Non-W head: stuck.
    let lamv = eval(&s_lam, &empty, &globals).unwrap();
    let r3 = elim_redex_closed(&lamv, &Value::Prim(Prim::Pt), &globals, &mut fuel).unwrap();
    assert!(r3.is_none());
}

#[test]
fn w_rect_rebuild_keeps_free_vars() {
    // Iota through a NON-mirroring environment with an OPEN family:
    // the payload family mentions an outer free variable (`Var(0)`),
    // but the environment holds closed entries at every position. The
    // rebuilt IH must keep the free variable free — resolving quoted
    // indices against the live env rebinds it (here to `Void`) and
    // silently puts a type where a term belongs.
    let globals = GlobalVals::new();
    let mut fuel = FUEL_LIMIT;
    let void = Core::Prim(Prim::Void);
    let closed_fam = Core::Lam {
        name: "_".to_string(),
        body: Arc::new(Core::Prim(Prim::Void)),
    };
    // s := \a f ih. ih Pt (forces the rebuilt IH, exposing its target).
    let s_lam = Core::Lam {
        name: "a".to_string(),
        body: Arc::new(Core::Lam {
            name: "f".to_string(),
            body: Arc::new(Core::Lam {
                name: "ih".to_string(),
                body: Arc::new(Core::App(
                    Box::new(Core::Bound(0)),
                    Box::new(Core::Prim(Prim::Pt)),
                )),
            }),
        }),
    };
    // f := \_. Bound(1): ignores its argument, returns the outer free var.
    let f_lam = Core::Lam {
        name: "_".to_string(),
        body: Arc::new(Core::Bound(1)),
    };
    let chain = |f: Core, a: Core| Core::app(f, a);
    let wre = chain(
        chain(
            chain(
                chain(Core::Prim(Prim::WRect), void.clone()),
                closed_fam.clone(),
            ),
            closed_fam.clone(),
        ),
        s_lam.clone(),
    );
    let sup = chain(
        chain(
            chain(
                chain(Core::Prim(Prim::Sup), void.clone()),
                closed_fam.clone(),
            ),
            void.clone(),
        ),
        f_lam.clone(),
    );
    // Outer free variable at level 0; evaluation env mirrors nothing.
    let outer = Env::from(vec![Value::Var(0)]);
    let funv = eval(&wre, &outer, &globals).unwrap();
    let argv = eval(&sup, &outer, &globals).unwrap();
    let r = elim_redex_closed(&funv, &argv, &globals, &mut fuel)
        .unwrap()
        .expect("canonical sup target must fire iota");
    // Peel the rebuilt stuck spine `w_rect A B P s w`; the target `w`
    // is `(f Pt)` = the outer free variable, still free.
    let mut head = r;
    let mut args = Vec::new();
    while let Value::App(f, a) = head {
        args.push(Arc::unwrap_or_clone(a));
        head = Arc::unwrap_or_clone(f);
    }
    assert!(matches!(head, Value::Prim(Prim::WRect)));
    assert_eq!(args.len(), 5);
    assert!(
        matches!(args[0], Value::Var(0)),
        "rebuilt target must stay free, got {:?}",
        args[0]
    );
}

#[test]
fn unit_iota() {
    // `unit_rect P b ()` reduces to `b` (iota); partial applications
    // stay stuck-neutral.
    let globals = GlobalVals::new();
    let empty = Env::new();
    let redex = Core::app(
        Core::app(
            Core::app(Core::Prim(Prim::UnitRect), Core::Prim(Prim::Absurd)),
            Core::Prim(Prim::Void),
        ),
        Core::Prim(Prim::Pt),
    );
    let v = eval(&redex, &empty, &globals).unwrap();
    assert!(matches!(v, Value::Prim(Prim::Void)));
    let partial = Core::app(Core::Prim(Prim::UnitRect), Core::Prim(Prim::Absurd));
    let w = eval(&partial, &empty, &globals).unwrap();
    assert!(matches!(w, Value::App(_, _)));
}

#[test]
fn absurd_is_stuck_neutral() {
    // `absurd` never unfolds and has no iota rule: applications of it are
    // neutral, and it is only convertible to itself.
    let globals = GlobalVals::new();
    let mut fuel = FUEL_LIMIT;
    let app = Value::App(
        Arc::new(Value::Prim(Prim::Absurd)),
        Arc::new(Value::Prim(Prim::Void)),
    );
    let w = whnf(&app, &globals, &mut fuel).unwrap();
    assert!(matches!(w, Value::App(_, _)));
    let absurd_ty = prim_conv_type(Prim::Absurd).unwrap();
    assert!(conv_at_closed(
        0,
        &Value::Prim(Prim::Absurd),
        &Value::Prim(Prim::Absurd),
        &absurd_ty,
        &mut Vec::new(),
        &globals
    ));
    assert!(!conv_at_closed(
        0,
        &Value::Prim(Prim::Absurd),
        &Value::Prim(Prim::Void),
        &absurd_ty,
        &mut Vec::new(),
        &globals
    ));
}

#[test]
fn pair_iota() {
    // `fst (a, b)` and `snd (a, b)` reduce; stuck scrutinees stay stuck.
    let globals = GlobalVals::new();
    let empty = Env::new();
    let pair = Core::Pair(
        Box::new(Core::Sort(Sort::Star)),
        Box::new(Core::Prim(Prim::Void)),
    );
    let f = Core::Fst(Box::new(pair.clone()));
    let v = eval(&f, &empty, &globals).unwrap();
    assert!(matches!(v, Value::Sort(Sort::Star)));
    let s = Core::Snd(Box::new(pair));
    let v = eval(&s, &empty, &globals).unwrap();
    assert!(matches!(v, Value::Prim(Prim::Void)));
    // Neutral scrutinee: stuck.
    let stuck = Core::Fst(Box::new(Core::Bound(0)));
    let env = Env::from(vec![Value::Var(0)]);
    let v = eval(&stuck, &env, &globals).unwrap();
    assert!(matches!(v, Value::Fst(_)));
}

#[test]
fn sigma_pair_duality() {
    // `(a, b)` is values only: `A and B` does NOT convert with it.
    let globals = GlobalVals::new();
    let empty = Env::new();
    let sigma = Core::Sigma {
        name: "_".to_string(),
        dom: Box::new(Core::Sort(Sort::Star)),
        cod: Arc::new(Core::Sort(Sort::Star)),
    };
    let pair = Core::Pair(
        Box::new(Core::Sort(Sort::Star)),
        Box::new(Core::Sort(Sort::Star)),
    );
    let sv = eval(&sigma, &empty, &globals).unwrap();
    let pv = eval(&pair, &empty, &globals).unwrap();
    assert!(!conv_type_closed(0, &sv, &pv, &mut Vec::new(), &globals));
}

#[test]
fn void_irrelevance_conv() {
    // Definitional Void irrelevance: any two neutrals convert at type `Void`,
    // never canonical intros of other types, lambdas, sorts, or type formers.
    let globals = GlobalVals::new();
    let t = |a: &Value, b: &Value| {
        conv_at_closed(0, a, b, &Value::Prim(Prim::Void), &mut Vec::new(), &globals)
    };
    let v0 = Value::Var(0);
    let v1 = Value::Var(1);
    let app = Value::App(Arc::new(v0.clone()), Arc::new(v1.clone()));
    let glob = Value::Global(3, vec![]);
    let fst = Value::Fst(Arc::new(v0.clone()));
    let snd = Value::Snd(Arc::new(v1.clone()));
    // Neutrals: equal at type `Void`.
    assert!(t(&v0, &v1));
    assert!(t(&v0, &app));
    assert!(t(&v0, &glob));
    assert!(t(&fst, &snd));
    // Non-neutrals: rejected against neutral and against each other.
    let lam_pt = eval(
        &Core::Lam {
            name: "_".into(),
            body: Arc::new(Core::Prim(Prim::Pt)),
        },
        &Env::new(),
        &globals,
    )
    .unwrap();
    let non_neutrals = [
        Value::Prim(Prim::Pt),
        Value::Inl(Arc::new(v0.clone())),
        Value::Pair(
            Arc::new(Value::Prim(Prim::Pt)),
            Arc::new(Value::Prim(Prim::Pt)),
        ),
        lam_pt,
        Value::Sort(Sort::Star),
        Value::Prim(Prim::Void),
        Value::Prim(Prim::Unit),
    ];
    for x in &non_neutrals {
        assert!(!t(&v0, x));
        assert!(!t(x, &v0));
        assert!(!t(x, x));
    }
    // Interaction with Sigma-eta: two distinct neutrals convert at `Void and Void`.
    let void_pair_ty = Value::Sigma {
        name: "_".into(),
        dom: Arc::new(Value::Prim(Prim::Void)),
        cod: Closure::new(Env::new(), Core::Prim(Prim::Void)),
    };
    let mut vts = vec![Some(void_pair_ty.clone()), Some(void_pair_ty.clone())];
    let q_eta = Value::Pair(
        Arc::new(Value::Fst(Arc::new(v1.clone()))),
        Arc::new(Value::Snd(Arc::new(v1.clone()))),
    );
    assert!(conv_at_closed(
        2,
        &v0,
        &q_eta,
        &void_pair_ty,
        &mut vts,
        &globals
    ));
}

#[test]
fn sigma_eta() {
    // `p ≡ (fst p, snd p)`: type-directed at `(Unit or Unit) and (Unit or Unit)`.
    let globals = GlobalVals::new();
    let bool_ty = Value::Either(
        Arc::new(Value::Prim(Prim::Unit)),
        Arc::new(Value::Prim(Prim::Unit)),
    );
    let sig_ty = Value::Sigma {
        name: "_".into(),
        dom: Arc::new(bool_ty),
        cod: Closure::new(
            Env::new(),
            Core::Either(
                Box::new(Core::Prim(Prim::Unit)),
                Box::new(Core::Prim(Prim::Unit)),
            ),
        ),
    };
    let mut vts = vec![Some(sig_ty.clone()), Some(sig_ty.clone())];
    let p = Value::Var(0);
    let eta = Value::Pair(
        Arc::new(Value::Fst(Arc::new(Value::Var(0)))),
        Arc::new(Value::Snd(Arc::new(Value::Var(0)))),
    );
    assert!(conv_at_closed(2, &p, &eta, &sig_ty, &mut vts, &globals));
    // Control: different neutrals stay unequal through eta.
    let q = Value::Pair(
        Arc::new(Value::Fst(Arc::new(Value::Var(1)))),
        Arc::new(Value::Snd(Arc::new(Value::Var(1)))),
    );
    assert!(!conv_at_closed(2, &p, &q, &sig_ty, &mut vts, &globals));
    // Canonicals of other types never expand.
    let inl = Value::Inl(Arc::new(Value::Var(0)));
    assert!(!conv_at_closed(2, &eta, &inl, &sig_ty, &mut vts, &globals));
}

#[test]
fn rewrite_pattern_validation_and_redex_rejection() {
    use super::rewrite::{validate_direction, DirectionReject, RewriteHead};
    // Valid subterm-shrinking rule: `fst (fst x) ~> fst x` (arity = 1, Bound(0) = x).
    let lhs = Core::Fst(Box::new(Core::Fst(Box::new(Core::Bound(0)))));
    let rhs = Core::Fst(Box::new(Core::Bound(0)));
    let (head, arity, _, _) = validate_direction(&lhs, &rhs, 1, &[]).expect("valid rule");
    assert_eq!(head, RewriteHead::Fst);
    assert_eq!(arity, 0);

    // Variable head rejected: `f x ~> x` (`App(Bound(1), Bound(0))`).
    let var_head = Core::app(Core::Bound(1), Core::Bound(0));
    assert_eq!(
        validate_direction(&var_head, &Core::Bound(0), 2, &[]).unwrap_err(),
        DirectionReject::InvalidHead
    );

    // Constructor head rejected: `inl x ~> x`.
    let ctor_head = Core::Inl(Box::new(Core::Bound(0)));
    assert_eq!(
        validate_direction(&ctor_head, &Core::Bound(0), 1, &[]).unwrap_err(),
        DirectionReject::InvalidHead
    );

    // Unused binder rejected (soundness gate for uninhabited binders like `Void`).
    // arity = 2: Bound(1) = v (unused), Bound(0) = x.
    assert_eq!(
        validate_direction(&lhs, &rhs, 2, &[]).unwrap_err(),
        DirectionReject::UnusedBinder(0)
    );

    // Non-linear LHS rejected: `fst (x, x)`? Use `absurd x x` (no iota redex).
    let nonlin = Core::app(
        Core::app(Core::Prim(Prim::Absurd), Core::Bound(0)),
        Core::Bound(0),
    );
    assert_eq!(
        validate_direction(&nonlin, &Core::Bound(0), 1, &[]).unwrap_err(),
        DirectionReject::NonLinearVar(0)
    );

    // β-redex in LHS rejected: `fst ((\y. y) x)`.
    let beta_lhs = Core::Fst(Box::new(Core::app(
        Core::Lam {
            name: "y".into(),
            body: Arc::new(Core::Bound(0)),
        },
        Core::Bound(0),
    )));
    assert_eq!(
        validate_direction(&beta_lhs, &Core::Bound(0), 1, &[]).unwrap_err(),
        DirectionReject::ContainsRedex
    );

    // ι-redex in LHS rejected: `fst (x, y)`.
    let iota_lhs = Core::Fst(Box::new(Core::Pair(
        Box::new(Core::Bound(1)),
        Box::new(Core::Bound(0)),
    )));
    assert_eq!(
        validate_direction(&iota_lhs, &Core::Bound(1), 2, &[]).unwrap_err(),
        DirectionReject::ContainsRedex
    );

    // Higher-order application on RHS (`absurd A f ~> f A`) is now admitted by CPO `@-right`.
    let ho_lhs = Core::app(
        Core::app(Core::Prim(Prim::Absurd), Core::Bound(1)),
        Core::Bound(0),
    );
    let ho_rhs = Core::app(Core::Bound(0), Core::Bound(1));
    let (ho_head, ho_arity, _, _) =
        validate_direction(&ho_lhs, &ho_rhs, 2, &[]).expect("CPO admits absurd A f ~> f A");
    assert_eq!(ho_head, RewriteHead::Prim(Prim::Absurd));
    assert_eq!(ho_arity, 2);
}

#[test]
fn rewrite_cpo_ordering() {
    use super::rewrite::{cpo_gt, Pat};
    let x = Pat::Var(0);
    let y = Pat::Var(1);

    // Subterm decrease: `fst x > x`.
    let fst_x = Pat::Fst(Box::new(x.clone()));
    assert!(cpo_gt(&fst_x, &x));
    assert!(!cpo_gt(&x, &fst_x));
    assert!(!cpo_gt(&fst_x, &fst_x));

    // Symmetric siblings incomparable: `fst x` vs `snd x`, `inl x` vs `inr x`.
    let snd_x = Pat::Snd(Box::new(x.clone()));
    assert!(!cpo_gt(&fst_x, &snd_x));
    assert!(!cpo_gt(&snd_x, &fst_x));
    let inl_x = Pat::Inl(Box::new(x.clone()));
    let inr_x = Pat::Inr(Box::new(x.clone()));
    assert!(!cpo_gt(&inl_x, &inr_x));
    assert!(!cpo_gt(&inr_x, &inl_x));

    // Eliminator > constructor: `absurd Unit x > inl x`.
    let abs_ux = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(Pat::Prim(Prim::Unit)),
        )),
        Box::new(x.clone()),
    );
    assert!(cpo_gt(&abs_ux, &inl_x));
    assert!(!cpo_gt(&inl_x, &abs_ux));

    // CPO `@-right`: `absurd A f > f A`.
    let abs_af = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(x.clone()),
        )),
        Box::new(y.clone()),
    );
    let f_a = Pat::App(Box::new(y.clone()), Box::new(x.clone()));
    assert!(cpo_gt(&abs_af, &f_a));
    assert!(!cpo_gt(&f_a, &abs_af));

    // Irreflexivity of non-Prim `App` and `Lam`.
    assert!(!cpo_gt(&f_a, &f_a));
    let lam_x = Pat::Lam(Box::new(Pat::Local(0)));
    assert!(!cpo_gt(&lam_x, &lam_x));

    // CPO `λ-right`: `absurd f x > \z. f z x`.
    let lam_fzx = Pat::Lam(Box::new(Pat::App(
        Box::new(Pat::App(Box::new(y.clone()), Box::new(Pat::Local(0)))),
        Box::new(x.clone()),
    )));
    assert!(cpo_gt(&abs_af, &lam_fzx));

    // Matched `Lam` decrease: `\z. fst z > \z. z`, not reversed.
    let lam_fst_z = Pat::Lam(Box::new(Pat::Fst(Box::new(Pat::Local(0)))));
    assert!(cpo_gt(&lam_fst_z, &lam_x));
    assert!(!cpo_gt(&lam_x, &lam_fst_z));

    // Variadic `Prim` spine: `either_rect A B (\_. C -> D) f g e x > either_rect A B (\_. D) (\a. f a x) (\b. g b x) e`.
    let mk_app = |f: Pat, a: Pat| Pat::App(Box::new(f), Box::new(a));
    let er_lhs = mk_app(
        mk_app(
            mk_app(
                mk_app(
                    mk_app(
                        mk_app(
                            mk_app(Pat::Prim(Prim::EitherRect), Pat::Var(0)),
                            Pat::Var(1),
                        ),
                        Pat::Lam(Box::new(Pat::Pi {
                            dom: Box::new(Pat::Var(2)),
                            cod: Box::new(Pat::Var(3)),
                        })),
                    ),
                    Pat::Var(4),
                ),
                Pat::Var(5),
            ),
            Pat::Var(6),
        ),
        Pat::Var(7),
    );
    let er_rhs = mk_app(
        mk_app(
            mk_app(
                mk_app(
                    mk_app(
                        mk_app(Pat::Prim(Prim::EitherRect), Pat::Var(0)),
                        Pat::Var(1),
                    ),
                    Pat::Lam(Box::new(Pat::Var(3))),
                ),
                Pat::Lam(Box::new(mk_app(
                    mk_app(Pat::Var(4), Pat::Local(0)),
                    Pat::Var(7),
                ))),
            ),
            Pat::Lam(Box::new(mk_app(
                mk_app(Pat::Var(5), Pat::Local(0)),
                Pat::Var(7),
            ))),
        ),
        Pat::Var(6),
    );
    assert!(cpo_gt(&er_lhs, &er_rhs));
    assert!(!cpo_gt(&er_rhs, &er_lhs));

    // `Pat::Wild` never participates in subterm extraction.
    let wild_x = Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(x.clone()),
    };
    let fst_wild_x = Pat::Fst(Box::new(wild_x));
    assert!(!cpo_gt(&fst_wild_x, &x));

    // Commutativity incomparable: `absurd x y` vs `absurd y x`.
    let ab_xy = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(x.clone()),
        )),
        Box::new(y.clone()),
    );
    let ab_yx = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(y.clone()),
        )),
        Box::new(x.clone()),
    );
    assert!(!cpo_gt(&ab_xy, &ab_yx));
    assert!(!cpo_gt(&ab_yx, &ab_xy));
}

#[test]
fn rewrite_wild_scope_guard_and_miller_codomain() {
    use super::rewrite::{Pat, RewriteHead, RewriteRule};

    // Rule: `absurd (\h. .(x)) y ~> x` where `.(x)` is a `Pat::Wild` forbidding `h` (local depth 0).
    let wild_no_local = Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(Pat::Var(0)),
    };
    let lhs = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(Pat::Lam(Box::new(wild_no_local))),
        )),
        Box::new(Pat::Var(0)),
    );
    let mut globals = GlobalVals::new();
    globals.rules.push(RewriteRule {
        id: 0,
        proof_global: 0,
        proof_name: "wild_guard".into(),
        level_vars: vec![],
        arity: 1,
        var_types: vec![],
        eq_ty: Core::Sort(Sort::Star),
        head: RewriteHead::Prim(Prim::Absurd),
        spine_arity: 2,
        lhs,
        rhs: Core::Bound(0),
        sort_guards: vec![],
        wild_guards: vec![],
    });

    // Allowed: `\h. Var(0)` does not mention `h`.
    let ok_t = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Lam {
                name: "h".into(),
                body: Closure::new(Env::from(vec![Value::Var(0)]), Core::Bound(1)),
            }),
        )),
        Arc::new(Value::Var(1)),
    );
    let mut fuel = FUEL_LIMIT;
    assert!(matches!(
        whnf(&ok_t, &globals, &mut fuel).unwrap(),
        Value::Var(1)
    ));

    // Forbidden: `\h. h` references local binder `h` outside `allowed_locals = []`.
    let bad_t = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Lam {
                name: "h".into(),
                body: Closure::new(Env::new(), Core::Bound(0)),
            }),
        )),
        Arc::new(Value::Var(1)),
    );
    let mut fuel2 = FUEL_LIMIT;
    assert!(matches!(
        whnf(&bad_t, &globals, &mut fuel2).unwrap(),
        Value::App(_, _)
    ));

    // Miller codomain capture: `absurd ((x:A) -> B x) y ~> B y`.
    let miller_lhs = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(Pat::Pi {
                dom: Box::new(Pat::Var(0)),
                cod: Box::new(Pat::App(Box::new(Pat::Var(1)), Box::new(Pat::Local(0)))),
            }),
        )),
        Box::new(Pat::Var(2)),
    );
    // arity = 3 -> A=Var(0)/Bound(2), B=Var(1)/Bound(1), y=Var(2)/Bound(0).
    let miller_rhs = Core::app(Core::Bound(1), Core::Bound(0));
    let mut mg = GlobalVals::new();
    mg.rules.push(RewriteRule {
        id: 0,
        proof_global: 0,
        proof_name: "miller_cod".into(),
        level_vars: vec![],
        arity: 3,
        var_types: vec![],
        eq_ty: Core::Sort(Sort::Star),
        head: RewriteHead::Prim(Prim::Absurd),
        spine_arity: 2,
        lhs: miller_lhs,
        rhs: miller_rhs,
        sort_guards: vec![],
        wild_guards: vec![],
    });

    // Non-dependent codomain `Unit -> Bool` (i.e. `B = \_. Bool`) matches and reduces to `Bool`.
    let nondep_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Pi {
                name: "_".into(),
                dom: Arc::new(Value::Prim(Prim::Unit)),
                cod: Closure::new(Env::new(), Core::Prim(Prim::Void)),
            }),
        )),
        Arc::new(Value::Prim(Prim::Pt)),
    );
    let mut fuel3 = FUEL_LIMIT;
    assert!(matches!(
        whnf(&nondep_target, &mg, &mut fuel3).unwrap(),
        Value::Prim(Prim::Void)
    ));

    // Dependent codomain `(x:Unit) -> x` applied to `()` reduces to `()`.
    let dep_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Pi {
                name: "x".into(),
                dom: Arc::new(Value::Prim(Prim::Unit)),
                cod: Closure::new(Env::new(), Core::Bound(0)),
            }),
        )),
        Arc::new(Value::Prim(Prim::Pt)),
    );
    let mut fuel4 = FUEL_LIMIT;
    assert!(matches!(
        whnf(&dep_target, &mg, &mut fuel4).unwrap(),
        Value::Prim(Prim::Pt)
    ));
}

#[test]
fn rewrite_whnf_binder_scope_escape_and_meta_stuck() {
    use super::rewrite::{Pat, RewriteHead, RewriteRule};
    use crate::lexer::Span;

    // Rule: `absurd (\_. x) y ~> x` (pattern var 0 inside a Lam, var 1 outside).
    let lhs = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(Pat::Lam(Box::new(Pat::Var(0)))),
        )),
        Box::new(Pat::Var(1)),
    );
    // arity = 2 -> Var(0) is Bound(1), Var(1) is Bound(0).
    let rhs = Core::Bound(1);
    let mut globals = GlobalVals::new();
    globals.rules.push(RewriteRule {
        id: 0,
        proof_global: 0,
        proof_name: "test_rule".into(),
        level_vars: vec![],
        arity: 2,
        var_types: vec![],
        eq_ty: Core::Sort(Sort::Star),
        head: RewriteHead::Prim(Prim::Absurd),
        spine_arity: 2,
        lhs,
        rhs,
        sort_guards: vec![],
        wild_guards: vec![],
    });

    // 1. Target `absurd (\_. Var(0)) Var(1)` matches and rewrites to `Var(0)`.
    let ok_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Lam {
                name: "_".into(),
                body: Closure::new(Env::from(vec![Value::Var(0)]), Core::Bound(1)),
            }),
        )),
        Arc::new(Value::Var(1)),
    );
    let mut fuel = FUEL_LIMIT;
    let res = whnf(&ok_target, &globals, &mut fuel).unwrap();
    assert!(matches!(res, Value::Var(0)), "expected Var(0), got {res:?}");

    // 2. Scope escape: `absurd (\z. z) Var(1)` must NOT match because `z` is the lambda's bound var.
    let escape_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Lam {
                name: "z".into(),
                body: Closure::new(Env::new(), Core::Bound(0)),
            }),
        )),
        Arc::new(Value::Var(1)),
    );
    let mut fuel2 = FUEL_LIMIT;
    let res2 = whnf(&escape_target, &globals, &mut fuel2).unwrap();
    assert!(
        matches!(res2, Value::App(_, _)),
        "scope escape must stay stuck, got {res2:?}"
    );

    // 3. Unsolved Meta in structural position (`Lam`) stays stuck.
    let meta_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::Prim(Prim::Absurd)),
            Arc::new(Value::Meta {
                id: 0,
                span: Span::empty(0),
                spine: vec![],
            }),
        )),
        Arc::new(Value::Var(1)),
    );
    let mut fuel3 = FUEL_LIMIT;
    let res3 = whnf(&meta_target, &globals, &mut fuel3).unwrap();
    assert!(
        matches!(res3, Value::App(_, _)),
        "unsolved meta must stay stuck, got {res3:?}"
    );

    // 4. Over-applied spine: `(absurd (\_. (\z. z)) Var(1)) ()` rewrites and beta-reduces to `()`.
    let over_target = Value::App(
        Arc::new(Value::App(
            Arc::new(Value::App(
                Arc::new(Value::Prim(Prim::Absurd)),
                Arc::new(Value::Lam {
                    name: "_".into(),
                    body: Closure::new(
                        Env::new(),
                        Core::Lam {
                            name: "z".into(),
                            body: Arc::new(Core::Bound(0)),
                        },
                    ),
                }),
            )),
            Arc::new(Value::Var(1)),
        )),
        Arc::new(Value::Prim(Prim::Pt)),
    );
    let mut fuel4 = FUEL_LIMIT;
    let res4 = whnf(&over_target, &globals, &mut fuel4).unwrap();
    assert!(
        matches!(res4, Value::Prim(Prim::Pt)),
        "over-applied rule must reduce, got {res4:?}"
    );
}

#[test]
fn rewrite_validate_direction_rejects_level_var_only_in_wild() {
    use super::rewrite::{validate_direction_pat, DirectionReject, Pat};
    use crate::levels::Level;

    // LHS: `absurd .(Type(?0)) x` where `Level::Var(0)` only appears inside `Pat::Wild`,
    // while RHS mentions `Type(?0)` directly.
    let lhs_pat = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::Prim(Prim::Absurd)),
            Box::new(Pat::Wild {
                allowed_locals: vec![],
                orig: Box::new(Pat::Sort(Sort::Type(Level::Var(0)))),
            }),
        )),
        Box::new(Pat::Var(0)),
    );
    let lhs_core = Core::app(
        Core::app(
            Core::Prim(Prim::Absurd),
            Core::Sort(Sort::Type(Level::Var(0))),
        ),
        Core::Bound(0),
    );
    let rhs_core = Core::Sort(Sort::Type(Level::Var(0)));
    assert_eq!(
        validate_direction_pat(lhs_pat, &lhs_core, &rhs_core, 1, &[0]).unwrap_err(),
        DirectionReject::UnboundLevelVar(0)
    );
}

#[test]
fn rewrite_unify_pats_wild_wild_checks_orig_and_scope() {
    use super::rewrite::{unify_pats, Pat, PatUnify};

    // 1. Conflicting `orig` payloads inside `(Pat::Wild, Pat::Wild)` must fail to unify.
    let w_unit = Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(Pat::Prim(Prim::Unit)),
    };
    let w_void = Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(Pat::Prim(Prim::Void)),
    };
    assert!(matches!(
        unify_pats(&w_unit, &w_void, 0),
        PatUnify::NoOverlap
    ));

    // 2. Compatible `orig` payloads unify pattern variables.
    let w_var0 = Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(Pat::Var(0)),
    };
    match unify_pats(&w_var0, &w_unit, 1) {
        PatUnify::Unified(subst) => assert_eq!(subst[0], Some(Pat::Prim(Prim::Unit))),
        other => panic!("expected PatUnify::Unified, got {other:?}"),
    }

    // 3. Scope mismatch under a binder (`allowed_locals: []` vs `Local(0)`) cannot
    //    be declared `NoOverlap`, because at runtime `WildEqGuard` checks definitional
    //    equality (e.g., `\u. ()` at `Unit` matches BOTH `orig: Var(0) := ()` with
    //    `allowed_locals: []` AND `orig: Local(0)` with `allowed_locals: [0]`).
    //    Gate 3B must fail closed as `Ambiguous`.
    let lam_no_local = Pat::Lam(Box::new(Pat::Wild {
        allowed_locals: vec![],
        orig: Box::new(Pat::Var(0)),
    }));
    let lam_uses_local = Pat::Lam(Box::new(Pat::Wild {
        allowed_locals: vec![0],
        orig: Box::new(Pat::Local(0)),
    }));
    assert!(matches!(
        unify_pats(&lam_no_local, &lam_uses_local, 1),
        PatUnify::Ambiguous
    ));
}

#[test]
fn rewrite_unify_pats_nested_catches_depth0_eta_and_miller_overlaps() {
    use super::rewrite::{unify_pats_nested, Pat, PatUnify};

    // Inner rule LHS: `unit_rect (Var 0) (Var 1) (Var 2)` (arity = 3, inner vars 0..3).
    // Outer pattern variables live in `3..`.
    let inner_lhs = Pat::App(
        Box::new(Pat::App(
            Box::new(Pat::App(
                Box::new(Pat::Prim(Prim::UnitRect)),
                Box::new(Pat::Var(0)),
            )),
            Box::new(Pat::Var(1)),
        )),
        Box::new(Pat::Var(2)),
    );

    // 1. Nested Π-η with Unit-η argument: `\_. f ()` vs stuck neutral `inner_lhs`.
    let lam_unit_app = Pat::Lam(Box::new(Pat::App(
        Box::new(Pat::Var(3)),
        Box::new(Pat::Prim(Prim::Pt)),
    )));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &lam_unit_app, 4, 3, 0),
        PatUnify::Ambiguous
    ));
    assert!(matches!(
        unify_pats_nested(&lam_unit_app, &inner_lhs, 4, 3, 0),
        PatUnify::Ambiguous
    ));

    // 2. Nested curried Π-η: `\x y. f x y` vs stuck neutral `inner_lhs`.
    let lam_curried = Pat::Lam(Box::new(Pat::Lam(Box::new(Pat::App(
        Box::new(Pat::App(Box::new(Pat::Var(3)), Box::new(Pat::Local(1)))),
        Box::new(Pat::Local(0)),
    )))));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &lam_curried, 4, 3, 0),
        PatUnify::Ambiguous
    ));

    // 3. Nested refutable Σ-η: `(fst p, y)` vs stuck neutral `inner_lhs`.
    let pair_refutable = Pat::Pair(
        Box::new(Pat::Fst(Box::new(Pat::Var(3)))),
        Box::new(Pat::Var(4)),
    );
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &pair_refutable, 5, 3, 0),
        PatUnify::Ambiguous
    ));
    assert!(matches!(
        unify_pats_nested(&pair_refutable, &inner_lhs, 5, 3, 0),
        PatUnify::Ambiguous
    ));

    // 4. Unary Miller pattern `f Local(0)` at `depth == 0` must fail closed as `Ambiguous`.
    let miller_app = Pat::App(Box::new(Pat::Var(3)), Box::new(Pat::Local(0)));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &miller_app, 4, 3, 1),
        PatUnify::Ambiguous
    ));

    // 5. Precision controls (must remain `NoOverlap`):
    //    - Irrefutable unary Miller `\x. f x`
    let lam_miller = Pat::Lam(Box::new(Pat::App(
        Box::new(Pat::Var(3)),
        Box::new(Pat::Local(0)),
    )));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &lam_miller, 4, 3, 0),
        PatUnify::NoOverlap
    ));
    //    - Rigid type body `\_. C -> D` (e.g. `either_rect_app_poly` motive)
    let lam_pi = Pat::Lam(Box::new(Pat::Pi {
        dom: Box::new(Pat::Var(3)),
        cod: Box::new(Pat::Var(4)),
    }));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &lam_pi, 5, 3, 0),
        PatUnify::NoOverlap
    ));
    //    - Constant lambda `\_. y` where `y` is an outer var (`>= inner_arity`)
    let lam_const = Pat::Lam(Box::new(Pat::Var(3)));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &lam_const, 4, 3, 0),
        PatUnify::NoOverlap
    ));
    //    - Irrefutable pair `(x, y)`
    let pair_irref = Pat::Pair(Box::new(Pat::Var(3)), Box::new(Pat::Var(4)));
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &pair_irref, 5, 3, 0),
        PatUnify::NoOverlap
    ));
    //    - Constructor-headed pair `(inl x, y)` (cannot match stuck `fst inner_lhs`)
    let pair_inl = Pat::Pair(
        Box::new(Pat::Inl(Box::new(Pat::Var(3)))),
        Box::new(Pat::Var(4)),
    );
    assert!(matches!(
        unify_pats_nested(&inner_lhs, &pair_inl, 5, 3, 0),
        PatUnify::NoOverlap
    ));
}
