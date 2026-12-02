use std::collections::HashMap;
use crate::levels::Level;
use super::*;

fn conv_type_closed(level: usize, a: &Value, b: &Value, var_types: &mut Vec<Option<Value>>, globals: &GlobalVals) -> bool {
    let mut fuel = FUEL_LIMIT;
    let mut ucs = Vec::new();
    ConvCtx::closed(globals, &mut fuel, &mut ucs, true)
        .conv_type(level, a, b, var_types, 0)
        .unwrap()
}

fn conv_at_closed(level: usize, a: &Value, b: &Value, ty: &Value, var_types: &mut Vec<Option<Value>>, globals: &GlobalVals) -> bool {
    let mut fuel = FUEL_LIMIT;
    let mut ucs = Vec::new();
    ConvCtx::closed(globals, &mut fuel, &mut ucs, true)
        .conv_at(level, a, b, ty, var_types, 0)
        .unwrap()
}

fn elim_redex_closed(fun: &Value, arg: &Value, globals: &GlobalVals, fuel: &mut u32) -> Result<Option<Value>, EvalError> {
    EvalCtx::new(globals, &no_metas, fuel).elim_redex(fun, arg, EVAL_DEPTH_LIMIT)
}

fn beta_reduces() {
    // (\x. x) * == *
    let globals = GlobalVals::new();
    let lam = Core::Lam { name: "x".into(), body: Box::new(Core::Bound(0)) };
    let app = Core::app(lam, Core::Sort(Sort::Star));
    let empty: Env = Vec::new();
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
    let f: Env = vec![Value::Var(0)];
    let lam_core = Core::Lam {
        name: "x".into(),
        body: Box::new(Core::App(
            Box::new(Core::Bound(1)),
            Box::new(Core::Bound(0)),
        )),
    };
    let lam_v = eval(&lam_core, &f, &globals).unwrap();
    let f_v = Value::Var(0);
    let fn_ty = Value::Pi {
        name: "_".into(),
        dom: Box::new(Value::Prim(Prim::Void)),
        cod: Closure::new(vec![], Core::Prim(Prim::Void)),
    };
    let mut var_types = vec![Some(fn_ty.clone())];
    assert!(conv_at_closed(1, &lam_v, &f_v, &fn_ty, &mut var_types, &globals));
}

#[test]
fn level_subst_renames_vars() {
    // `Type(?3)` under `[?3 := Type(?7)]` becomes `Type(?7)`; concrete
    // levels and `*` are untouched; instance entries map too.
    let mut m = HashMap::new();
    m.insert(3u32, Level::Var(7));
    let v = Value::Pi {
        name: "A".to_string(),
        dom: Box::new(Value::Sort(Sort::Type(Level::Var(3)))),
        cod: Closure::new(
            vec![Value::Sort(Sort::Star)],
            Core::Sort(Sort::Type(Level::Var(3))),
        ),
    };
    let out = subst_level_value(&v, &m);
    match out {
        Value::Pi { dom, cod, .. } => {
            assert!(matches!(*dom, Value::Sort(Sort::Type(Level::Var(7)))));
            assert!(matches!(*cod.term, Core::Sort(Sort::Type(Level::Var(7)))));
            // Closure env walked as well (`*` untouched).
            assert!(matches!(cod.env[0], Value::Sort(Sort::Star)));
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
        Box::new(Value::Global(0, vec![Level::Var(9)])),
        Box::new(Value::Sort(Sort::Type(Level::Var(4)))),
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
        &Value::App(Box::new(Value::Var(0)), Box::new(Value::Var(1)))
    ));
    assert!(t(&pt, &Value::Global(3, vec![])));
    // Canonical others: unequal.
    assert!(!t(&pt, &Value::Inl(Box::new(Value::Var(0)))));
    assert!(!t(
        &pt,
        &Value::Pair(Box::new(Value::Prim(Prim::Pt)), Box::new(Value::Prim(Prim::Pt)))
    ));
    assert!(!t(&pt, &Value::Sort(Sort::Star)));
    assert!(!t(&pt, &Value::Prim(Prim::Void)));
    assert!(!t(&pt, &Value::Prim(Prim::Unit)));
    // Previously over-identified untyped `Lam` vs `Void`/`Pt`: now rejected at every type.
    let lam_pt = eval(
        &Core::Lam { name: "_".into(), body: Box::new(Core::Prim(Prim::Pt)) },
        &Vec::new(),
        &globals,
    )
    .unwrap();
    let pi_unit = Value::Pi {
        name: "_".into(),
        dom: Box::new(Value::Prim(Prim::Unit)),
        cod: Closure::new(vec![], Core::Prim(Prim::Unit)),
    };
    assert!(!t(&lam_pt, &Value::Prim(Prim::Void)));
    assert!(!t(&lam_pt, &Value::Prim(Prim::Pt)));
    assert!(!conv_at_closed(0, &lam_pt, &Value::Prim(Prim::Void), &pi_unit, &mut Vec::new(), &globals));
    assert!(!conv_at_closed(0, &lam_pt, &Value::Prim(Prim::Pt), &pi_unit, &mut Vec::new(), &globals));
    assert!(!conv_type_closed(0, &lam_pt, &Value::Prim(Prim::Void), &mut Vec::new(), &globals));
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
    let empty: Env = Vec::new();
    let mut fuel = FUEL_LIMIT;
    let a_ty = Core::Prim(Prim::Void);
    let b_fam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Prim(Prim::Void)) };
    let p_mot = Core::Lam { name: "_".to_string(), body: Box::new(Core::Prim(Prim::Void)) };
    // s := \a f ih. a
    let s_lam = Core::Lam {
        name: "a".to_string(),
        body: Box::new(Core::Lam {
            name: "f".to_string(),
            body: Box::new(Core::Lam {
                name: "ih".to_string(),
                body: Box::new(Core::Bound(2)),
            }),
        }),
    };
    let chain = |f: Core, a: Core| Core::app(f, a);
    let wre = chain(
        chain(chain(chain(chain(Core::Prim(Prim::WRect), a_ty.clone()), b_fam.clone()), p_mot.clone()), s_lam.clone()),
        chain(chain(chain(chain(Core::Prim(Prim::Sup), a_ty.clone()), b_fam.clone()), a_ty.clone()), b_fam.clone()),
    );
    let v = eval(&wre, &empty, &globals).unwrap();
    // `s a f ih` with `s` returning `a` (here `a` is `Void` itself).
    assert!(matches!(v, Value::Prim(Prim::Void)));
    // Partial chain (4 args, missing scrutinee): stuck, not iota.
    let partial = chain(
        chain(chain(chain(Core::Prim(Prim::WRect), a_ty.clone()), b_fam.clone()), p_mot.clone()),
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
    let closed_fam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Prim(Prim::Void)) };
    // s := \a f ih. ih Pt (forces the rebuilt IH, exposing its target).
    let s_lam = Core::Lam {
        name: "a".to_string(),
        body: Box::new(Core::Lam {
            name: "f".to_string(),
            body: Box::new(Core::Lam {
                name: "ih".to_string(),
                body: Box::new(Core::App(
                    Box::new(Core::Bound(0)),
                    Box::new(Core::Prim(Prim::Pt)),
                )),
            }),
        }),
    };
    // f := \_. Bound(1): ignores its argument, returns the outer free var.
    let f_lam = Core::Lam { name: "_".to_string(), body: Box::new(Core::Bound(1)) };
    let chain = |f: Core, a: Core| Core::app(f, a);
    let wre = chain(
        chain(chain(chain(Core::Prim(Prim::WRect), void.clone()), closed_fam.clone()), closed_fam.clone()),
        s_lam.clone(),
    );
    let sup = chain(
        chain(chain(chain(Core::Prim(Prim::Sup), void.clone()), closed_fam.clone()), void.clone()),
        f_lam.clone(),
    );
    // Outer free variable at level 0; evaluation env mirrors nothing.
    let outer: Env = vec![Value::Var(0)];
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
        args.push(*a);
        head = *f;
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
    let empty: Env = Vec::new();
    let redex = Core::app(
        Core::app(Core::app(Core::Prim(Prim::UnitRect), Core::Prim(Prim::Absurd)), Core::Prim(Prim::Void)),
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
    let app = Value::App(Box::new(Value::Prim(Prim::Absurd)), Box::new(Value::Prim(Prim::Void)));
    let w = whnf(&app, &globals, &mut fuel).unwrap();
    assert!(matches!(w, Value::App(_, _)));
    let absurd_ty = prim_conv_type(Prim::Absurd).unwrap();
    assert!(conv_at_closed(0, &Value::Prim(Prim::Absurd), &Value::Prim(Prim::Absurd), &absurd_ty, &mut Vec::new(), &globals));
    assert!(!conv_at_closed(0, &Value::Prim(Prim::Absurd), &Value::Prim(Prim::Void), &absurd_ty, &mut Vec::new(), &globals));
}

#[test]
fn pair_iota() {
    // `fst (a, b)` and `snd (a, b)` reduce; stuck scrutinees stay stuck.
    let globals = GlobalVals::new();
    let empty: Env = Vec::new();
    let pair = Core::Pair(Box::new(Core::Sort(Sort::Star)), Box::new(Core::Prim(Prim::Void)));
    let f = Core::Fst(Box::new(pair.clone()));
    let v = eval(&f, &empty, &globals).unwrap();
    assert!(matches!(v, Value::Sort(Sort::Star)));
    let s = Core::Snd(Box::new(pair));
    let v = eval(&s, &empty, &globals).unwrap();
    assert!(matches!(v, Value::Prim(Prim::Void)));
    // Neutral scrutinee: stuck.
    let stuck = Core::Fst(Box::new(Core::Bound(0)));
    let env: Env = vec![Value::Var(0)];
    let v = eval(&stuck, &env, &globals).unwrap();
    assert!(matches!(v, Value::Fst(_)));
}

#[test]
fn sigma_pair_duality() {
    // `(a, b)` is values only: `A and B` does NOT convert with it.
    let globals = GlobalVals::new();
    let empty: Env = Vec::new();
    let sigma = Core::Sigma {
        name: "_".to_string(),
        dom: Box::new(Core::Sort(Sort::Star)),
        cod: Box::new(Core::Sort(Sort::Star)),
    };
    let pair = Core::Pair(Box::new(Core::Sort(Sort::Star)), Box::new(Core::Sort(Sort::Star)));
    let sv = eval(&sigma, &empty, &globals).unwrap();
    let pv = eval(&pair, &empty, &globals).unwrap();
    assert!(!conv_type_closed(0, &sv, &pv, &mut Vec::new(), &globals));
}

#[test]
fn sigma_eta() {
    // `p ≡ (fst p, snd p)`: type-directed at `Void and Void`.
    let globals = GlobalVals::new();
    let sig_ty = Value::Sigma {
        name: "_".into(),
        dom: Box::new(Value::Prim(Prim::Void)),
        cod: Closure::new(vec![], Core::Prim(Prim::Void)),
    };
    let mut vts = vec![Some(sig_ty.clone()), Some(sig_ty.clone())];
    let p = Value::Var(0);
    let eta = Value::Pair(
        Box::new(Value::Fst(Box::new(Value::Var(0)))),
        Box::new(Value::Snd(Box::new(Value::Var(0)))),
    );
    assert!(conv_at_closed(2, &p, &eta, &sig_ty, &mut vts, &globals));
    // Control: different neutrals stay unequal through eta.
    let q = Value::Pair(
        Box::new(Value::Fst(Box::new(Value::Var(1)))),
        Box::new(Value::Snd(Box::new(Value::Var(1)))),
    );
    assert!(!conv_at_closed(2, &p, &q, &sig_ty, &mut vts, &globals));
    // Canonicals of other types never expand.
    let inl = Value::Inl(Box::new(Value::Var(0)));
    assert!(!conv_at_closed(2, &eta, &inl, &sig_ty, &mut vts, &globals));
}