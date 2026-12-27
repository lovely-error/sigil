//! Single source of truth for primitive constant types (used by both
//! type-directed conversion and type inference).

use super::eval::eval;
use super::ir::{Core, Env, EvalError, GlobalVals, Prim, Value};
use crate::levels::{Level, Sort};
use std::sync::Arc;

/// Build the closed `Core` type of a primitive constant, calling `mk_sort` for
/// each level-polymorphic sort position (`Type0` in conversion, fresh level
/// variables in type inference) while pinning `*` wherever small predicates
/// are required (`QuotInd` motive `P`, inlined `LEIB` predicates).
pub fn prim_type_core(p: Prim, mk_sort: &mut dyn FnMut() -> Core) -> Option<Core> {
    let b = Core::Bound;
    let app = |f: Core, a: Core| Core::App(Box::new(f), Box::new(a));
    let pair = |a: Core, c: Core| Core::Pair(Box::new(a), Box::new(c));
    let pi = |name: &str, dom: Core, cod: Core| Core::Pi {
        name: name.to_string(),
        dom: Box::new(dom),
        cod: Arc::new(cod),
    };
    let sigma = |name: &str, dom: Core, cod: Core| Core::Sigma {
        name: name.to_string(),
        dom: Box::new(dom),
        cod: Arc::new(cod),
    };
    let either = |a: Core, c: Core| Core::Either(Box::new(a), Box::new(c));
    let inl = |a: Core| Core::Inl(Box::new(a));
    let inr = |c: Core| Core::Inr(Box::new(c));
    let star = || Core::Sort(Sort::Star);
    match p {
        Prim::Absurd => Some(pi("A", mk_sort(), pi("_", Core::Prim(Prim::Void), b(1)))),
        Prim::SigRect => {
            let s_a = mk_sort();
            let s_b = mk_sort();
            let s_p = mk_sort();
            let sigma_ab = sigma("x", b(1), app(b(1), b(0)));
            Some(pi(
                "A",
                s_a,
                pi(
                    "B",
                    pi("_", b(0), s_b),
                    pi(
                        "P",
                        pi("_", sigma_ab, s_p),
                        pi(
                            "f",
                            pi(
                                "a",
                                b(2),
                                pi("b", app(b(2), b(0)), app(b(2), pair(b(1), b(0)))),
                            ),
                            pi("p", sigma("x", b(3), app(b(3), b(0))), app(b(2), b(0))),
                        ),
                    ),
                ),
            ))
        }
        Prim::EitherRect => {
            let s_a = mk_sort();
            let s_b = mk_sort();
            let s_p = mk_sort();
            let either_ab = either(b(1), b(0));
            Some(pi(
                "A",
                s_a,
                pi(
                    "B",
                    s_b,
                    pi(
                        "P",
                        pi("_", either_ab, s_p),
                        pi(
                            "f",
                            pi("a", b(2), app(b(1), inl(b(0)))),
                            pi(
                                "g",
                                pi("b", b(2), app(b(2), inr(b(0)))),
                                pi("e", either(b(4), b(3)), app(b(3), b(0))),
                            ),
                        ),
                    ),
                ),
            ))
        }
        Prim::UnitRect => {
            let s_p = mk_sort();
            Some(pi(
                "P",
                pi("_", Core::Prim(Prim::Unit), s_p),
                pi(
                    "b",
                    app(b(0), Core::Prim(Prim::Pt)),
                    pi("u", Core::Prim(Prim::Unit), app(b(2), b(0))),
                ),
            ))
        }
        Prim::W => {
            let s_a = mk_sort();
            let s_b = mk_sort();
            let s_m = mk_sort();
            Some(pi("A", s_a, pi("B", pi("_", b(0), s_b), s_m)))
        }
        Prim::Sup => {
            let s_a = mk_sort();
            let s_b = mk_sort();
            Some(pi(
                "A",
                s_a,
                pi(
                    "B",
                    pi("_", b(0), s_b),
                    pi(
                        "a",
                        b(1),
                        pi(
                            "f",
                            pi(
                                "_",
                                app(b(1), b(0)),
                                app(app(Core::Prim(Prim::W), b(3)), b(2)),
                            ),
                            app(app(Core::Prim(Prim::W), b(3)), b(2)),
                        ),
                    ),
                ),
            ))
        }
        Prim::WRect => {
            let s_a = mk_sort();
            let s_b = mk_sort();
            let s_p = mk_sort();
            Some(pi(
                "A",
                s_a,
                pi(
                    "B",
                    pi("_", b(0), s_b),
                    pi(
                        "P",
                        pi("_", app(app(Core::Prim(Prim::W), b(1)), b(0)), s_p),
                        pi(
                            "s",
                            pi(
                                "a",
                                b(2),
                                pi(
                                    "f",
                                    pi(
                                        "_",
                                        app(b(2), b(0)),
                                        app(app(Core::Prim(Prim::W), b(4)), b(3)),
                                    ),
                                    pi(
                                        "ih",
                                        pi("b", app(b(3), b(1)), app(b(3), app(b(1), b(0)))),
                                        app(
                                            b(3),
                                            app(
                                                app(
                                                    app(app(Core::Prim(Prim::Sup), b(5)), b(4)),
                                                    b(2),
                                                ),
                                                b(1),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            pi(
                                "w",
                                app(app(Core::Prim(Prim::W), b(3)), b(2)),
                                app(b(2), b(0)),
                            ),
                        ),
                    ),
                ),
            ))
        }
        Prim::QuotLift => {
            let s_a = mk_sort();
            let s_r = mk_sort();
            let s_b = mk_sort();
            let leib = pi(
                "Q2",
                pi("_", b(4), star()),
                pi("_", app(b(0), app(b(4), b(3))), app(b(1), app(b(5), b(3)))),
            );
            Some(pi(
                "A",
                s_a,
                pi(
                    "R",
                    pi("_", b(0), pi("_", b(1), s_r)),
                    pi(
                        "B",
                        s_b,
                        pi(
                            "f",
                            pi("_", b(2), b(1)),
                            pi(
                                "h",
                                pi(
                                    "a",
                                    b(3),
                                    pi("b", b(4), pi("_", app(app(b(4), b(1)), b(0)), leib)),
                                ),
                                pi("q", Core::Quotient(Box::new(b(4)), Box::new(b(3))), b(3)),
                            ),
                        ),
                    ),
                ),
            ))
        }
        Prim::QuotInd => {
            let s_a = mk_sort();
            let s_r = mk_sort();
            let e_ab = app(
                app(
                    app(app(app(Core::Prim(Prim::QuotSound), b(7)), b(6)), b(3)),
                    b(2),
                ),
                b(1),
            );
            let transported = app(app(e_ab, b(5)), app(b(4), b(3)));
            let t_fam = app(b(4), Core::QuotMk(Box::new(b(1))));
            let leib = pi(
                "Q2",
                pi("_", t_fam, star()),
                pi("_", app(b(0), transported), app(b(1), app(b(5), b(3)))),
            );
            Some(pi(
                "A",
                s_a,
                pi(
                    "R",
                    pi("_", b(0), pi("_", b(1), s_r)),
                    pi(
                        "P",
                        pi("_", Core::Quotient(Box::new(b(1)), Box::new(b(0))), star()),
                        pi(
                            "f",
                            pi("a", b(2), app(b(1), Core::QuotMk(Box::new(b(0))))),
                            pi(
                                "coh",
                                pi(
                                    "a",
                                    b(3),
                                    pi("b", b(4), pi("_", app(app(b(4), b(1)), b(0)), leib)),
                                ),
                                pi(
                                    "q",
                                    Core::Quotient(Box::new(b(4)), Box::new(b(3))),
                                    app(b(3), b(0)),
                                ),
                            ),
                        ),
                    ),
                ),
            ))
        }
        Prim::QuotSound => {
            let s_a = mk_sort();
            let s_r = mk_sort();
            let quot = Core::Quotient(Box::new(b(4)), Box::new(b(3)));
            let leib = pi(
                "Q2",
                pi("_", quot, star()),
                pi(
                    "_",
                    app(b(0), Core::QuotMk(Box::new(b(3)))),
                    app(b(1), Core::QuotMk(Box::new(b(3)))),
                ),
            );
            Some(pi(
                "A",
                s_a,
                pi(
                    "R",
                    pi("_", b(0), pi("_", b(1), s_r)),
                    pi(
                        "a",
                        b(1),
                        pi("b", b(2), pi("_", app(app(b(2), b(1)), b(0)), leib)),
                    ),
                ),
            ))
        }
        Prim::Void | Prim::Unit | Prim::Pt => None,
    }
}

/// Evaluate a primitive constant's type in the empty environment using `mk_sort`
/// for polymorphic sort positions.
pub fn eval_prim_type(
    p: Prim,
    mk_sort: &mut dyn FnMut() -> Core,
) -> Option<Result<Value, EvalError>> {
    prim_type_core(p, mk_sort).map(|core| eval(&core, &Env::new(), &GlobalVals::new()))
}

/// Conversion-level type of a primitive constant, using `Type0` for
/// level-polymorphic sort positions (since `conv_at_m` delegates every `Sort(_)`
/// to `conv_type_m` regardless of level) and `*` wherever small predicates are
/// fixed (`QuotInd` motive `P`, inlined `LEIB` predicates).
pub fn prim_conv_type(p: Prim) -> Option<Value> {
    use std::sync::OnceLock;
    let init = || {
        let mut ty0 = || Core::Sort(Sort::Type(Level::Const(0)));
        eval_prim_type(p, &mut ty0)
            .expect("matched primitive has a type")
            .expect("closed primitive type evaluates")
    };
    match p {
        Prim::Absurd => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::SigRect => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::EitherRect => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::UnitRect => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::W => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::Sup => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::WRect => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::QuotLift => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::QuotInd => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::QuotSound => {
            static CELL: OnceLock<Value> = OnceLock::new();
            Some(CELL.get_or_init(init).clone())
        }
        Prim::Void | Prim::Unit | Prim::Pt => None,
    }
}
