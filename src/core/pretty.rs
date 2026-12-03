//! Pretty-printing for Core terms and NbE Values.

use super::ir::{Core, GlobalVals, Value, FUEL_LIMIT};
use super::quote::quote;

// ---------------------------------------------------------------------------
// Pretty-printing (de Bruijn core with a name stack)
// ---------------------------------------------------------------------------

/// Render a core term with shadowing-avoiding names. `names` maps levels to
/// display names (outermost first); globals render as `g<ix>` unless global
/// names are supplied.
pub fn pretty_core(term: &Core, globals_names: &[String]) -> String {
    let mut names: Vec<String> = Vec::new();
    pretty_core_with(term, &mut names, globals_names)
}

/// Render a core term starting from an outer local binder context (`initial_names`,
/// outermost first).
pub fn pretty_core_in_ctx(
    term: &Core,
    initial_names: &[String],
    globals_names: &[String],
) -> String {
    let mut names = initial_names.to_vec();
    pretty_core_with(term, &mut names, globals_names)
}

fn freshen(base: &str, taken: &[String]) -> String {
    if !taken.iter().any(|n| n == base) {
        return base.to_string();
    }
    let mut i = 1u32;
    loop {
        let cand = format!("{base}{i}");
        if !taken.iter().any(|n| n == &cand) {
            return cand;
        }
        i += 1;
    }
}

fn pretty_core_with(term: &Core, names: &mut Vec<String>, gnames: &[String]) -> String {
    match term {
        Core::Bound(ix) => {
            if *ix < names.len() {
                names[names.len() - 1 - ix].clone()
            } else {
                format!("?b{ix}")
            }
        }
        Core::Global(g, _) => gnames.get(*g).cloned().unwrap_or_else(|| format!("g{g}")),
        Core::Sort(s) => s.to_string(),
        Core::Prim(p) => p.name().to_string(),
        Core::Pi { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            let dom_s = pretty_core_with(dom, names, gnames);
            names.push(disp.clone());
            let cod_s = pretty_core_with(cod, names, gnames);
            names.pop();
            if disp == "_" {
                format!("({dom_s} -> {cod_s})")
            } else {
                format!("(({disp} : {dom_s}) -> {cod_s})")
            }
        }
        Core::Lam { name, body } => {
            // Collect nested lambdas: `\x y. b`.
            let mut params = vec![name.clone()];
            let mut cur = &**body;
            while let Core::Lam { name: n, body: b } = cur {
                params.push(n.clone());
                cur = b;
            }
            // Freshen all params against the context.
            let mut disp_params = Vec::new();
            for p in &params {
                let d = if p == "_" || p.is_empty() {
                    "_".to_string()
                } else {
                    freshen(p, names)
                };
                names.push(d.clone());
                disp_params.push(d);
            }
            let body_s = pretty_core_with(cur, names, gnames);
            for _ in &params {
                names.pop();
            }
            format!("\\{} . {body_s}", disp_params.join(" "))
        }
        Core::Sigma { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            let dom_s = pretty_core_with(dom, names, gnames);
            names.push(disp.clone());
            let cod_s = pretty_core_with(cod, names, gnames);
            names.pop();
            if disp == "_" {
                format!("({dom_s} and {cod_s})")
            } else {
                format!("(({disp} : {dom_s}) and {cod_s})")
            }
        }
        Core::Pair(a, b) => {
            format!(
                "({}, {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(b, names, gnames)
            )
        }
        Core::Either(a, b) => {
            format!(
                "({} or {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(b, names, gnames)
            )
        }
        Core::Inl(a) => {
            format!("(inl {})", pretty_core_with(a, names, gnames))
        }
        Core::Inr(b) => {
            format!("(inr {})", pretty_core_with(b, names, gnames))
        }
        Core::Quotient(a, r) => {
            format!(
                "(Quot {} {})",
                pretty_core_with(a, names, gnames),
                pretty_core_with(r, names, gnames)
            )
        }
        Core::QuotMk(a) => {
            format!("(quot_mk {})", pretty_core_with(a, names, gnames))
        }
        Core::Fst(p) => {
            format!("(fst {})", pretty_core_with(p, names, gnames))
        }
        Core::Snd(p) => {
            format!("(snd {})", pretty_core_with(p, names, gnames))
        }
        Core::App(f, a) => {
            format!(
                "({} {})",
                pretty_core_with(f, names, gnames),
                pretty_core_with(a, names, gnames)
            )
        }
        Core::Let {
            name,
            ann,
            val,
            body,
        } => {
            let ann_s = match ann {
                Some(a) => pretty_core_with(a, names, gnames),
                None => "_".to_string(),
            };
            let val_s = pretty_core_with(val, names, gnames);
            let disp = if name == "_" {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            names.push(disp.clone());
            let body_s = pretty_core_with(body, names, gnames);
            names.pop();
            format!("(let {disp} : {ann_s} = {val_s} in {body_s})")
        }
        Core::Ann(e, t) => {
            format!(
                "({} : {})",
                pretty_core_with(e, names, gnames),
                pretty_core_with(t, names, gnames)
            )
        }
        // Holes display as written (`_`); positions come from spans in hole
        // error messages, so distinct holes need no numbering here.
        Core::Hole { .. } => "_".to_string(),
    }
}

/// Render a value by quoting it first (for error messages).
pub fn pretty_value(v: &Value, level: usize, globals: &GlobalVals, gnames: &[String]) -> String {
    let mut fuel = FUEL_LIMIT;
    match quote(level, v, globals, &mut fuel, 0) {
        Ok(c) => pretty_core(&c, gnames),
        Err(_) => "<stuck>".to_string(),
    }
}

/// Render a value using known local binder names (`local_names`, outermost first).
pub fn pretty_value_in_ctx(
    v: &Value,
    level: usize,
    local_names: &[String],
    globals: &GlobalVals,
    gnames: &[String],
) -> String {
    let mut fuel = FUEL_LIMIT;
    match quote(level, v, globals, &mut fuel, 0) {
        Ok(c) => {
            let names = build_display_names(level, local_names);
            pretty_core_in_ctx(&c, &names, gnames)
        }
        Err(_) => "<stuck>".to_string(),
    }
}

/// Precedence-aware human-readable core printer (omits redundant parens for
/// `f a b` and `A -> B -> C`).
pub fn pretty_core_human(
    term: &Core,
    initial_names: &[String],
    globals_names: &[String],
) -> String {
    let mut names = initial_names.to_vec();
    pretty_core_human_prec(term, &mut names, globals_names, PREC_TOP)
}

/// Render a core term in human-readable form using known local binder names
/// (`local_names`, outermost first, padded/freshened to `level`).
pub fn pretty_core_display(
    term: &Core,
    level: usize,
    local_names: &[String],
    gnames: &[String],
) -> String {
    let names = build_display_names(level, local_names);
    pretty_core_human(term, &names, gnames)
}

/// Render a value in human-readable form using known local binder names.
/// When `normalize` is false, globals stay folded (quoted with empty `GlobalVals`);
/// when `normalize` is true, full delta/beta/iota normalization is applied.
pub fn pretty_value_display(
    v: &Value,
    level: usize,
    local_names: &[String],
    globals: &GlobalVals,
    gnames: &[String],
    normalize: bool,
) -> String {
    let mut fuel = FUEL_LIMIT;
    let empty = GlobalVals::new();
    let quote_globals = if normalize { globals } else { &empty };
    match quote(level, v, quote_globals, &mut fuel, 0) {
        Ok(c) => {
            let names = build_display_names(level, local_names);
            pretty_core_human(&c, &names, gnames)
        }
        Err(_) => "<stuck>".to_string(),
    }
}

fn build_display_names(level: usize, local_names: &[String]) -> Vec<String> {
    let mut names = Vec::with_capacity(level);
    for i in 0..level {
        let raw = local_names.get(i).map(|s| s.as_str()).unwrap_or("");
        let name = if raw.is_empty() || raw == "_" {
            format!("x{i}")
        } else {
            freshen(raw, &names)
        };
        names.push(name);
    }
    names
}

const PREC_TOP: u8 = 0;
const PREC_OR: u8 = 1;
const PREC_AND: u8 = 2;
const PREC_APP: u8 = 3;
const PREC_ATOM: u8 = 4;

fn wrap_if(s: String, need_parens: bool) -> String {
    if need_parens {
        format!("({s})")
    } else {
        s
    }
}

fn pretty_core_human_prec(
    term: &Core,
    names: &mut Vec<String>,
    gnames: &[String],
    parent_prec: u8,
) -> String {
    match term {
        Core::Bound(ix) => {
            if *ix < names.len() {
                names[names.len() - 1 - ix].clone()
            } else {
                format!("?b{ix}")
            }
        }
        Core::Global(g, _) => gnames.get(*g).cloned().unwrap_or_else(|| format!("g{g}")),
        Core::Sort(s) => s.to_string(),
        Core::Prim(p) => p.name().to_string(),
        Core::Hole { .. } => "_".to_string(),
        Core::Pair(a, b) => {
            let sa = pretty_core_human_prec(a, names, gnames, PREC_TOP);
            let sb = pretty_core_human_prec(b, names, gnames, PREC_TOP);
            format!("({sa}, {sb})")
        }
        Core::Ann(e, t) => {
            let se = pretty_core_human_prec(e, names, gnames, PREC_TOP);
            let st = pretty_core_human_prec(t, names, gnames, PREC_TOP);
            format!("({se} : {st})")
        }
        Core::Pi { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            let s = if disp == "_" {
                let dom_s = pretty_core_human_prec(dom, names, gnames, PREC_APP);
                names.push(disp);
                let cod_s = pretty_core_human_prec(cod, names, gnames, PREC_TOP);
                names.pop();
                format!("{dom_s} -> {cod_s}")
            } else {
                let dom_s = pretty_core_human_prec(dom, names, gnames, PREC_TOP);
                names.push(disp.clone());
                let cod_s = pretty_core_human_prec(cod, names, gnames, PREC_TOP);
                names.pop();
                format!("({disp} : {dom_s}) -> {cod_s}")
            };
            wrap_if(s, parent_prec > PREC_TOP)
        }
        Core::Lam { name, body } => {
            let mut params = vec![name.clone()];
            let mut cur = &**body;
            while let Core::Lam { name: n, body: b } = cur {
                params.push(n.clone());
                cur = b;
            }
            let mut disp_params = Vec::new();
            for p in &params {
                let d = if p == "_" || p.is_empty() {
                    "_".to_string()
                } else {
                    freshen(p, names)
                };
                names.push(d.clone());
                disp_params.push(d);
            }
            let body_s = pretty_core_human_prec(cur, names, gnames, PREC_TOP);
            for _ in &params {
                names.pop();
            }
            let s = format!("\\{}. {body_s}", disp_params.join(" "));
            wrap_if(s, parent_prec > PREC_TOP)
        }
        Core::Let {
            name,
            ann,
            val,
            body,
        } => {
            let val_s = pretty_core_human_prec(val, names, gnames, PREC_TOP);
            let ann_part = match ann {
                Some(a) => format!(" : {}", pretty_core_human_prec(a, names, gnames, PREC_TOP)),
                None => String::new(),
            };
            let disp = if name == "_" {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            names.push(disp.clone());
            let body_s = pretty_core_human_prec(body, names, gnames, PREC_TOP);
            names.pop();
            let s = format!("let {disp}{ann_part} = {val_s} in {body_s}");
            wrap_if(s, parent_prec > PREC_TOP)
        }
        Core::Either(a, b) => {
            let sa = pretty_core_human_prec(a, names, gnames, PREC_AND);
            let sb = pretty_core_human_prec(b, names, gnames, PREC_OR);
            wrap_if(format!("{sa} or {sb}"), parent_prec > PREC_OR)
        }
        Core::Sigma { name, dom, cod } => {
            let disp = if name == "_" || name.is_empty() {
                "_".to_string()
            } else {
                freshen(name, names)
            };
            if disp == "_" {
                let dom_s = pretty_core_human_prec(dom, names, gnames, PREC_APP);
                names.push(disp);
                let cod_s = pretty_core_human_prec(cod, names, gnames, PREC_AND);
                names.pop();
                wrap_if(format!("{dom_s} and {cod_s}"), parent_prec > PREC_AND)
            } else {
                let dom_s = pretty_core_human_prec(dom, names, gnames, PREC_TOP);
                names.push(disp.clone());
                let cod_s = pretty_core_human_prec(cod, names, gnames, PREC_TOP);
                names.pop();
                wrap_if(
                    format!("({disp} : {dom_s}) and {cod_s}"),
                    parent_prec > PREC_TOP,
                )
            }
        }
        Core::App(f, a) => {
            let sf = pretty_core_human_prec(f, names, gnames, PREC_APP);
            let sa = pretty_core_human_prec(a, names, gnames, PREC_ATOM);
            wrap_if(format!("{sf} {sa}"), parent_prec > PREC_APP)
        }
        Core::Inl(a) => {
            let sa = pretty_core_human_prec(a, names, gnames, PREC_ATOM);
            wrap_if(format!("inl {sa}"), parent_prec > PREC_APP)
        }
        Core::Inr(b) => {
            let sb = pretty_core_human_prec(b, names, gnames, PREC_ATOM);
            wrap_if(format!("inr {sb}"), parent_prec > PREC_APP)
        }
        Core::Fst(p) => {
            let sp = pretty_core_human_prec(p, names, gnames, PREC_ATOM);
            wrap_if(format!("fst {sp}"), parent_prec > PREC_APP)
        }
        Core::Snd(p) => {
            let sp = pretty_core_human_prec(p, names, gnames, PREC_ATOM);
            wrap_if(format!("snd {sp}"), parent_prec > PREC_APP)
        }
        Core::QuotMk(a) => {
            let sa = pretty_core_human_prec(a, names, gnames, PREC_ATOM);
            wrap_if(format!("quot_mk {sa}"), parent_prec > PREC_APP)
        }
        Core::Quotient(a, r) => {
            let sa = pretty_core_human_prec(a, names, gnames, PREC_ATOM);
            let sr = pretty_core_human_prec(r, names, gnames, PREC_ATOM);
            wrap_if(format!("Quot {sa} {sr}"), parent_prec > PREC_APP)
        }
    }
}
