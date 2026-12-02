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
            format!("({} {})", pretty_core_with(f, names, gnames), pretty_core_with(a, names, gnames))
        }
        Core::Let { name, ann, val, body } => {
            let ann_s = match ann {
                Some(a) => pretty_core_with(a, names, gnames),
                None => "_".to_string(),
            };
            let val_s = pretty_core_with(val, names, gnames);
            let disp = if name == "_" { "_".to_string() } else { freshen(name, names) };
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