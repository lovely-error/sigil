//! Universe levels, constraints, and the satisfiability check.
//!
//! ECC-shaped hierarchy, Phase 1 (see `check.rs` header for the full story):
//! - `Level ::= Const(n) | Var(a)`. Deliberately NO `Succ`/`Max`: instead of
//!   computing successors and maxima symbolically, formation mints a fresh
//!   level variable with `<=` constraints (`Type(l) : Type(?m)` with `l < ?m`;
//!   Pi/Sigma/Either at `Type(?m)` with both sides `<= ?m`). Concrete inputs
//!   still compute directly (no variables, no constraints).
//! - `Star` (`*`, impredicative bottom) is NOT a level: level variables range
//!   over `Type`-levels (`>= 0`) only. For constraint math `Star` ranks as
//!   `-1`, so `Star <= anything` is free and `anything <= Star` (other than
//!   `Star` itself) is unsatisfiable.
//! - Constraints are difference constraints (`Le`/`Lt`) over `i64` ranks.
//!   Satisfiability = no negative cycle (Bellman-Ford with all-zero init, so
//!   disconnected components are covered too) plus the `>= 0` floor for vars.
//! - `LevelSupply` is an explicit per-checker counter (no process-global
//!   mutable state), so parallel test runs and independent `Checker` instances
//!   are completely isolated and deterministic.

use std::cmp::Reverse;
use std::collections::hash_map::Entry;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::fmt;

/// A universe level: concrete `Const(n)` (`Type0`, `Type1`, ...) or an
/// inference variable `Var(a)` (surface `Type`, typical ambiguity).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Level {
    Const(u32),
    Var(u32),
}

/// The sorts. `Star` (`*`) is the impredicative bottom; `Type(l)` is level
/// `l` of a predicative-in-the-large hierarchy (`Type0`, `Type1`, ... and
/// inference variables from bare surface `Type`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Star,
    Type(Level),
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Star => write!(f, "*"),
            Sort::Type(Level::Const(0)) => write!(f, "Type0"),
            Sort::Type(Level::Const(n)) => write!(f, "Type{n}"),
            Sort::Type(Level::Var(a)) => write!(f, "Type(?{a})"),
        }
    }
}

/// Relation between levels: `<=` (`Le`, offset 0), `<` (`Lt`, offset 1), or
/// `Plus(k)` (`lhs + k <= rhs`, canonicalized so `0 => Le`, `1 => Lt`, and
/// `k >= 2` represents projected strict chains such as `a < ?m < b`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Rel {
    Le,
    Lt,
    Plus(u32),
}

impl Rel {
    /// Non-negative integer offset `k` such that `lhs rel rhs` means `lhs + k <= rhs`.
    pub fn offset(self) -> u32 {
        match self {
            Rel::Le => 0,
            Rel::Lt => 1,
            Rel::Plus(k) => k,
        }
    }

    /// Canonical constructor from a non-negative offset `k` (`lhs + k <= rhs`).
    pub fn from_offset(k: u32) -> Self {
        match k {
            0 => Rel::Le,
            1 => Rel::Lt,
            k => Rel::Plus(k),
        }
    }
}

/// One level constraint `lhs rel rhs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Constraint {
    pub lhs: Level,
    pub rhs: Level,
    pub rel: Rel,
}

impl Constraint {
    pub fn new(lhs: Level, rel: Rel, rhs: Level) -> Self {
        Self {
            lhs,
            rhs,
            rel: Rel::from_offset(rel.offset()),
        }
    }

    /// True if the constraint is unconditionally satisfied under the `>= 0`
    /// variable floor (e.g. `a <= a`, `0 <= ?v`, or a valid concrete bound).
    pub fn is_trivial(&self) -> bool {
        let off = self.rel.offset();
        match (self.lhs, self.rhs) {
            (a, b) if a == b && off == 0 => true,
            (Level::Const(0), Level::Var(_)) if off == 0 => true,
            (Level::Const(m), Level::Const(n)) => (m as u64) + (off as u64) <= (n as u64),
            _ => false,
        }
    }
}

impl fmt::Display for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.rel {
            Rel::Le | Rel::Plus(0) => write!(f, "{} <= {}", self.lhs, self.rhs),
            Rel::Lt | Rel::Plus(1) => write!(f, "{} < {}", self.lhs, self.rhs),
            Rel::Plus(k) => write!(f, "{} + {k} <= {}", self.lhs, self.rhs),
        }
    }
}

impl fmt::Display for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Level::Const(n) => write!(f, "{n}"),
            Level::Var(a) => write!(f, "?{a}"),
        }
    }
}

/// Deterministic, per-checker supply of fresh universe level variable ids.
#[derive(Debug, Clone, Default)]
pub struct LevelSupply {
    next: u32,
}

impl LevelSupply {
    pub fn new() -> Self {
        Self { next: 0 }
    }

    /// Mint a fresh level variable id, failing loudly rather than wrapping if
    /// the `u32` supply is ever exhausted.
    pub fn fresh(&mut self) -> u32 {
        let id = self.next;
        self.next = id
            .checked_add(1)
            .expect("universe level variable supply exhausted");
        id
    }

    /// Mint a fresh `Level::Var(id)`.
    pub fn fresh_level(&mut self) -> Level {
        Level::Var(self.fresh())
    }

    /// Next fresh level variable id that will be minted (monotone high-water mark).
    pub fn next_id(&self) -> u32 {
        self.next
    }
}

/// Substitute levels through one side of a constraint.
fn subst_side(l: Level, m: &HashMap<u32, Level>) -> Level {
    match l {
        Level::Const(n) => Level::Const(n),
        Level::Var(a) => m.get(&a).copied().unwrap_or(Level::Var(a)),
    }
}

/// Substitute universe levels through a constraint (scheme instantiation).
pub fn subst_level_constraint(c: &Constraint, m: &HashMap<u32, Level>) -> Constraint {
    Constraint::new(subst_side(c.lhs, m), c.rel, subst_side(c.rhs, m))
}

/// A satisfiable difference-constraint graph together with Bellman-Ford
/// potentials `pot` satisfying `w + pot[u] - pot[v] >= 0` for every edge
/// `(u, v, w)`, ready for O(|V_vis| * (|E| + |V| log |V|)) exact projection.
#[derive(Debug, Clone)]
pub struct SolvedConstraints {
    ids: Vec<u32>,
    idx: HashMap<u32, usize>,
    edges: Vec<(usize, usize, i64)>,
    pot: Vec<i64>,
}

impl SolvedConstraints {
    /// Exact existential projection of the solved constraint system onto
    /// `visible` level variables (eliminating all hidden variables via Johnson
    /// reweighting + Dijkstra from `visible ∪ {0}`, followed by 0-weight SCC
    /// partitioning and exact transitive reduction).
    ///
    /// Semantic equivalence: for every assignment `σ : visible -> Z_{>= 0}`,
    /// `(∃ τ : hidden -> Z_{>= 0}. (σ ∪ τ) |= cs)  <=>  σ |= projected`.
    pub fn project(&self, visible: &[u32]) -> Result<Vec<Constraint>, String> {
        let mut active_vis: Vec<(u32, usize)> = Vec::new();
        let mut seen_vis: HashSet<u32> = HashSet::new();
        for &v in visible {
            if seen_vis.insert(v) {
                if let Some(&node) = self.idx.get(&v) {
                    active_vis.push((v, node));
                }
            }
        }
        if active_vis.is_empty() {
            return Ok(Vec::new());
        }

        let nvars = self.ids.len();
        let z = nvars;
        let nnodes = nvars + 1;
        let nvis = active_vis.len();
        let pz = nvis;
        let k = nvis + 1;

        let mut pnode = Vec::with_capacity(k);
        for &(_, node) in &active_vis {
            pnode.push(node);
        }
        pnode.push(z);

        // Build Johnson-reweighted adjacency list (all edge weights >= 0).
        let mut adj: Vec<Vec<(usize, i64)>> = vec![Vec::new(); nnodes];
        for &(u, v, w) in &self.edges {
            let rw = w
                .checked_add(self.pot[u])
                .and_then(|x| x.checked_sub(self.pot[v]))
                .ok_or_else(|| "universe constraint arithmetic overflow".to_string())?;
            debug_assert!(rw >= 0, "Bellman-Ford potential must yield non-negative edge");
            adj[u].push((v, rw));
        }

        // Shortest paths between every pair in `active_vis ∪ {z}` via Dijkstra.
        let mut dist_mat: Vec<Vec<Option<i64>>> = vec![vec![None; k]; k];
        let mut d_rw = vec![i64::MAX; nnodes];
        let mut heap: BinaryHeap<Reverse<(i64, usize)>> = BinaryHeap::new();
        for i in 0..k {
            let src = pnode[i];
            d_rw.fill(i64::MAX);
            heap.clear();
            d_rw[src] = 0;
            heap.push(Reverse((0, src)));
            while let Some(Reverse((d, u))) = heap.pop() {
                if d > d_rw[u] {
                    continue;
                }
                for &(v, rw) in &adj[u] {
                    let nd = d
                        .checked_add(rw)
                        .ok_or_else(|| "universe constraint arithmetic overflow".to_string())?;
                    if nd < d_rw[v] {
                        d_rw[v] = nd;
                        heap.push(Reverse((nd, v)));
                    }
                }
            }
            for j in 0..k {
                let tgt = pnode[j];
                if d_rw[tgt] != i64::MAX {
                    let true_d = d_rw[tgt]
                        .checked_sub(self.pot[src])
                        .and_then(|x| x.checked_add(self.pot[tgt]))
                        .ok_or_else(|| "universe constraint arithmetic overflow".to_string())?;
                    dist_mat[i][j] = Some(true_d);
                }
            }
        }

        let same_scc = |a: usize, b: usize| -> bool {
            matches!(
                (dist_mat[a][b], dist_mat[b][a]),
                (Some(d1), Some(d2)) if d1.checked_add(d2) == Some(0)
            )
        };

        let mut out: Vec<Constraint> = Vec::new();

        // 1. Variables in `z`'s 0-weight SCC are pinned to an exact constant `c >= 0`.
        let mut assigned = vec![false; nvis];
        for i in 0..nvis {
            if same_scc(pz, i) {
                assigned[i] = true;
                let c_i64 = dist_mat[pz][i].expect("z-SCC distance exists");
                debug_assert!(c_i64 >= 0);
                let c = u32::try_from(c_i64)
                    .map_err(|_| "universe constraint arithmetic overflow".to_string())?;
                out.push(Constraint::new(
                    Level::Var(active_vis[i].0),
                    Rel::Le,
                    Level::Const(c),
                ));
                if c > 0 {
                    out.push(Constraint::new(
                        Level::Const(c),
                        Rel::Le,
                        Level::Var(active_vis[i].0),
                    ));
                }
            }
        }

        // 2. Partition remaining variables into equality SCCs (`d(u, v) = d(v, u) = 0`),
        //    emitting a minimal cycle per SCC and keeping the first member as representative.
        let mut reps: Vec<usize> = Vec::with_capacity(nvis + 1);
        for i in 0..nvis {
            if assigned[i] {
                continue;
            }
            let mut scc = vec![i];
            assigned[i] = true;
            for j in (i + 1)..nvis {
                if !assigned[j] && same_scc(i, j) {
                    debug_assert_eq!(dist_mat[i][j], Some(0));
                    debug_assert_eq!(dist_mat[j][i], Some(0));
                    assigned[j] = true;
                    scc.push(j);
                }
            }
            reps.push(i);
            if scc.len() >= 2 {
                for w in 0..scc.len() {
                    let u = active_vis[scc[w]].0;
                    let v = active_vis[scc[(w + 1) % scc.len()]].0;
                    out.push(Constraint::new(Level::Var(u), Rel::Le, Level::Var(v)));
                }
            }
        }
        reps.push(pz);

        // 3. Exact transitive reduction on the quotient graph over `reps`
        //    (strictly positive cycles guarantee unique minimal edge set).
        for &a in &reps {
            for &b in &reps {
                if a == b {
                    continue;
                }
                let Some(dab) = dist_mat[a][b] else {
                    continue;
                };
                // Implicit `>= 0` floor (`a -> z` weight 0) is always enforced.
                if b == pz && dab == 0 {
                    continue;
                }
                let redundant = reps.iter().any(|&w| {
                    w != a
                        && w != b
                        && matches!(
                            (dist_mat[a][w], dist_mat[w][b]),
                            (Some(daw), Some(dwb)) if (daw as i128) + (dwb as i128) <= (dab as i128)
                        )
                });
                if redundant {
                    continue;
                }
                if a == pz {
                    debug_assert!(dab >= 0);
                    let n = u32::try_from(dab)
                        .map_err(|_| "universe constraint arithmetic overflow".to_string())?;
                    out.push(Constraint::new(
                        Level::Var(active_vis[b].0),
                        Rel::Le,
                        Level::Const(n),
                    ));
                } else if b == pz {
                    debug_assert!(dab < 0);
                    let m = u32::try_from(-dab)
                        .map_err(|_| "universe constraint arithmetic overflow".to_string())?;
                    out.push(Constraint::new(
                        Level::Const(m),
                        Rel::Le,
                        Level::Var(active_vis[a].0),
                    ));
                } else {
                    // Every positive-weight edge leaves `z`, so any path with `dab > 0`
                    // factors through `pz` and was eliminated by `w = pz` above.
                    debug_assert!(dab <= 0);
                    let k = u32::try_from(-dab)
                        .map_err(|_| "universe constraint arithmetic overflow".to_string())?;
                    out.push(Constraint::new(
                        Level::Var(active_vis[b].0),
                        Rel::from_offset(k),
                        Level::Var(active_vis[a].0),
                    ));
                }
            }
        }

        Ok(out)
    }
}

/// Solve a set of difference constraints via Bellman-Ford, returning either
/// the solved graph + Johnson potentials (for optional exact projection) or
/// a descriptive unsatisfiability error.
pub fn solve_constraints(cs: &[Constraint]) -> Result<SolvedConstraints, String> {
    // Collect variable ids in O(|cs|) preserving first-seen order.
    let mut ids: Vec<u32> = Vec::new();
    let mut idx: HashMap<u32, usize> = HashMap::new();
    for c in cs {
        for l in [c.lhs, c.rhs] {
            if let Level::Var(a) = l {
                if let Entry::Vacant(e) = idx.entry(a) {
                    e.insert(ids.len());
                    ids.push(a);
                }
            }
        }
    }
    let nvars = ids.len();
    // Node `nvars` is the constant-zero reference. Edges `(u, v, w)` mean
    // `x_v <= x_u + w`. Variable nodes also get the `>= 0` floor as
    // `x_ref <= x_v + 0`.
    let z = nvars;
    let mut edges: Vec<(usize, usize, i64)> = Vec::new();
    let mut edge_pos: HashMap<(usize, usize), usize> = HashMap::new();
    let mut push_edge = |u: usize, v: usize, w: i64| {
        if u == v && w >= 0 {
            return;
        }
        match edge_pos.entry((u, v)) {
            Entry::Occupied(e) => {
                let ei = *e.get();
                if w < edges[ei].2 {
                    edges[ei].2 = w;
                }
            }
            Entry::Vacant(e) => {
                e.insert(edges.len());
                edges.push((u, v, w));
            }
        }
    };

    for c in cs {
        let (a, b) = (c.lhs, c.rhs);
        let off = c.rel.offset() as i64;
        match (a, b) {
            (Level::Const(m), Level::Const(n)) => {
                if (m as i64) + off > (n as i64) {
                    return Err(format!("level contradiction: {c}"));
                }
            }
            (Level::Const(m), Level::Var(v)) => {
                // `m + off <= x_v`: edge `v -> z` with weight `-(m + off)`.
                push_edge(idx[&v], z, -((m as i64) + off));
            }
            (Level::Var(v), Level::Const(n)) => {
                // `x_v + off <= n`: edge `z -> v` with weight `n - off`.
                push_edge(z, idx[&v], (n as i64) - off);
            }
            (Level::Var(u), Level::Var(v)) => {
                // `x_u + off <= x_v`, i.e. `x_u <= x_v + (-off)`:
                // edge `v -> u` with weight `-off`.
                push_edge(idx[&v], idx[&u], -off);
            }
        }
    }
    // `Star` handling: constraints never mention `Star` as a `Level` (it is a
    // separate `Sort` constructor). Callers normalize `Star` away before
    // pushing: `Star <= _` is dropped (free), `_ <= Star` with a `Type` side
    // is an immediate error, `Star <= Star` is dropped. So nothing to do here
    // beyond the floor below.
    for v in 0..nvars {
        // Floor `x_v >= 0`: edge `v -> z` weight `0`.
        push_edge(v, z, 0);
    }
    let nnodes = nvars + 1;
    // Bellman-Ford with all-zero init (catches cycles in every component).
    let mut dist = vec![0i64; nnodes];
    let mut pred: Vec<Option<usize>> = vec![None; nnodes];
    let mut last = None;
    for _ in 0..nnodes {
        last = None;
        for (ei, &(u, v, w)) in edges.iter().enumerate() {
            let cand = dist[u]
                .checked_add(w)
                .ok_or_else(|| "universe constraint arithmetic overflow".to_string())?;
            if dist[v] > cand {
                dist[v] = cand;
                pred[v] = Some(ei);
                last = Some(v);
            }
        }
        if last.is_none() {
            break;
        }
    }
    if let Some(tip) = last {
        // Negative cycle: walk back to extract it for the message. Every
        // node on a relaxed cycle has a predecessor (it relaxed this very
        // round), but a hostile shape reaching a never-relaxed node must
        // fail closed, never panic on a user program.
        let step = |v: usize, pred: &[Option<usize>]| -> Option<usize> {
            pred.get(v).and_then(|o| *o).map(|ei| edges[ei].0)
        };
        let mut v = tip;
        for _ in 0..nnodes {
            match step(v, &pred) {
                Some(u) => v = u,
                None => return Err("universe inconsistency (cyclic level constraints)".to_string()),
            }
        }
        let start = v;
        let mut cycle = vec![v];
        loop {
            match step(v, &pred) {
                Some(u) => v = u,
                None => return Err("universe inconsistency (cyclic level constraints)".to_string()),
            }
            cycle.push(v);
            if v == start || cycle.len() > nnodes + 1 {
                break;
            }
        }
        cycle.reverse();
        let involved: Vec<String> = cycle
            .iter()
            .filter_map(|&n| {
                if n == z {
                    Some("0".to_string())
                } else {
                    ids.get(n).map(|a| format!("?{a}"))
                }
            })
            .collect();
        return Err(format!(
            "universe inconsistency (cyclic level constraints through {})",
            involved.join(", ")
        ));
    }
    Ok(SolvedConstraints {
        ids,
        idx,
        edges,
        pot: dist,
    })
}

/// Check a set of constraints for satisfiability. `Ok(())` means some
/// assignment of `Type`-levels (`>= 0`) to variables satisfies all of them;
/// `Err` describes one violated requirement (concrete contradiction or a
/// negative cycle through variables).
pub fn check_satisfiable(cs: &[Constraint]) -> Result<(), String> {
    solve_constraints(cs).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concrete_levels() {
        // `0 <= 1`, `1 < 2` fine; `2 <= 1`, `1 < 1` contradictory.
        assert!(check_satisfiable(&[
            Constraint::new(Level::Const(0), Rel::Le, Level::Const(1)),
            Constraint::new(Level::Const(1), Rel::Lt, Level::Const(2)),
        ])
        .is_ok());
        assert!(
            check_satisfiable(&[Constraint::new(Level::Const(2), Rel::Le, Level::Const(1))])
                .is_err()
        );
        assert!(
            check_satisfiable(&[Constraint::new(Level::Const(1), Rel::Lt, Level::Const(1))])
                .is_err()
        );
    }

    #[test]
    fn var_bounds_and_floor() {
        // `?a >= 3`, `?a <= 5` satisfiable; `?a <= -1`-via-`?a < 0`
        // (i.e. `?a <= Const(0)-1`) violates the `>= 0` floor.
        let a = Level::Var(9001);
        assert!(check_satisfiable(&[
            Constraint::new(Level::Const(3), Rel::Le, a),
            Constraint::new(a, Rel::Le, Level::Const(5)),
        ])
        .is_ok());
        assert!(check_satisfiable(&[Constraint::new(a, Rel::Lt, Level::Const(0))]).is_err());
    }

    #[test]
    fn strict_cycle_fails_loose_cycle_passes() {
        // `?a <= ?b <= ?a` fine (set equal); `?a < ?b <= ?a` impossible.
        let (a, b) = (Level::Var(9101), Level::Var(9102));
        assert!(check_satisfiable(&[
            Constraint::new(a, Rel::Le, b),
            Constraint::new(b, Rel::Le, a),
        ])
        .is_ok());
        assert!(check_satisfiable(&[
            Constraint::new(a, Rel::Lt, b),
            Constraint::new(b, Rel::Le, a),
        ])
        .is_err());
    }

    #[test]
    fn hurkens_shaped_cycle_fails() {
        // The shape lurking inside paradoxes: `?a < ?b`, `?b <= ?c`,
        // `?c <= ?a` forces `?a < ?a`.
        let (a, b, c) = (Level::Var(9201), Level::Var(9202), Level::Var(9203));
        assert!(check_satisfiable(&[
            Constraint::new(a, Rel::Lt, b),
            Constraint::new(b, Rel::Le, c),
            Constraint::new(c, Rel::Le, a),
        ])
        .is_err());
    }

    #[test]
    fn rel_plus_and_projection_exactness() {
        let (a, b, m1, m2) = (Level::Var(1), Level::Var(2), Level::Var(3), Level::Var(4));
        // Hidden strict chain `a < m1 < m2 <= b` projects to `a + 2 <= b`.
        let cs = vec![
            Constraint::new(a, Rel::Lt, m1),
            Constraint::new(m1, Rel::Lt, m2),
            Constraint::new(m2, Rel::Le, b),
        ];
        let proj = solve_constraints(&cs).unwrap().project(&[1, 2]).unwrap();
        assert_eq!(proj, vec![Constraint::new(a, Rel::Plus(2), b)]);

        // `a = 1, b = 2` fails `a + 2 <= b`; `a = 1, b = 3` succeeds.
        let mut bad = proj.clone();
        bad.push(Constraint::new(Level::Const(1), Rel::Le, a));
        bad.push(Constraint::new(b, Rel::Le, Level::Const(2)));
        assert!(check_satisfiable(&bad).is_err());

        let mut good = proj.clone();
        good.push(Constraint::new(Level::Const(1), Rel::Le, a));
        good.push(Constraint::new(b, Rel::Le, Level::Const(3)));
        assert!(check_satisfiable(&good).is_ok());

        // No visible vars => empty projected constraints.
        let empty_proj = solve_constraints(&cs).unwrap().project(&[]).unwrap();
        assert!(empty_proj.is_empty());
    }

    #[test]
    fn projection_sccs_constants_and_transitive_reduction() {
        // 3-var equality SCC `1 == 2 == 3`, constant-pinned `4 == 3`, `1 < 4`, `4 < 5`,
        // plus hidden intermediate vars `10`, `11`.
        let v = |i| Level::Var(i);
        let cs = vec![
            Constraint::new(v(1), Rel::Le, v(10)),
            Constraint::new(v(10), Rel::Le, v(2)),
            Constraint::new(v(2), Rel::Le, v(3)),
            Constraint::new(v(3), Rel::Le, v(1)),
            Constraint::new(Level::Const(3), Rel::Le, v(11)),
            Constraint::new(v(11), Rel::Le, v(4)),
            Constraint::new(v(4), Rel::Le, Level::Const(3)),
            Constraint::new(v(2), Rel::Lt, v(4)),
            Constraint::new(v(4), Rel::Lt, v(5)),
        ];
        let vis = [1, 2, 3, 4, 5];
        let proj = solve_constraints(&cs).unwrap().project(&vis).unwrap();
        // `4 == 3`, `1 == 2 == 3` (3-cycle), `1 <= 2` (from `1 < 4 = 3`), `4 <= 5` (from `4 < 5`).
        assert!(proj.len() <= 7, "expected minimal reduced constraints, got: {proj:?}");

        // Exhaustive semantic equivalence over small integer assignments.
        assert_projection_equiv(&cs, &vis, &[10, 11], 5);
    }

    /// Verify for every assignment `σ ∈ [0..=max_val]^|vis|` that
    /// `(∃ τ >= 0. (σ ∪ τ) |= orig) <=> σ |= proj` using Bellman-Ford on `orig + σ`
    /// vs `proj + σ`.
    fn assert_projection_equiv(orig: &[Constraint], vis: &[u32], _hid: &[u32], max_val: u32) {
        let proj = solve_constraints(orig).unwrap().project(vis).unwrap();
        let mut assignment = vec![0u32; vis.len()];
        loop {
            let mut pin = Vec::with_capacity(vis.len() * 2);
            for (&vid, &val) in vis.iter().zip(&assignment) {
                pin.push(Constraint::new(Level::Const(val), Rel::Le, Level::Var(vid)));
                pin.push(Constraint::new(Level::Var(vid), Rel::Le, Level::Const(val)));
            }
            let mut c_orig = orig.to_vec();
            c_orig.extend_from_slice(&pin);
            let mut c_proj = proj.clone();
            c_proj.extend_from_slice(&pin);
            assert_eq!(
                check_satisfiable(&c_orig).is_ok(),
                check_satisfiable(&c_proj).is_ok(),
                "projection mismatch at {vis:?} = {assignment:?}\norig: {orig:?}\nproj: {proj:?}"
            );
            // Next assignment in lexicographic order.
            let mut k = vis.len();
            while k > 0 {
                k -= 1;
                if assignment[k] < max_val {
                    assignment[k] += 1;
                    break;
                }
                assignment[k] = 0;
                if k == 0 {
                    return;
                }
            }
            if vis.is_empty() {
                return;
            }
        }
    }

    #[test]
    fn projection_semantic_equivalence_cases() {
        let v = |i| Level::Var(i);
        // Case 1: diamond with strict + loose paths and upper/lower bounds via hidden vars.
        let c1 = vec![
            Constraint::new(v(1), Rel::Le, v(10)),
            Constraint::new(v(10), Rel::Lt, v(2)),
            Constraint::new(v(1), Rel::Lt, v(11)),
            Constraint::new(v(11), Rel::Lt, v(2)),
            Constraint::new(v(2), Rel::Le, v(3)),
            Constraint::new(v(10), Rel::Le, Level::Const(4)),
            Constraint::new(Level::Const(1), Rel::Le, v(11)),
        ];
        assert_projection_equiv(&c1, &[1, 2, 3], &[10, 11], 5);

        // Case 2: disjoint upper and lower constant bounds (`1 <= 2`, `5 <= 2` via `3`),
        // testing elimination of positive-weight binary paths through `z`.
        let c2 = vec![
            Constraint::new(v(1), Rel::Le, v(10)),
            Constraint::new(v(10), Rel::Le, Level::Const(2)),
            Constraint::new(Level::Const(3), Rel::Le, v(11)),
            Constraint::new(v(11), Rel::Lt, v(2)),
            Constraint::new(v(1), Rel::Le, v(3)),
            Constraint::new(v(3), Rel::Le, v(2)),
        ];
        assert_projection_equiv(&c2, &[1, 2, 3], &[10, 11], 5);

        // Case 3: pinned to 0 + strict chain + equality SCC through hidden var.
        let c3 = vec![
            Constraint::new(v(1), Rel::Le, Level::Const(0)),
            Constraint::new(v(1), Rel::Lt, v(2)),
            Constraint::new(v(2), Rel::Le, v(10)),
            Constraint::new(v(10), Rel::Le, v(3)),
            Constraint::new(v(3), Rel::Le, v(2)),
        ];
        assert_projection_equiv(&c3, &[1, 2, 3], &[10], 4);
    }
}
