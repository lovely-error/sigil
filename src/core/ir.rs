//! Core IR (de Bruijn indices), NbE runtime values (de Bruijn levels),
//! closures, globals, and evaluation error/limit constants.

use crate::levels::{Level, Sort};
use crate::lexer::Span;
use std::cell::{Cell, RefCell};
use std::fmt;
use std::sync::Arc;

/// Evaluation fuel: bounds beta/delta steps so diverging terms (e.g.
/// `(\x. x x) (\x. x x)`) become errors instead of hangs. Calibrated at
/// 100k (not 20k): conversion walks unfolded proof terms with a shared
/// budget, and `nat_ind`/`funext`-scale chains (nested transports through
/// delta-unfolded globals) legitimately need tens of thousands of steps —
/// verified by `nat_ind_stuck_at_sound`, which exhausts 20k but settles
/// well under 100k. Raised to 400k after `examples/afsnat.sig`: AFS-style
/// subtype certificates (`limSucc`-shaped Σ-pairs unfolding inside
/// Leibniz-path types against abstract variables) peak just under 150k
/// steps for one conversion, and chained derivations multiply that.
/// Diverging terms still error, only slightly later (steps are
/// microseconds; the depth cap, not fuel, guards the stack).
pub const FUEL_LIMIT: u32 = 400_000;
/// Nesting-depth cap for evaluation (threaded functionally: each nested call
/// gets `depth - 1`, so no decrement discipline can leak). Bounds Rust-stack
/// use no matter what the step budget allows: depth and work are capped
/// independently, and deep-but-shallow-nesting computation is unaffected.
/// Calibrated for small host stacks (Windows main thread is ~1MB in debug
/// builds with fat frames): whatever nesting survives a diverging probe
/// cleanly also bounds legitimate code, which nests far shallower.
pub const EVAL_DEPTH_LIMIT: u32 = 256;
/// Structural recursion cap for conversion/quote.
pub const DEPTH_LIMIT: u32 = 200;

// ---------------------------------------------------------------------------
// Primitive constants (zero-arity)
// ---------------------------------------------------------------------------

/// Zero-arity primitive constants shared by surface syntax, core terms, and
/// NbE values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Prim {
    /// Empty type (`Void : *`, no constructors).
    Void,
    /// Vacuous eliminator `absurd : (A:Type(?a)) -> Void -> A` (stuck).
    Absurd,
    /// One-element type (`Unit : *`).
    Unit,
    /// Sole value `()` of `Unit`.
    Pt,
    /// Unit eliminator `unit_rect : (P:(Unit -> Type(?p))) -> P () -> (u:Unit) -> P u`.
    UnitRect,
    /// Well-founded trees `W : (A:Type(?a)) -> (B:(A -> Type(?b))) -> Type(?m)`.
    W,
    /// W introduction `sup`.
    Sup,
    /// W eliminator `w_rect`.
    WRect,
    /// Dependent pair eliminator `sig_rect`.
    SigRect,
    /// Sum eliminator `either_rect`.
    EitherRect,
    /// Quotient eliminator `quot_lift`.
    QuotLift,
    /// Dependent quotient eliminator `quot_ind`.
    QuotInd,
    /// Quotient soundness axiom `quot_sound` (stuck).
    QuotSound,
}

impl Prim {
    /// Surface spelling used by pretty-printing and diagnostics.
    pub fn name(self) -> &'static str {
        match self {
            Prim::Void => "Void",
            Prim::Absurd => "absurd",
            Prim::Unit => "Unit",
            Prim::Pt => "()",
            Prim::UnitRect => "unit_rect",
            Prim::W => "W",
            Prim::Sup => "sup",
            Prim::WRect => "w_rect",
            Prim::SigRect => "sig_rect",
            Prim::EitherRect => "either_rect",
            Prim::QuotLift => "quot_lift",
            Prim::QuotInd => "quot_ind",
            Prim::QuotSound => "quot_sound",
        }
    }

    /// Whether this constant is a canonical type former (`Void`, `Unit`).
    pub fn is_type_head(self) -> bool {
        matches!(self, Prim::Void | Prim::Unit)
    }

    /// Whether this constant is a callable primitive with a Pi-type signature.
    pub fn is_callable_const(self) -> bool {
        matches!(
            self,
            Prim::Absurd
                | Prim::SigRect
                | Prim::EitherRect
                | Prim::UnitRect
                | Prim::W
                | Prim::Sup
                | Prim::WRect
                | Prim::QuotLift
                | Prim::QuotInd
                | Prim::QuotSound
        )
    }
}

impl fmt::Display for Prim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// ---------------------------------------------------------------------------
// Core terms (de Bruijn indices)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Core {
    Bound(usize),
    /// Global use with an explicit universe instance: `inst` assigns the
    /// global's scheme variables (in scheme order — see `check`).
    Global(usize, Vec<Level>),
    Sort(Sort),
    /// Zero-arity primitive constant (type formers, `()`, eliminators, axioms).
    Prim(Prim),
    Pi {
        name: String,
        dom: Box<Core>,
        cod: Arc<Core>,
    },
    /// Dependent pair type `(x : A) and B` (cod under binder). Non-dependent
    /// `A and B` uses `"_"`. Formation is PREDICATIVE.
    Sigma {
        name: String,
        dom: Box<Core>,
        cod: Arc<Core>,
    },
    /// Pair value `(a, b)` (checked against Sigma types only; unlike
    /// `and`, it never forms a type).
    Pair(Box<Core>, Box<Core>),
    /// Projections (term formers, so their types come from the scrutinee).
    Fst(Box<Core>),
    Snd(Box<Core>),
    /// Non-dependent sum type `A or B` (predicative formation, like Sigma).
    Either(Box<Core>, Box<Core>),
    /// Left / right injection (check-only against a known sum, like pairs).
    Inl(Box<Core>),
    Inr(Box<Core>),
    /// Quotient type former `Quot A R` (predicative formation, like sums:
    /// lives at the max of its parts' levels).
    Quotient(Box<Core>, Box<Core>),
    /// Quotient introduction `quot_mk a` (check-only against a known
    /// quotient, like injections).
    QuotMk(Box<Core>),
    Lam {
        name: String,
        body: Arc<Core>,
    },
    App(Box<Core>, Box<Core>),
    Let {
        name: String,
        ann: Option<Box<Core>>,
        val: Box<Core>,
        body: Box<Core>,
    },
    /// `(e : T)`. Preserved for pretty-printing; evaluation ignores the type.
    Ann(Box<Core>, Box<Core>),
    /// A surface `_` hole (or a re-quoted [`Value::Meta`] with an explicit
    /// spine). Scoped once (the `id` is globally unique, minted from the
    /// checker's hole supply); when `spine` is `None`, evaluation snapshots the
    /// current environment into a [`Value::Meta`]; when `Some`, evaluation
    /// evaluates the explicit spine terms instead so quoting preserves spines.
    Hole {
        id: u32,
        span: Span,
        spine: Option<Vec<Core>>,
    },
}

impl Core {
    pub fn app(f: Core, a: Core) -> Self {
        Core::App(Box::new(f), Box::new(a))
    }
}

// ---------------------------------------------------------------------------
// Values (de Bruijn levels) + closures + persistent Arc environments
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct EnvNode {
    parent: Option<Arc<EnvNode>>,
    val: Value,
    len: usize,
}

/// Persistent evaluation environment: O(1) clone, O(1) push/extend, O(1)
/// pointer equality, and O(ix) de Bruijn index lookup (ix = 0 is innermost).
#[derive(Debug, Clone, Default)]
pub struct Env {
    head: Option<Arc<EnvNode>>,
}

impl Env {
    pub fn new() -> Self {
        Self { head: None }
    }

    pub fn len(&self) -> usize {
        self.head.as_ref().map_or(0, |n| n.len)
    }

    pub fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    pub fn push(&mut self, val: Value) {
        let len = self.len() + 1;
        let parent = self.head.take();
        self.head = Some(Arc::new(EnvNode { parent, val, len }));
    }

    pub fn extend_one(&self, val: Value) -> Self {
        let len = self.len() + 1;
        Self {
            head: Some(Arc::new(EnvNode {
                parent: self.head.clone(),
                val,
                len,
            })),
        }
    }

    /// Look up by de Bruijn index (`ix = 0` is the most recently pushed value).
    pub fn get_rev(&self, ix: usize) -> Option<&Value> {
        let mut cur = self.head.as_ref()?;
        if ix >= cur.len {
            return None;
        }
        for _ in 0..ix {
            cur = cur.parent.as_ref()?;
        }
        Some(&cur.val)
    }

    /// Look up by de Bruijn level (`level = 0` is the outermost value).
    pub fn get(&self, level: usize) -> Option<&Value> {
        let len = self.len();
        if level >= len {
            return None;
        }
        self.get_rev(len - 1 - level)
    }

    /// Return a prefix environment of length `new_len <= self.len()` in O(diff).
    pub fn truncate_to(&self, new_len: usize) -> Self {
        let len = self.len();
        if new_len >= len {
            return self.clone();
        }
        if new_len == 0 {
            return Self::new();
        }
        let mut cur = self.head.as_ref();
        for _ in 0..(len - new_len) {
            cur = cur.and_then(|n| n.parent.as_ref());
        }
        Self { head: cur.cloned() }
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.head, &other.head) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    /// Iterate over all bound values (innermost to outermost — order-agnostic
    /// scans like `contains_meta`/`level_vars` avoid any allocation).
    pub fn iter(&self) -> EnvIter<'_> {
        EnvIter {
            cur: self.head.as_deref(),
        }
    }

    /// Collect values in level order (`0..len`, outermost to innermost).
    pub fn to_vec(&self) -> Vec<Value> {
        let mut out = Vec::with_capacity(self.len());
        let mut cur = self.head.as_deref();
        while let Some(node) = cur {
            out.push(node.val.clone());
            cur = node.parent.as_deref();
        }
        out.reverse();
        out
    }

    /// Map every entry in level order, preserving `Env` structure.
    pub fn map(&self, mut f: impl FnMut(&Value) -> Value) -> Self {
        let mut vals = Vec::with_capacity(self.len());
        let mut cur = self.head.as_deref();
        while let Some(node) = cur {
            vals.push(&node.val);
            cur = node.parent.as_deref();
        }
        let mut out = Self::new();
        for v in vals.into_iter().rev() {
            out.push(f(v));
        }
        out
    }

    /// Fallibly map every entry in level order, preserving `Env` structure.
    pub fn try_map<E>(&self, mut f: impl FnMut(&Value) -> Result<Value, E>) -> Result<Self, E> {
        let mut vals = Vec::with_capacity(self.len());
        let mut cur = self.head.as_deref();
        while let Some(node) = cur {
            vals.push(&node.val);
            cur = node.parent.as_deref();
        }
        let mut out = Self::new();
        for v in vals.into_iter().rev() {
            out.push(f(v)?);
        }
        Ok(out)
    }
}

pub struct EnvIter<'a> {
    cur: Option<&'a EnvNode>,
}

impl<'a> Iterator for EnvIter<'a> {
    type Item = &'a Value;
    fn next(&mut self) -> Option<Self::Item> {
        let node = self.cur?;
        self.cur = node.parent.as_deref();
        Some(&node.val)
    }
}

impl<'a> IntoIterator for &'a Env {
    type Item = &'a Value;
    type IntoIter = EnvIter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl From<Vec<Value>> for Env {
    fn from(vals: Vec<Value>) -> Self {
        vals.into_iter().collect()
    }
}

impl FromIterator<Value> for Env {
    fn from_iter<T: IntoIterator<Item = Value>>(iter: T) -> Self {
        let mut env = Env::new();
        for v in iter {
            env.push(v);
        }
        env
    }
}

#[derive(Debug, Clone)]
pub struct Closure {
    pub env: Env,
    pub term: Arc<Core>,
}

/// Callback for resolving assigned metavariables on the fly during
/// evaluation/whnf/conversion. Returns `None` if unsolved or unknown.
pub type MetaLookup<'a> = &'a dyn Fn(u32, &[Value]) -> Option<Value>;

pub fn no_metas(_id: u32, _spine: &[Value]) -> Option<Value> {
    None
}

impl Closure {
    pub fn new(env: Env, term: Core) -> Self {
        Self {
            env,
            term: Arc::new(term),
        }
    }

    pub fn from_arc(env: Env, term: Arc<Core>) -> Self {
        Self { env, term }
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.term, &other.term) && self.env.ptr_eq(&other.env)
    }
}

#[derive(Debug, Clone)]
pub enum Value {
    Var(usize),
    /// Stuck global use (unfolds in `whnf` by instantiating the stored
    /// scheme value with `inst`).
    Global(usize, Vec<Level>),
    Sort(Sort),
    /// Zero-arity primitive constant (type formers, `()`, eliminators, axioms).
    Prim(Prim),
    Pi {
        name: String,
        dom: Arc<Value>,
        cod: Closure,
    },
    Sigma {
        name: String,
        dom: Arc<Value>,
        cod: Closure,
    },
    Pair(Arc<Value>, Arc<Value>),
    /// Stuck projections (iota fires in `eval`/`whnf` when the scrutinee is
    /// a `Pair`; otherwise neutral).
    Fst(Arc<Value>),
    Snd(Arc<Value>),
    /// Sum type (predicative; both sides ordinary values).
    Either(Arc<Value>, Arc<Value>),
    /// Canonical injections (no reduction: introduction forms).
    Inl(Arc<Value>),
    Inr(Arc<Value>),
    /// Quotient type (predicative; parts ordinary values).
    Quotient(Arc<Value>, Arc<Value>),
    /// Canonical quotient introduction (no reduction: introduction form).
    QuotMk(Arc<Value>),
    Lam {
        name: String,
        body: Closure,
    },
    App(Arc<Value>, Arc<Value>),
    /// An unsolved elaboration hole: `id` matches the [`Core::Hole`] it was
    /// elaborated from, `span` locates the surface `_` for error messages,
    /// and `spine` snapshots the environment at elaboration (levels are
    /// absolute, so the snapshot stays meaningful wherever checking goes —
    /// same convention as [`Closure`]). Stuck everywhere (no iota, no delta):
    /// solving happens in the checker's unification, never here.
    Meta {
        id: u32,
        span: Span,
        spine: Vec<Value>,
    },
}

#[derive(Debug, Clone)]
pub struct EvalError {
    pub msg: String,
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "evaluation error: {}", self.msg)
    }
}

impl std::error::Error for EvalError {}

use super::rewrite::RewriteTable;

/// Values of already-checked globals, by def index. `None` = failed/unknown
/// (never unfolded; referencing one is a scope/check error raised earlier).
#[derive(Debug, Default)]
pub struct GlobalVals {
    vals: Vec<Option<GlobalDef>>,
    /// Active proof-gated rewrite rules consulted by `whnf_in` on stuck neutrals.
    pub rules: RewriteTable,
    tracking_unfolds: Cell<bool>,
    unfold_log: RefCell<Vec<usize>>,
}

impl Clone for GlobalVals {
    fn clone(&self) -> Self {
        Self {
            vals: self.vals.clone(),
            rules: self.rules.clone(),
            tracking_unfolds: Cell::new(false),
            unfold_log: RefCell::new(Vec::new()),
        }
    }
}

/// One global definition: its value plus its scheme level-variables in
/// instance order, so `Global(g, inst)` unfolds by substituting `inst`.
#[derive(Debug, Clone)]
pub struct GlobalDef {
    pub value: Value,
    pub ty: Value,
    pub levels: Vec<u32>,
    /// Indices into `levels` of variables that actually appear in `value`.
    /// Scheme variables outside this set cannot affect `unfold_global` and
    /// need not be equated when matching two spines of the same global.
    pub value_level_ixs: Vec<usize>,
}

impl GlobalVals {
    pub fn new() -> Self {
        Self {
            vals: Vec::new(),
            rules: RewriteTable::new(),
            tracking_unfolds: Cell::new(false),
            unfold_log: RefCell::new(Vec::new()),
        }
    }
    pub fn push(&mut self, v: Option<GlobalDef>) {
        self.vals.push(v);
    }
    pub fn pop(&mut self) -> Option<Option<GlobalDef>> {
        self.vals.pop()
    }
    pub fn set(&mut self, ix: usize, v: Option<GlobalDef>) {
        self.vals[ix] = v;
    }
    pub fn get(&self, ix: usize) -> Option<&Option<GlobalDef>> {
        self.vals.get(ix)
    }
    pub fn len(&self) -> usize {
        self.vals.len()
    }
    pub fn is_empty(&self) -> bool {
        self.vals.is_empty()
    }
    pub fn truncate(&mut self, defs_len: usize, rules_len: usize) {
        self.vals.truncate(defs_len);
        self.rules.truncate(rules_len);
    }
    pub fn start_unfold_tracking(&self) {
        self.unfold_log.borrow_mut().clear();
        self.tracking_unfolds.set(true);
    }
    pub fn stop_and_take_unfolds(&self) -> Vec<usize> {
        self.tracking_unfolds.set(false);
        let mut log = std::mem::take(&mut *self.unfold_log.borrow_mut());
        log.sort_unstable();
        log.dedup();
        log
    }
    pub(crate) fn record_unfold(&self, g: usize) {
        if self.tracking_unfolds.get() {
            self.unfold_log.borrow_mut().push(g);
        }
    }
}

#[cfg(test)]
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        // Structural equality is only used in tests, never for typing
        // (typing uses `conv` modulo unfolding/eta). Keep it simple.
        match (self, other) {
            (Value::Var(a), Value::Var(b)) => a == b,
            (Value::Global(a, ai), Value::Global(b, bi)) => a == b && ai == bi,
            (Value::Sort(a), Value::Sort(b)) => a == b,
            (Value::Prim(a), Value::Prim(b)) => a == b,
            (Value::Meta { id: a, .. }, Value::Meta { id: b, .. }) => a == b,
            _ => false,
        }
    }
}
