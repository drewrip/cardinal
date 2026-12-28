//! Bounds on a query's output cardinality.
//!
//! The largest `lo` and smallest `hi` with `lo <= X <= hi` that Z3 proves,
//! of the root's cardinality or of any operator's ([`PlanBounds`]). A bound
//! is reported only when Z3 proves it; an undecided check never yields one.
//!
//! Each check asks whether a claim (`X <= n`, `X >= n`) follows from the
//! constraints. A proof is close to free: one conflict of bound
//! propagation, well under a millisecond. A refutation needs a model, which
//! can take the check's whole budget and stay undecided. So the search
//! spends proofs to save refutations. `hi` is searched first:
//!
//! 1. **Cap**: `X <= 2^30`, with the first check's larger budget. Not
//!    proven, there is no upper bound.
//! 2. **Scan**: the constraints' integer constants (row counts, pins,
//!    limits, literals), from the top, until one is refuted or a second
//!    is left undecided. The bound is most often one of them.
//! 3. **Tight**: `X <= hi - 1`. Refuted, `hi` is the bound after one
//!    refutation. Claimed again whenever a constant is proven.
//! 4. **Shortcut**: when `hi` is `f` or `f + 1` and `f` is the proven
//!    floor, `X >= f + 1`. Proven, both bounds are settled without a
//!    model; refuted, the lower search needs no other claim.
//! 5. **Jump**: a model whose `X` jumped past its claim, likely to the
//!    maximum: that value is claimed next.
//! 6. **Bisection** of what is left.
//!
//! Every model seen narrows the search: no claim below its value is
//! provable. With [`SearchOptions::ordered`] off, the search only bisects.
//! Then `lo`, capped by `hi`, gallops up from 0 and bisects: it is most
//! often small. Where every check is decided, the order does not change
//! the bounds, only their cost.
//!
//! Z3's incremental solver, which the checks' push and pop need, skips the
//! preprocessing that makes some refutations tractable. So the constraints
//! are simplified once before the search ([`SearchOptions::simplify`]),
//! keeping the variables searched.
//!
//! Each check's budget is a resource limit (Z3's `rlimit`), not a time:
//! the same constraints give the same bounds however loaded the machine
//! is. A generous timeout only guards against a check that stalls
//! ([`Limits`](crate::Limits)).

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashSet};
use std::fmt;
use std::time::{Duration, Instant};

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{AstKind, SatResult, Solver};

use crate::Limits;
use crate::analysis::{set_limits, solver_with_limits};

/// The proven range of a query's output cardinality `X`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Bounds {
    /// `X >= lower`.
    pub lower: u64,
    /// `X <= upper`, if any is proven.
    pub upper: Option<u64>,
}

impl Bounds {
    /// True if `rows` is in the range.
    pub fn holds(&self, rows: u64) -> bool {
        self.lower <= rows && self.upper.is_none_or(|hi| rows <= hi)
    }
}

impl fmt::Display for Bounds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.upper {
            Some(hi) if hi == self.lower => write!(f, "X = {hi}"),
            Some(hi) => write!(f, "{} <= X <= {hi}", self.lower),
            None => write!(f, "X >= {}", self.lower),
        }
    }
}

/// The proven range of every operator's output cardinality, and of their sum.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PlanBounds {
    /// One per plan node, children before parents, as in
    /// [`Trace::nodes`](crate::Trace::nodes): a node's id is its index.
    pub nodes: Vec<NodeBounds>,
    /// The sum of every node's output cardinality: the rows the plan's
    /// operators produce in all.
    pub total: Bounds,
}

/// The proven range of one operator's output cardinality.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NodeBounds {
    /// The cardinality variable.
    pub var: String,
    /// The operator, as DataFusion shows it on one line.
    pub operator: String,
    /// Node ids of the operator's inputs, in order.
    pub inputs: Vec<usize>,
    pub bounds: Bounds,
}

/// Largest constant tried; a bound needing more is treated as unbounded.
const CAP: u64 = 1 << 30;

/// How solver checks came out: decided, or why not; and the work and
/// time they took.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CheckStats {
    /// Checks that found a model: a claim refuted, or a claim added.
    pub sat: u32,
    /// Checks that found none: a claim proven, or contradicted.
    pub unsat: u32,
    /// Gave up at the resource limit: a bigger budget might have decided
    /// it. Depends only on the constraints, never on the machine's load.
    pub limited: u32,
    /// Gave up at the wall-clock guard: can depend on the machine's load.
    pub timed_out: u32,
    /// Gave up for another reason (Z3 is incomplete on nonlinear integer
    /// arithmetic): no budget would decide it.
    pub incomplete: u32,
    /// Z3's `rlimit count`, summed over the checks.
    pub rlimit: u64,
    pub time: Duration,
}

impl CheckStats {
    /// Every check.
    pub fn checks(&self) -> u32 {
        self.sat + self.unsat + self.unknown()
    }

    /// Checks that gave up, for any reason.
    pub fn unknown(&self) -> u32 {
        self.limited + self.timed_out + self.incomplete
    }

    /// Checks `solver`, counting the outcome. `rlimit` is the check's
    /// resource limit, which tells a check that spent it from one canceled
    /// otherwise.
    pub(crate) fn check(&mut self, solver: &Solver, rlimit: u32) -> SatResult {
        let before = rlimit_count(solver);
        let start = Instant::now();
        let result = solver.check();
        self.time += start.elapsed();
        let spent = rlimit_count(solver).saturating_sub(before);
        self.rlimit += spent;
        match result {
            SatResult::Sat => self.sat += 1,
            SatResult::Unsat => self.unsat += 1,
            // Z3 reports a check stopped by its timer as "timeout" or as
            // "canceled", as it does one stopped at the resource limit:
            // which one it was, the work spent tells.
            SatResult::Unknown => match solver.get_reason_unknown().as_deref() {
                _ if spent >= u64::from(rlimit) => self.limited += 1,
                Some("timeout" | "canceled" | "max. resource limit exceeded") => self.timed_out += 1,
                _ => self.incomplete += 1,
            },
        }
        result
    }
}

impl std::ops::AddAssign for CheckStats {
    fn add_assign(&mut self, o: CheckStats) {
        self.sat += o.sat;
        self.unsat += o.unsat;
        self.limited += o.limited;
        self.timed_out += o.timed_out;
        self.incomplete += o.incomplete;
        self.rlimit += o.rlimit;
        self.time += o.time;
    }
}

/// Z3's resource count of `solver`'s context so far.
fn rlimit_count(solver: &Solver) -> u64 {
    match solver.get_statistics().value("rlimit count") {
        Some(z3::StatisticsValue::UInt(n)) => n.into(),
        _ => 0,
    }
}

/// How a bounds search went: its solver checks, the claims they were
/// of, and the simplification before them.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SearchStats {
    pub checks: CheckStats,
    pub claims: Claims,
    pub simplify: SimplifyStats,
}

impl std::ops::AddAssign for SearchStats {
    fn add_assign(&mut self, o: SearchStats) {
        self.checks += o.checks;
        self.claims += o.claims;
        self.simplify += o.simplify;
    }
}

/// The claims a search checked, by the step that chose each, in the order
/// the upper search takes them ([`SearchOptions::ordered`]). They add up
/// to [`CheckStats::checks`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Claims {
    /// `X <= 2^30`, which tells whether there is an upper bound at all.
    pub cap: u32,
    /// The constraints' constants, from the top.
    pub scan: u32,
    /// The claim just below what is proven.
    pub tight: u32,
    /// `X >= f + 1` of an upper bound `f` or `f + 1`, where `f` is the
    /// proven floor.
    pub shortcut: u32,
    /// The value a model jumped to past its claim.
    pub jump: u32,
    /// The upper search's bisection.
    pub bisection: u32,
    /// The lower search's.
    pub lower: u32,
    /// That an operator outputs its input's rows ([`PlanBounds`]).
    pub equal: u32,
}

impl Claims {
    /// Every claim.
    pub fn total(&self) -> u32 {
        self.cap + self.scan + self.tight + self.shortcut + self.jump + self.bisection + self.lower + self.equal
    }
}

impl std::ops::AddAssign for Claims {
    fn add_assign(&mut self, o: Claims) {
        self.cap += o.cap;
        self.scan += o.scan;
        self.tight += o.tight;
        self.shortcut += o.shortcut;
        self.jump += o.jump;
        self.bisection += o.bisection;
        self.lower += o.lower;
        self.equal += o.equal;
    }
}

/// How the constraints were simplified before a search
/// ([`SearchOptions::simplify`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SimplifyStats {
    /// Searches whose constraints were simplified.
    pub simplified: u32,
    /// Simplifications that gave up (at their budget, most often): their
    /// searches ran on the constraints as they were.
    pub failed: u32,
    pub time: Duration,
    /// Assertions before the simplification and after, of the searches
    /// simplified.
    pub before: usize,
    pub after: usize,
}

impl std::ops::AddAssign for SimplifyStats {
    fn add_assign(&mut self, o: SimplifyStats) {
        self.simplified += o.simplified;
        self.failed += o.failed;
        self.time += o.time;
        self.before += o.before;
        self.after += o.after;
    }
}

/// How the bounds search runs ([`Options::search`](crate::Options::search)).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SearchOptions {
    /// Order the upper search's claims by their likely cost: the
    /// constraints' constants, the claim just below what is proven, the
    /// exact-bound shortcut and the models' jumps, before bisecting. Off,
    /// it only bisects. Defaults to true.
    pub ordered: bool,
    /// When to simplify the constraints before the search. Defaults to
    /// [`Simplify::Auto`].
    pub simplify: Simplify,
}

impl Default for SearchOptions {
    fn default() -> Self {
        SearchOptions { ordered: true, simplify: Simplify::Auto }
    }
}

/// When to simplify the constraints once before the bounds search: Z3's
/// incremental solver skips the preprocessing that makes some refutations
/// tractable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Simplify {
    Never,
    Always,
    /// Unless [`Options::degrees`](crate::Options::degrees) is on and there
    /// are more than [`Simplify::MAX_DEGREE_ASSERTIONS`] assertions: there
    /// the simplified systems solve slower.
    Auto,
}

impl Simplify {
    /// [`Simplify::Auto`]'s threshold.
    pub const MAX_DEGREE_ASSERTIONS: usize = 50_000;

    /// Whether to simplify `assertions` assertions, with degrees or not.
    pub(crate) fn decide(self, degrees: bool, assertions: usize) -> bool {
        match self {
            Simplify::Never => false,
            Simplify::Always => true,
            Simplify::Auto => !degrees || assertions <= Self::MAX_DEGREE_ASSERTIONS,
        }
    }
}

/// The step that chose a claim ([`Claims`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    Cap,
    Scan,
    Tight,
    Shortcut,
    Jump,
    Bisection,
    Lower,
    Equal,
}

/// The non-negative integer numerals of `e`, into `out`. Terms in `seen`
/// are skipped, and those visited added to it: a term shared by many
/// assertions is walked once.
pub(crate) fn numerals(e: &Dynamic, seen: &mut HashSet<Dynamic>, out: &mut BTreeSet<u64>) {
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if !seen.insert(e.clone()) {
            continue;
        }
        match e.kind() {
            AstKind::Numeral => {
                if let Some(n) = e.as_int().and_then(|n| n.as_u64()) {
                    out.insert(n);
                }
            }
            AstKind::App => stack.extend(e.children()),
            _ => {}
        }
    }
}

pub(crate) struct Search {
    solver: Solver,
    /// The root's term.
    output: Int,
    limits: Limits,
    options: SearchOptions,
    /// The constraints' integer constants, sorted.
    constants: Vec<u64>,
    stats: Cell<SearchStats>,
    /// Whether a check has run, loading the constraints.
    warm: Cell<bool>,
    /// Each variable the search may bound, and the term the simplification
    /// made of it; none if the constraints were not simplified.
    terms: Vec<(Int, Int)>,
    /// The terms searched for bounds, and what the checks so far tell
    /// of each: every model a check finds narrows each one's search.
    targets: RefCell<Vec<(Int, Known)>>,
}

/// What the checks so far tell of one target `x`.
#[derive(Debug, Clone, Copy, Default)]
struct Known {
    /// `x >= floor` is proven.
    floor: u64,
    /// `x <= ceil` is proven, if any.
    ceil: Option<u64>,
    /// The least and greatest `x` in a model of the constraints, if any
    /// was seen (`u64::MAX` for one beyond it): `x > least` and `x < most`
    /// are not provable.
    least: Option<u64>,
    most: Option<u64>,
}

impl Search {
    /// A search over `constraints`, bounding variable `root`, and any of
    /// `targets` or a term of them ([`Search::range`]). `constants` are
    /// the constraints' integer constants, sorted, which the ordered search
    /// tries first. If `options` say so, the constraints are simplified
    /// first, keeping `root` and `targets`.
    pub(crate) fn new(
        constraints: &[Bool],
        root: &str,
        targets: &[Int],
        limits: Limits,
        options: SearchOptions,
        constants: &[u64],
    ) -> Self {
        let root = Int::new_const(root);
        let mut stats = SearchStats::default();
        let mut kept: Vec<Int> = targets.to_vec();
        if !kept.contains(&root) {
            kept.push(root.clone());
        }
        let simplified = match options.simplify {
            Simplify::Never => None,
            // Decided by the analysis; a search over bare constraints
            // simplifies.
            Simplify::Always | Simplify::Auto => {
                let start = Instant::now();
                let timeout = limits.first_timeout_ms().map(|ms| Duration::from_millis(ms.into()));
                let s = crate::simplify::simplify(constraints, &kept, timeout);
                stats.simplify.time = start.elapsed();
                match &s {
                    Some(s) => {
                        stats.simplify.simplified = 1;
                        stats.simplify.before = constraints.len();
                        stats.simplify.after = s.constraints.len();
                    }
                    None => stats.simplify.failed = 1,
                }
                s
            }
        };
        let solver = solver_with_limits(limits.search_first, limits.first_timeout_ms());
        let terms = match simplified {
            Some(s) => {
                s.constraints.iter().for_each(|f| solver.assert(f));
                kept.into_iter().zip(s.terms).collect()
            }
            None => {
                constraints.iter().for_each(|f| solver.assert(f));
                vec![]
            }
        };
        let mut search = Search {
            solver,
            output: root.clone(),
            limits,
            options,
            constants: constants.to_vec(),
            stats: Cell::new(stats),
            warm: Cell::new(false),
            terms,
            targets: RefCell::default(),
        };
        search.output = search.term(&root);
        search
    }

    /// The term `x`, of the variables the search keeps, became.
    fn term(&self, x: &Int) -> Int {
        if self.terms.is_empty() {
            return x.clone();
        }
        if let Some((_, t)) = self.terms.iter().find(|(v, _)| v == x) {
            return t.clone();
        }
        let pairs: Vec<(&Int, &Int)> = self.terms.iter().map(|(v, t)| (v, t)).collect();
        x.substitute(&pairs)
    }

    /// The checks so far.
    pub(crate) fn stats(&self) -> SearchStats {
        self.stats.get()
    }

    /// The resource and time limits of the next check: larger for the
    /// first.
    fn limits(&self) -> (u32, Option<u32>) {
        let l = &self.limits;
        if self.warm.get() { (l.search, l.timeout_ms) } else { (l.search_first, l.first_timeout_ms()) }
    }

    /// Checks the solver, counting the outcome.
    fn check(&self) -> SatResult {
        let first = !self.warm.get();
        let mut stats = self.stats.get();
        let result = stats.checks.check(&self.solver, self.limits().0);
        self.stats.set(stats);
        self.warm.set(true);
        if first {
            let (rlimit, ms) = self.limits();
            set_limits(&self.solver, rlimit, ms);
        }
        result
    }

    /// True if the constraints entail `claim`, which `step` chose.
    fn proves(&self, claim: Bool, step: Step) -> bool {
        let mut stats = self.stats.get();
        let c = &mut stats.claims;
        *match step {
            Step::Cap => &mut c.cap,
            Step::Scan => &mut c.scan,
            Step::Tight => &mut c.tight,
            Step::Shortcut => &mut c.shortcut,
            Step::Jump => &mut c.jump,
            Step::Bisection => &mut c.bisection,
            Step::Lower => &mut c.lower,
            Step::Equal => &mut c.equal,
        } += 1;
        self.stats.set(stats);
        self.solver.push();
        self.solver.assert(claim.not());
        let result = self.check();
        if result == SatResult::Sat {
            self.observe();
        }
        self.solver.pop(1);
        result == SatResult::Unsat
    }

    /// Records each target's value in the model the last check found, a
    /// model of the constraints.
    fn observe(&self) {
        let mut targets = self.targets.borrow_mut();
        if targets.is_empty() {
            return;
        }
        let Some(model) = self.solver.get_model() else { return };
        for (x, k) in targets.iter_mut() {
            let v = model.eval(x, true).and_then(|v| v.as_u64()).unwrap_or(u64::MAX);
            k.least = Some(k.least.map_or(v, |l| l.min(v)));
            k.most = Some(k.most.map_or(v, |m| m.max(v)));
        }
    }

    fn known(&self, i: usize) -> Known {
        self.targets.borrow()[i].1
    }

    /// True if the constraints entail `x >= n` of target `i`.
    fn proves_at_least(&self, i: usize, n: u64, step: Step) -> bool {
        let x = self.targets.borrow()[i].0.clone();
        let proven = self.proves(x.ge(Int::from_u64(n)), step);
        if proven {
            let k = &mut self.targets.borrow_mut()[i].1;
            k.floor = k.floor.max(n);
        }
        proven
    }

    /// True if the constraints entail `x <= n` of target `i`.
    fn proves_at_most(&self, i: usize, n: u64, step: Step) -> bool {
        let x = self.targets.borrow()[i].0.clone();
        let proven = self.proves(x.le(Int::from_u64(n)), step);
        if proven {
            let k = &mut self.targets.borrow_mut()[i].1;
            k.ceil = Some(k.ceil.map_or(n, |c| c.min(n)));
        }
        proven
    }

    /// The proven range of `x`, one of the search's targets or a term of
    /// them.
    pub(crate) fn range(&self, x: &Int) -> Bounds {
        let i = self.target(&self.term(x));
        self.range_of(i)
    }

    /// The proven range of `X`.
    pub(crate) fn bounds(&self) -> Bounds {
        let i = self.target(&self.output);
        self.range_of(i)
    }

    /// The index of the target term `x`, made one if it is not yet.
    fn target(&self, x: &Int) -> usize {
        let mut targets = self.targets.borrow_mut();
        match targets.iter().position(|(t, _)| t == x) {
            Some(i) => i,
            None => {
                targets.push((x.clone(), Known::default()));
                targets.len() - 1
            }
        }
    }

    /// The largest `N` with `x >= N` of target `i`, searched only where the
    /// checks so far leave it: from what is proven up to the least value seen.
    ///
    /// It gallops up from what is proven (`+1`, `+2`, `+4`, …), then
    /// bisects below the first claim that fails. A proof is cheap, while a
    /// refutation needs a model, which can take the whole timeout: a small
    /// lower bound, the most common, costs about one failed check.
    fn lower(&self, i: usize) -> u64 {
        let k = self.known(i);
        let top = [k.least, k.ceil, Some(CAP)].into_iter().flatten().min().unwrap_or(CAP);
        let mut lo = k.floor.min(top);
        let mut step = 1;
        let mut hi = loop {
            let n = (lo + step).min(top);
            if n <= lo {
                return lo;
            }
            if !self.proves_at_least(i, n, Step::Lower) {
                break self.known(i).least.map_or(n - 1, |l| l.min(n - 1)).max(lo);
            }
            lo = n;
            step *= 2;
        };
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.proves_at_least(i, mid + 1, Step::Lower) {
                lo = mid + 1;
            } else {
                hi = self.known(i).least.map_or(mid, |l| l.min(mid)).max(lo);
            }
        }
        hi
    }

    /// The smallest `N` with `x <= N` of target `i`, searched only where the
    /// checks so far leave it: from the greatest value seen up to what is
    /// proven. Searched before [`Self::lower`], which it caps.
    fn upper(&self, i: usize) -> Option<u64> {
        if self.known(i).most.is_some_and(|m| m > CAP) {
            return None;
        }
        if self.known(i).ceil.is_none_or(|c| c > CAP) && !self.proves_at_most(i, CAP, Step::Cap) {
            return None;
        }
        let k = self.known(i);
        let hi = k.ceil.unwrap_or(CAP).min(CAP);
        let lo = k.floor.max(k.most.unwrap_or(0)).min(hi);
        Some(match self.options.ordered {
            true => self.ordered_upper(i, lo, hi),
            false => self.bisect_upper(i, lo, hi),
        })
    }

    /// The least value at least `n` not yet refuted as `x`'s upper bound,
    /// of target `i`, within `hi`: a model's value refutes each below it.
    fn raised(&self, i: usize, n: u64, hi: u64) -> u64 {
        n.max(self.known(i).most.unwrap_or(0)).min(hi)
    }

    /// [`Self::upper`] by bisection of `lo..=hi`, `hi` proven.
    fn bisect_upper(&self, i: usize, mut lo: u64, mut hi: u64) -> u64 {
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.proves_at_most(i, mid, Step::Bisection) {
                hi = mid;
            } else {
                lo = self.raised(i, mid + 1, hi);
            }
        }
        hi
    }

    /// [`Self::upper`] of `lo..=hi`, `hi` proven, its claims ordered so that
    /// proofs, which are cheap, save refutations, which need a model (see
    /// the [module docs](self)).
    fn ordered_upper(&self, i: usize, mut lo: u64, mut hi: u64) -> u64 {
        // The constants, from the top, until one is refuted, or a second
        // left undecided: a claim Z3 gives up on can be harder than a
        // stronger one below it.
        let scan: Vec<u64> = self.constants.iter().rev().copied().filter(|&c| lo < c && c < hi).collect();
        let mut undecided = false;
        for c in scan {
            let unknown = self.stats.get().checks.unknown();
            if self.proves_at_most(i, c, Step::Scan) {
                hi = c;
            } else if !undecided && self.stats.get().checks.unknown() > unknown {
                undecided = true;
            } else {
                lo = self.raised(i, c + 1, hi);
                break;
            }
        }
        // Whether to claim `hi - 1` next.
        let mut tight = lo < hi;
        // Whether the last model jumped past its claim, and the jumps tried.
        let mut jumped = false;
        let mut tried = None;
        while lo < hi {
            let k = self.known(i);
            // The lower search's first claim: proven, it settles both
            // bounds without a model; refuted, its model settles the lower.
            if hi == lo + 1 && k.floor == lo && k.least.is_none_or(|l| l >= hi) && self.proves_at_least(i, hi, Step::Shortcut) {
                lo = hi;
                continue;
            }
            let (mid, step) = match k.most {
                _ if tight => (hi - 1, Step::Tight),
                Some(m) if jumped && lo <= m && m < hi && tried != Some(m) => {
                    tried = Some(m);
                    (m, Step::Jump)
                }
                _ => (lo + (hi - lo) / 2, Step::Bisection),
            };
            tight = false;
            if self.proves_at_most(i, mid, step) {
                hi = mid;
                tight = self.constants.binary_search(&mid).is_ok();
            } else {
                jumped = self.known(i).most.is_some_and(|m| m > mid + 1);
                lo = self.raised(i, mid + 1, hi);
            }
        }
        hi
    }

    /// The proven range of target `i`: the upper bound first, whose proof
    /// caps the lower bound's search.
    fn range_of(&self, i: usize) -> Bounds {
        let upper = self.upper(i);
        Bounds { lower: self.lower(i), upper }
    }

    /// The proven range of each of `cards`, and of their sum. Each card is
    /// non-negative and one of the search's targets, and `X` is one of
    /// them, whose range is [`Search::bounds`]. `same[i]` is a card that
    /// `cards[i]` may equal: if it provably does, they share a range.
    ///
    /// Every model a check finds bounds each card's search: `X >= v + 1` and
    /// `X <= v - 1` are unprovable of a card that is `v` in it.
    pub(crate) fn plan(&self, cards: &[Int], same: &[Option<usize>]) -> (Vec<Bounds>, Bounds) {
        let cards: Vec<Int> = cards.iter().map(|x| self.term(x)).collect();
        let total = Int::add(&cards);
        *self.targets.borrow_mut() = cards.iter().chain([&total]).map(|x| (x.clone(), Known::default())).collect();
        let root = self.bounds();
        let mut out: Vec<Bounds> = vec![];
        for (i, x) in cards.iter().enumerate() {
            // The simplification can make two cards one term.
            let b = match (cards[..i].iter().position(|c| c == x), same[i]) {
                _ if *x == self.output => root,
                (Some(j), _) => out[j],
                (None, Some(j)) if self.proves(x.eq(&cards[j]), Step::Equal) => out[j],
                (None, _) => self.range_of(i),
            };
            out.push(b);
        }
        // The sum is at least the cards' least, and at most their greatest.
        let t = cards.len();
        {
            let k = &mut self.targets.borrow_mut()[t].1;
            k.floor = k.floor.max(out.iter().map(|b| b.lower).sum());
            if let Some(hi) = out.iter().map(|b| b.upper).sum::<Option<u64>>() {
                k.ceil = Some(k.ceil.map_or(hi, |c| c.min(hi)));
            }
        }
        (out, self.range_of(t))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The searches compared: plain bisection, ordered, and ordered over
    /// simplified constraints.
    const MODES: [SearchOptions; 3] = [
        SearchOptions { ordered: false, simplify: Simplify::Never },
        SearchOptions { ordered: true, simplify: Simplify::Never },
        SearchOptions { ordered: true, simplify: Simplify::Always },
    ];

    /// A search over the SMT-LIB `smt`, bounding `root` and any of
    /// `targets`.
    fn over_with(smt: &str, root: &str, targets: &[&str], options: SearchOptions) -> Search {
        let solver = Solver::new();
        solver.from_string(smt);
        let assertions = solver.get_assertions();
        let mut constants = (HashSet::new(), BTreeSet::new());
        for f in &assertions {
            numerals(&Dynamic::from_ast(f), &mut constants.0, &mut constants.1);
        }
        let constants: Vec<u64> = constants.1.into_iter().collect();
        let targets: Vec<Int> = targets.iter().map(|v| Int::new_const(*v)).collect();
        Search::new(&assertions, root, &targets, Limits::default(), options, &constants)
    }

    fn over(smt: &str, root: &str) -> Search {
        over_with(smt, root, &[], SearchOptions::default())
    }

    /// `plan` gives every card the range a search of it alone gives, and
    /// the plain search's.
    fn plan_matches_lone_searches(smt: &str, vars: &[&str]) {
        let cards: Vec<Int> = vars.iter().map(|v| Int::new_const(*v)).collect();
        let same: Vec<Option<usize>> = (0..vars.len()).map(|i| i.checked_sub(1)).collect();
        let plain = over_with(smt, vars[vars.len() - 1], vars, MODES[0]).plan(&cards, &same);
        for mode in MODES {
            let search = over_with(smt, vars[vars.len() - 1], vars, mode);
            let (ranges, total) = search.plan(&cards, &same);
            for (v, r) in vars.iter().zip(&ranges) {
                let alone = over_with(smt, v, &[], mode);
                assert_eq!(*r, alone.bounds(), "{v} {mode:?}");
            }
            let alone = over_with(smt, vars[0], vars, mode);
            assert_eq!(total, alone.range(&Int::add(&cards)), "total {mode:?}");
            assert_eq!((ranges, total), plain, "{mode:?}");
        }
    }

    #[test]
    fn plan_ranges_are_those_of_lone_searches() {
        let decls = "(declare-const a Int) (declare-const b Int) (declare-const c Int) (declare-const d Int)";
        plan_matches_lone_searches(
            &format!("{decls} (assert (<= 3 a 40)) (assert (<= a b (* 2 a))) (assert (= c (+ a b))) (assert (= d c))"),
            &["a", "b", "c", "d"],
        );
        plan_matches_lone_searches(
            &format!("{decls} (assert (>= a 0)) (assert (<= 0 b 5)) (assert (= c 7)) (assert (<= 0 d b))"),
            &["a", "b", "c", "d"],
        );
        plan_matches_lone_searches(
            &format!("{decls} (assert (<= 0 a 10)) (assert (= (+ a b) 10)) (assert (>= b 0)) (assert (= c (- 10 a))) (assert (<= 0 d 1))"),
            &["a", "b", "c", "d"],
        );
    }

    /// The bounds of `x` over `smt`, the same by every search.
    fn bounds_of(smt: &str) -> Bounds {
        let smt = format!("(declare-const x Int) {smt}");
        let b = over_with(&smt, "x", &[], MODES[0]).bounds();
        for mode in MODES {
            assert_eq!(over_with(&smt, "x", &[], mode).bounds(), b, "{smt} {mode:?}");
        }
        b
    }

    #[test]
    fn lower_bounds_are_exact() {
        for n in [0, 1, 7, 1_000] {
            let b = bounds_of(&format!("(assert (<= {n} x 5000))"));
            assert_eq!(b, Bounds { lower: n, upper: Some(5000) });
        }
        assert_eq!(bounds_of("(assert (= x 5))"), Bounds { lower: 5, upper: Some(5) });
    }

    #[test]
    fn lower_bound_without_an_upper_one() {
        assert_eq!(bounds_of("(assert (>= x 7))"), Bounds { lower: 7, upper: None });
    }

    #[test]
    fn bounds_between_constants() {
        let decls = "(declare-const y Int) (declare-const z Int)";
        assert_eq!(
            bounds_of(&format!("{decls} (assert (<= 0 y 30)) (assert (<= 0 z 100)) (assert (<= x (* 2 y) z))")),
            Bounds { lower: 0, upper: Some(60) }
        );
        assert_eq!(
            bounds_of(&format!("{decls} (assert (<= 1 y 30)) (assert (= z 4)) (assert (= x (+ y z)))")),
            Bounds { lower: 5, upper: Some(34) }
        );
    }

    /// Once the upper bound is searched, a lower bound of 0 costs at most
    /// two checks.
    #[test]
    fn small_lower_bound_is_cheap() {
        for mode in MODES {
            let search = over_with("(declare-const x Int) (assert (<= 0 x 5000))", "x", &[], mode);
            let i = search.target(&search.output);
            assert_eq!(search.upper(i), Some(5000));
            let before = search.stats().checks.checks();
            assert_eq!(search.lower(i), 0);
            assert!(search.stats().checks.checks() - before <= 2, "{:?}", search.stats());
        }
    }

    /// The ordered search settles an exact bound, as of a scalar
    /// aggregate, by proofs alone.
    #[test]
    fn exact_bound_needs_no_refutation() {
        for smt in ["(assert (= x 1))", "(declare-const y Int) (assert (<= 0 y 9)) (assert (= x (ite (> y 3) 1 1)))"] {
            let search = over(&format!("(declare-const x Int) {smt}"), "x");
            let b = search.bounds();
            assert_eq!(b.upper, Some(b.lower), "{smt}");
            let s = search.stats();
            assert_eq!(s.checks.sat + s.checks.unknown(), 0, "{smt}: {s:?}");
        }
    }

    /// An upper bound that is one of the constraints' constants costs the
    /// ordered search at most two refutations: the scan's first failure,
    /// and the claim just below it.
    #[test]
    fn constant_bound_needs_at_most_two_refutations() {
        let decls = "(declare-const x Int) (declare-const y Int) (declare-const z Int)";
        for smt in [
            "(assert (<= 0 x 5000))",
            "(assert (<= 3 x 40))",
            "(assert (<= 0 y 700)) (assert (<= 0 z 20)) (assert (<= x y)) (assert (<= x (* 50 z)))",
            "(assert (<= 0 y 70)) (assert (= z 12)) (assert (<= x y)) (assert (<= x (+ z 100)))",
        ] {
            let search = over(&format!("{decls} {smt}"), "x");
            let i = search.target(&search.output);
            search.upper(i);
            let s = search.stats();
            assert!(s.checks.sat + s.checks.unknown() <= 2, "{smt}: {s:?}");
            assert!(s.claims.scan > 0, "{smt}: {s:?}");
        }
    }

    /// Every check is counted as a claim of the step that chose it.
    #[test]
    fn claims_add_up() {
        let smt = "(declare-const x Int) (declare-const y Int) (assert (<= 0 y 30)) (assert (<= 1 x (* 3 y)))";
        for mode in MODES {
            let search = over_with(smt, "x", &["x", "y"], mode);
            search.bounds();
            search.range(&Int::new_const("y"));
            let s = search.stats();
            assert_eq!(s.claims.total(), s.checks.checks(), "{mode:?}: {s:?}");
            assert_eq!(s.claims.cap, 2, "{mode:?}: {s:?}");
            assert_eq!(s.simplify.simplified, u32::from(mode.simplify == Simplify::Always), "{s:?}");
        }
    }

    #[test]
    fn numerals_are_collected() {
        let solver = Solver::new();
        solver.from_string("(declare-const x Int) (declare-const y Int) (assert (<= (- 3) x (+ y 17))) (assert (= y (* 2 x 17)))");
        let mut out = (HashSet::new(), BTreeSet::new());
        for f in solver.get_assertions() {
            numerals(&Dynamic::from_ast(&f), &mut out.0, &mut out.1);
        }
        assert_eq!(out.1.into_iter().collect::<Vec<_>>(), vec![2, 3, 17]);
    }

    /// The first check, which loads the constraints, gets the larger
    /// limits; the rest the usual ones.
    #[test]
    fn first_check_gets_more_time() {
        let search = over("(declare-const x Int) (assert (<= 0 x 5))", "x");
        let l = Limits::default();
        assert_eq!(search.limits(), (l.search_first, l.first_timeout_ms()));
        search.check();
        assert_eq!(search.limits(), (l.search, l.timeout_ms));
        search.check();
        assert_eq!(search.limits(), (l.search, l.timeout_ms));
    }

    /// Z3 is the pinned release, not an older system library: older ones
    /// prove far slower.
    #[test]
    fn z3_is_recent() {
        let v: Vec<u32> = z3::full_version().split('.').take(2).map(|n| n.parse().unwrap()).collect();
        assert!(v >= vec![4, 13], "Z3 {}", z3::full_version());
    }
}
