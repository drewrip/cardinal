//! The constraints simplified once, before the bounds search.
//!
//! Z3's incremental solver, which the search's push and pop need, skips
//! the preprocessing its one-shot solver runs. Some refutations are only
//! tractable after it, so the search runs it once itself, as tactics:
//! `simplify, propagate-values, solve-eqs, elim-uncnstr,
//! cofactor-term-ite, simplify`.
//!
//! The variables the search bounds (its targets) must survive: `solve-eqs`
//! would substitute them away, and `elim-uncnstr` drop them. So each
//! target `t_i` is asserted as `keep__(i, t_i)`, with `¬keep__(-1, -1)`:
//! `keep__` is an uninterpreted predicate that occurs more than once, so
//! never unconstrained. Afterwards, `keep__(i, t)`'s argument `t` is the
//! term `t_i` became, or, after cofactoring, an `ite` of `keep__`s is an
//! `ite` of terms (TPC-H q03's root becomes `ite(10 ≤ op13, 10, op13)`).
//!
//! The simplification preserves satisfiability with the targets fixed:
//! a claim on their terms is proven of the simplified constraints exactly
//! when it is of the original ones, and a model's values of the terms are
//! values the original constraints admit.
//!
//! (Z3's simplifiers attached to the solver, `Z3_solver_add_simplifier`,
//! would do this incrementally, but the `z3` crate gives no access to the
//! solver's handle.)

use z3::ast::{Ast, Bool, Dynamic, Int};
use std::time::Duration;

use z3::{DeclKind, FuncDecl, Goal, Sort, Tactic};

/// The tactics run, in order.
const TACTICS: [&str; 6] = ["simplify", "propagate-values", "solve-eqs", "elim-uncnstr", "cofactor-term-ite", "simplify"];

/// The name of the predicate that keeps the targets.
const KEEP: &str = "keep__";

/// Constraints simplified, and the term each target became.
pub(crate) struct Simplified {
    pub(crate) constraints: Vec<Bool>,
    /// One per target, in order.
    pub(crate) terms: Vec<Int>,
}

/// `constraints` simplified, keeping `targets`, guarded by `timeout`, if
/// any. `None` if it gave up, or left a target or the goal in a form not
/// read back: then the search runs on `constraints`.
///
/// Tactics take no resource limit (Z3 applies one only to a solver's
/// checks), so the guard is a time, as the checks' guard against a stall
/// is: generous, it does not make the bounds depend on the machine's load.
pub(crate) fn simplify(constraints: &[Bool], targets: &[Int], timeout: Option<Duration>) -> Option<Simplified> {
    let keep = FuncDecl::new(KEEP, &[&Sort::int(), &Sort::int()], &Sort::bool());
    let kept = |i: i64, t: &Int| keep.apply(&[&Int::from_i64(i), t]).as_bool().expect("a predicate");
    let goal = Goal::new(true, false, false);
    constraints.iter().for_each(|f| goal.assert(f));
    for (i, t) in targets.iter().enumerate() {
        goal.assert(&kept(i as i64, t));
    }
    goal.assert(&kept(-1, &Int::from_i64(-1)).not());
    let mut tactic = TACTICS.iter().map(|t| Tactic::new(t)).reduce(|a, b| a.and_then(&b)).expect("tactics");
    if let Some(t) = timeout {
        tactic = tactic.try_for(t);
    }
    let result = tactic.apply(&goal, None).ok()?;
    let goals: Vec<Goal> = result.list_subgoals().collect();
    let [goal] = &goals[..] else { return None };
    if goal.is_decided_unsat() {
        // Every claim follows, as it does of the original constraints.
        return Some(Simplified { constraints: vec![Bool::from_bool(false)], terms: targets.to_vec() });
    }
    let mut terms: Vec<Option<Int>> = vec![None; targets.len()];
    let mut out = vec![];
    for f in goal.get_formulas() {
        let d = Dynamic::from_ast(&f);
        if !is_kept(&d) {
            out.push(f);
            continue;
        }
        if d.decl().kind() == DeclKind::Not {
            continue;
        }
        let (i, t) = read(&d)?;
        let slot = terms.get_mut(usize::try_from(i).ok()?)?;
        if slot.replace(t).is_some() {
            return None;
        }
    }
    let terms = terms.into_iter().collect::<Option<Vec<Int>>>()?;
    Some(Simplified { constraints: out, terms })
}

/// True if `f` is `keep__(..)`, its negation, or an `ite` of them.
fn is_kept(f: &Dynamic) -> bool {
    if !f.is_app() {
        return false;
    }
    let d = f.decl();
    match d.kind() {
        DeclKind::Not | DeclKind::Ite => f.children().iter().skip(usize::from(d.kind() == DeclKind::Ite)).any(is_kept),
        DeclKind::Uninterpreted => d.name() == KEEP,
        _ => false,
    }
}

/// The target and term of `f`, `keep__(i, t)` or an `ite` of them over one
/// target.
fn read(f: &Dynamic) -> Option<(i64, Int)> {
    let d = f.decl();
    let c = f.children();
    match d.kind() {
        DeclKind::Uninterpreted if d.name() == KEEP => Some((c[0].as_int()?.as_i64()?, c[1].as_int()?)),
        DeclKind::Ite => {
            let ((i, a), (j, b)) = (read(&c[1])?, read(&c[2])?);
            (i == j).then(|| (i, c[0].as_bool().expect("a condition").ite(&a, &b)))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use z3::{SatResult, Solver};

    fn parse(smt: &str) -> Vec<Bool> {
        let solver = Solver::new();
        solver.from_string(smt);
        solver.get_assertions()
    }

    /// Targets survive `solve-eqs` and `elim-uncnstr`, as terms whose
    /// range is the original variables'.
    #[test]
    fn targets_survive() {
        let a = parse(
            "(declare-const x Int) (declare-const y Int) (declare-const z Int) (declare-const u Int)
             (assert (= y (+ x 1))) (assert (<= 0 x 10)) (assert (= z (+ u y))) (assert (>= u 0))",
        );
        let (x, y, z) = (Int::new_const("x"), Int::new_const("y"), Int::new_const("z"));
        let s = simplify(&a, &[x, y.clone(), z], None).expect("simplified");
        let solver = Solver::new();
        s.constraints.iter().for_each(|f| solver.assert(f));
        let proves = |c: Bool| {
            solver.push();
            solver.assert(c.not());
            let r = solver.check();
            solver.pop(1);
            r == SatResult::Unsat
        };
        assert!(proves(s.terms[1].le(Int::from_i64(11))));
        assert!(!proves(s.terms[1].le(Int::from_i64(10))));
        assert!(proves(s.terms[1].ge(Int::from_i64(1))));
        assert!(proves(s.terms[2].ge(Int::from_i64(1))));
        assert!(!proves(s.terms[2].le(Int::from_i64(1_000))));
    }

    #[test]
    fn contradictions_stay() {
        let a = parse("(declare-const x Int) (assert (<= 5 x)) (assert (<= x 3))");
        let s = simplify(&a, &[Int::new_const("x")], None).expect("simplified");
        let solver = Solver::new();
        s.constraints.iter().for_each(|f| solver.assert(f));
        assert_eq!(solver.check(), SatResult::Unsat);
    }
}
