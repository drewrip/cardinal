//! Properties: what holds of any rows, as claims on their quantities.
//!
//! Each property is a function of the quantities of the rows it is about
//! (Z3 terms: row counts, distinct counts, ends of ranges), and returns its
//! claims. It asserts nothing, reads no plan and finds nothing: its caller
//! knows how the rows relate, the [rules](crate::rules) from the plan's
//! shape, [`link`](crate::link) otherwise. This is the one place
//! to check each claim's soundness, given that its premise holds.
//!
//! Properties of rows related to other rows take [`Pair`]s: one quantity of
//! rows `a` and the same kind of quantity of rows `b`. Which pairs a caller
//! passes says how the rows relate:
//!
//! | Relationship | Property | Pairs |
//! |---|---|---|
//! | same rows | [`same`] | `Card` and each column's |
//! | subset | [`within`], [`fewer_duplicates`], [`bounded_loss`] | `Card` and each column's |
//! | wider | [`within`] | each column's, no `Card`, no `Deg` |
//! | one class ([link](crate::link)) | [`same`] | `Card` and each column's |
//! | SPJ subtrees, semi or anti joins, nested ([link](crate::link)) | [`within`], [`fewer_duplicates`], [`bounded_loss`] | `Card` and each column's |
//! | disjoint SPJ subtrees ([link](crate::link)) | [`disjoint`] | both `Card`s, within the inputs' product |
//! | GROUP BYs of fewer keys or rows ([link](crate::link)) | [`fewer`], [`same`], [`within`] | both `Card`s; each key column's |
//! | a semi and an anti join of one left ([link](crate::link)) | [`split`] | the three `Card`s |
//! | subset kept by one column's values (a filter on it, a semi or anti join on it) | [`value_split`] | both `Card`s, the column's `Ndv` and `Deg` |
//!
//! A `Deg` pair holds wherever rows, not only values, are kept: `same` and
//! `subset`. A wider relationship (an inner join's side, a GROUP BY's key)
//! keeps values but not how many rows share one.

use z3::ast::{Bool, Int};


/// A quantity of rows `a` and the same kind of quantity of rows `b`.
#[derive(Clone, Copy)]
pub enum Pair<'a> {
    /// Their cardinalities: `|a|`, `|b|`.
    Card(&'a Int, &'a Int),
    /// Distinct values of some keys of `a`, and of the same keys (or more)
    /// of `b`. [`fewer_duplicates`] needs the same keys on both sides.
    Ndv(&'a Int, &'a Int),
    /// Ends of the intervals holding one column's non-NULL values, in one
    /// unit.
    Min(&'a Int, &'a Int),
    Max(&'a Int, &'a Int),
    /// One column's greatest degree: the most rows sharing one of its
    /// values, NULL counting as one.
    Deg(&'a Int, &'a Int),
}

impl<'a> Pair<'a> {
    fn terms(&self) -> (&'a Int, &'a Int) {
        match *self {
            Pair::Card(a, b) | Pair::Ndv(a, b) | Pair::Min(a, b) | Pair::Max(a, b) | Pair::Deg(a, b) => (a, b),
        }
    }
}

/// `a` and `b` are the same rows: each pair is equal.
pub fn same(pairs: &[Pair]) -> Vec<Bool> {
    pairs
        .iter()
        .map(|p| {
            let (a, b) = p.terms();
            a.eq(b)
        })
        .collect()
}

/// Each of `a`'s rows or values is one of `b`'s: `Card`, `Ndv`, `Max` and
/// `Deg` are `≤`, `Min` `≥`. A `Deg` pair needs `a`'s rows a sub-multiset of
/// `b`'s: no value then has more rows.
pub fn within(pairs: &[Pair]) -> Vec<Bool> {
    pairs
        .iter()
        .map(|p| match *p {
            Pair::Min(a, b) => a.ge(b),
            Pair::Card(a, b) | Pair::Ndv(a, b) | Pair::Max(a, b) | Pair::Deg(a, b) => a.le(b),
        })
        .collect()
}

/// `a ⊆ b` as rows: each column has no more duplicates in `a` than in
/// `b`, `|a| − ndv(a) ≤ |b| − ndv(b)`: `b`'s values `a` lacks are on the
/// `|b| − |a|` rows it left out. One claim per `Ndv` pair, none without a
/// `Card` pair; `Min`, `Max` and `Deg` are ignored.
pub fn fewer_duplicates(pairs: &[Pair]) -> Vec<Bool> {
    let Some((ca, cb)) = card(pairs) else {
        return vec![];
    };
    pairs
        .iter()
        .filter_map(|p| match *p {
            Pair::Ndv(a, b) => Some(Int::sub(&[ca, a]).le(Int::sub(&[cb, b]))),
            _ => None,
        })
        .collect()
}

/// `a ⊆ b` as rows: the `|b| − |a|` rows `a` left out hold at most that
/// many of `b`'s most common value, `deg(b) ≤ deg(a) + |b| − |a|`. One
/// claim per `Deg` pair, none without a `Card` pair. It carries caps down,
/// from a filter's degree to its input's.
pub fn bounded_loss(pairs: &[Pair]) -> Vec<Bool> {
    let Some((ca, cb)) = card(pairs) else {
        return vec![];
    };
    pairs
        .iter()
        .filter_map(|p| match *p {
            Pair::Deg(a, b) => Some(b.le(Int::add(&[a, cb]) - ca)),
            _ => None,
        })
        .collect()
}

/// `a ⊆ b` as rows, and each of a column's values has all its rows of `b`
/// in `a` or none (a filter on the column alone): the heaviest value lies
/// in one part. `deg(b) ≤ deg(a)`, or it lies in the `|b| − |a|` rows left
/// out, among their `ndv(b) − ndv(a)` values, each with a row: `deg(b) ≤
/// |b| − |a| − (ndv(b) − ndv(a)) + 1`. Rows left out hold a value `a`
/// lacks: `|b| > |a| ⇒ ndv(b) ≥ ndv(a) + 1`.
pub fn value_split(a: &Int, b: &Int, ndv_a: &Int, ndv_b: &Int, deg_a: &Int, deg_b: &Int) -> Vec<Bool> {
    let rest = Int::sub(&[b, a]) - Int::sub(&[ndv_b, ndv_a]) + Int::from_u64(1);
    vec![
        Bool::or(&[deg_b.le(deg_a), deg_b.le(&rest)]),
        b.gt(a).implies(ndv_b.ge(ndv_a + Int::from_u64(1))),
    ]
}

/// The first `Card` pair of `pairs`.
fn card<'a>(pairs: &[Pair<'a>]) -> Option<(&'a Int, &'a Int)> {
    pairs.iter().find_map(|p| match *p {
        Pair::Card(a, b) => Some((a, b)),
        _ => None,
    })
}

/// `|a| ≤ |b|`, nothing said of values: an outer join over narrower inputs
/// emits each preserved row once per partner or once padded.
pub fn fewer(a: &Int, b: &Int) -> Vec<Bool> {
    vec![a.le(b)]
}

/// Rows apart within `whole`: `Σ |part| ≤ |whole|`.
pub fn disjoint(parts: &[&Int], whole: &Int) -> Vec<Bool> {
    vec![Int::add(parts).le(whole)]
}

/// `d ⊆ c`: `d`'s rows failing `P` are among `c`'s, `|d| − |d ∧ P| ≤ |c| −
/// |c ∧ P|`.
pub fn failing(d: &Int, dp: &Int, c: &Int, cp: &Int) -> Vec<Bool> {
    vec![Int::sub(&[d, dp]).le(Int::sub(&[c, cp]))]
}

/// Each row of `d` holds a row of `c`: if every row of `c` satisfies `P`,
/// so does every row of `d`, `|c ∧ P| = |c| ⇒ |d ∧ P| = |d|`.
pub fn implied(c: &Int, cp: &Int, d: &Int, dp: &Int) -> Vec<Bool> {
    vec![cp.eq(c).implies(dp.eq(d))]
}

/// Each row has a partner or none: `|K ⋉ O| + |K ▷ O| = |K|`.
pub fn split(semi: &Int, anti: &Int, kept: &Int) -> Vec<Bool> {
    vec![Int::add(&[semi, anti]).eq(kept)]
}

/// Fewer keys have no more combinations: `ndv(K) ≤ ndv(K')` for `K ⊆ K'`.
pub fn fewer_keys(k: &Int, wider: &Int) -> Vec<Bool> {
    vec![k.le(wider)]
}

/// Values of rows each holding a row of `c` are `c`'s: `ndv(K | d) ≤ |c|`.
pub fn values_of_rows(ndv: &Int, c: &Int) -> Vec<Bool> {
    vec![ndv.le(c)]
}
