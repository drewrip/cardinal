//! Degrees from reference plans: the profiles under `tests/duckdb/deg`
//! (`GROUP BY k HAVING count(*) > d`, at `d` and one below `k`'s greatest
//! degree, at TPC-H scale factor 0.01) pin the degree of `k` on its table's
//! scan in the query.

mod fixtures;

use cardinal::observed::ObservedPlan;
use cardinal::{Analysis, Options};
use fixtures::{context, foreign_keys, plans};
use z3::ast::Int;
use z3::{SatResult, Solver};

fn options() -> Options {
    Options { foreign_keys: foreign_keys(), ..Default::default() }
}

/// The probes of `deg` whose names start with `prefix`.
async fn probes(prefix: &str) -> Vec<ObservedPlan> {
    plans("deg").await.into_iter().filter(|p| p.name.starts_with(prefix)).collect()
}

/// The least and greatest degree `sql`'s constraints, with `probes`, allow
/// column `column` of its scan of `table`.
async fn degree(sql: &str, table: &str, column: &str, probes: &[ObservedPlan]) -> (i64, Option<i64>) {
    let ctx = context();
    let a = Analysis::sql(&ctx, sql).await.unwrap().options(options()).with_plans(probes).build().unwrap();
    let (scan, _) = a.scans.iter().find(|(_, t)| t == table).unwrap_or_else(|| panic!("no scan of {table}: {}", a.plan));
    let scanned: Vec<String> = a
        .constraints()
        .split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|v| v.starts_with(&format!("{scan}_c")) && v.ends_with("_deg"))
        .map(str::to_string)
        .collect();
    // The scan projects some of the table's columns: `column`'s, by the
    // plan's text.
    let var = scanned
        .iter()
        .find(|v| {
            let j: usize = v[scan.len() + 2..v.len() - 4].parse().unwrap();
            a.plan.lines().any(|l| l.contains(&format!("TableScan: {table}")) && projected(l, j) == Some(column))
        })
        .unwrap_or_else(|| panic!("no degree of {table}.{column} in {scanned:?}: {}", a.plan))
        .clone();
    let solver = Solver::new();
    solver.from_string(a.constraints());
    let d = Int::new_const(var.as_str());
    // The least value of `[from, to]` at which `holds` is proven, if any.
    let least = |from: i64, to: i64, holds: &dyn Fn(i64) -> z3::ast::Bool| {
        let proven = |n: i64| solver.check_assumptions(&[holds(n).not()]) == SatResult::Unsat;
        if !proven(to) {
            return None;
        }
        let (mut lo, mut hi) = (from, to);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if proven(mid) { hi = mid } else { lo = mid + 1 }
        }
        Some(lo)
    };
    // The greatest `n` with `d ≥ n` proven, and the least with `d ≤ n`.
    let floor = least(0, CAP, &|n| d.ge(Int::from_i64(CAP - n))).map_or(0, |n| CAP - n);
    (floor, least(0, CAP, &|n| d.le(Int::from_i64(n))))
}

/// Above every table's rows.
const CAP: i64 = 1_000_000;

/// Column `j` of a `TableScan` line's projection.
fn projected(line: &str, j: usize) -> Option<&str> {
    let list = line.split("projection=[").nth(1)?.split(']').next()?;
    list.split(", ").nth(j)
}

/// `HAVING count(*) > d − 1` keeps groups and `> d` none: the key's
/// greatest degree is `d`, on the query's own scan of its table; without
/// them it is only at least 1.
#[tokio::test]
async fn having_probes_pin_a_degree() {
    let cases = [
        ("SELECT count(*) FROM lineitem JOIN orders ON l_orderkey = o_orderkey", "lineitem", "l_orderkey", "orderkey", 7),
        ("SELECT count(*) FROM customer JOIN nation ON c_nationkey = n_nationkey", "customer", "c_nationkey", "nationkey", 72),
        ("SELECT count(*) FROM partsupp JOIN part ON ps_partkey = p_partkey", "partsupp", "ps_partkey", "ps_partkey", 4),
        ("SELECT count(*) FROM lineitem JOIN part ON l_partkey = p_partkey", "lineitem", "l_partkey", "l_partkey", 51),
    ];
    for (sql, table, column, prefix, d) in cases {
        assert_eq!(degree(sql, table, column, &probes(prefix).await).await, (d, Some(d)), "{table}.{column}");
        let (lo, hi) = degree(sql, table, column, &[]).await;
        assert!(lo <= 1 && hi.is_none(), "{table}.{column} without probes: {lo}..{hi:?}");
    }
}
