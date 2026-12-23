//! Degrees from reference plans, at TPC-H scale factor 0.01. The profiles
//! under `tests/duckdb/deg`: probes `GROUP BY k HAVING count(*) > d`, at
//! `d` and one below `k`'s greatest degree, which pin the degree of `k` on
//! its table's scan in the query; `input_*`, which pin a join's filtered
//! inputs; and `join_*`, the joins they bound, run for their true rows.

mod fixtures;

use cardinal::observed::ObservedPlan;
use std::sync::Arc;

use datafusion::arrow::datatypes::{Field, Schema};
use datafusion::common::{Constraint, Constraints};
use datafusion::datasource::MemTable;
use datafusion::prelude::SessionContext;
use cardinal::{Analysis, Options};
use fixtures::{context, foreign_keys, json, plans};
use z3::ast::Int;
use z3::{SatResult, Solver};

fn options() -> Options {
    Options { foreign_keys: foreign_keys(), degrees: true, ..Default::default() }
}

/// The probes of `deg` whose names start with `prefix`.
async fn probes(prefix: &str) -> Vec<ObservedPlan> {
    plans("deg").await.into_iter().filter(|p| p.name.starts_with(prefix)).collect()
}

/// The least and greatest degree `sql`'s constraints, with `probes`, allow
/// column `column` of its scan of `table`.
async fn degree(ctx: &SessionContext, sql: &str, table: &str, column: &str, probes: &[ObservedPlan]) -> (i64, Option<i64>) {
    let a = Analysis::sql(ctx, sql).await.unwrap().options(options()).with_plans(probes).build().unwrap();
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
/// them it is only at least 1. With keys or without.
#[tokio::test]
async fn having_probes_pin_a_degree() {
    let cases = [
        ("SELECT count(*) FROM lineitem JOIN orders ON l_orderkey = o_orderkey", "lineitem", "l_orderkey", "orderkey", 7),
        ("SELECT count(*) FROM customer JOIN nation ON c_nationkey = n_nationkey", "customer", "c_nationkey", "nationkey", 72),
        ("SELECT count(*) FROM partsupp JOIN part ON ps_partkey = p_partkey", "partsupp", "ps_partkey", "ps_partkey", 4),
        ("SELECT count(*) FROM lineitem JOIN part ON l_partkey = p_partkey", "lineitem", "l_partkey", "l_partkey", 51),
    ];
    for ctx in [context(), keyed_context().await] {
        for (sql, table, column, prefix, d) in cases {
            assert_eq!(degree(&ctx, sql, table, column, &probes(prefix).await).await, (d, Some(d)), "{table}.{column}");
            let (lo, hi) = degree(&ctx, sql, table, column, &[]).await;
            assert!(lo <= 1 && hi.is_none(), "{table}.{column} without probes: {lo}..{hi:?}");
        }
    }
}

/// The TPC-H tables, empty, as [`context`] makes them, with TPC-H's
/// declared schema: their primary keys, and every column NOT NULL.
async fn keyed_context() -> SessionContext {
    let keys: &[(&str, &[&str])] = &[
        ("region", &["r_regionkey"]),
        ("nation", &["n_nationkey"]),
        ("part", &["p_partkey"]),
        ("supplier", &["s_suppkey"]),
        ("partsupp", &["ps_partkey", "ps_suppkey"]),
        ("customer", &["c_custkey"]),
        ("orders", &["o_orderkey"]),
        ("lineitem", &["l_orderkey", "l_linenumber"]),
    ];
    let mut tables: Vec<(String, Vec<(String, String)>)> = vec![];
    for c in json("catalog.json").as_array().unwrap() {
        let table = c["table_name"].as_str().unwrap();
        let column = (c["column_name"].as_str().unwrap().to_string(), c["data_type"].as_str().unwrap().to_string());
        match tables.last_mut() {
            Some((t, columns)) if t == table => columns.push(column),
            _ => tables.push((table.to_string(), vec![column])),
        }
    }
    let ctx = SessionContext::new();
    for (table, columns) in tables {
        let (_, key) = keys.iter().find(|(t, _)| *t == table).unwrap();
        let fields: Vec<Field> =
            columns.iter().map(|(c, t)| Field::new(c, fixtures::arrow_type(t), false)).collect();
        let positions = key.iter().map(|k| columns.iter().position(|(c, _)| c == k).unwrap()).collect();
        let constraints = Constraints::new_unverified(vec![Constraint::PrimaryKey(positions)]);
        let mem = MemTable::try_new(Arc::new(Schema::new(fields)), vec![vec![]]).unwrap().with_constraints(constraints);
        ctx.register_table(table.as_str(), Arc::new(mem)).unwrap();
    }
    ctx
}

/// `DEG.md`'s six joins, reconstructed, and the upper bound each must
/// reach or beat: the one its replay derived from the profiles.
const JOINS: &[(&str, u64)] = &[
    ("join_selective_orders", 112),
    ("join_broader_orders", 26_670),
    ("join_filtered_lineitem", 112),
    ("join_orders_fk", 60_175),
    ("join_nation_customers", 100),
    ("join_lineitem_partsupp", 33_964),
    // Selective orders and a join: lineitem's degree through it.
    ("join_through_join", 112),
    // Few parts and a join on a non-key: 19 parts · 51 lineitems · 4
    // suppliers, through it.
    ("join_through_fanout", 3_876),
];

/// Each join, with every probe and input as reference plans, but not its
/// own profile: without keys, and with primary and foreign keys. Its upper
/// bound holds its true rows and is at most the cap; without degrees, or
/// without their products, it is looser, but for the foreign key's
/// control.
#[tokio::test]
async fn degrees_bound_joins() {
    let all = plans("deg").await;
    let references: Vec<&ObservedPlan> = all.iter().filter(|p| !p.name.starts_with("join_")).collect();
    for keyed in [false, true] {
        let ctx = if keyed { keyed_context().await } else { context() };
        let fks = if keyed { foreign_keys() } else { vec![] };
        for &(name, cap) in JOINS {
            let own = all.iter().find(|p| p.name == name).unwrap();
            let rows = own.nodes[own.root].rows;
            let sql = fixtures::query("deg", name);
            let bound = |degrees: bool, degree_products: bool| {
                let options = Options { foreign_keys: fks.clone(), degrees, degree_products, ..Default::default() };
                let (ctx, sql, references) = (&ctx, &sql, &references);
                async move {
                    let a = Analysis::sql(ctx, sql).await.unwrap().options(options).with_plans(references.iter().copied()).build().unwrap();
                    a.bounds().unwrap()
                }
            };
            let (with, without) = (bound(true, true).await, bound(false, true).await);
            // Only the products bound rows by degrees.
            assert_eq!(bound(true, false).await, without, "{name} (keys: {keyed})");
            println!("{name} (keys: {keyed}): {rows} rows, upper {:?}, without degrees {:?}", with.upper, without.upper);
            assert!(with.holds(rows), "{name} (keys: {keyed}): {with:?} misses {rows}");
            assert!(with.upper.is_some_and(|u| u <= cap), "{name} (keys: {keyed}): {with:?} above {cap}");
            if name != "join_orders_fk" {
                assert!(without.upper.is_none_or(|u| u > cap), "{name} (keys: {keyed}): {without:?} needs no degrees");
            }
        }
    }
}


/// `customer ⋈ customer` on `c_nationkey` counts `Σ d² = 91,544` pairs over
/// 1,500 rows, so `deg² + 1,500 − deg ≤ 91,544`: `deg ≤ 300`. With it and
/// no count probe on `c_nationkey`, one nation's customers are at most
/// 300. Only with the schema's NOT NULL: a NULL group matches nothing.
#[tokio::test]
async fn a_self_join_caps_a_degree() {
    let all = plans("deg").await;
    let references: Vec<&ObservedPlan> =
        all.iter().filter(|p| !p.name.starts_with("join_") && !p.name.starts_with("nationkey")).collect();
    let sql = fixtures::query("deg", "join_nation_customers");
    for keyed in [false, true] {
        let ctx = if keyed { keyed_context().await } else { context() };
        let options = Options { foreign_keys: if keyed { foreign_keys() } else { vec![] }, degrees: true, ..Default::default() };
        let a = Analysis::sql(&ctx, &sql).await.unwrap().options(options).with_plans(references.iter().copied()).build().unwrap();
        let b = a.bounds().unwrap();
        println!("nation and customers by a self-join (keys: {keyed}): {b:?}");
        assert!(b.holds(69));
        if keyed {
            assert!(b.upper.is_some_and(|u| u <= 300), "{b:?}");
        }
    }
}
