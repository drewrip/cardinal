//! The trace of an analysis: every constraint with its node and source line,
//! and minimal sets of constraints that prove each bound.

mod common;

use cardinal::{Analysis, Bounds, Builder, Options, Proof, ProofStatus, Trace};
use datafusion::prelude::SessionContext;

/// `users(id PRIMARY KEY, age)` and `orders(id PRIMARY KEY, user_id)`,
/// declared in SQL.
async fn shop() -> SessionContext {
    let ctx = SessionContext::new();
    for ddl in [
        "CREATE TABLE users (id BIGINT PRIMARY KEY, age BIGINT)",
        "CREATE TABLE orders (id BIGINT PRIMARY KEY, user_id BIGINT)",
    ] {
        ctx.sql(ddl).await.unwrap();
    }
    ctx
}

async fn traced_query(sql: &str) -> Builder<'static> {
    let options = Options { trace: true, ..Default::default() };
    Analysis::sql(&shop().await, sql).await.unwrap().options(options)
}

async fn traced(sql: &str) -> Analysis {
    traced_query(sql).await.build().unwrap()
}

fn node_of<'a>(t: &'a Trace, kind: &str) -> usize {
    t.nodes.iter().position(|n| n.label.starts_with(kind)).unwrap_or_else(|| panic!("no {kind} in {t:#?}"))
}

#[tokio::test]
async fn untraced_analysis_has_no_trace() {
    let a = Analysis::sql(&shop().await, "SELECT * FROM users").await.unwrap().build().unwrap();
    assert!(a.trace.is_none());
    assert!(a.explain(&Bounds::default()).is_err());
}

#[tokio::test]
async fn every_constraint_has_a_source_and_every_node_constraints() {
    let a = traced("SELECT u.age, count(*) FROM users u JOIN orders o ON u.id = o.user_id WHERE u.age > 30 GROUP BY u.age").await;
    let t = a.trace.as_ref().unwrap();
    for c in &t.constraints {
        assert!(c.node.is_none_or(|n| n < t.nodes.len()), "{c:?}");
        let sources = ["src/analysis.rs:", "src/link.rs:", "src/keys.rs:", "src/rules/"];
        assert!(sources.iter().any(|s| c.source.contains(s)), "{c:?}");
        assert!(!c.function.is_empty(), "{c:?}");
        assert!(!c.vars.is_empty(), "{c:?}");
    }
    for n in &t.nodes {
        assert!(t.of_node(n.id).next().is_some(), "{n:?} has no constraints");
    }
    assert_eq!(t.root, t.nodes.last().unwrap().var);
}

#[tokio::test]
async fn smt2_loads_back_with_every_constraint() {
    let a = traced("SELECT * FROM users WHERE age > 30").await;
    let t = a.trace.as_ref().unwrap();
    let solver = z3::Solver::new();
    solver.from_string(t.to_smt2());
    assert_eq!(solver.get_assertions().len(), t.constraints.len());
}

#[tokio::test]
async fn trace_round_trips_through_json() {
    let a = traced("SELECT DISTINCT age FROM users").await;
    let t = a.trace.unwrap();
    let back: Trace = serde_json::from_str(&serde_json::to_string(&t).unwrap()).unwrap();
    assert_eq!(back, t);
}

/// `sql`, traced, with `users` holding 100 rows and `orders` 300.
async fn traced_sized(sql: &str) -> Analysis {
    let q = traced_query(sql).await;
    q.with_cardinalities([("users", 100), ("orders", 300)].iter().cloned()).build().unwrap()
}

/// Whether `proof`'s core has a constraint that a fact gave.
fn uses_a_fact(t: &Trace, proof: &Proof) -> bool {
    proof.core.iter().any(|&c| t.constraints[c].fact.is_some())
}

#[tokio::test]
async fn filter_bound_is_proven_by_the_filter_and_the_tables_size() {
    let a = traced_sized("SELECT * FROM users WHERE age > 30").await;
    let bounds = a.bounds().unwrap();
    assert_eq!(bounds.upper, Some(100));
    let proofs = a.explain(&bounds).unwrap();
    let t = a.trace.as_ref().unwrap();
    let filter = node_of(t, "Filter");
    let upper = proofs.iter().find(|p| p.name == "upper").unwrap();
    assert_eq!(upper.claim, "X <= 100");
    assert_eq!(upper.status, ProofStatus::Proven);
    assert!(upper.core.iter().any(|&c| t.constraints[c].node == Some(filter)), "{upper:?}");
    assert!(uses_a_fact(t, upper), "{upper:?}");
}

#[tokio::test]
async fn self_join_bound_needs_the_join() {
    let a = traced_sized("SELECT * FROM users a JOIN users b ON a.id = b.id").await;
    let bounds = a.bounds().unwrap();
    assert_eq!(bounds.upper, Some(100));
    let proofs = a.explain(&bounds).unwrap();
    let upper = proofs.iter().find(|p| p.name == "upper").unwrap();
    assert_eq!(upper.status, ProofStatus::Proven);
    let t = a.trace.as_ref().unwrap();
    let join = node_of(t, "Inner Join");
    assert!(upper.core.iter().any(|&c| t.constraints[c].node == Some(join)), "{upper:?}");
}

#[tokio::test]
async fn lower_bound_is_proven_too() {
    let a = traced_sized("SELECT * FROM users u LEFT JOIN orders o ON u.id = o.user_id").await;
    let bounds = a.bounds().unwrap();
    assert_eq!(bounds.lower, 100);
    let proofs = a.explain(&bounds).unwrap();
    let lower = proofs.iter().find(|p| p.name == "lower").unwrap();
    assert_eq!(lower.claim, "X >= 100");
    assert_eq!(lower.status, ProofStatus::Proven);
    assert!(uses_a_fact(a.trace.as_ref().unwrap(), lower), "{lower:?}");
}

#[tokio::test]
async fn unbounded_has_nothing_to_prove() {
    let a = traced("SELECT * FROM users, orders").await;
    let bounds = a.bounds().unwrap();
    assert_eq!(bounds.upper, None);
    assert!(a.explain(&bounds).unwrap().is_empty());
}

#[tokio::test]
async fn link_assertions_are_traced() {
    let a = traced("SELECT id FROM users WHERE age < 18 UNION ALL SELECT id FROM users WHERE age >= 18").await;
    let t = a.trace.as_ref().unwrap();
    let linked: Vec<&str> =
        t.constraints.iter().filter(|c| c.source.contains("src/link.rs:")).map(|c| c.function.as_str()).collect();
    for f in ["disjoint link", "eq link", "subset link"] {
        assert!(linked.contains(&f), "no {f} in {linked:?}");
    }
}

/// A filter's output, and a subset link's rows, have no more duplicates
/// per column than their superset: `|a| - ndv(a) <= |b| - ndv(b)`.
#[tokio::test]
async fn fewer_duplicates_are_traced() {
    let a = traced("SELECT id FROM users WHERE age < 18 UNION ALL SELECT id FROM users WHERE age < 18 AND id > 5").await;
    let t = a.trace.as_ref().unwrap();
    let filter = node_of(t, "Filter");
    assert!(t.constraints.iter().any(|c| c.function == "fewer duplicates" && c.node == Some(filter)), "{t:#?}");
    let subtracts = |c: &&cardinal::Constraint| c.function == "subset link" && c.smt.contains("(- ");
    assert!(t.constraints.iter().any(|c| subtracts(&c)), "{t:#?}");
}

/// A key column's degree: a filter's input holds at most the rows it left
/// out more of a value, and so does a subset link's superset.
#[tokio::test]
async fn degree_loss_is_traced() {
    let sql = "SELECT age, count(*) FROM (SELECT age FROM users WHERE id < 18 UNION ALL SELECT age FROM users WHERE id < 18 AND age > 5) GROUP BY age";
    let options = Options { trace: true, degrees: true, ..Default::default() };
    let a = Analysis::sql(&shop().await, sql).await.unwrap().options(options).build().unwrap();
    let t = a.trace.as_ref().unwrap();
    let filter = node_of(t, "Filter");
    assert!(t.constraints.iter().any(|c| c.function == "degree loss" && c.node == Some(filter)), "{t:#?}");
    assert!(t.constraints.iter().any(|c| c.function == "subset link" && c.smt.contains("_deg")), "{t:#?}");
}

/// Where degrees come from: a group's count, an empty `HAVING`, a
/// partition's row numbers, and a composite key; and where they bound
/// rows: a join's fan-out; and through a join on a unique key.
#[tokio::test]
async fn degree_evidence_is_traced() {
    let ctx = shop().await;
    ctx.sql("CREATE TABLE items (o BIGINT, n BIGINT, PRIMARY KEY (o, n))").await.unwrap();
    let options = Options { trace: true, degrees: true, ..Default::default() };
    let functions = |sql: &'static str| {
        let ctx = ctx.clone();
        let options = options.clone();
        async move {
            let a = Analysis::sql(&ctx, sql).await.unwrap().options(options).build().unwrap();
            a.trace.unwrap().constraints.iter().map(|c| c.function.clone()).collect::<Vec<_>>()
        }
    };
    let grouped = functions("SELECT age, count(*) FROM users GROUP BY age HAVING count(*) > 3").await;
    for f in ["group count", "empty filter", "group key degree"] {
        assert!(grouped.contains(&f.to_string()), "no {f} in {grouped:?}");
    }
    let numbered =
        functions("SELECT * FROM (SELECT age, row_number() OVER (PARTITION BY age) AS rn FROM users) WHERE rn > 2").await;
    assert!(numbered.contains(&"row number degree".to_string()), "{numbered:?}");
    let keyed = functions("SELECT * FROM items JOIN orders ON items.o = orders.id").await;
    assert!(keyed.contains(&"key extension".to_string()), "{keyed:?}");
    let fanned = functions("SELECT * FROM users LEFT JOIN orders ON users.age = orders.user_id").await;
    assert!(fanned.contains(&"join fan-out".to_string()), "{fanned:?}");
    let once = functions("SELECT * FROM orders JOIN users ON orders.user_id = users.id").await;
    assert!(once.contains(&"join degree".to_string()), "{once:?}");
}

#[tokio::test]
async fn every_operators_bound_is_proven_from_its_own_subtree() {
    let a = traced_sized("SELECT * FROM users WHERE age > 30").await;
    let plan = a.plan_bounds().unwrap();
    let proofs = a.explain_plan(&plan).unwrap();
    assert_eq!(proofs.len(), plan.nodes.len());
    let t = a.trace.as_ref().unwrap();
    let filter = node_of(t, "Filter");
    let upper = proofs[filter].iter().find(|p| p.name == format!("n{filter}.upper")).unwrap();
    assert_eq!(upper.claim, format!("|#{filter}| <= 100"));
    assert_eq!(upper.status, ProofStatus::Proven);
    assert!(upper.minimal && uses_a_fact(t, upper), "{upper:?}");
    // A node's bound needs nothing above it.
    let above: Vec<usize> = (filter + 1..t.nodes.len()).collect();
    assert!(upper.core.iter().all(|&c| t.constraints[c].node.is_none_or(|n| !above.contains(&n))), "{upper:?}");
    // Nothing to prove, no proofs.
    for (n, ps) in plan.nodes.iter().zip(&proofs) {
        assert_eq!(ps.is_empty(), n.bounds.lower == 0 && n.bounds.upper.is_none());
    }
}
