//! Checks a real execution of an analyzed plan against its constraints.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use datafusion::arrow::datatypes::{Field, Schema};
use datafusion::arrow::record_batch::{RecordBatch, RecordBatchOptions};
use datafusion::arrow::row::{RowConverter, SortField};
use datafusion::common::TableReference;
use datafusion::common::tree_node::TreeNode;
use datafusion::datasource::{MemTable, provider_as_source};
use datafusion::execution::context::SessionState;
use datafusion::logical_expr::LogicalPlan;
use datafusion::logical_expr::logical_plan::{Join, TableScanBuilder};
use datafusion::physical_plan::collect;
use datafusion::physical_planner::{DefaultPhysicalPlanner, PhysicalPlanner};
use datafusion::prelude::SessionContext;
use z3::SatResult;
use z3::ast::Int;

use crate::analysis::{Dependency, Determines, Node, new_solver};
use crate::rules::join::auxiliary_joins;
use crate::{Error, Result, Validation};

/// Evaluates `nodes` bottom-up and returns the actual value of every variable
/// of every node that could be evaluated, as (variable, value), children before
/// parents: each node's row count, then each output column's distinct count,
/// then each degreed column's greatest degree. Also the least and greatest non-NULL value of each column with min and
/// max variables (none for a column without a value), by variable, each
/// with how many counts come before it.
///
/// Each node runs over scans of its children's materialized output rather than
/// over its original subtree, so a parent sees exactly the rows its children's
/// counts describe.
///
/// Each outer or anti join's auxiliary joins ([`auxiliary_joins`]) are
/// counted too, as the analysis names them. Also returns the first
/// functional dependency a node's rows break, described.
pub(crate) async fn evaluate(
    nodes: &[Node],
    ctx: &SessionContext,
) -> (Vec<(String, u64)>, Vec<(usize, String, i64)>, Option<String>) {
    let state = ctx.state();
    let mut broken = None;
    let mut counts = vec![];
    let mut ends = vec![];
    // For each node, a scan over its materialized output, if it was evaluated.
    let mut outputs: Vec<Option<LogicalPlan>> = Vec::with_capacity(nodes.len());
    // For each node, its measured values (row count, then NDVs), if evaluated.
    let mut measured: Vec<Option<Vec<Option<u64>>>> = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        if has_side_effects(&node.plan) {
            outputs.push(None);
            measured.push(None);
            continue;
        }
        if let Some(raw) = &node.raw_scan
            && let Some(batches) = run(&state, &raw.plan).await
        {
            record(&mut counts, &raw.var, &raw.ndv_vars, &measure(&batches, raw.ndv_vars.len()));
            degrees(&mut counts, &batches, &raw.deg_vars);
            ranges(&mut ends, counts.len(), &batches, &raw.min_vars, &raw.max_vars);
        }
        // A subquery's result is its plan's result; the wrapper has no physical
        // form of its own.
        if let LogicalPlan::Subquery(_) = node.plan
            && let [input] = node.inputs[..]
            && let Some(values) = measured[input].clone()
        {
            record(&mut counts, &node.var, &node.ndv_vars, &values);
            // The wrapper's columns are its plan's: so are their degrees.
            let theirs = &nodes[input].deg_vars;
            for (mine, theirs) in node.deg_vars.iter().zip(theirs) {
                if let (Some(mine), Some(theirs)) = (mine, theirs)
                    && let Some(&(_, v)) = counts.iter().rev().find(|(n, _)| n == theirs)
                {
                    counts.push((mine.clone(), v));
                }
            }
            outputs.push(outputs[input].clone());
            measured.push(Some(values));
            continue;
        }
        let inputs: Option<Vec<LogicalPlan>> =
            node.inputs.iter().map(|i| outputs[*i].clone()).collect();
        if let LogicalPlan::Join(join) = &node.plan
            && let Some([left, right]) = inputs.as_deref()
        {
            for (suffix, join_type) in auxiliary_joins(join) {
                let variant = Join::try_new(
                    Arc::new(left.clone()),
                    Arc::new(right.clone()),
                    join.on.clone(),
                    join.filter.clone(),
                    join_type,
                    join.join_constraint,
                    join.null_equality,
                    false,
                );
                if let Ok(variant) = variant
                    && let Some(batches) = run(&state, &LogicalPlan::Join(variant)).await
                {
                    counts.push((format!("{}_{suffix}", node.var), rows(&batches)));
                }
            }
        }
        let batches = match inputs {
            Some(inputs) if inputs.is_empty() => run(&state, &node.plan).await,
            Some(inputs) => match node.plan.with_new_exprs(node.plan.expressions(), inputs) {
                Ok(plan) => run(&state, &plan).await,
                Err(_) => None,
            },
            // An input could not be evaluated on its own (e.g. a recursive CTE's
            // work table), so try the whole subtree. That re-executes the inputs,
            // so it is only consistent if none of the missing inputs was counted.
            None if node
                .inputs
                .iter()
                .all(|i| outputs[*i].is_some() || measured[*i].is_none()) =>
            {
                run(&state, &node.plan).await
            }
            None => None,
        };
        let Some(batches) = batches else {
            outputs.push(None);
            measured.push(None);
            continue;
        };
        let values = measure(&batches, node.ndv_vars.len());
        record(&mut counts, &node.var, &node.ndv_vars, &values);
        degrees(&mut counts, &batches, &node.deg_vars);
        if broken.is_none() {
            broken = node.dependencies.iter().find_map(|d| breaks(&batches, d)).map(|why| format!("{}: {why}", node.var));
        }
        ranges(&mut ends, counts.len(), &batches, &node.min_vars, &node.max_vars);
        measured.push(Some(values));
        outputs.push(materialize(id, &node.plan, batches));
    }
    (counts, ends, broken)
}

/// How `batches` break `d`, if they do: rows agreeing on its columns that
/// disagree on what it says they determine. A column the row format cannot
/// encode is not checked.
fn breaks(batches: &[RecordBatch], d: &Dependency) -> Option<String> {
    let on = groups(batches, &d.on)?;
    match &d.determines {
        Determines::Row => (on != rows(batches)).then(|| format!("{:?} determine a row, but {on} values on {} rows", d.on, rows(batches))),
        Determines::Columns(cols) => {
            let all: Vec<usize> = d.on.iter().chain(cols).copied().collect();
            let both = groups(batches, &all)?;
            (on != both).then(|| format!("{:?} determine {cols:?}, but {on} values on them are {both} with them", d.on))
        }
    }
}

/// How many distinct values the columns `k` take together (NULLs equal).
fn groups(batches: &[RecordBatch], k: &[usize]) -> Option<u64> {
    let Some(first) = batches.first() else {
        return Some(0);
    };
    if k.is_empty() {
        return Some(rows(batches).min(1));
    }
    let width = first.num_columns();
    if k.iter().any(|&j| j >= width) {
        return None;
    }
    let fields = k.iter().map(|&j| SortField::new(first.schema().field(j).data_type().clone())).collect();
    let converter = RowConverter::new(fields).ok()?;
    let mut seen = HashSet::new();
    for b in batches {
        let columns: Vec<_> = k.iter().map(|&j| Arc::clone(b.column(j))).collect();
        let rows = converter.convert_columns(&columns).ok()?;
        for row in rows.iter() {
            seen.insert(row.as_ref().to_vec());
        }
    }
    Some(seen.len() as u64)
}

/// Row count, then each column's distinct count (NULL counted as one value);
/// `None` for a column whose type the row format cannot encode.
fn measure(batches: &[RecordBatch], columns: usize) -> Vec<Option<u64>> {
    let mut values = vec![Some(rows(batches))];
    values.extend((0..columns).map(|j| distinct(batches, j)));
    values
}

fn distinct(batches: &[RecordBatch], j: usize) -> Option<u64> {
    let Some(first) = batches.first() else {
        return Some(0);
    };
    let data_type = first.schema().field(j).data_type().clone();
    let converter = RowConverter::new(vec![SortField::new(data_type)]).ok()?;
    let mut seen = HashSet::new();
    for b in batches {
        let rows = converter.convert_columns(&[Arc::clone(b.column(j))]).ok()?;
        for row in rows.iter() {
            seen.insert(row.as_ref().to_vec());
        }
    }
    Some(seen.len() as u64)
}

/// Each column's greatest degree, for those with a variable `vars`: the
/// rows of its most common value, NULLs equal, compared by the row format
/// as [`distinct`] does; 0 without rows. A column the row format cannot
/// encode is left free.
fn degrees(counts: &mut Vec<(String, u64)>, batches: &[RecordBatch], vars: &[Option<String>]) {
    for (j, var) in vars.iter().enumerate() {
        let Some(var) = var else { continue };
        if let Some(d) = max_degree(batches, j) {
            counts.push((var.clone(), d));
        }
    }
}

fn max_degree(batches: &[RecordBatch], j: usize) -> Option<u64> {
    let Some(first) = batches.first() else {
        return Some(0);
    };
    let data_type = first.schema().field(j).data_type().clone();
    let converter = RowConverter::new(vec![SortField::new(data_type)]).ok()?;
    let mut seen: HashMap<Vec<u8>, u64> = HashMap::new();
    for b in batches {
        let rows = converter.convert_columns(&[Arc::clone(b.column(j))]).ok()?;
        for row in rows.iter() {
            *seen.entry(row.as_ref().to_vec()).or_default() += 1;
        }
    }
    Some(seen.values().copied().max().unwrap_or(0))
}

fn record(counts: &mut Vec<(String, u64)>, var: &str, ndv_vars: &[String], values: &[Option<u64>]) {
    for (name, value) in std::iter::once(var)
        .chain(ndv_vars.iter().map(String::as_str))
        .zip(values)
    {
        if let Some(v) = value {
            counts.push((name.to_string(), *v));
        }
    }
}

/// The least and greatest non-NULL value of each column with min and max
/// variables, as the raw integers its [`crate::analysis::Unit`] counts in
/// (days, a timestamp's unit, a decimal's unscaled value). A column without
/// a value, or with one that does not fit, leaves them free.
fn ranges(ends: &mut Vec<(usize, String, i64)>, at: usize, batches: &[RecordBatch], mins: &[Option<String>], maxs: &[Option<String>]) {
    use datafusion::arrow::array::{Array, AsArray, Int64Array};
    use datafusion::arrow::compute::{CastOptions, cast_with_options, max, min};
    use datafusion::arrow::datatypes::{DataType, Decimal128Type};
    let strict = CastOptions { safe: false, ..Default::default() };
    'columns: for (j, (lo, hi)) in mins.iter().zip(maxs).enumerate() {
        let (Some(lo), Some(hi)) = (lo, hi) else { continue };
        let mut seen: Option<(i64, i64)> = None;
        for b in batches {
            let column = b.column(j);
            let ends = if let DataType::Decimal128(..) = column.data_type() {
                // Casting would rescale; the unscaled values are the raw ones.
                let column = column.as_primitive::<Decimal128Type>();
                match (min(column), max(column)) {
                    (Some(a), Some(z)) => match (i64::try_from(a), i64::try_from(z)) {
                        (Ok(a), Ok(z)) => Some((a, z)),
                        _ => continue 'columns,
                    },
                    _ => None,
                }
            } else {
                let Ok(column) = cast_with_options(column, &DataType::Int64, &strict) else { continue 'columns };
                let Some(column) = column.as_any().downcast_ref::<Int64Array>() else { continue 'columns };
                min(column).zip(max(column))
            };
            if let Some((a, z)) = ends {
                seen = Some(seen.map_or((a, z), |(x, y)| (x.min(a), y.max(z))));
            }
        }
        if let Some((a, z)) = seen {
            ends.push((at, lo.clone(), a));
            ends.push((at, hi.clone(), z));
        }
    }
}

/// Pins each count, in order, onto the constraints and reports the first one
/// that makes them unsatisfiable. The least and greatest values `ends` go
/// in among them, each after the counts before it: they are no operator's
/// rows.
pub(crate) fn check(
    constraints: &str,
    assertions: usize,
    counts: &[(String, u64)],
    ends: &[(usize, String, i64)],
) -> Result<Validation> {
    let solver = new_solver();
    solver.from_string(constraints);
    let parsed = solver.get_assertions().len();
    if parsed != assertions {
        return Err(Error::Internal(format!(
            "constraints parsed back to {parsed} assertions, expected {assertions}"
        )));
    }
    let mut rows = HashMap::new();
    let mut undecided = false;
    let mut pins: Vec<(&String, Int, bool)> = vec![];
    let mut ends = ends.iter().peekable();
    for (i, (var, n)) in counts.iter().enumerate() {
        while let Some((_, v, e)) = ends.next_if(|(at, _, _)| *at <= i) {
            pins.push((v, Int::from_i64(*e), false));
        }
        pins.push((var, Int::from_u64(*n), true));
    }
    pins.extend(ends.map(|(_, v, e)| (v, Int::from_i64(*e), false)));
    for (var, n, count) in pins {
        if count {
            rows.insert(var.clone(), n.as_u64().unwrap_or_default());
        }
        solver.assert(Int::new_const(var.as_str()).eq(&n));
        match solver.check() {
            SatResult::Sat => {}
            SatResult::Unknown => undecided = true,
            SatResult::Unsat => {
                return Ok(Validation {
                    rows,
                    violation: Some(var.clone()),
                    undecided,
                });
            }
        }
    }
    Ok(Validation {
        rows,
        violation: None,
        undecided,
    })
}

fn rows(batches: &[RecordBatch]) -> u64 {
    batches.iter().map(|b| b.num_rows() as u64).sum()
}

/// True if `plan` contains an operator that is not a read-only query.
fn has_side_effects(plan: &LogicalPlan) -> bool {
    plan.exists(|p| {
        Ok(matches!(
            p,
            LogicalPlan::Dml(_)
                | LogicalPlan::Ddl(_)
                | LogicalPlan::Copy(_)
                | LogicalPlan::Statement(_)
                | LogicalPlan::Explain(_)
                | LogicalPlan::Analyze(_)
                | LogicalPlan::Extension(_)
        ))
    })
    .unwrap_or(true)
}

/// Executes `plan` exactly as given: physical planning only, no logical
/// re-optimization.
async fn run(state: &SessionState, plan: &LogicalPlan) -> Option<Vec<RecordBatch>> {
    let physical = DefaultPhysicalPlanner::default()
        .create_physical_plan(plan, state)
        .await
        .ok()?;
    collect(physical, state.task_ctx()).await.ok()
}

/// A scan over `batches` that carries `plan`'s output schema, qualifiers
/// included, so it can stand in for `plan` as an input of its parent.
fn materialize(id: usize, plan: &LogicalPlan, batches: Vec<RecordBatch>) -> Option<LogicalPlan> {
    let schema = plan.schema();
    let arrow = Arc::clone(schema.inner());
    let batches = batches
        .into_iter()
        .map(|b| {
            let options = RecordBatchOptions::new().with_row_count(Some(b.num_rows()));
            RecordBatch::try_new_with_options(Arc::clone(&arrow), b.columns().to_vec(), &options)
        })
        .collect::<std::result::Result<Vec<_>, _>>()
        .ok()?;
    let mem = MemTable::try_new(Arc::clone(&arrow), vec![batches]).ok()?;
    // The builder derives the scan's schema by qualifying every field with the
    // table name, which fails when `plan`'s output repeats a column name (e.g.
    // `a.id` and `b.id` after a join). So build it over a placeholder with unique
    // names, then swap in the real source and `plan`'s own schema.
    let placeholder = Schema::new(
        arrow
            .fields()
            .iter()
            .enumerate()
            .map(|(i, f)| Field::new(format!("c{i}"), f.data_type().clone(), true))
            .collect::<Vec<_>>(),
    );
    let placeholder = MemTable::try_new(Arc::new(placeholder), vec![vec![]]).ok()?;
    let mut scan = TableScanBuilder::new(
        TableReference::bare(format!("__cardinal_{id}")),
        provider_as_source(Arc::new(placeholder)),
    )
    .build()
    .ok()?;
    scan.source = provider_as_source(Arc::new(mem));
    scan.projected_schema = Arc::clone(schema);
    Some(LogicalPlan::TableScan(scan))
}
