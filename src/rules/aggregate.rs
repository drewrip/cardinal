//! GROUP BY and aggregates.

use datafusion::common::Column;
use datafusion::logical_expr::Expr;
use datafusion::logical_expr::logical_plan::{Aggregate, LogicalPlan};
use z3::ast::{Bool, Int};

use super::op_output::{self, ranges};
use super::{col, column_index, determined, key_column, strip_alias, unproject};
use crate::analysis::{Analyzer, OpOutput, int, product};
use crate::domain::{Dom, Facts};
use crate::keys::Nulls;
use crate::properties::within;

impl<'a> Analyzer<'a> {
    /// `Aggregate`: one row per group. Notation as in
    /// [the module](super#notation).
    ///
    /// - **Claim**: without GROUP BY, `X = 1`. With GROUP BY on keys `K`:
    ///   `X ≤ l`, `l ≥ 1 ⇒ X ≥ 1`, `X ≤ Π ndv(K)` (or of the keys that
    ///   determine the rest, or of one column determining every key,
    ///   [`Self::determining_column`]), and `X = l` if `K`, or the columns
    ///   it determines, cover a unique key. A key column holds an input
    ///   row's value ([`wider rows`](super::op_output)), and every one, `ndv ≥`
    ///   its input's (not for floats, merged by SQL equality); another key
    ///   has its expression's `ndv` bound ([`Self::expr_ndv`]). `count`
    ///   columns sum to at most `l`; `min` and `max` take their argument's
    ///   range ([`Self::aggregate_ranges`]). A `count`'s greatest value is
    ///   a key's degree ([`Self::group_count`]), and a key column's degree
    ///   is within its input's ([`Self::group_key_degree`]) and the other
    ///   keys' values ([`Self::key_extension`]).
    /// - **When**: ROLLUP, CUBE and GROUPING SETS get nothing: they may emit
    ///   more rows than they read.
    pub fn aggregate(&mut self, plan: &LogicalPlan, agg: &Aggregate) -> OpOutput {
        let l = self.visit(&agg.input);
        if super::grouping_sets(agg) {
            // ROLLUP / CUBE / GROUPING SETS can emit more rows than they read.
            return self.fresh("GroupingSets", plan);
        }
        if agg.group_expr.is_empty() {
            let mut o = self.fresh("ScalarAggregate", plan);
            self.assert(o.card.eq(int(1)));
            self.aggregate_ranges(agg, &o, &l);
            o.facts = aggregate_facts(plan, agg, &l.facts);
            return o;
        }
        let mut o = self.fresh("GroupBy", plan);
        o.facts = aggregate_facts(plan, agg, &l.facts);
        self.aggregate_ranges(agg, &o, &l);
        // Groups split the input's rows, so their counts sum to at most its
        // row count.
        for (i, e) in agg.aggr_expr.iter().enumerate() {
            if let Expr::AggregateFunction(f) = strip_alias(e)
                && f.func.name() == "count"
            {
                o.subset_bounds.sums.push((col(plan, agg.group_expr.len() + i), l.card.clone()));
            }
        }
        self.assert(o.card.le(&l.card));
        self.assert(l.card.ge(int(1)).implies(o.card.ge(int(1))));
        // One group per distinct combination of group values; every value of a
        // group expression shows up in some group.
        let mut factors = vec![];
        let mut columns = vec![];
        for (j, e) in agg.group_expr.iter().enumerate() {
            match column_index(&agg.input, e) {
                Some(i) => {
                    columns.push((j, i));
                    if !plan.schema().field(j).data_type().is_floating() {
                        self.assert(o.ndv[j].ge(&l.ndv[i]));
                    }
                }
                None => self.expr_ndv(&o.ndv[j], e, &agg.input, &l),
            }
            factors.push(&o.ndv[j]);
        }
        self.assert_property("wider", within(&op_output::columns(&o, &l, &columns)));
        self.group_key_degree(&o, &l, &columns);
        self.group_count(agg, &o, &l);
        if let Some(p) = product(&factors, self.max_product) {
            self.assert(o.card.le(p));
        }
        // Keys the others determine add no groups.
        let determining = self.determining_keys(plan, agg.group_expr.len(), &super::sizes(plan, &o.facts));
        if determining.len() < factors.len() {
            let factors: Vec<&Int> = determining.iter().map(|&j| &o.ndv[j]).collect();
            if let Some(p) = product(&factors, self.max_product) {
                self.assert(o.card.le(p));
            }
        }
        self.determining_column(agg, &o);
        // One row per combination of keys.
        let keys: Vec<usize> = (0..agg.group_expr.len()).collect();
        self.key_extension(&o, &keys, &super::sizes(plan, &o.facts)[..keys.len()]);
        // Grouping by a unique key leaves every row its own group, as does
        // grouping by columns that determine one.
        let cols: Option<Vec<Column>> = agg
            .group_expr
            .iter()
            .map(|e| key_column(&agg.input, e))
            .collect();
        let keyed = cols.is_some_and(|cols| self.covers_key(&agg.input, &cols, Nulls::Equal)) || {
            let keys: Vec<usize> = agg.group_expr.iter().filter_map(|e| column_index(&agg.input, e)).collect();
            self.determines_key(&agg.input, &keys)
        };
        if keyed {
            self.assert(o.card.eq(&l.card));
        }
        o
    }

    /// Part of [`Self::aggregate`]: a column that determines every key, as a
    /// key of `nation` does its name, has at least as many values as there are
    /// groups. It may be one of the input's, or of the rows the projections and
    /// filters below it read: those keep fewer rows, each computed from one of
    /// them. The first of at most 64 columns tried bounds the groups.
    pub fn determining_column(&self, agg: &Aggregate, o: &OpOutput) {
        let (mut node, mut keys) = (self.nodes.len() - 1, agg.group_expr.clone());
        let mut tries = 64;
        loop {
            let plan = &self.nodes[node].plan;
            for c in 0..plan.schema().fields().len() {
                if tries == 0 {
                    return;
                }
                tries -= 1;
                let closed = self.fd_closure(plan, &[c]);
                if keys.iter().all(|e| determined(e, plan, &closed)) {
                    self.assert(o.card.le(Int::new_const(self.nodes[node].ndv_vars[c].as_str())));
                    return;
                }
            }
            // The keys over the operator's input.
            keys = match plan {
                LogicalPlan::Projection(p) => {
                    let unprojected: Option<Vec<Expr>> = keys.iter().map(|e| unproject(e, plan, &p.expr)).collect();
                    match unprojected {
                        Some(k) => k,
                        None => return,
                    }
                }
                LogicalPlan::Filter(_) => keys,
                _ => return,
            };
            node = self.nodes[node].inputs[0];
        }
    }

    /// `group key degree`, part of [`Self::aggregate`]: `columns` pairs
    /// each key column with its input's.
    ///
    /// - **Claim**: `deg(k) ≤ deg_l(k)` for each key column `k`.
    /// - **Why**: the groups with `k = v` have disjoint, nonempty sets of
    ///   the input's rows with `k = v`.
    /// - **Not here**: `Distinct`, a [`subset`](Self::subset) of its input,
    ///   already has it.
    pub fn group_key_degree(&self, o: &OpOutput, l: &OpOutput, columns: &[(usize, usize)]) {
        let claims = columns
            .iter()
            .filter_map(|&(j, i)| Some(o.deg[j].as_ref()?.le(l.deg[i].as_ref()?)))
            .collect();
        self.assert_property("group key degree", claims);
    }

    /// `group count`, part of [`Self::aggregate`]: a group's `count` is at
    /// most its rows, all of one key value.
    ///
    /// - **Claim**: for a `count` column `j` with range variables, by a
    ///   single key `k`, counting every row (`count(*)`, or `count(c)` with
    ///   `c` never NULL; no `DISTINCT`, no `FILTER`): `X ≥ 1 ⇒ max(j) =
    ///   deg_l(k) ∧ min(j) ≥ 1`. Any other `count`, or by each of several
    ///   keys: `X ≥ 1 ⇒ max(j) ≤ deg_l(k)`.
    /// - **Why**: one group per value of `k`, NULL included, holding all
    ///   its rows. Over no rows there is no group, and no count.
    pub fn group_count(&self, agg: &Aggregate, o: &OpOutput, l: &OpOutput) {
        let in_schema = agg.input.schema();
        let groups = agg.group_expr.len();
        let keys: Vec<&Int> = agg
            .group_expr
            .iter()
            .filter_map(|e| l.deg[column_index(&agg.input, e)?].as_ref())
            .collect();
        let nonempty = o.card.ge(int(1));
        let mut claims = vec![];
        for (n, e) in agg.aggr_expr.iter().enumerate() {
            let Expr::AggregateFunction(f) = strip_alias(e) else { continue };
            let j = groups + n;
            let (Some(lo), Some(hi)) = (&o.min[j], &o.max[j]) else { continue };
            if f.func.name() != "count" {
                continue;
            }
            let every_row = f.params.filter.is_none()
                && !f.params.distinct
                && f.params.args.iter().all(|a| l.facts.dom(a, in_schema).never_null());
            for deg in &keys {
                claims.push(match every_row && groups == 1 {
                    true => nonempty.implies(Bool::and(&[hi.eq(*deg), lo.ge(int(1))])),
                    false => nonempty.implies(hi.le(*deg)),
                });
            }
        }
        self.assert_property("group count", claims);
    }

    /// Part of [`Self::aggregate`]: a MIN's or MAX's values are its
    /// argument's.
    pub fn aggregate_ranges(&self, agg: &Aggregate, o: &OpOutput, l: &OpOutput) {
        let groups = agg.group_expr.len();
        for (j, e) in agg.aggr_expr.iter().enumerate() {
            let arg = match strip_alias(e) {
                Expr::AggregateFunction(f) if matches!(f.func.name(), "min" | "max") && f.params.args.len() == 1 => &f.params.args[0],
                _ => continue,
            };
            let j = groups + j;
            if let Some(i) = column_index(&agg.input, arg) {
                self.assert_property("within", within(&ranges(o, l, &[(j, i)])));
            }
        }
    }
}

/// Facts on an aggregate's output: each group key takes its expression's
/// values, and MIN or MAX takes one of its argument's values, or NULL.
pub(crate) fn aggregate_facts(plan: &LogicalPlan, agg: &Aggregate, input: &Facts) -> Facts {
    let in_schema = agg.input.schema();
    let groups = agg.group_expr.len();
    let mut out = Facts::default();
    for (j, e) in agg.group_expr.iter().chain(&agg.aggr_expr).enumerate() {
        let dom = if j < groups {
            input.dom(e, in_schema)
        } else {
            match strip_alias(e) {
                Expr::AggregateFunction(f)
                    if matches!(f.func.name(), "min" | "max") && f.params.args.len() == 1 =>
                {
                    input.dom(&f.params.args[0], in_schema).with_null()
                }
                // A group has at least one row, and `count(*)` counts it.
                Expr::AggregateFunction(f) if f.func.name() == "count" => {
                    let counts_all = f.params.filter.is_none()
                        && !f.params.distinct
                        && f.params.args.iter().all(|a| input.dom(a, in_schema).never_null());
                    Dom::at_least(if groups > 0 && counts_all { 1 } else { 0 })
                }
                _ => continue,
            }
        };
        out.add(&col(plan, j), dom, plan.schema());
    }
    out
}
