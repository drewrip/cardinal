//! Rules: the constraints each operator puts on its output, given its inputs.
//!
//! The analysis visits a DataFusion [`LogicalPlan`] bottom-up, and
//! [`Analyzer::visit_node`] hands each operator to its rule once its inputs
//! have their op outputs ([`OpOutput`]). The rule makes the operator's op
//! output and relates it to theirs:
//!
//! ```text
//!         Join            X, ndv, min, max  ◀── join: X ≤ l·r, ...
//!        ╱    ╲
//!   Filter    Scan        l, r               ◀── visited first
//!     │
//!   Scan
//! ```
//!
//! # Spec
//!
//! - **Input**: one operator, visited after its inputs, and its inputs'
//!   op outputs: their variables and what is known of their rows (value
//!   domains, keys, the stored table they are rows of).
//! - **Output**: the operator's op output. That is fresh variables (`X`, the
//!   output cardinality; per column `ndv`, and `min` and `max` for integer,
//!   date, timestamp and decimal columns some range or key reads, related
//!   only between columns of one unit and scale; `deg` for non-float
//!   columns some join, grouping or partition reads as a key), Z3
//!   assertions relating
//!   them to the inputs' (`l`, `r`), and a record of the op output, with
//!   what is known of its rows.
//! - **Guarantees**: every assertion holds for every execution of the
//!   operator on any data satisfying the declared keys and foreign keys,
//!   so the constraints admit every real run (`Analysis::validate` checks
//!   this against data).
//! - **Scope**: what each operator adds, and
//!   [properties](crate::properties) of rows where the plan makes the
//!   relationship plain: an operator and its input, one op output
//!   ([`op_output`]).
//! - **Not done**: relationships between operators off one path are
//!   [link](crate::link)'s.
//!
//! # Notation
//!
//! `X` is the output's rows, `l` and `r` the inputs' (`l` alone for one
//! input), `ndv(c)` a column's distinct values, NULL counting as one, and
//! `deg(c)` the most rows sharing one of its values: `deg` is the ℓ∞ norm
//! of `c`'s degree sequence, `X` its ℓ1 norm. `X = 0 ⇔ deg = 0`.
//!
//! # Rules
//!
//! One function per operator, which states its rule's claim:
//!
//! | Operator | Rule |
//! |---|---|
//! | `TableScan` | [`Analyzer::scan`] |
//! | `Projection` | [`Analyzer::projection`] |
//! | `Subquery`, `SubqueryAlias`, `Repartition` | [`Analyzer::pass_through`] |
//! | `Window` | [`Analyzer::window`] |
//! | `Filter` | [`Analyzer::filter`] |
//! | `Sort` | [`Analyzer::sort`] |
//! | `Limit` | [`Analyzer::limit`] |
//! | `Distinct` | [`Analyzer::distinct`] |
//! | `DistinctOn` | [`Analyzer::distinct_on`] |
//! | `Aggregate` | [`Analyzer::aggregate`] |
//! | `Join` | [`Analyzer::join`] |
//! | `Union` | [`Analyzer::union`] |
//! | `Values` | [`Analyzer::values`] |
//! | `EmptyRelation` | [`Analyzer::empty_relation`] |
//! | every op output, and its input | [`op_output`] |
//!
//! Unnest, recursive CTEs and the rest get no rule of their own: only those
//! on every op output. Their inputs are still visited, so their scans
//! count.
//!
//! A trace names each constraint's rule by the function that asserted it:
//! the rule's own, or a part of it it calls ([`Analyzer::join_sides`],
//! ...), or the [property](crate::properties) it is (`subset`, ...). An
//! assertion about an op output is given to the node its rule was for.

mod aggregate;
pub(crate) mod join;
pub mod op_output;

use std::collections::BTreeSet;

use datafusion::arrow::datatypes::DataType;
use datafusion::common::tree_node::{Transformed, TreeNode};
use datafusion::common::{Column, DFSchema};
use datafusion::logical_expr::logical_plan::{
    Aggregate, Distinct, DistinctOn, EmptyRelation, FetchType, Filter, Limit, LogicalPlan, Projection, SkipType, Sort, TableScan,
    Union, Values, Window,
};
use datafusion::logical_expr::utils::split_conjunction;
use datafusion::logical_expr::{BinaryExpr, Cast, Expr, ExprSchemable, Operator, TryCast};
use z3::ast::{Bool, Int};

use crate::analysis::{Analyzer, TableColumn, RawScan, OpOutput, ScanKind, inexact_filters, int, max, min, product, range_names};
use crate::domain::{self, Dom, Facts};
use crate::keys::Nulls;
use crate::properties::{Pair, same};
use op_output::with_card;

impl<'a> Analyzer<'a> {
    /// The ranges `predicate` holds between two columns on every row of
    /// `o`, the output of `plan` keeping only rows that satisfy it: equal
    /// columns take the same values, and `a < b` puts `b`'s least above
    /// `a`'s least and `a`'s greatest below `b`'s.
    pub fn range_pairs(&self, predicate: &Expr, plan: &LogicalPlan, o: &OpOutput) {
        let index = |e: &Expr| column_index(plan, e).filter(|&i| o.min[i].is_some());
        for conj in split_conjunction(predicate) {
            let Expr::BinaryExpr(BinaryExpr { left, op, right }) = conj else { continue };
            let (Some(a), Some(b)) = (index(left), index(right)) else { continue };
            if o.unit[a] != o.unit[b] {
                continue;
            }
            let lo_hi = |i: usize| (o.min[i].as_ref().unwrap(), o.max[i].as_ref().unwrap());
            // Each `x` is below a `y` (by one, `strict`ly).
            let below = |x: usize, y: usize, strict: bool| {
                let ((x_lo, x_hi), (y_lo, y_hi)) = (lo_hi(x), lo_hi(y));
                let gap = int(strict as u64);
                self.assert(y_lo.ge(x_lo + &gap));
                self.assert(x_hi.le(y_hi - &gap));
            };
            match op {
                Operator::Eq => {
                    let ((a_lo, a_hi), (b_lo, b_hi)) = (lo_hi(a), lo_hi(b));
                    self.assert(a_lo.eq(b_lo));
                    self.assert(a_hi.eq(b_hi));
                }
                Operator::Lt => below(a, b, true),
                Operator::LtEq => below(a, b, false),
                Operator::Gt => below(b, a, true),
                Operator::GtEq => below(b, a, false),
                _ => {}
            }
        }
    }

    /// Visits `plan`'s inputs and applies its operator's rule
    /// ([the table](self#rules)). A scan also returns its raw scan, before
    /// pushed-down filters.
    pub fn visit_node(&mut self, plan: &LogicalPlan) -> (OpOutput, Option<RawScan>) {
        let out = match plan {
            LogicalPlan::TableScan(scan) => return self.scan(plan, scan),
            LogicalPlan::Projection(p) => self.projection(plan, p),
            LogicalPlan::Subquery(p) => self.pass_through("Subquery", plan, &p.subquery),
            LogicalPlan::SubqueryAlias(p) => self.pass_through("SubqueryAlias", plan, &p.input),
            LogicalPlan::Repartition(p) => self.pass_through("Repartition", plan, &p.input),
            LogicalPlan::Window(p) => self.window(plan, p),
            LogicalPlan::Filter(f) => self.filter(plan, f),
            LogicalPlan::Distinct(Distinct::All(input)) => self.distinct(plan, input),
            LogicalPlan::Distinct(Distinct::On(on)) => self.distinct_on(plan, on),
            LogicalPlan::Sort(s) => self.sort(plan, s),
            LogicalPlan::Limit(lim) => self.limit(plan, lim),
            LogicalPlan::Aggregate(agg) => self.aggregate(plan, agg),
            LogicalPlan::Join(join) => self.join(plan, join),
            LogicalPlan::Union(u) => self.union(plan, u),
            LogicalPlan::Values(v) => self.values(plan, v),
            LogicalPlan::EmptyRelation(e) => self.empty_relation(plan, e),
            other => {
                // Unsupported operator: visit children so their scans still count,
                // but say nothing about this operator's output beyond the basics.
                for input in other.inputs() {
                    self.visit(input);
                }
                self.fresh(&format!("Unknown_{}", variant_name(other)), plan)
            }
        };
        (out, None)
    }

    /// `Projection`: the same rows, each column computed from them.
    ///
    /// - **Claim**: [`same rows`](op_output) as the input, a column or
    ///   an injective cast of one holding its value. Another deterministic
    ///   expression has `ndv ≤ Π ndv` of the columns it reads; a literal `≤
    ///   1` ([`Self::expr_ndv`]).
    pub fn projection(&mut self, plan: &LogicalPlan, p: &Projection) -> OpOutput {
        let l = self.visit(&p.input);
        let mut o = self.fresh("Projection", plan);
        let mut columns = vec![];
        for (j, e) in p.expr.iter().enumerate() {
            match column_index(&p.input, e) {
                Some(i) => columns.push((j, i)),
                None => {
                    self.expr_ndv(&o.ndv[j], e, &p.input, &l);
                    self.computed_degree(&o, j, e, &p.input, &l);
                }
            }
        }
        self.assert_property("same rows", same(&with_card(&o, &l, &columns)));
        o.facts = computed_facts(plan, &p.expr, &p.input, &l.facts);
        o.subset_bounds = l.subset_bounds.rename(&|c| passed_column(plan, &p.expr, c));
        o
    }

    /// `Window`: the input's rows and columns, then one column per window
    /// function.
    ///
    /// - **Claim**: as [`Self::pass_through`] for the input's columns.
    ///   `row_number`, `rank` and `dense_rank` are `≥ 1`, and `row_number`
    ///   with its partition columns is unique ([`Self::window_functions`]).
    ///   Their greatest value is a partition key's degree
    ///   ([`Self::row_number_degree`]).
    pub fn window(&mut self, plan: &LogicalPlan, p: &Window) -> OpOutput {
        let mut o = self.pass_through("Window", plan, &p.input);
        self.window_functions(plan, &p.input, &p.window_expr, &mut o);
        o
    }

    /// `Filter`: some of the input's rows, each satisfying the predicate.
    ///
    /// - **Claim**: a [`subset`](Self::subset) of the input, with no more
    ///   duplicates per column. For `a = b`: `ndv(a) = ndv(b)` ([`Self::filter_ndv`]). `a < b` orders their
    ///   ranges ([`Self::range_pairs`]). The predicate's domains hold above.
    ///   No row passing `c > k` caps `c` ([`Self::empty_filter`]). A
    ///   predicate on one column's values keeps all of a value's rows or
    ///   none ([`Self::value_split`]).
    /// - **When**: `a = b` skips floats, whose SQL equality merges values
    ///   distinct as bits (`-0.0 = 0.0`).
    pub fn filter(&mut self, plan: &LogicalPlan, f: &Filter) -> OpOutput {
        let l = self.visit(&f.input);
        let mut o = self.fresh("Filter", plan);
        self.subset(&o, &l, &aligned(l.ndv.len(), 0));
        self.filter_ndv(&f.predicate, &f.input, &o);
        self.range_pairs(&f.predicate, plan, &o);
        self.empty_filter(&f.predicate, &f.input, &o, &l);
        self.value_split(&f.input, &[&f.predicate], &o, &l);
        o.inherit(&l);
        o.facts.assume(&f.predicate, plan.schema());
        o
    }

    /// `Distinct`: one row per distinct input row.
    ///
    /// - **Claim**: a [`subset`](Self::subset) of the input, with no more
    ///   duplicates per column; `l ≥ 1 ⇒ X ≥ 1`, `X ≤ Π ndv` of the input's columns, or of the columns that
    ///   determine the rest. Columns keep every value ([`Self::kept_values`]).
    ///   A unique input: `X = l`. Its rows are distinct
    ///   ([`Self::key_extension`]).
    pub fn distinct(&mut self, plan: &LogicalPlan, input: &LogicalPlan) -> OpOutput {
        let l = self.visit(input);
        let mut o = self.fresh("Distinct", plan);
        o.inherit(&l);
        self.subset(&o, &l, &aligned(l.ndv.len(), 0));
        self.assert(l.card.ge(int(1)).implies(o.card.ge(int(1))));
        self.kept_values(plan, &o, &l);
        let all: Vec<&Int> = l.ndv.iter().collect();
        if let Some(p) = product(&all, self.max_product) {
            self.assert(o.card.le(p));
        }
        // Columns the others determine add no distinct rows.
        let sizes = sizes(input, &l.facts);
        let determining = self.determining_keys(input, all.len(), &sizes);
        if determining.len() < all.len() {
            let factors: Vec<&Int> = determining.iter().map(|&j| &l.ndv[j]).collect();
            if let Some(p) = product(&factors, self.max_product) {
                self.assert(o.card.le(p));
            }
        }
        let cols: Vec<Column> = (0..input.schema().fields().len())
            .map(|i| Column::from(input.schema().qualified_field(i)))
            .collect();
        if self.covers_key(input, &cols, Nulls::Equal) {
            self.assert(o.card.eq(&l.card));
        }
        // Its rows are distinct.
        let every: Vec<usize> = (0..o.ndv.len()).collect();
        self.key_extension(&o, &every, &sizes);
        o
    }

    /// `DistinctOn`: one row per distinct combination of the `ON`
    /// expressions.
    ///
    /// - **Claim**: `X ≤ l`, `l ≥ 1 ⇒ X ≥ 1`, `X ≤ Π ndv` of the `ON`
    ///   expressions, without those the others determine.
    pub fn distinct_on(&mut self, plan: &LogicalPlan, on: &DistinctOn) -> OpOutput {
        let l = self.visit(&on.input);
        let mut o = self.fresh("DistinctOn", plan);
        o.facts = computed_facts(plan, &on.select_expr, &on.input, &l.facts);
        self.assert(o.card.le(&l.card));
        self.assert(l.card.ge(int(1)).implies(o.card.ge(int(1))));
        // ON expressions the others determine add no rows.
        let mut on_expr: Vec<&Expr> = on.on_expr.iter().collect();
        for e in &on.on_expr {
            let rest: Vec<&Expr> = on_expr.iter().copied().filter(|x| *x != e).collect();
            let cols: Vec<usize> = rest.iter().filter_map(|x| column_index(&on.input, x)).collect();
            if determined(e, &on.input, &self.fd_closure(&on.input, &cols)) {
                on_expr = rest;
            }
        }
        let bounds: Option<Vec<Int>> =
            on_expr.iter().map(|e| expr_bound(e, &on.input, &l, self.max_product)).collect();
        if let Some(bounds) = bounds
            && let Some(p) = product(&bounds.iter().collect::<Vec<_>>(), self.max_product)
        {
            self.assert(o.card.le(p));
        }
        o
    }

    /// `Sort`: the input's rows in order, or its first `n` with `fetch n`.
    ///
    /// - **Claim**: [`same rows`](op_output) as the input; with `fetch
    ///   n`, a [`subset`](Self::subset) of it, with no more duplicates per
    ///   column, and `X = min(n, l)`.
    pub fn sort(&mut self, plan: &LogicalPlan, s: &Sort) -> OpOutput {
        let l = self.visit(&s.input);
        let mut o = self.fresh("Sort", plan);
        let columns = aligned(l.ndv.len(), 0);
        o.inherit(&l);
        match s.fetch {
            None => self.assert_property("same rows", same(&with_card(&o, &l, &columns))),
            // Top-k: exactly the first n rows.
            Some(n) => {
                self.subset(&o, &l, &columns);
                self.assert(o.card.eq(min(&int(n as u64), &l.card)));
            }
        }
        o
    }

    /// `Limit`: the input's rows after skipping `k`, at most `n` of them.
    ///
    /// - **Claim**: a [`subset`](Self::subset) of the input, with no more
    ///   duplicates per column. Literal skip `k`
    ///   and fetch `n`: `X = min(n, max(l − k, 0))`; otherwise `X ≤ n` for a
    ///   literal fetch.
    pub fn limit(&mut self, plan: &LogicalPlan, lim: &Limit) -> OpOutput {
        let l = self.visit(&lim.input);
        let mut o = self.fresh("Limit", plan);
        o.inherit(&l);
        self.subset(&o, &l, &aligned(l.ndv.len(), 0));
        let skip = match lim.get_skip_type() {
            Ok(SkipType::Literal(k)) => Some(k as u64),
            _ => None,
        };
        let fetch = match lim.get_fetch_type() {
            Ok(FetchType::Literal(n)) => Some(n.map(|n| n as u64)),
            _ => None,
        };
        match (skip, fetch) {
            // Exactly min(n, max(l - k, 0)) rows.
            (Some(k), Some(n)) => {
                let after_skip = max(&(&l.card - int(k)), &int(0));
                let rows = match n {
                    Some(n) => min(&int(n), &after_skip),
                    None => after_skip,
                };
                self.assert(o.card.eq(rows));
            }
            (_, Some(Some(n))) => self.assert(o.card.le(int(n))),
            _ => {}
        }
        o
    }

    /// `Union` (`UNION ALL`): every input's rows.
    ///
    /// - **Claim**: each input a [`subset`](Self::subset) of the output,
    ///   with no more duplicates per column; `X
    ///   = Σ` inputs; `ndv ≤ Σ ndv` and `deg ≤ Σ deg` per column; each range
    ///   within the inputs' together.
    pub fn union(&mut self, plan: &LogicalPlan, u: &Union) -> OpOutput {
        let inputs: Vec<OpOutput> = u.inputs.iter().map(|i| self.visit(i)).collect();
        let mut o = self.fresh("Union", plan);
        for j in 0..plan.schema().fields().len() {
            let dom = u.inputs.iter().zip(&inputs).fold(Dom::nothing(), |acc, (input, out)| {
                acc.union(&out.facts.dom(&col(input, j), input.schema()))
            });
            o.facts.add(&col(plan, j), dom, plan.schema());
        }
        let cards: Vec<&Int> = inputs.iter().map(|r| &r.card).collect();
        self.assert(o.card.eq(Int::add(&cards)));
        for input in &inputs {
            self.subset(input, &o, &aligned(o.ndv.len(), 0));
        }
        for (j, v) in o.ndv.iter().enumerate() {
            let parts: Vec<&Int> = inputs.iter().map(|r| &r.ndv[j]).collect();
            self.assert(v.le(Int::add(&parts)));
        }
        // A value's rows are each some input's.
        for (j, d) in o.deg.iter().enumerate() {
            let parts: Option<Vec<&Int>> = inputs.iter().map(|r| r.deg.get(j).and_then(Option::as_ref)).collect();
            if let (Some(d), Some(parts)) = (d, parts) {
                self.assert(d.le(Int::add(&parts)));
            }
        }
        // Each value is one of some input's.
        for j in 0..o.min.len() {
            if inputs.iter().any(|r| r.unit.get(j) != Some(&o.unit[j])) {
                continue;
            }
            let ends = |ends: fn(&OpOutput) -> &Vec<Option<Int>>| -> Option<Vec<Int>> {
                inputs.iter().map(|r| ends(r).get(j).cloned().flatten()).collect()
            };
            if let (Some(lo), Some(los)) = (&o.min[j], ends(|r| &r.min)) {
                self.assert(lo.ge(los.iter().skip(1).fold(los[0].clone(), |a, b| min(&a, b))));
            }
            if let (Some(hi), Some(his)) = (&o.max[j], ends(|r| &r.max)) {
                self.assert(hi.le(his.iter().skip(1).fold(his[0].clone(), |a, b| max(&a, b))));
            }
        }
        o
    }

    /// `Values`: the rows listed.
    ///
    /// - **Claim**: `X =` the rows listed; each column within the values
    ///   listed for it.
    pub fn values(&mut self, plan: &LogicalPlan, v: &Values) -> OpOutput {
        let mut o = self.fresh("Values", plan);
        self.assert(o.card.eq(int(v.values.len() as u64)));
        for j in 0..plan.schema().fields().len() {
            let dom = v
                .values
                .iter()
                .fold(Dom::nothing(), |acc, row| acc.union(&Facts::default().dom(&row[j], plan.schema())));
            o.facts.add(&col(plan, j), dom, plan.schema());
        }
        o
    }

    /// `EmptyRelation`: no rows, or one without columns.
    ///
    /// - **Claim**: `X = 0`, or `1` if it produces a row.
    pub fn empty_relation(&mut self, plan: &LogicalPlan, e: &EmptyRelation) -> OpOutput {
        let o = self.fresh("EmptyRelation", plan);
        self.assert(o.card.eq(int(e.produce_one_row as u64)));
        o
    }

    /// `TableScan`: a stored table's rows, less those its pushed-down filters
    /// drop. Also returns the raw scan, as [`Self::visit_node`] does.
    ///
    /// - **Claim**: `X = |T|`, the table's variable, shared by every scan of
    ///   it, as are its columns' quantities ([`Self::same_table`]). Pushed-down filters add a filter over the scan (`ScanFilter`),
    ///   a [`subset`](Self::subset) of the scan's rows, with no more
    ///   duplicates per column, and the filters' domains, unless the provider applies them inexactly. A pushed-down
    ///   `fetch` bounds nothing.
    /// - **Why**: a provider must return at least `fetch` rows and may return
    ///   more; DataFusion keeps the limit above.
    pub fn scan(&mut self, plan: &LogicalPlan, scan: &TableScan) -> (OpOutput, Option<RawScan>) {
        // The scan before pushed-down filters and fetch: its keys are the
        // table's, with no column pinned.
        let mut raw = scan.clone();
        raw.filters.clear();
        raw.fetch = None;
        let raw = LogicalPlan::TableScan(raw);
        let mut raw_scan = None;
        let mut out = match (self.resolve)(scan) {
            ScanKind::Base { key, display } => {
                let t = self.table(&key, &display);
                let mut s = self.fresh(&format!("Scan_{display}"), plan);
                self.assert(s.card.eq(&t));
                // Stored tables enforce their columns' nullability.
                let schema = plan.schema();
                for (j, field) in schema.fields().iter().enumerate() {
                    if !field.is_nullable() {
                        s.facts.add(&field_col(schema, j), Dom::non_null(), schema);
                    }
                }
                self.same_table(&key, plan, &s);
                self.composite_key(scan, &s);
                if self.referenced_sizes {
                    self.referenced_tables(scan);
                    self.referenced_size(scan, &s);
                }
                let name = self.name_of(&s.card);
                self.scans.push((name.clone(), display, s.card.clone()));
                if !scan.filters.is_empty() {
                    raw_scan = Some(RawScan {
                        var: name,
                        ndv_vars: self.names_of(&s),
                        min_vars: range_names(&s.min),
                        max_vars: range_names(&s.max),
                        deg_vars: range_names(&s.deg),
                        plan: raw.clone(),
                    });
                }
                s
            }
            ScanKind::NonBase => self.fresh(&format!("NonBaseScan_{}", scan.table_name), plan),
        };
        // Pushed-down filters behave like a Filter wrapping the scan: whether the
        // provider applies them exactly or not, it cannot add rows. A pushed-down
        // `fetch` is only a hint: providers must return *at least* that many rows
        // and may return more (DataFusion keeps the Limit above), so it bounds
        // nothing.
        if !scan.filters.is_empty() {
            self.finish(&out, &raw);
            let mut f = self.fresh("ScanFilter", plan);
            self.subset(&f, &out, &aligned(out.ndv.len(), 0));
            f.facts = out.facts.clone();
            // Filters applied inexactly may let through rows that fail them.
            if !inexact_filters(scan) {
                for filter in &scan.filters {
                    f.facts.assume(filter, plan.schema());
                    self.range_pairs(filter, plan, &f);
                }
                if let [filter] = &scan.filters[..] {
                    self.empty_filter(filter, plan, &f, &out);
                }
                let filters: Vec<&Expr> = scan.filters.iter().collect();
                self.value_split(&raw, &filters, &f, &out);
            }
            out = f;
        }
        (out, raw_scan)
    }

    /// Ranking functions number rows from 1, and `row_number()` numbers each
    /// partition's rows 1, 2, 3, ...: with the partition keys, it is unique.
    pub fn window_functions(&self, plan: &LogicalPlan, input: &LogicalPlan, exprs: &[Expr], o: &mut OpOutput) {
        let n = input.schema().fields().len();
        for (i, e) in exprs.iter().enumerate() {
            let Expr::WindowFunction(w) = strip_alias(e) else {
                continue;
            };
            let name = w.fun.name();
            if !matches!(name, "row_number" | "rank" | "dense_rank") || w.params.filter.is_some() {
                continue;
            }
            let c = col(plan, n + i);
            o.facts.add(&c, Dom::at_least(1), plan.schema());
            self.row_number_degree(input, &w.params.partition_by, name == "row_number", n + i, o);
            let Some(partition) = row_number(e) else { continue };
            let key: Option<Vec<Expr>> = partition
                .iter()
                .map(|p| matches!(strip_alias(p), Expr::Column(_)).then(|| strip_alias(p).clone()))
                .collect();
            if let Some(mut key) = key {
                key.push(c);
                o.subset_bounds.keys.push(key);
            }
        }
    }

    /// `row number degree`, part of [`Self::window`]: output column `j` of
    /// `o` numbers or ranks each partition by `partition` (columns of
    /// `input`, whose rows `o` has, its columns first).
    ///
    /// - **Claim**: `row_number()` by a single key `k`: `X ≥ 1 ⇒ max(j) =
    ///   deg(k) ∧ min(j) ≥ 1`. `rank()` or `dense_rank()`, or by each of
    ///   several keys: `X ≥ 1 ⇒ max(j) ≤ deg(k)`.
    /// - **When**: `j` has range variables.
    /// - **Why**: a partition holds the rows of one key value, NULL
    ///   included, which `row_number` numbers `1, 2, …` and a rank at most
    ///   that.
    pub fn row_number_degree(&self, input: &LogicalPlan, partition: &[Expr], numbers: bool, j: usize, o: &OpOutput) {
        let (Some(lo), Some(hi)) = (&o.min[j], &o.max[j]) else { return };
        let keys: Vec<&Int> = partition.iter().filter_map(|p| o.deg[column_index(input, p)?].as_ref()).collect();
        let nonempty = o.card.ge(int(1));
        let claims = keys
            .iter()
            .map(|deg| match numbers && partition.len() == 1 {
                true => nonempty.implies(Bool::and(&[hi.eq(*deg), lo.ge(int(1))])),
                false => nonempty.implies(hi.le(*deg)),
            })
            .collect();
        self.assert_property("row number degree", claims);
    }

    /// `empty filter`: of `o`, the rows of `input` (`l`) that `predicate`
    /// keeps.
    ///
    /// - **Claim**: `X = 0 ∧ l ≥ 1 ⇒ max_l(c) ≤ k` for `c > k`, and the
    ///   like for `≥`, `<`, `≤` (`min_l(c) ≥ k` for `c < k`): the ends that
    ///   the negated comparison's domain gives.
    /// - **When**: `predicate` is a single comparison of a column `c` with
    ///   range variables and never NULL on `input` with a constant `k`. A
    ///   further conjunct voids it.
    /// - **Why**: no row passes, so every row fails it, and a non-NULL `c`
    ///   fails `c > k` only if `c ≤ k`.
    pub fn empty_filter(&self, predicate: &Expr, input: &LogicalPlan, o: &OpOutput, l: &OpOutput) {
        let schema = input.schema();
        let Expr::BinaryExpr(BinaryExpr { left, op, right }) = strip_alias(predicate) else { return };
        if !matches!(op, Operator::Gt | Operator::GtEq | Operator::Lt | Operator::LtEq) {
            return;
        }
        let constant = |e: &Expr| e.column_refs().is_empty() && !opaque(e);
        let c = match (strip_alias(left), strip_alias(right)) {
            (Expr::Column(c), k) | (k, Expr::Column(c)) if constant(k) => c,
            _ => return,
        };
        let Ok(i) = schema.index_of_column(c) else { return };
        let (Some(lo), Some(hi)) = (&l.min[i], &l.max[i]) else { return };
        let column = Expr::Column(c.clone());
        if !l.facts.dom(&column, schema).never_null() {
            return;
        }
        let Some(negated) = op.negate() else { return };
        let mut failing = Facts::default();
        failing.assume(&Expr::BinaryExpr(BinaryExpr::new(left.clone(), negated, right.clone())), schema);
        let (from, to) = failing.dom(&column, schema).int_range();
        let (any_from, any_to) = Facts::default().dom(&column, schema).int_range();
        let empty = Bool::and(&[o.card.eq(int(0)), l.card.ge(int(1))]);
        let mut claims = vec![];
        if let Some(from) = from.filter(|_| from != any_from).and_then(|v| i64::try_from(v).ok()) {
            claims.push(empty.implies(lo.ge(Int::from_i64(from))));
        }
        if let Some(to) = to.filter(|_| to != any_to).and_then(|v| i64::try_from(v).ok()) {
            claims.push(empty.implies(hi.le(Int::from_i64(to))));
        }
        self.assert_property("empty filter", claims);
    }

    /// `same table`: `s`, an unfiltered scan of the stored table `key` by
    /// `plan`, has its rows.
    ///
    /// - **Claim**: each column's `ndv`, `min`, `max` and `deg` equal those
    ///   of the table's first scan with the column ([`same`]). Rows are
    ///   already equal by the table's size.
    /// - **Why**: link relates plan nodes, and the scan before a filter is
    ///   pushed down into it (a raw scan) is none: without this, what rules
    ///   say of a raw scan's columns reaches no other scan.
    pub fn same_table(&mut self, key: &str, plan: &LogicalPlan, s: &OpOutput) {
        let mut claims = vec![];
        for (j, f) in plan.schema().fields().iter().enumerate() {
            let mine = TableColumn { ndv: s.ndv[j].clone(), min: s.min[j].clone(), max: s.max[j].clone(), deg: s.deg[j].clone() };
            let k = (key.to_string(), f.name().clone());
            let Some(entry) = self.table_columns.get_mut(&k) else {
                self.table_columns.insert(k, mine);
                continue;
            };
            let mut pairs = vec![Pair::Ndv(&mine.ndv, &entry.ndv)];
            for (a, b, pair) in [
                (&mine.min, &entry.min, Pair::Min as fn(_, _) -> _),
                (&mine.max, &entry.max, Pair::Max),
                (&mine.deg, &entry.deg, Pair::Deg),
            ] {
                if let (Some(a), Some(b)) = (a, b) {
                    pairs.push(pair(a, b));
                }
            }
            claims.extend(same(&pairs));
            // A later scan may have what the first lacked.
            for (theirs, ours) in [(&mut entry.min, &mine.min), (&mut entry.max, &mine.max), (&mut entry.deg, &mine.deg)] {
                if theirs.is_none() {
                    *theirs = ours.clone();
                }
            }
        }
        self.assert_property("same table", claims);
    }

    /// `value split`: `o` keeps the rows of `input` (`l`) by what `reads`
    /// says of each, its columns `input`'s.
    ///
    /// - **Claim**: [`value_split`](crate::properties::value_split) of each
    ///   column `c` with a degree that determines every column `reads`
    ///   reads: the heaviest value of `c` is all kept or all left out.
    /// - **When**: `reads` are deterministic, and read only `c` or columns
    ///   `c` determines (`fd_closure`).
    /// - **Why**: rows agreeing on `c` agree on what `reads` reads, so all
    ///   are kept or none.
    pub fn value_split(&self, input: &LogicalPlan, reads: &[&Expr], o: &OpOutput, l: &OpOutput) {
        let mut claims = vec![];
        for (i, deg_l) in l.deg.iter().enumerate() {
            let (Some(deg_l), Some(Some(deg_o))) = (deg_l, o.deg.get(i)) else { continue };
            let closure = self.fd_closure(input, &[i]);
            if reads.iter().all(|e| determined(e, input, &closure)) {
                claims.extend(crate::properties::value_split(&o.card, &l.card, &o.ndv[i], &l.ndv[i], deg_o, deg_l));
            }
        }
        self.assert_property("value split", claims);
    }

    /// `Subquery`, `SubqueryAlias` and `Repartition`: the input's rows, whose
    /// columns come first and unchanged. `kind` names the operator.
    ///
    /// - **Claim**: [`same rows`](op_output) as the input, column for
    ///   column.
    pub fn pass_through(&mut self, kind: &str, plan: &LogicalPlan, input: &LogicalPlan) -> OpOutput {
        let l = self.visit(input);
        let mut o = self.fresh(kind, plan);
        self.assert_property("same rows", same(&with_card(&o, &l, &aligned(l.ndv.len(), 0))));
        o.facts = l.facts.by_position(input.schema(), plan.schema());
        let by_position = |c: &Column| {
            let i = input.schema().index_of_column(c).ok()?;
            child_column(plan, i)
        };
        o.subset_bounds = l.subset_bounds.rename(&by_position);
        o
    }

    /// `computed degree`: output column `j` of `o` computes `e` over the
    /// rows of `input` (`l`), the same rows.
    ///
    /// - **Claim**: `deg(j) ≥ deg_l(c)`, for `e` deterministic and reading
    ///   one column `c`.
    /// - **Why**: rows sharing `c`'s value share `e`'s.
    pub fn computed_degree(&self, o: &OpOutput, j: usize, e: &Expr, input: &LogicalPlan, l: &OpOutput) {
        let Some(d) = &o.deg[j] else { return };
        let refs = e.column_refs();
        if opaque(e) || refs.len() != 1 {
            return;
        }
        let Some(i) = refs.iter().next().and_then(|c| input.schema().index_of_column(c).ok()) else { return };
        if let Some(di) = &l.deg[i] {
            self.assert_property("computed degree", vec![d.ge(di)]);
        }
    }

    /// `o` keeps every value of `l`'s columns: `ndv ≥` its input's. Not for
    /// floats: deduplicating by SQL equality can merge values that are
    /// distinct as bits (`-0.0` and `0.0`).
    pub fn kept_values(&self, plan: &LogicalPlan, o: &OpOutput, l: &OpOutput) {
        for (j, (a, b)) in o.ndv.iter().zip(&l.ndv).enumerate() {
            if !plan.schema().field(j).data_type().is_floating() {
                self.assert(a.ge(b));
            }
        }
    }

    /// Bounds output column `v`, computed by `e` over the rows of `input`, if
    /// `e` is not a column: a column's are related as the same rows'
    /// ([`op_output`]).
    pub fn expr_ndv(&self, v: &Int, e: &Expr, input: &LogicalPlan, l: &OpOutput) {
        if let Some(bound) = expr_bound(e, input, l, self.max_product) {
            self.assert(v.le(bound));
        }
    }

    /// `ndv(a) = ndv(b)` and `deg(a) = deg(b)` (`equal columns`) on `o`,
    /// the output of filtering `input` by `predicate`, for each `a = b` it
    /// holds.
    pub fn filter_ndv(&self, predicate: &Expr, input: &LogicalPlan, o: &OpOutput) {
        // Every surviving row has a = b (neither NULL).
        for (a, b) in equalities(predicate, input) {
            self.assert(o.ndv[a].eq(&o.ndv[b]));
            // Rows sharing a's value share b's.
            if let (Some(x), Some(y)) = (&o.deg[a], &o.deg[b]) {
                self.assert_property("equal columns", vec![x.eq(y)]);
            }
        }
    }
}

/// `n` columns paired with the same positions of another op output's, from
/// position `at` on: `(at + i, i)`.
pub(crate) fn aligned(n: usize, at: usize) -> Vec<(usize, usize)> {
    (0..n).map(|i| (at + i, i)).collect()
}

/// The size of each output column's domain in `facts`, if finite.
pub(crate) fn sizes(plan: &LogicalPlan, facts: &Facts) -> Vec<Option<u128>> {
    (0..plan.schema().fields().len()).map(|j| facts.dom(&col(plan, j), plan.schema()).size()).collect()
}

/// `e`, over the output of projection `plan` computing `exprs`, as an
/// expression over its input. `None` if it reads what it can't rewrite.
pub(crate) fn unproject(e: &Expr, plan: &LogicalPlan, exprs: &[Expr]) -> Option<Expr> {
    let mut ok = true;
    let out = e
        .clone()
        .transform_up(|x| match &x {
            Expr::Column(c) => match plan.schema().index_of_column(c) {
                Ok(j) => Ok(Transformed::yes(strip_alias(&exprs[j]).clone())),
                Err(_) => {
                    ok = false;
                    Ok(Transformed::no(x))
                }
            },
            _ => Ok(Transformed::no(x)),
        })
        .ok()?
        .data;
    ok.then_some(out)
}

/// Output column `j` of `plan`, as an expression.
pub(crate) fn col(plan: &LogicalPlan, j: usize) -> Expr {
    field_col(plan.schema(), j)
}

/// Column `j` of `schema`, as an expression.
pub(crate) fn field_col(schema: &DFSchema, j: usize) -> Expr {
    Expr::Column(Column::from(schema.qualified_field(j)))
}

/// Facts on the output of an operator computing `exprs` over the rows of
/// `input`: each output column takes its expression's values, and facts on
/// input columns passed through unchanged still hold.
pub(crate) fn computed_facts(plan: &LogicalPlan, exprs: &[Expr], input: &LogicalPlan, facts: &Facts) -> Facts {
    let passed = |c: &Column| passed_column(plan, exprs, c);
    let mut out = facts.rename(&passed);
    for (j, e) in exprs.iter().enumerate() {
        if let Some(e) = domain::rename(e, &passed) {
            out.define(&col(plan, j), &e, plan.schema());
        }
        out.add(&col(plan, j), facts.dom(e, input.schema()), plan.schema());
    }
    out
}

/// The output column of `plan`, computing `exprs`, that passes input column
/// `c` through unchanged.
pub(crate) fn passed_column(plan: &LogicalPlan, exprs: &[Expr], c: &Column) -> Option<Column> {
    let j = exprs
        .iter()
        .position(|e| matches!(strip_alias(e), Expr::Column(x) if x == c))?;
    Some(Column::from(plan.schema().qualified_field(j)))
}

pub(crate) fn strip_alias(e: &Expr) -> &Expr {
    match e {
        Expr::Alias(a) => strip_alias(&a.expr),
        e => e,
    }
}

/// The partition of `e`, if it is an unfiltered `row_number()`: it numbers
/// each partition's rows 1, 2, 3, ..., so it is unique with them.
pub(crate) fn row_number(e: &Expr) -> Option<&[Expr]> {
    match strip_alias(e) {
        Expr::WindowFunction(f) if f.fun.name() == "row_number" && f.params.filter.is_none() => Some(&f.params.partition_by),
        _ => None,
    }
}

/// True if `agg` groups by ROLLUP, CUBE or GROUPING SETS, which may emit
/// more rows than they read and repeat keys across grouping levels.
pub(crate) fn grouping_sets(agg: &Aggregate) -> bool {
    agg.group_expr.iter().any(|e| matches!(e, Expr::GroupingSet(_)))
}

/// True unless `e` is a deterministic function of the columns it reads: it
/// is volatile, or reads a subquery, an outer query or a parameter.
pub(crate) fn opaque(e: &Expr) -> bool {
    e.is_volatile()
        || e.exists(|x| {
            Ok(matches!(
                x,
                Expr::ScalarSubquery(_)
                    | Expr::Exists(_)
                    | Expr::InSubquery(_)
                    | Expr::SetComparison(_)
                    | Expr::OuterReferenceColumn(..)
                    | Expr::Placeholder(_)
            ))
        })
        .unwrap_or(true)
}

/// True if `e`, over the rows of `input`, takes one value on rows that agree
/// on the columns `determined` (positions in `input`'s output).
pub(crate) fn determined(e: &Expr, input: &LogicalPlan, determined: &BTreeSet<usize>) -> bool {
    !opaque(e)
        && e.column_refs()
            .into_iter()
            .all(|c| input.schema().index_of_column(c).is_ok_and(|i| determined.contains(&i)))
}

/// Pairs of `input`'s output positions that `predicate` holds equal on every
/// row it keeps. Floats are left out: SQL equality identifies values that
/// are distinct as bits (`-0.0 = 0.0`).
pub(crate) fn equalities(predicate: &Expr, input: &LogicalPlan) -> Vec<(usize, usize)> {
    split_conjunction(predicate)
        .into_iter()
        .filter_map(|conj| match conj {
            Expr::BinaryExpr(BinaryExpr { left, op: Operator::Eq, right }) => {
                Some((exact_index(input, left)?, exact_index(input, right)?))
            }
            _ => None,
        })
        .collect()
}

/// [`column_index`], of a column whose type is not a float.
pub(crate) fn exact_index(input: &LogicalPlan, e: &Expr) -> Option<usize> {
    let i = column_index(input, e)?;
    (!input.schema().field(i).data_type().is_floating()).then_some(i)
}

/// The closure `close` gives of `keys`, where each of `pairs` holds two
/// columns equal on every row: a column equal to a determined one is
/// determined too.
pub(crate) fn with_equalities(
    mut keys: Vec<usize>,
    pairs: &[(usize, usize)],
    close: impl Fn(&[usize]) -> BTreeSet<usize>,
) -> BTreeSet<usize> {
    loop {
        let closed = close(&keys);
        let before = keys.len();
        for &(a, b) in pairs {
            for (x, y) in [(a, b), (b, a)] {
                if closed.contains(&x) && !closed.contains(&y) && !keys.contains(&y) {
                    keys.push(y);
                }
            }
        }
        if keys.len() == before {
            return closed;
        }
    }
}

/// An upper bound on the number of distinct values `e` takes over the rows of
/// `input`, or `None` if nothing better than the row count is known. A
/// deterministic function of some columns takes at most as many values as
/// there are combinations of theirs.
pub(crate) fn expr_bound(e: &Expr, input: &LogicalPlan, l: &OpOutput, cap: usize) -> Option<Int> {
    if let Some(c) = key_column(input, e) {
        let i = input.schema().index_of_column(&c).ok()?;
        return Some(l.ndv[i].clone());
    }
    if opaque(e) {
        return None;
    }
    // By position: `column_refs` is a set, in no fixed order.
    let positions: Option<BTreeSet<usize>> =
        e.column_refs().into_iter().map(|c| input.schema().index_of_column(c).ok()).collect();
    let factors: Vec<&Int> = positions?.iter().map(|&i| &l.ndv[i]).collect();
    product(&factors, cap)
}

/// The column `e` reads from `input`, if `e` is that column possibly wrapped in
/// casts that cannot make two distinct values equal.
pub(crate) fn key_column(input: &LogicalPlan, e: &Expr) -> Option<Column> {
    match e {
        Expr::Column(c) => Some(c.clone()),
        Expr::Alias(a) => key_column(input, &a.expr),
        Expr::Cast(Cast { expr, field }) | Expr::TryCast(TryCast { expr, field }) => {
            let from = expr.get_type(input.schema()).ok()?;
            injective_cast(&from, field.data_type()).then(|| key_column(input, expr))?
        }
        _ => None,
    }
}

/// The position in `input`'s output of the column `e` reads (see
/// [`key_column`]).
pub(crate) fn column_index(input: &LogicalPlan, e: &Expr) -> Option<usize> {
    input.schema().index_of_column(&key_column(input, e)?).ok()
}

/// True if casting `from` to `to` maps distinct values to distinct values.
pub(crate) fn injective_cast(from: &DataType, to: &DataType) -> bool {
    use DataType::*;
    // Decimal digits an integer type's values need.
    let digits = match from {
        Int8 | UInt8 => Some(3),
        Int16 | UInt16 => Some(5),
        Int32 | UInt32 => Some(10),
        Int64 => Some(19),
        UInt64 => Some(20),
        _ => None,
    };
    from == to
        || domain::wider_type(from, to)
        || matches!(
            (from, to),
            // Floats hold integers exactly up to 2^24 and 2^53.
            (Int8 | Int16 | UInt8 | UInt16, Float32) | (Int8 | Int16 | Int32 | UInt8 | UInt16 | UInt32, Float64)
        )
        || match (digits, to) {
            (Some(d), Decimal128(p, s) | Decimal256(p, s)) => i16::from(*p) - i16::from(*s) >= d,
            _ => false,
        }
}

/// The column of `child` feeding output position `i`, for operators whose
/// output columns start with their child's columns unchanged.
pub(crate) fn child_column(child: &LogicalPlan, i: usize) -> Option<Column> {
    let schema = child.schema();
    (i < schema.fields().len()).then(|| Column::from(schema.qualified_field(i)))
}

/// Maps `cols` of `plan`'s output to the child columns at the same positions.
pub(crate) fn same_positions(plan: &LogicalPlan, child: &LogicalPlan, cols: &[Column]) -> Option<Vec<Column>> {
    cols.iter()
        .map(|c| {
            let i = plan.schema().index_of_column(c).ok()?;
            child_column(child, i)
        })
        .collect()
}

/// Columns of `schema` that take one non-NULL value on every row
/// `predicate` keeps: equal to a non-NULL constant, or with a domain of at
/// most one value (`= $1`, `IN (7)`, `BETWEEN 5 AND 5`). Not `IS NULL`: a
/// UNIQUE constraint on a NULL column does not make the rest unique.
pub(crate) fn pinned(predicate: &Expr, schema: &DFSchema) -> Vec<Column> {
    let mut out: Vec<Column> = split_conjunction(predicate)
        .into_iter()
        .filter_map(|e| match e {
            Expr::BinaryExpr(BinaryExpr { left, op: Operator::Eq, right }) => {
                match (strip_alias(left), strip_alias(right)) {
                    (Expr::Column(c), Expr::Literal(v, _)) | (Expr::Literal(v, _), Expr::Column(c)) if !v.is_null() => {
                        Some(c.clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    let mut facts = Facts::default();
    facts.assume(predicate, schema);
    for j in 0..schema.fields().len() {
        let c = Column::from(schema.qualified_field(j));
        let d = facts.dom(&Expr::Column(c.clone()), schema);
        if !out.contains(&c) && d.never_null() && d.size().is_some_and(|n| n <= 1) {
            out.push(c);
        }
    }
    out
}

/// [`pinned`], by every filter `scan` applies exactly.
pub(crate) fn scan_pinned(scan: &TableScan, schema: &DFSchema) -> Vec<Column> {
    if inexact_filters(scan) {
        return vec![];
    }
    let mut out = vec![];
    for c in scan.filters.iter().flat_map(|f| pinned(f, schema)) {
        if !out.contains(&c) {
            out.push(c);
        }
    }
    out
}

/// For an operator whose rows are some of its one input's, none repeated,
/// with the input's columns first and unchanged: the input, and whether it
/// keeps every row, in order. The walks that follow columns down a plan
/// ([`Analyzer::covers_key`], [`Analyzer::fd_closure`],
/// [`Analyzer::stored_column`], ...) pass through these alike; a
/// projection, which computes its columns, each handles itself.
///
/// | Operator | Keeps every row |
/// |---|---|
/// | `Sort` without fetch, `Repartition`, `Subquery`, `SubqueryAlias`, `Window` | yes |
/// | `Filter`, `Sort` with fetch, `Limit`, `Distinct` | no |
pub(crate) fn passed_rows(plan: &LogicalPlan) -> Option<(&LogicalPlan, bool)> {
    Some(match plan {
        LogicalPlan::Sort(s) => (&s.input, s.fetch.is_none()),
        LogicalPlan::Repartition(r) => (&r.input, true),
        LogicalPlan::Subquery(s) => (&s.subquery, true),
        LogicalPlan::SubqueryAlias(a) => (&a.input, true),
        LogicalPlan::Window(w) => (&w.input, true),
        LogicalPlan::Filter(f) => (&f.input, false),
        LogicalPlan::Limit(l) => (&l.input, false),
        LogicalPlan::Distinct(Distinct::All(input)) => (input, false),
        _ => return None,
    })
}

/// Positions of `cols` in `plan`'s output.
pub(crate) fn output_indices(plan: &LogicalPlan, cols: &[Column]) -> Option<Vec<usize>> {
    cols.iter()
        .map(|c| plan.schema().index_of_column(c).ok())
        .collect()
}

pub(crate) fn variant_name(plan: &LogicalPlan) -> &'static str {
    match plan {
        LogicalPlan::Unnest(_) => "Unnest",
        LogicalPlan::RecursiveQuery(_) => "RecursiveQuery",
        LogicalPlan::Extension(_) => "Extension",
        LogicalPlan::Explain(_) => "Explain",
        LogicalPlan::Analyze(_) => "Analyze",
        LogicalPlan::Statement(_) => "Statement",
        LogicalPlan::Dml(_) => "Dml",
        LogicalPlan::Ddl(_) => "Ddl",
        LogicalPlan::Copy(_) => "Copy",
        LogicalPlan::DescribeTable(_) => "DescribeTable",
        _ => "Other",
    }
}
