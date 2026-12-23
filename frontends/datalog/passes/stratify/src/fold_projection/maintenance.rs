//! Decide which positive views suffice for a recursive round, arbitrary
//! insert batches and a final UCQ, or compile the witnesses into a new
//! Source. See FactoredRound.select and RecursiveSelection.feasible.
use super::{Arm, arm, unsupported, visit_maps};
use crate::source::{self, Program, Query};
use cq_datalog_support::ensure;
use std::collections::BTreeSet;
use syn::{
    Ident, LitInt, Result, Token,
    parse::{Parse, ParseStream},
};

mod demand;
mod synthesis;
use synthesis::{Clause, Equations};
pub use synthesis::{Representation, Representations};

#[cfg(test)]
mod tests;

/// Each block lists independent clauses, except `query`, whose arms form
/// one union. Relation names in bodies refer to the original program.
/// Omit `stored` to derive projections. An explicit empty block proposes none.
pub struct Request {
    limit: usize,
    stored: Option<Vec<Query>>,
    incoming: Vec<Query>,
    temporary: Vec<Query>,
    query: Vec<Query>,
}

impl Parse for Request {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        let limit = input.parse::<LitInt>()?.base10_parse()?;
        input.parse::<Token![,]>()?;
        let block = |name: &str| -> Result<Vec<Query>> {
            let id: Ident = input.parse()?;
            ensure(id == name, &id, &format!("expected `{name}`"))?;
            let body;
            syn::braced!(body in input);
            let mut clauses = Vec::new();
            while !body.is_empty() {
                clauses.push(body.parse()?);
            }
            Ok(clauses)
        };
        let stored = if input.fork().parse::<Ident>()? == "incoming" {
            None
        } else {
            Some(block("stored")?)
        };
        let incoming = block("incoming")?;
        let temporary = block("temporary")?;
        let query = block("query")?;
        let Some(first) = query.first() else {
            return Err(input.error("expected at least one query arm"));
        };
        for q in &query[1..] {
            ensure(
                q.head.relation == first.head.relation
                    && q.head.args.len() == first.head.args.len(),
                &q.head,
                "expected one query head and arity",
            )?;
        }
        Ok(Self {
            limit,
            stored,
            incoming,
            temporary,
            query,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Selection {
    /// Zero-based positions in `stored`, in order, including duplicates.
    pub retained: Vec<usize>,
    /// Can the selected views answer the query without consulting base rows?
    pub feasible: bool,
    /// Did a nonempty proposal pass both tests on the final catalogue?
    pub factored: bool,
    pub work: usize,
}

struct Problem {
    rules: Vec<Vec<Arm>>,
    stored: Vec<Arm>,
    incoming: Vec<Arm>,
    temporary: Vec<Arm>,
    query: Vec<Arm>,
}

impl Request {
    pub fn select(&self, source: &Program) -> Result<Selection> {
        self.resolve(source, &[])?.select(self.limit)
    }

    /// Try the private definitions of a checked factor rewrite in addition
    /// to the explicit temporary views. They are not extra recursive rules.
    pub fn select_factored(&self, source: &Program, target: &Program) -> Result<Selection> {
        self.factored(source, target)?.select(self.limit)
    }

    fn factored(&self, source: &Program, target: &Program) -> Result<Problem> {
        crate::factor::check(source, target)?;
        self.resolve(source, &target.rules[source.rules.len()..])
    }

    fn resolve(&self, source: &Program, extra: &[Query]) -> Result<Problem> {
        let graph = source::contract::check(source)?.graph;
        ensure(
            !source.specialized() && source.invariants.is_empty() && source.observer.is_none(),
            &source.name,
            "analyze unobserved source before specialization and hoisting",
        )?;
        let clause = |(i, q): (usize, &Query)| arm(i, q, &graph).ok_or_else(|| unsupported(q));
        let mut rules: Vec<Vec<Arm>> = (0..source.declarations.len()).map(|_| Vec::new()).collect();
        for (i, q) in source.rules.iter().enumerate() {
            let owner = graph.index(&q.head.relation)?;
            rules[owner].push(clause((i, q))?);
        }
        // The Source contract checks rule arities, not request bodies.
        let view = |(i, q): (usize, &Query)| {
            let p = clause((i, q))?;
            for (r, args) in &p.body {
                ensure(
                    args.len() == source.declarations[*r].arity(),
                    q,
                    "view atom arity mismatch",
                )?;
            }
            Ok(p)
        };
        let views = |qs: &[Query]| qs.iter().enumerate().map(view).collect::<Result<Vec<_>>>();
        let query = views(&self.query)?;
        let stored = match &self.stored {
            Some(clauses) => views(clauses)?,
            None => demand::projections(source, &rules, &query),
        };
        Ok(Problem {
            rules,
            stored,
            incoming: views(&self.incoming)?,
            temporary: extra
                .iter()
                .chain(&self.temporary)
                .enumerate()
                .map(view)
                .collect::<Result<_>>()?,
            query,
        })
    }
}

// One shared budget includes failed probes. Exhaustion is not a proof
// that a view is unusable: never return an incompletely pruned catalogue.
struct Budget(usize);
impl Budget {
    fn spend(&mut self, n: usize) -> Result<()> {
        self.0 = self.0.checked_sub(n).ok_or_else(|| {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "recursive view selection work limit exceeded",
            )
        })?;
        Ok(())
    }
}

type Tuple = (usize, Vec<usize>);

// CanonicalViews.calls_spec: walk homomorphisms, not the power of the
// active domain. Multiple witnesses for one projected tuple give one call.
fn tuples(view: &Arm, database: &Arm, budget: &mut Budget) -> Result<BTreeSet<Vec<usize>>> {
    budget.spend(1)?;
    let mut rows = BTreeSet::new();
    visit_maps(
        view,
        database,
        std::iter::empty(),
        || budget.spend(1),
        |map| {
            rows.insert(view.output.iter().map(|&x| map[x]).collect());
            // A nullary projection has at most one tuple.
            view.output.is_empty()
        },
    )?;
    Ok(rows)
}

// RelationalRewriting.expand_exact. Each call gets fresh existential
// names even if the view, a projected column or a base atom is repeated.
fn expand(
    views: &[&Arm],
    p: &Arm,
    budget: &mut Budget,
    emit: Option<&mut Vec<Clause>>,
) -> Result<Arm> {
    let mut body = Vec::new();
    let mut calls = Vec::new();
    let mut variables = p.variables;
    for (slot, &v) in views.iter().enumerate() {
        let mut names = Vec::new();
        for row in tuples(v, p, budget)? {
            budget.spend(v.body.len() + v.variables)?;
            names.clear();
            names.extend(variables..variables + v.variables);
            variables += v.variables;
            for (&x, &y) in v.output.iter().zip(&row) {
                names[x] = y;
            }
            // CanonicalViews.candidate: retain exactly the calls whose
            // expansion is tested below, using the current dense numbering.
            if emit.is_some() {
                calls.push((slot, row));
            }
            body.extend(
                v.body
                    .iter()
                    .map(|(i, args)| (*i, args.iter().map(|&x| names[x]).collect())),
            );
        }
    }
    if let Some(arms) = emit {
        arms.push(Clause {
            calls,
            head: p.output.clone(),
        });
    }
    Ok(Arm {
        rule: p.rule,
        body,
        output: p.output.clone(),
        variables,
    })
}

fn contains(p: &Arm, database: &Arm, budget: &mut Budget) -> Result<bool> {
    budget.spend(1)?;
    visit_maps(
        p,
        database,
        p.output
            .iter()
            .copied()
            .zip(database.output.iter().copied()),
        || budget.spend(1),
        |_| true,
    )
}

// RelationalRewriting.check is UNION containment: a different arm can
// justify the expanded candidate. Checking only its own arm is incomplete.
fn readable(
    views: &[&Arm],
    query: &[Arm],
    budget: &mut Budget,
    mut emit: Option<&mut Vec<Clause>>,
) -> Result<bool> {
    for p in query {
        let database = expand(views, p, budget, emit.as_deref_mut())?;
        let mut found = false;
        for q in query {
            if contains(q, &database, budget)? {
                found = true;
                break;
            }
        }
        if !found {
            return Ok(false);
        }
    }
    Ok(true)
}

// BatchRewriting.pack: disjoint old/incoming namespaces, NOT disjoint facts.
fn tagged(p: &Arm, tag: usize) -> Arm {
    Arm {
        rule: p.rule,
        body: p
            .body
            .iter()
            .map(|(i, xs)| (2 * i + tag, xs.clone()))
            .collect(),
        output: p.output.clone(),
        variables: p.variables,
    }
}

// Enumerate a product in place, with no product-sized count or table.
fn advance(digits: &mut [usize], radix: impl Fn(usize) -> usize) -> bool {
    for (i, d) in digits.iter_mut().enumerate().rev() {
        *d += 1;
        if *d < radix(i) {
            return true;
        }
        *d = 0;
    }
    false
}

fn possible(
    inputs: &[&Arm],
    v: &Arm,
    budget: &mut Budget,
    mut emit: Option<&mut Vec<Clause>>,
) -> Result<bool> {
    let mut branch = tagged(v, 0);
    let mut tags = vec![0; v.body.len()];
    loop {
        budget.spend(1 + v.body.len())?;
        for ((r, _), tag) in branch.body.iter_mut().zip(&tags) {
            *r = (*r & !1) | tag;
        }
        let mut database = expand(inputs, &branch, budget, emit.as_deref_mut())?;
        // target_exact: evaluate on the union instead of constructing
        // the same exponential product a second time for containment.
        for (r, _) in &mut database.body {
            *r /= 2;
        }
        if !contains(v, &database, budget)? {
            return Ok(false);
        }
        if !advance(&mut tags, |_| 2) {
            return Ok(true);
        }
    }
}

fn root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

impl Problem {
    // ConjunctiveRound.flat: variable identification applies to the
    // entire branch, including old reads and the projected tuple.
    fn branch(&self, v: &Arm, choices: &[usize], budget: &mut Budget) -> Result<Arm> {
        budget.spend(1 + v.body.len() + v.variables)?;
        let mut parent: Vec<_> = (0..v.variables).collect();
        let mut body: Vec<Tuple> = Vec::new();
        for ((i, args), &choice) in v.body.iter().zip(choices) {
            if choice == 0 {
                body.push((*i, args.clone()));
                continue;
            }
            let rule = &self.rules[*i][choice - 1];
            budget.spend(rule.body.len() + rule.variables)?;
            let base = parent.len();
            parent.extend(base..base + rule.variables);
            for (&x, &y) in args.iter().zip(&rule.output) {
                let a = root(&mut parent, x);
                let b = root(&mut parent, base + y);
                parent[b] = a;
            }
            body.extend(
                rule.body
                    .iter()
                    .map(|(r, xs)| (*r, xs.iter().map(|x| base + x).collect())),
            );
        }
        for (_, xs) in &mut body {
            for x in xs {
                *x = root(&mut parent, *x);
            }
        }
        let output = v.output.iter().map(|&x| root(&mut parent, x)).collect();
        Ok(Arm {
            rule: v.rule,
            body,
            output,
            variables: parent.len(),
        })
    }

    fn round(
        &self,
        views: &[&Arm],
        v: &Arm,
        budget: &mut Budget,
        mut emit: Option<&mut Vec<Clause>>,
        include_old: bool,
    ) -> Result<bool> {
        // Only owners read by the view can contribute. Compute this once,
        // not once per branch. Do not feed new rows to another producer.
        let mut owners: Vec<_> = v
            .body
            .iter()
            .map(|a| a.0)
            .filter(|&i| !self.rules[i].is_empty())
            .collect();
        owners.sort_unstable();
        owners.dedup();
        let mut choices = vec![0; v.body.len()];
        let mut new = Vec::new();
        // The all-old arm is tested in either case. Direct recursive
        // insertion already retains it; a fresh temporary table does not.
        let mut record = include_old;
        loop {
            let branch = self.branch(v, &choices, budget)?;
            let mut database = expand(
                views,
                &branch,
                budget,
                if record { emit.as_deref_mut() } else { None },
            )?;
            record = true;
            // next_exact: evaluate v on ONE inflationary step of the
            // canonical expansion. All producers read the same snapshot.
            if !contains(v, &database, budget)? {
                if owners.is_empty() {
                    return Ok(false);
                }
                for &i in &owners {
                    for rule in &self.rules[i] {
                        new.extend(
                            tuples(rule, &database, budget)?
                                .into_iter()
                                .map(|xs| (i, xs)),
                        );
                    }
                }
                database.body.append(&mut new);
                if !contains(v, &database, budget)? {
                    return Ok(false);
                }
            }
            if !advance(&mut choices, |k| self.rules[v.body[k].0].len() + 1) {
                return Ok(true);
            }
        }
    }

    fn accepts(
        &self,
        views: &[&Arm],
        cut: &[&Arm],
        budget: &mut Budget,
        mut code: Option<&mut Equations>,
    ) -> Result<bool> {
        for v in cut {
            let arms = code.as_deref_mut().map(|c| c.temporary.relation());
            if !self.round(views, v, budget, arms, true)? {
                return Ok(false);
            }
        }
        for v in views {
            let arms = code.as_deref_mut().map(|c| c.recursive.relation());
            if !readable(cut, std::slice::from_ref(*v), budget, arms)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn select(&self, limit: usize) -> Result<Selection> {
        self.solve(limit, None)
    }

    fn solve(&self, limit: usize, code: Option<&mut Equations>) -> Result<Selection> {
        self.solve_subset(
            self.stored.iter().collect(),
            &self.tagged_inputs(),
            &mut Budget(limit),
            code,
        )
    }

    fn tagged_inputs(&self) -> Vec<Arm> {
        self.stored
            .iter()
            .map(|p| tagged(p, 0))
            .chain(self.incoming.iter().map(|p| tagged(p, 1)))
            .collect()
    }

    fn solve_subset(
        &self,
        mut views: Vec<&Arm>,
        tagged: &[Arm],
        budget: &mut Budget,
        mut code: Option<&mut Equations>,
    ) -> Result<Selection> {
        let limit = budget.0;
        let (old, new) = tagged.split_at(self.stored.len());
        let cut: Vec<_> = self.temporary.iter().collect();
        let mut inputs = Vec::with_capacity(views.len() + new.len());
        let mut kept = Vec::new();
        // Catalogue.greatest: simultaneous removal. A failed cut never
        // justifies removal; FactoredRound.sufficient is one-way only.
        loop {
            let factored =
                !cut.is_empty() && self.accepts(&views, &cut, budget, code.as_deref_mut())?;
            if !factored {
                if let Some(c) = code.as_deref_mut() {
                    *c = Equations::default();
                }
            }
            inputs.clear();
            inputs.extend(views.iter().map(|v| &old[v.rule]));
            inputs.extend(new);
            kept.clear();
            for &v in &views {
                if !factored {
                    let arms = code.as_deref_mut().map(|c| c.recursive.relation());
                    if !self.round(&views, v, budget, arms, false)? {
                        continue;
                    }
                }
                let arms = code.as_deref_mut().map(|c| c.updates.relation());
                if possible(&inputs, v, budget, arms)? {
                    kept.push(v);
                }
            }
            if views.len() == kept.len() {
                return Ok(Selection {
                    feasible: readable(&views, &self.query, budget, code.map(|c| &mut c.reader))?,
                    retained: views.iter().map(|v| v.rule).collect(),
                    factored,
                    work: limit - budget.0,
                });
            }
            // A deletion changes input positions, even for surviving
            // outputs. Never reuse witnesses across catalogue iterations.
            if let Some(c) = code.as_deref_mut() {
                *c = Equations::default();
            }
            std::mem::swap(&mut views, &mut kept);
        }
    }
}
