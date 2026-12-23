//! A separately linked search strategy and valuation analysis. Neither the
//! planner nor the parser knows this package's name, parameters or choices.
use cq_cost::cost::{OrderPolicy, formula::schedule::{Library, Statement}};
use cq_cost_model::{Basis, Model, Optimizer, Proposals, Search, Space, bounds::Dataset,
    enumerate::{Choice, Dynamic, Prefix, Strategy, Traversal, Visitor},
    optimizer::{Adoption, Offers}, rank::Pricing, record::{ExportError, PlannerInput, Result}};
use std::{fmt::Write, fs};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Start(usize);

impl Visitor for Start {
    fn branches(&mut self, prefix: Prefix<'_>, choices: &[Choice]) -> Result<Vec<usize>> {
        Ok(choices.iter().enumerate().filter_map(|(at, choice)| {
            let read = choice.step.read.as_ref()?;
            (!read.partial && (!prefix.steps.is_empty() || read.source_occurrence == self.0)).then_some(at)
        }).collect())
    }
}
impl Strategy for Start {
    fn search(&self, search: Traversal<'_>) -> Result<()> {
        if search.hole() != 0 { return Err(ExportError("unexpected extra join".into())); }
        let mut visitor = *self;
        search.depth_first(32, true, &mut visitor)
    }
}
impl Adoption for Start {
    fn choose(&self, offers: &mut Offers<'_, '_>) -> Result<String> {
        // A user preference can override a cheaper incumbent, but it cannot
        // nominate an order not returned by the traversal or assign a price.
        offers.accept()?;
        Ok(format!("requested driving input {}", self.0))
    }
}
impl OrderPolicy for Start {
    fn validate(&self, input: &PlannerInput) -> Result<()> {
        if self.0 > 1 { return Err(ExportError("unknown driving input".into())); }
        super::Reuse(self.0).validate(input)
    }
    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>> {
        let prices = Pricing::independent(
            |q| Ok(Some(if q.prefix.steps.len() == 1 { 4.0 } else { 3.0 })),
            |q| {
                let read = if q.prefix.step.read.is_some() { q.frames } else { 0.0 };
                Ok(Some(read + if q.first_use && !q.shared { 4.0 } else { 0.0 }))
            },
        );
        model.optimize(Optimizer::new(prices, *self).with_adoption(*self), |_| Ok(()))
    }
}

pub(super) fn register(package: &mut Library) -> Result<()> {
    package.define("start", |_, args| Ok(Statement::order_policy(Start(
        syn::parse2::<syn::LitInt>(args)?.base10_parse()?))))?;
    Ok(())
}

pub(super) fn guide() -> &'static str {
    include_str!("../doc/pipeline.md").split_once("### Replacing valuation search and prices").unwrap().1
        .split_once("```text\n").unwrap().1.split_once("\n```").unwrap().0
}

fn guided_price<'m>(model: &'m Model<'_>) -> Result<Proposals<'m>> {
    include!(env!("CQ_POLICY_GUIDE"))
}

pub(super) fn check(input: &PlannerInput, facts: &cq_evidence::DatasetEvidence, original: &PlannerInput) -> Result<()> {
    let atoms = Space { phased: 0, ..Space::default() };
    let model = Model::new(Dataset::new(input, facts)?, "cpu", atoms, None)?;
    let guide = guided_price(&model)?.propose()?;
    let hole = &guide.holes[0];
    assert_eq!(hole.candidates[hole.selected].plan.order, [1,0]);
    let delegated = Pricing::default().with_cardinality(|q| q.stock()).with_cost(|q| q.stock());
    let stock = model.listed()?.remove(0);
    let same = model.listed_with(&Optimizer::new(delegated, Dynamic::default()))?.remove(0);
    assert_eq!(stock.searched, same.searched);
    let observations = |list: cq_cost_model::Listing| list.valuations.into_iter()
        .map(|v| (v.plan, v.estimate, v.steps)).collect::<Vec<_>>();
    assert_eq!(observations(stock), observations(same));
    for first in 0..=1 {
        let preferred = move |steps: &[cq_cost_model::CostStep]| {
            if steps[0].read.as_ref().unwrap().source_occurrence == first { 1.0 } else { 1000.0 }
        };
        // Change only cardinality, then only execution cost. Both choices
        // must affect standalone, incremental and execution-only prices.
        for pricing in [Pricing::default().with_cardinality(move |q| Ok(Some(preferred(q.prefix.steps)))),
                        Pricing::default().with_cost(move |q| Ok(Some(preferred(q.prefix.steps))))] {
            let optimizer = Optimizer::new(pricing, Dynamic::default());
            let listing = model.listed_with(&optimizer)?.remove(0);
            let (winner, work) = listing.searched.unwrap();
            assert_eq!(winner.order, [first, 1 - first]);
            let proposals = model.optimize(optimizer, |_| Ok(()))?;
            let report = proposals.propose()?;
            let h = &report.holes[0];
            let candidate = &h.candidates[h.selected];
            assert_eq!(candidate.plan.order, winner.order);
            assert_eq!(h.standalone_estimate, Some(work.ceil() as u64));
            assert_eq!(h.basis, Basis::Predicted);
            // One frame per step, including both normalized head bindings.
            assert_eq!(proposals.evaluation_work(h)?, Some(candidate.plan.steps.len() as f64));
        }
        let mut p = Start(first).proposals(&model)?;
        let report = p.propose()?;
        let h = &report.holes[0];
        assert_eq!(h.candidates[h.selected].plan.order, [first, 1 - first]);
        assert_eq!(p.evaluation_work(h)?, Some(7.0));
        assert_eq!(h.search, Search::Truncated);
        let chosen = &h.candidates[h.selected];
        let stock = super::Reuse(1 - first).proposals(&model)?.propose()?;
        let replayed = &stock.holes[0];
        assert_eq!(replayed.candidates[replayed.selected].cost, chosen.cost);
        p.excluded[0].indexes = chosen.plan.demands.clone();
        assert!(p.propose().is_err(), "a requested but forbidden index was accepted");
    }
    // An analysis with no stock facts for a recursive occurrence can still
    // estimate the trace. That does not create a certificate of actual cost.
    let recursive = Model::new(Dataset::new(original, facts)?, "cpu", atoms, None)?;
    let prices = Pricing::independent(|_| Ok(Some(1.0)), |q| Ok(Some(q.frames)));
    let optimizer = Optimizer::new(prices, Dynamic::default()).with_priority(|a, b| b.hole.id.cmp(&a.hole.id));
    let proposals = recursive.optimize(optimizer, |_| Ok(()))?;
    let report = proposals.propose()?;
    let mut steady = report.holes.iter().filter(|h| matches!(h.origin, cq_cost_model::record::Origin::Rule { seed: false, .. }));
    let (a, b) = (steady.next().unwrap(), steady.next().unwrap());
    assert!(b.planning_rank < a.planning_rank);
    for h in [a, b] {
        let selected = &h.candidates[h.selected];
        assert_eq!(selected.estimate, Some(selected.plan.steps.len() as u64));
        assert!(selected.cost.whole_run.is_none());
        assert_eq!(h.basis, Basis::Predicted);
    }
    for invalid in [-1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        for prices in [Pricing::default().with_cardinality(move |_| Ok(Some(invalid))),
                       Pricing::default().with_cost(move |_| Ok(Some(invalid)))] {
            let optimizer = Optimizer::new(prices, Dynamic::default());
            assert!(model.optimize(optimizer, |_| Ok(()))?.propose().is_err());
        }
    }
    let prices = Pricing::independent(|_| Ok(None), |_| panic!("unknown cardinality was priced"));
    assert!(model.listed_with(&Optimizer::new(prices, Dynamic::default()))?[0].searched.is_none());
    compare(&model)?;
    println!("External prices, cardinalities, omitted branches, adoption, exclusions, priority and certificates passed.");
    Ok(())
}

// ValuationPolicy.fixture uses this exact finite interpreter: a table with
// one quote per reached prefix. Missing key = error, present None = unknown.
fn compare(model: &Model<'_>) -> Result<()> {
    let mut proof = String::from("From Stdlib Require Import List.\nFrom Calculus Require ValuationPolicy.\nImport ListNotations.\n");
    let paths: [&'static [usize]; 4] = [&[0], &[0,1], &[1], &[1,0]];
    for (case, rates) in [
        vec![Some(8), Some(2), Some(2), Some(3)],
        vec![Some(1), Some(3), Some(4), Some(5)],
        vec![None, Some(8), Some(0), Some(2)],
        vec![Some(0), None, None],
        vec![Some(1), Some(2), Some(3)],
    ].into_iter().enumerate() {
        let entries = paths.iter().zip(&rates).map(|(path, quote)| {
            let p = format!("{path:?}").replace(',', ";");
            let q = quote.map_or("None".to_string(), |n| format!("Some {n}"));
            format!("({p}, {q})")
        }).collect::<Vec<_>>().join("; ");
        let prices = Pricing::independent(|_| Ok(Some(1.0)), move |q| {
            // Project onto the two read occurrences. Bindings do not add a
            // charge in this interpretation or change the read history.
            if q.prefix.step.read.is_none() { return Ok(Some(0.0)); }
            let reads = || q.prefix.steps.iter().filter_map(|s| s.read.as_ref().map(|r| r.source_occurrence));
            let i = paths.iter().position(|p| reads().eq(p.iter().copied())).unwrap();
            Ok(rates.get(i).ok_or_else(|| ExportError("missing prefix".into()))?.map(f64::from))
        });
        let optimizer = Optimizer::new(prices, Dynamic::default());
        // The formal minimum describes search, before adoption or pins.
        let answer = match model.listed_with(&optimizer) {
            Err(e) => { assert!(e.to_string().contains("missing prefix"), "{e}"); "None".to_string() }
            Ok(mut listings) => match listings.remove(0).searched {
                Some((plan, n)) => format!("Some (Some ({}, {n}))", format!("{:?}", plan.order).replace(',', ";")),
                None => "Some None".to_string(),
            }
        };
        writeln!(proof, "Example valuation_{case} : ValuationPolicy.fixture [[0;1];[1;0]] [{entries}] = {answer}. Proof. reflexivity. Qed.").unwrap();
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_VALUATION") { fs::write(path, proof).unwrap(); }
    Ok(())
}
