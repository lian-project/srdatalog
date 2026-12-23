//! Compiled by the sibling comparison, outside both planner libraries.
//! A two-input analysis: derive connected joins, preferring a probe into
//! a relation whose keyed access is already available to the application.
use cq_cost::cost::{OrderPolicy, formula::{self, schedule::{Library, Statement}}};
use cq_cost_model::{Model, OrderDecision, Proposals, record::{self, ExportError, PlannerInput, Result}};
use cq_schedule::{Derivation, Theory, replay};
use std::fs;

mod valuation_policy;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Reuse(usize);
struct Join<'a>(&'a record::Hole);
enum Rule { Read(usize), Join }
struct Access { order: Vec<usize>, variables: Vec<String> }
impl OrderDecision for Access {
    fn order(&self) -> &[usize] { &self.order }
    fn reason(&self) -> String { format!("reuse keyed access to occurrence {}", self.order[1]) }
}
impl Theory for Join<'_> {
    type Goal = usize;
    type Rule = Rule;
    type Artifact = Access;
    type Error = ExportError;
    fn premises(&self, count: &usize, rule: &Rule) -> Result<Vec<usize>> {
        match (count, rule) {
            (2, Rule::Join) => Ok(vec![1, 1]),
            (1, Rule::Read(_)) => Ok(vec![]),
            _ => Err(ExportError("wrong join arity".into())),
        }
    }
    fn conclude(&self, _: &usize, rule: &Rule, mut children: Vec<Access>) -> Result<Access> {
        match rule {
            Rule::Read(id) => {
                let read = self.0.occurrences.iter().find(|o| o.source_path == [*id])
                    .ok_or_else(|| ExportError("unknown occurrence".into()))?;
                let step = &self.0.candidate_reference.steps[read.normalized_path[0]];
                Ok(Access { order: vec![*id], variables: step.provides.clone() })
            }
            Rule::Join => {
                let probe = children.pop().unwrap();
                let mut scan = children.pop().unwrap();
                if scan.order == probe.order || !probe.variables.iter().any(|v| scan.variables.contains(v)) {
                    return Err(ExportError("no shared lookup key".into()));
                }
                scan.order.extend(probe.order);
                scan.variables.extend(probe.variables);
                Ok(scan)
            }
        }
    }
}
impl OrderPolicy for Reuse {
    fn validate(&self, input: &PlannerInput) -> Result<()> {
        if input.holes.len() != 1 || input.holes[0].occurrences.len() != 2 {
            return Err(ExportError("expected one binary join".into()));
        }
        Ok(())
    }
    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>> {
        model.proposals_with(|orders| {
            let hole = &orders.input().holes[0];
            let scan = hole.occurrences.iter().find(|o| o.source_path != [self.0]).unwrap();
            let proof = Derivation { rule: Rule::Join, children: vec![
                Derivation::leaf(Rule::Read(scan.source_path[0])), Derivation::leaf(Rule::Read(self.0)),
            ] };
            let access = replay(&Join(hole), &2, &proof).map_err(|e| ExportError(e.to_string()))?;
            orders.recommend(hole.id, access)
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Stock;
impl OrderPolicy for Stock {
    fn validate(&self, _: &PlannerInput) -> Result<()> { Ok(()) }
    fn proposals<'m>(&self, model: &'m Model<'_>) -> Result<Proposals<'m>> {
        model.proposals_with(cq_cost_model::variables::measured)
    }
}

fn main() -> Result<()> {
    let original = record::from_stored(&fs::read_to_string("plans.json").unwrap())?;
    let json = fs::read_to_string("facts.json").unwrap();
    let facts = cq_evidence::parse_bytes(json.as_bytes()).unwrap();
    let source = format!(r###"struct Paths;
        relation Edge(x:i32,y:i32) = (edges); relation Path(x:i32,y:i32);
        declared_evidence r##"{json}"## {{ Edge = "Edge" full [x="x",y="y"]; }}
        output Path; Two: Path(*x,*z) :- Edge(x,y), Edge(y,z);"###);
    let input = cq_cost::export::compile_datalog(&source, original.configuration.clone())?;
    valuation_policy::check(&input, &facts, &original)?;
    let mut lib = Library::standard()?;
    let mut package = Library::default();
    package.define("reuse", |_, args| Ok(Statement::order_policy(Reuse(
        syn::parse2::<syn::LitInt>(args)?.base10_parse()?))))?;
    package.define("stock", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(Statement::order_policy(Stock))
    })?;
    package.propose("lookup", |_, _| Ok(["first", "second"].into_iter().enumerate()
        .map(|(i, name)| (name.into(), Derivation::leaf(Statement::order_policy(Reuse(i))))).collect()))?;
    valuation_policy::register(&mut package)?;
    lib.install("lab", package)?;
    let plan = |text: &str| lib.compile(&input, text)?.plan(&input, &facts, None, Default::default());
    // An explicit request binds the tuning to its export. Everything else,
    // including the full report, must match the implicit stock policy.
    let mut expected = plan("")?;
    assert!(expected.tuning.constraints.input_hash.is_none());
    expected.tuning.constraints.input_hash = Some(input.input_hash.clone());
    assert_eq!(serde_json::to_value(expected).unwrap(), serde_json::to_value(plan("lab::stock;")?).unwrap());
    for text in ["lab::reuse(0); lab::reuse(1);", "lab::stock; lab::reuse(0);", "lab::reuse(1); lab::stock;",
                 "rule(Two) { lab::reuse(0); }", "lab::reuse(2);"] { assert!(plan(text).is_err(), "{text}"); }
    let run = |text: &str, expected: [usize;2], present: bool| -> Result<_> {
        lib.compile(&input, text)?.plan_with(&input, &facts, None, Default::default(), |env| {
            let h = &env.report.holes[0];
            assert_eq!(h.candidates[h.selected].plan.order, expected);
            assert_eq!(env.proposals.witness::<Access>(h).is_some(), present);
            assert!(env.proposals.realization(h).is_none());
            env.standard()
        })
    };
    let right = run("lab::reuse(0); lab::reuse(0);", [1,0], true)?;
    let left = run("lab::reuse(1);", [0,1], true)?;
    assert_ne!(left.pipeline, right.pipeline);
    // Run the public guide, not a second copy of the schedule. A different
    // search procedure must erase to the same pipeline for the same order.
    let guided = run(valuation_policy::guide(), [1,0], false)?;
    assert_eq!(guided.pipeline, right.pipeline);
    assert_eq!(run("lab::start(0);", [0,1], false)?.pipeline, left.pipeline);
    assert_eq!(run("lab::start(1); require join_order == [Edge@0,Edge@1];", [0,1], false)?.pipeline, left.pipeline);
    assert!(plan("lab::start(2);").is_err());
    assert!(plan("lab::start(1); lab::reuse(0);").is_err());
    use cq_cost::selection::{Planner, Mode};
    let planner = Planner { input: &input, evidence: &facts, profile: None, space: Default::default() };
    // Prefer probing the index on column 1. The price inspects the checked
    // key, not the proposal label, policy type or requested order.
    let (best, receipt) = planner.select(&lib, lib.strategy("")?, Default::default(),
        Mode::Search { limit: 2 }, |env| env.standard(), |_| Ok(true), |p| {
            let h = &p.report.holes[0];
            Ok(!h.candidates[h.selected].plan.demands.iter().any(|d| d.key == [1]))
        }).unwrap();
    assert_eq!(best.pipeline, right.pipeline);
    let (again, _) = planner.select(&lib, lib.strategy("")?, Default::default(),
        Mode::Replay(receipt), |env| env.standard(), |_| Ok(true),
        |_| -> Result<bool> { panic!("replay repriced") }).unwrap();
    assert_eq!(again.pipeline, best.pipeline);
    let pinned = run("lab::reuse(0); require join_order == [Edge@0,Edge@1];", [0,1], false)?;
    assert_eq!(pinned.pipeline, left.pipeline);
    for (name, production) in [("left", left), ("right", right)] {
        let text = formula::native::schedule(&input, &production)?;
        let manual = plan(&text)?;
        assert_eq!(manual.pipeline, production.pipeline);
        fs::write(format!("{name}.pipeline"), production.pipeline).unwrap();
    }
    println!("External join theory: two orders, manual replay, pin precedence, witness invalidation, conflicts and stock parity passed.");
    Ok(())
}
