//! A serial composition using the public pricing and macro interfaces only.
use super::{Fixture, evidence, program};
use cq_cost::cost::formula::{
    self, CodegenPlan, ExecutionModel, PlanningContext, SerialPlan, emit,
    schedule::{Library, packages::QueryExecution},
    tuning,
};
use cq_cost_model::record::{Origin, Result};
use std::collections::BTreeMap;

fn replacement(env: &PlanningContext<'_, '_>) -> Result<CodegenPlan> {
    env.compose(
        |env| {
            let mut terminals = BTreeMap::new();
            for hole in &env.report.holes {
                let Origin::Rule { variant, .. } = hole.origin else { continue };
                let prices = tuning::serial_prices(env, hole)?;
                let pin = env.constraints().variants.get(&variant)
                    .and_then(|rule| rule.get::<QueryExecution>());
                let execution_model = match (pin, prices.pull, prices.push) {
                    (Some(&model), _, _) => model,
                    (_, Some(a), Some(b)) if a < b => ExecutionModel::Pull,
                    (_, Some(a), Some(b)) if b < a => ExecutionModel::Push,
                    _ => ExecutionModel::recorded(env.recorded, hole.hole)?,
                };
                terminals.insert(variant, SerialPlan {
                    execution_model,
                    pull_cost: prices.pull,
                    push_cost: prices.push,
                    basis: "independent serial selector",
                });
            }
            Ok(terminals)
        },
        |cx, terminals| {
            let mut assembly = emit::serial_base(cx)?;
            for (&variant, terminal) in &terminals {
                if terminal.execution_model == ExecutionModel::Push {
                    let queue = assembly.rule_pipeline(variant);
                    queue.sequence = None;
                    queue.grade = None;
                    queue.print_input = Some(cq_pipeline::PrintInput::Structures);
                    queue.print = Some(syn::parse_quote!(::cq_datalog::passes::print_push));
                }
            }
            emit::bind_serial(assembly, terminals)
        },
    )
}

#[test]
fn only_the_complete_program_price_selects_an_exposed_terminal() {
    use cq_cost::cost::formula::native::{self, PlanSearch, Serial};
    use cq_schedule::{policy, symbolic::Search};
    use cq_schedule_graph::Backend;
    use std::{cell::Cell, rc::Rc};

    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let calls = Rc::new(Cell::new(0));
    let mut rules = Library::standard().unwrap();
    let observed = Rc::clone(&calls);
    rules.offer::<QueryExecution>(move |_, _| {
        observed.set(observed.get() + 1);
        Ok(vec![ExecutionModel::Push, ExecutionModel::Pull])
    });
    let rates = super::advice::example("### Comparing physical plans after one solve");
    let planner = PlanSearch::<Serial>::new(&native::serial_operations().unwrap(), Serial::GRAPH)
        .unwrap().with_plans(|env| tuning::serial_plans(env, |v| Some(format!("delivery_{v}"))));
    let run = |source: &str, mode| {
        let plans = planner.search(Search::pure(input.clone()), &facts, None, Default::default(),
            &rules, rules.strategy(source).unwrap());
        let mut seen = Vec::new();
        let (receipt, (_, code)) = policy::plan(plans.constrain(Default::default()), mode,
            |_| Ok(true), |candidate| {
                let row = &candidate.plan()[&0];
                assert!(row.push_cost.unwrap() < row.pull_cost.unwrap());
                seen.push(row.execution_model);
                Ok(row.execution_model != ExecutionModel::Pull)
            }, native::Candidate::emit)?;
        Ok::<_, policy::PlanError<_>>((receipt, code, seen))
    };
    let (receipt, code, seen) = run(rates, policy::Mode::Search { limit: 2 }).unwrap();
    assert_eq!(calls.get(), 1);
    assert_eq!(seen, [ExecutionModel::Pull, ExecutionModel::Push]);
    assert_eq!(receipt["delivery_0"], "pull");
    assert!(!code.assembly.routes.contains_key(&0));
    let (_, replayed, seen) = run(rates, policy::Mode::Replay(receipt.clone())).unwrap();
    assert!(seen.is_empty());
    assert_eq!(replayed.details().get::<native::StockReport>().unwrap().serial[&0].execution_model, ExecutionModel::Pull);
    let source = format!("{rates} rule(Seed) {{ require execution_model == push; }}");
    let (fixed, code, seen) = run(&source, policy::Mode::Search { limit: 1 }).unwrap();
    assert!(fixed.is_empty());
    assert!(code.assembly.routes.contains_key(&0));
    assert_eq!(seen, [ExecutionModel::Push]);
    assert!(run(&source, policy::Mode::Replay(receipt)).is_err());
}

#[test]
fn replacing_serial_selection_and_lowering_preserves_the_macro_pipeline() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let automatic = formula::plan(&input, &facts, None, Default::default()).unwrap();
    let direct = formula::plan_with(&input, &facts, None, Default::default(), replacement).unwrap();
    assert_eq!(direct.pipeline, automatic.pipeline);

    let library = Library::standard().unwrap();
    let compare = |source: &str, expected| {
        let policy = library.compile(&input, source).unwrap();
        let stock = policy.plan(&input, &facts, None, Default::default()).unwrap();
        let custom = policy.plan_with(&input, &facts, None, Default::default(), replacement).unwrap();
        assert_eq!(custom.stock().unwrap().serial[&0].execution_model, expected);
        assert_eq!(custom.pipeline, stock.pipeline);
        custom.pipeline
    };
    let rates = "execution_costs(push => price(1,1), pull => price(0,3));";
    let priced = compare(rates, ExecutionModel::Push);
    let forced = compare(&format!("{rates} rule(Seed) {{ require execution_model == pull; }}"), ExecutionModel::Pull);
    assert_ne!(priced, forced);
    compare("rule(Seed) { original(valuation); require execution_model == push; }", ExecutionModel::Push);
}
