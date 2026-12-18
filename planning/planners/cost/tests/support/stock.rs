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
            assembly.serial = terminals;
            Ok(assembly)
        },
    )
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
        assert_eq!(custom.serial[&0].execution_model, expected);
        assert_eq!(custom.pipeline, stock.pipeline);
        custom.pipeline
    };
    let rates = "execution_costs(push => price(1,1), pull => price(0,3));";
    let priced = compare(rates, ExecutionModel::Push);
    let forced = compare(&format!("{rates} rule(Seed) {{ execution_model(pull); }}"), ExecutionModel::Pull);
    assert_ne!(priced, forced);
    compare("rule(Seed) { original(valuation); execution_model(push); }", ExecutionModel::Push);
}
