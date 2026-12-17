use super::{Fixture, config, evidence, program};
use cq_cost::{
    cost::formula::{
        self, ExecutionModel, PlanConstraints, PlanningContext, RuleConstraints, SerialPlan,
        native::{Compiler, Plan, Resolved, SerialPlans, SerialProgram, parse_with},
        schedule::{Decisions, Library, TargetContext},
    },
    export,
};
use cq_cost_model::record::{ExportError, Result, Target};
use cq_schedule::contract::Pass;
use std::rc::Rc;

fn manual(env: &PlanningContext<'_, '_>, execution_model: ExecutionModel) -> Result<Resolved> {
    let plan = SerialPlan {
        execution_model,
        pull_cost: None,
        push_cost: None,
        basis: "application policy",
    };
    Resolved::new(env, Plan::Serial(SerialPlans::from([(0, plan)])))
}

#[test]
fn a_custom_graph_must_implement_the_selected_delivery() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    // This backend implements only streaming. Its local contract ensures the
    // route has an owner, but says nothing about the selected delivery.
    let mut lib = Library::default();
    lib.pass("stream", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &TargetContext, _: &mut Decisions| {
            Ok(Pass::<Rc<SerialPlans>, SerialProgram, TargetContext, ExportError>::checked(
                |_, variants| Ok(Rc::clone(variants)),
                |_, _| Ok(SerialProgram { push: vec![0] }),
                |_, variants, program| {
                    if !program.push.iter().all(|v| variants.contains_key(v)) {
                        return Err(ExportError("unknown stream".into()));
                    }
                    Ok(())
                },
            ))
        })
    }).unwrap();
    let (compiler, _) = parse_with(
        Target::Cpu,
        "backend(selected) { let packet = stream(selected); return packet; }",
        &Library::standard().unwrap(),
        &lib,
    ).unwrap();
    let compile = |model| formula::plan_with(&input, &facts, None, Default::default(), |env| {
        env.compose(|env| manual(env, model), |cx, plan| compiler.lower(cx, plan))
    });
    let result = compile(ExecutionModel::Push).unwrap();
    let recipe: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&result.pipeline).unwrap();
    let round = cq_datalog_configuration::compile_round(
        &recipe.resolve_entry(false).unwrap(), input.source.parse().unwrap(),
    ).unwrap();
    assert_eq!(round.holes[0].interface, cq_lang_datalog_round::HoleInterface::Push);
    assert_eq!(result.serial[&0].basis, "application policy");
    let error = compile(ExecutionModel::Pull).err().unwrap();
    assert!(error.0.contains("disagrees with selected delivery"));
}

#[test]
fn resolved_plans_cannot_cross_exports_or_constraint_sets() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let other = export::compile_datalog(&input.source.replace("Seed", "Other"), config()).unwrap();
    let compiler = Compiler::standard(Target::Cpu).unwrap();
    let mut pins = PlanConstraints::default();
    pins.restrict(&input, |_| true, RuleConstraints {
        execution_model: Some(ExecutionModel::Pull), ..Default::default()
    }).unwrap();
    let free = PlanConstraints::default();
    for (target, tuning) in [(&other, &free), (&input, &pins)] {
        let (_, selected) = formula::with_solution(
            &input, &facts, None, Default::default(), &free, |env| manual(env, ExecutionModel::Push),
        ).unwrap();
        let error = formula::plan_constrained(target, &facts, None, Default::default(), tuning, |env| {
            compiler.lower(&env.lowering(), selected)
        }).err().unwrap();
        assert!(error.0.contains("another solved program"));
    }
    let invalid = formula::plan_constrained(&input, &facts, None, Default::default(), &pins, |env| {
        let error = manual(env, ExecutionModel::Push).err().unwrap();
        assert!(error.0.contains("execution_model constraint"));
        let mut assembly = env.standard()?;
        assembly.serial.clear();
        Ok(assembly)
    }).err().unwrap();
    assert!(invalid.0.contains("execution_model constraint"));
}
