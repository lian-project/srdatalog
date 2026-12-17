use super::{Fixture, config, evidence, program};
use cq_cost::{
    cost::formula::{
        self, CodegenPlan, ExecutionModel, LoweringContext, PlanConstraints, PlanningContext,
        RuleConstraints, SerialPlan,
        native::{
            Compiler, Provider, Resolved, Serial, SerialPlans, SerialProgram, parse_with, register,
        },
        schedule::{self, Decisions, Library, Statement, TargetContext, packages::QueryExecution},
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
    Resolved::new::<Serial>(env, SerialPlans::from([(0, plan)]))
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
            Ok(Pass::<
                Rc<SerialPlans>,
                SerialProgram,
                TargetContext,
                ExportError,
            >::checked(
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
    })
    .unwrap();
    let (compiler, _) = parse_with(
        Target::Cpu,
        "backend(selected) { packet <- stream(selected); return packet; }",
        &Library::standard().unwrap(),
        &lib,
    )
    .unwrap();
    let compile = |model| {
        formula::plan_with(&input, &facts, None, Default::default(), |env| {
            env.compose(
                |env| manual(env, model),
                |cx, plan| compiler.lower(cx, plan),
            )
        })
    };
    let result = compile(ExecutionModel::Push).unwrap();
    let recipe: cq_datalog_configuration::DatalogConfiguration =
        syn::parse_str(&result.pipeline).unwrap();
    let round = cq_datalog_configuration::compile_round(
        &recipe.resolve_entry(false).unwrap(),
        input.source.parse().unwrap(),
    )
    .unwrap();
    assert_eq!(
        round.holes[0].interface,
        cq_lang_datalog_round::HoleInterface::Push
    );
    assert_eq!(result.serial[&0].basis, "application policy");
    let error = compile(ExecutionModel::Pull).err().unwrap();
    assert!(error.0.contains("disagrees with selected delivery"));
}

#[test]
fn a_private_plan_and_packet_use_the_same_checked_compiler_boundary() {
    struct Single(SerialPlans);
    struct Packet {
        stream: Option<usize>,
        retained: Option<Rc<Single>>,
    }
    struct Application;

    impl Provider for Application {
        type Plan = Single;
        type Program = Packet;
        const TARGET: Target = Target::Cpu;
        const GRAPH: &'static str = "fn(x) { p <- packet(x); return p; }";
        const ENTRY: &'static str = "generate";

        fn select(env: &PlanningContext<'_, '_>) -> Result<Single> {
            let mut plans = Serial::select(env)?;
            for decision in plans.values_mut() {
                decision.basis = "single-route compiler";
            }
            Ok(Single(plans))
        }

        fn validate(env: &PlanningContext<'_, '_>, selected: &Single) -> Result<()> {
            if selected.0.len() != 1 {
                return Err(ExportError("one route required".into()));
            }
            Serial::validate(env, &selected.0)
        }

        fn check(packet: &Packet, selected: &Single) -> Result<()> {
            let (&variant, plan) = selected.0.first_key_value().unwrap();
            if packet.stream != (plan.execution_model == ExecutionModel::Push).then_some(variant) {
                return Err(ExportError("wrong application route".into()));
            }
            Ok(())
        }

        fn emit(
            env: &LoweringContext<'_>,
            selected: Single,
            packet: Packet,
        ) -> Result<CodegenPlan> {
            Serial::emit(
                env,
                selected.0,
                SerialProgram {
                    push: packet.stream.into_iter().collect(),
                },
            )
        }
    }

    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut rules = Library::standard().unwrap();
    rules
        .define("backend", |names, args| {
            Ok(Statement::constrain::<QueryExecution>(
                *names.value::<ExecutionModel>(args)?,
            ))
        })
        .unwrap();
    let mut operations = Library::default();
    for (name, retain) in [("packet", false), ("retain", true)] {
        operations
            .pass(name, move |_, args| {
                syn::parse2::<syn::parse::Nothing>(args)?;
                Ok(move |_: &TargetContext, _: &mut Decisions| {
                    Ok(
                        Pass::<Rc<Single>, Packet, TargetContext, ExportError>::checked(
                            |_, selected| Ok(*selected.0.first_key_value().unwrap().0),
                            move |selected, variant| {
                                Ok(Packet {
                                    stream: Some(*variant),
                                    retained: retain.then_some(selected),
                                })
                            },
                            |_, variant, packet| {
                                if packet.stream != Some(*variant)
                                    || packet
                                        .retained
                                        .as_ref()
                                        .is_some_and(|owner| !owner.0.contains_key(variant))
                                {
                                    return Err(ExportError("unowned stream".into()));
                                }
                                Ok(())
                            },
                        ),
                    )
                })
            })
            .unwrap();
    }
    let compile = |source| {
        let (compiler, strategy) =
            parse_with(register::<Application>(), source, &rules, &operations)?;
        let program = strategy
            .constrain(Default::default())
            .unwrap()
            .replay(&Default::default())
            .unwrap();
        schedule::check(&input, &program)?.plan_with(
            &input,
            &facts,
            None,
            Default::default(),
            |env| compiler.compose(env),
        )
    };
    let result = compile("backend(push);").unwrap();
    assert_eq!(result.serial[&0].execution_model, ExecutionModel::Push);
    assert_eq!(result.serial[&0].basis, "single-route compiler");
    let wrong = compile("backend(pull);").err().unwrap();
    assert!(wrong.0.contains("wrong application route"));
    let leaked = compile("generate(x) { p <- retain(x); return p; } backend(push);")
        .err()
        .unwrap();
    assert!(leaked.0.contains("retained the selected plan"));

    // The same private graph and vocabulary must work after a dependent
    // prefix, not just when an export is known at link time.
    use cq_cost::selection::{MacroPlanner, Mode};
    use cq_schedule::symbolic::Search;
    let (compiler, manual) =
        parse_with(register::<Application>(), "backend(push);", &rules, &operations).unwrap();
    let planner = MacroPlanner {
        evidence: &facts, profile: None, space: Default::default(), library: rules, compiler,
    };
    let (joint, receipt) = planner.plan_exports(
        Search::pure(input.clone()), manual, Default::default(), Mode::Search { limit: 1 },
    ).unwrap();
    assert_eq!(joint.pipeline, result.pipeline);
    assert_eq!(joint.serial[&0].basis, "single-route compiler");
    let replay = planner.plan_exports(
        Search::pure(input), planner.library.strategy("backend(push);").unwrap(),
        Default::default(), Mode::Replay(receipt),
    ).unwrap().0;
    assert_eq!(joint.pipeline, replay.pipeline);
}

#[test]
fn resolved_plans_cannot_cross_exports_or_constraint_sets() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let other = export::compile_datalog(&input.source.replace("Seed", "Other"), config()).unwrap();
    let compiler = Compiler::standard(Target::Cpu).unwrap();
    let mut pins = PlanConstraints::default();
    pins.restrict(
        &input,
        |_| true,
        RuleConstraints {
            execution_model: Some(ExecutionModel::Pull),
            ..Default::default()
        },
    )
    .unwrap();
    let free = PlanConstraints::default();
    for (target, tuning) in [(&other, &free), (&input, &pins)] {
        let (_, selected) =
            formula::with_solution(&input, &facts, None, Default::default(), &free, |env| {
                manual(env, ExecutionModel::Push)
            })
            .unwrap();
        let error =
            formula::plan_constrained(target, &facts, None, Default::default(), tuning, |env| {
                compiler.lower(&env.lowering(), selected)
            })
            .err()
            .unwrap();
        assert!(error.0.contains("another solved program"));
    }
    let invalid =
        formula::plan_constrained(&input, &facts, None, Default::default(), &pins, |env| {
            let error = manual(env, ExecutionModel::Push).err().unwrap();
            assert!(error.0.contains("execution_model constraint"));
            let mut assembly = env.standard()?;
            assembly.serial.clear();
            Ok(assembly)
        })
        .err()
        .unwrap();
    assert!(invalid.0.contains("execution_model constraint"));
}
