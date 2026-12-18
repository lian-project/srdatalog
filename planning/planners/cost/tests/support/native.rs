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
use cq_schedule_graph::Backend;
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
    use cq_cost::selection::{MacroPlanner, Mode, Pins};
    use cq_schedule::{
        contract::Optimization,
        symbolic::{Expression, Search},
    };
    use std::cell::RefCell;

    struct Single(SerialPlans);
    impl Single {
        fn stream(&self) -> Option<usize> {
            let (&variant, plan) = self.0.first_key_value().unwrap();
            (plan.execution_model == ExecutionModel::Push).then_some(variant)
        }
    }
    enum Routes {
        Inline(Option<usize>),
        Table(Vec<usize>),
    }
    impl Routes {
        fn streams(&self) -> &[usize] {
            match self {
                Self::Inline(route) => route.as_slice(),
                Self::Table(routes) => routes,
            }
        }
    }
    struct Packet {
        routes: Routes,
        retained: Option<Rc<Single>>,
    }
    thread_local! {
        static EMITTED: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
    }
    let emitted = || EMITTED.with_borrow_mut(std::mem::take);
    struct Application;

    impl Provider for Application {

        fn check_input(input: &cq_cost_model::record::PlannerInput) -> Result<()> {
            Serial::check_input(input)
        }
        fn check_incumbent(record: formula::native::Incumbent<'_>) -> Result<()> {
            Serial::check_incumbent(record)
        }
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

    }

    impl Backend for Application {
        type Error = ExportError;
        type Context<'a> = LoweringContext<'a>;
        type Plan = Single;
        type Program = Packet;
        type Goal = TargetContext;
        type Output = CodegenPlan;
        const GOAL: TargetContext = Serial::GOAL;
        const GRAPH: &'static str = "fn(x) { p <- packet(x); return p; }";

        fn check(packet: &Packet, selected: &Single) -> Result<()> {
            if packet.routes.streams() != selected.stream().as_slice() {
                return Err(ExportError("wrong application route".into()));
            }
            Ok(())
        }

        fn emit(
            env: &LoweringContext<'_>,
            selected: Single,
            packet: Packet,
        ) -> Result<CodegenPlan> {
            let (encoding, push) = match packet.routes {
                Routes::Inline(route) => ("inline", route.into_iter().collect()),
                Routes::Table(routes) => ("table", routes),
            };
            EMITTED.with_borrow_mut(|calls| calls.push(encoding));
            Serial::emit(env, selected.0, SerialProgram { push })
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
                                    routes: Routes::Inline(Some(*variant)),
                                    retained: retain.then_some(selected),
                                })
                            },
                            |_, variant, packet| {
                                if packet.routes.streams() != [*variant]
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
        Search::pure(input.clone()), planner.library.strategy("backend(push);").unwrap(),
        Default::default(), Mode::Replay(receipt),
    ).unwrap().0;
    assert_eq!(joint.pipeline, replay.pipeline);
    assert_eq!(emitted(), ["inline"; 3]);

    // Only a solved push route admits a dispatch table. A pull route
    // contributes one packet and no encoding site to the receipt.
    operations
        .optimization::<Rc<Single>, Packet, TargetContext>("encode", |_, args| {
            syn::parse2::<syn::parse::Nothing>(args)?;
            Ok(Optimization::checked(
                |_, selected: &Rc<Single>| Ok(selected.stream()),
                |_, _, stream| {
                    if stream.is_none() {
                        return Search::pure(false);
                    }
                    Expression::choose(
                        "encoding".into(),
                        vec![
                            ("inline".into(), Expression::generate(|| Ok(false))),
                            ("table".into(), Expression::generate(|| Ok(true))),
                        ],
                    )
                    .unwrap()
                    .into()
                },
                |_, &stream, &table| {
                    if table && stream.is_none() {
                        return Err(ExportError("empty dispatch table".into()));
                    }
                    Ok(stream)
                },
                |table, &stream| {
                    let routes = if table {
                        Routes::Table(stream.into_iter().collect())
                    } else {
                        Routes::Inline(stream)
                    };
                    Ok(Packet { routes, retained: None })
                },
                |_, _, stream, packet| {
                    if packet.routes.streams() != stream.as_slice() {
                        return Err(ExportError("lost dispatch route".into()));
                    }
                    Ok(())
                },
            ))
        })
        .unwrap();
    let source = "
        generate {
            assembly <- {adaptive, streaming};
            match assembly {
                adaptive => { fn(x) { p <- encode(x); return p; } }
                streaming => { fn(x) { p <- packet(x); return p; } }
            }
        }
        delivery <- {push, pull};
        match delivery {
            push => { backend(push); }
            pull => { backend(pull); }
        }
    ";
    let (compiler, manual) =
        parse_with(register::<Application>(), source, &planner.library, &operations).unwrap();
    let planner = MacroPlanner { compiler, ..planner };
    let manual = manual.reusable();
    let run = |pin: Option<&str>, mode| {
        let mut pins = Pins::default();
        if let Some(pin) = pin {
            pins.bind(pin).unwrap();
        }
        planner.plan_exports(Search::pure(input.clone()), manual(), pins, mode)
    };

    // The streaming-only pass produces a locally owned but incorrect
    // packet for pull. Earlier valid candidates must not hide that error.
    let invalid = run(None, Mode::Search { limit: 5 }).err().unwrap();
    assert!(invalid.to_string().contains("wrong application route"));
    let adaptive = Some("assembly=adaptive");
    let limited = run(adaptive, Mode::Search { limit: 2 }).err().unwrap();
    assert!(limited.to_string().contains("more than 2 plans"));
    assert!(emitted().is_empty());
    run(adaptive, Mode::Search { limit: 3 }).unwrap();
    assert_eq!(emitted().len(), 1);

    // A pin on the dependent site alone selects the sole matching path.
    // Both packets emit the same pipeline, so observe the actual encoding
    // consumed on replay, not just the residual hash.
    let (table, receipt) = run(Some("encoding=table"), Mode::Search { limit: 1 }).unwrap();
    assert_eq!(table.pipeline, result.pipeline);
    assert_eq!(emitted(), ["table"]);
    assert_eq!(
        serde_json::to_value(&receipt).unwrap()["bindings"],
        serde_json::json!([["assembly", "adaptive"], ["delivery", "push"], ["encoding", "table"]])
    );
    let (replay, _) = run(None, Mode::Replay(receipt)).unwrap();
    assert_eq!(replay.pipeline, table.pipeline);
    assert_eq!(emitted(), ["table"]);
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
        RuleConstraints::one::<QueryExecution>(ExecutionModel::Pull),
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
