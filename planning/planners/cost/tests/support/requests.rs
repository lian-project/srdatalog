//! A composition crate using only public APIs. The planner has no batch
//! field; the target already accepts MiniLinq's vectorization pass.
use super::{Fixture, evidence, program};
use cq_cost::{
    cost::formula::{
        CodegenPlan, PhysicalPlan, PlanningContext, native,
        schedule::{Domain, Library, Program, Request, Requests, Statement},
    },
    selection::{Mode, Pins, Planner, candidates},
};
use cq_cost_model::record::{ExportError, PlannerInput, Result, Target};
use quote::ToTokens;
use std::{collections::BTreeSet, fmt::Write};

const GUIDE: &str = include_str!("../../../../../doc/pipeline.md");
pub(super) fn example(heading: &str) -> &'static str {
    GUIDE
        .split_once(heading)
        .unwrap()
        .1
        .split_once("```text\n")
        .unwrap()
        .1
        .split_once("\n```")
        .unwrap()
        .0
}

#[test]
fn schedule_guide_lists_the_linked_vocabulary() {
    for (heading, library) in [
        ("Stock schedule vocabulary", Library::standard().unwrap()),
        ("Stock compiler vocabulary", native::library().unwrap()),
    ] {
        let names = example(heading);
        let documented = names.split_whitespace().collect::<BTreeSet<_>>();
        assert_eq!(documented.len(), names.split_whitespace().count());
        assert_eq!(documented, library.vocabulary().collect());
    }
}

#[test]
fn schedule_table_examples_parse_in_the_documented_library() {
    let library = Library::standard().unwrap();
    library.parse(example("### Properties, values and search")).unwrap();
    let (_, rows) = GUIDE.split_once("| Schedule statement | Role | Meaning |\n").unwrap();
    let (table, _) = rows.split_once("\n\n").unwrap();
    let mut examples = table.lines().skip(1).peekable();
    assert!(examples.peek().is_some(), "empty schedule reference");
    for row in examples {
        let statement = row.strip_prefix("| `").and_then(|r| r.split_once("` | ")).unwrap().0;
        library.parse(statement).unwrap_or_else(|e| panic!("{statement}: {e}"));
    }
}

#[test]
fn requirements_are_not_operations_or_assignments() {
    let mut lib = Library::standard().unwrap();
    assert!(lib.constant("require", 1usize).is_err());
    assert!(lib.install("require", Library::default()).is_err());
    lib.property("bad", None, |_: bool| Ok(Statement::focus(|_| true))).unwrap();
    for invalid in [
        "execution_model(push);",
        "expansion_pool(resume_passes(3));",
        "expansion_strategy(resume_passes(3));",
        "require execution_model = push;",
        "require execution_model == push == pull;",
        "require execution_model == push { original(valuation); }",
        "require execution_model() == push;",
        "require push == pull;",
        "require rule == true;",
        "require valuation == true;",
        "require bad == true;",
        "require size_ratio == 4;",
        "require size_ratio(R,S) == 4;",
        "require size_ratio(R) == 4u32;",
        "require join_order == R, S;",
        "require grain_size == resume_passes(3);",
        "require expansion_strategy == resume_passes(require chunk == 3);",
    ] {
        assert!(lib.parse(invalid).is_err(), "{invalid}");
    }
}

#[test]
fn stock_names_have_no_privileged_meaning() {
    use cq_cost::cost::formula::{PlanConstraints, schedule::packages::QueryExecution, ExecutionModel};
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    for package in [Library::standard().unwrap(), native::library().unwrap()] {
        let mut application = Library::default();
        for name in package.vocabulary() {
            application.define(name, |_, _| {
                Ok(Statement::constrain::<QueryExecution>(ExecutionModel::Push))
            }).unwrap();
        }
        for name in package.vocabulary() {
            let checked = application.compile(&input, &format!("{name};")).unwrap();
            let pins = checked.request::<PlanConstraints>().unwrap();
            assert_eq!(pins.variants[&0].get::<QueryExecution>(), Some(&ExecutionModel::Push), "{name}");
        }
    }
}

#[test]
fn application_rule_property_is_checked_printed_and_replayed() {
    use cq_cost::cost::formula::{PlanConstraints, schedule::RuleProperty};
    use cq_cost_model::record::Origin;
    struct Width;
    impl RuleProperty for Width {
        type Value = usize;
        type Plan = CodegenPlan;
        const NAME: &'static str = "width";
        fn validate(target: Target, _: &Origin, n: &usize) -> Result<()> {
            if target == Target::Cpu && matches!(n, 8 | 32) { Ok(()) }
            else { Err(ExportError("unsupported batch".into())) }
        }
        fn output(plan: &CodegenPlan) -> Option<&Self::Plan> { Some(plan) }
        fn selected(plan: &Self::Plan, variant: usize) -> Option<usize> {
            let queue = plan.routes.get(&variant).or(plan.program.cq.as_ref())?;
            let call = queue.stage.as_ref()?;
            let syn::Expr::Call(expr) = syn::parse2(call.arguments.clone()).ok()? else { return None };
            let n = syn::parse2::<syn::LitInt>(expr.args.first()?.to_token_stream()).ok()?.base10_parse().ok()?;
            (call.to_token_stream().to_string() == vectorize(n).to_token_stream().to_string()).then_some(n)
        }
        fn reported(plan: &PhysicalPlan, _: usize) -> Result<Option<usize>> { Ok(Some(size(plan))) }
    }
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut lib = Library::standard().unwrap();
    let mut package = Library::default();
    package.rule_property::<Width>(None).unwrap();
    lib.install("lab", package).unwrap();
    let apply = |text: &str, force: Option<usize>| {
        lib.compile(&input, text)?.plan_with(&input, &facts, None, Default::default(), |env| {
            let pins = env.request::<PlanConstraints>().unwrap();
            let n = *pins.variants[&0].get::<Width>().unwrap();
            let mut output = env.standard()?;
            set_batch(&mut output, force.unwrap_or(n));
            Ok(output)
        })
    };
    let text = "require lab::width == 32; require execution_model == push;";
    let plan = apply(text, None).unwrap();
    assert_eq!(size(&plan), 32);
    assert_eq!(serde_json::to_value(&plan.tuning).unwrap()["variants"]["0"]["width"], 32);
    let mut printer = native::printer::Printer::standard();
    printer.rule_property::<Width>("lab");
    let saved = printer.render(&input, &plan).unwrap();
    assert_eq!(apply(&saved, None).unwrap().pipeline, plan.pipeline);
    assert!(apply(text, Some(8)).err().unwrap().0.contains("width constraint"));
    assert!(lib.compile(&input, "require lab::width == 0;").is_err());
    assert!(lib.compile(&input, "require lab::width == 32; require lab::width == 8;").is_err());
}

#[derive(Default)]
struct Batch(usize);
impl Domain for Batch {
    type Key = ();
    type Value = usize;
    const LOWER: Option<fn(&mut Requests, (), usize) -> Result<()>> = Some(|requests, (), n| {
        requests.require::<Batch>().0 = n;
        Ok(())
    });
}

fn vectorize(n: usize) -> cq_stage::Invocation {
    let size = syn::Index::from(n);
    syn::parse_quote!(::mini_linq::passes::vectorize(batch(#size)))
}

impl Request for Batch {
    type Output = CodegenPlan;
    fn validate(&self, input: &PlannerInput) -> Result<()> {
        if input.configuration.target != Target::Cpu || self.0 == 0 || self.0 > u32::MAX as usize {
            return Err(ExportError("expected a positive host batch size".into()));
        }
        Ok(())
    }
    fn check(&self, output: &CodegenPlan) -> Result<()> {
        let expected = vectorize(self.0).to_token_stream().to_string();
        for queue in output.program.cq.iter().chain(output.routes.values()) {
            if queue.stage.to_token_stream().to_string() != expected {
                return Err(ExportError("lost batch size".into()));
            }
        }
        if output.program.cq.is_none() {
            return Err(ExportError("missing default route".into()));
        }
        Ok(())
    }
}

fn package() -> Result<Library> {
    let mut package = Library::default();
    package.property("batch", None, |n: usize| Ok(Statement::global::<Batch>((), n)))?;
    package.propose("size", |input, _| {
        if input.configuration.target != Target::Cpu {
            return Ok(Vec::new());
        }
        Ok([("wide", 32), ("small", 8)]
            .into_iter()
            .map(|(name, n)| {
                (
                    name.into(),
                    Program::leaf(Statement::global::<Batch>((), n)),
                )
            })
            .collect())
    })?;
    Ok(package)
}

fn set_batch(plan: &mut CodegenPlan, n: usize) {
    for queue in plan.program.cq.iter_mut().chain(plan.routes.values_mut()) {
        queue.stage = Some(vectorize(n));
    }
}
fn compile(env: &PlanningContext<'_, '_>) -> Result<CodegenPlan> {
    let mut output = env.standard()?;
    let n = env
        .request::<Batch>()
        .ok_or_else(|| ExportError("missing batch".into()))?
        .0;
    set_batch(&mut output, n);
    Ok(output)
}
fn size(plan: &PhysicalPlan) -> usize {
    let cfg: cq_datalog_configuration::DatalogConfiguration =
        syn::parse_str(&plan.pipeline).unwrap();
    let call = cfg.cq.unwrap().stage.unwrap();
    let syn::Expr::Call(expr) = syn::parse2(call.arguments).unwrap() else {
        panic!("expected batch(n)")
    };
    syn::parse2::<syn::LitInt>(expr.args[0].to_token_stream())
        .unwrap()
        .base10_parse()
        .unwrap()
}

#[test]
fn private_programs_are_ranked_and_replayed_without_a_macro_packet() {
    use cq_cost::cost::formula::schedule::{Decisions, check};
    use cq_schedule::contract::Pass;

    // The edit works in lanes. Only the backend converts the vector to a
    // byte count, and the request must check that final representation.
    #[derive(Default)]
    struct Lanes(u8);
    struct Vector(u8);
    struct Read(u8);
    impl Domain for Lanes {
        type Key = ();
        type Value = u8;
        const LOWER: Option<fn(&mut Requests, (), u8) -> Result<()>> = Some(|requests, (), n| {
            requests.require::<Lanes>().0 = n;
            Ok(())
        });
    }
    impl Request for Lanes {
        type Output = Read;
        fn validate(&self, _: &PlannerInput) -> Result<()> {
            if matches!(self.0, 2 | 8) { Ok(()) } else { Err(ExportError("unsupported width".into())) }
        }
        fn check(&self, read: &Read) -> Result<()> {
            if read.0 == 8 * self.0 { Ok(()) } else { Err(ExportError("wrong read width".into())) }
        }
    }
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut library = Library::default();
    library.property("width", None, |n: u8| Ok(Statement::global::<Lanes>((), n))).unwrap();
    library.define("vectorize", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(Statement::edit::<Vector>(|env, variants, vector| {
            assert_eq!(variants, &[0]);
            vector.0 *= env.request::<Lanes>().unwrap().0;
            Ok(())
        }))
    }).unwrap();
    library.pass("emit", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|&bytes: &u8, _: &mut Decisions| {
            Ok(Pass::<Vector, Read, u8, ExportError>::checked(
                |_, vector| Ok(vector.0),
                move |vector, _| Ok(Read(bytes * vector.0)),
                |_, &n, read| Lanes(n).check(read),
            ))
        })
    }).unwrap();
    library.propose("lanes", |_, _| Ok([("narrow", 2), ("wide", 8)]
        .into_iter()
        .map(|(name, n)| (name.into(), Program::leaf(Statement::global::<Lanes>((), n))))
        .collect())).unwrap();
    let manual = library.parse("require width == 8; vectorize;").unwrap();
    let backend = library.backend::<Vector, Read>(
        &input, &manual, 8u8, "fn(x) { bytes <- emit(x); return bytes; }",
    ).unwrap();
    let (_, direct) = backend.plan_with(&input, &facts, None, Default::default(), |_| Ok(Vector(1))).unwrap();
    assert_eq!(direct.0, 64);

    // Even a graph with the right output must accept the edit's input.
    let wrong = library.backend::<Read, Read>(&input, &manual, 8u8, "fn(x) { return x; }").err().unwrap();
    assert!(wrong.0.contains("Vector"));
    let policy = check(&input, &manual).unwrap();
    let wrong = policy.realize::<Read, Read>(&input, &facts, None, Default::default(),
        |_| panic!("incompatible edit reached lowering"), Ok).err().unwrap();
    assert!(wrong.0.contains("Vector"));
    // Correct assembly, wrong final output.
    let wrong = policy.realize(&input, &facts, None, Default::default(),
        |_| Ok(Vector(1)), Ok).err().unwrap();
    assert!(wrong.0.contains("requires output") && wrong.0.contains("Read"));

    let run = |mode: Mode, capacity, element_bytes| {
        let terms = candidates(
            &input, &facts, None, Default::default(), &library, library.strategy("vectorize;").unwrap(),
            |record, term| term.realize(record, &facts, None, Default::default(),
                |_| Ok(Vector(1)), |vector| Ok(Read(vector.0 * element_bytes))),
        ).unwrap();
        let replay = matches!(mode, Mode::Replay(_));
        mode.select(
            terms.constrain(Default::default()),
            |(_, read)| Ok(read.0 <= capacity),
            |(_, read)| {
                assert!(!replay);
                Ok(80u8.div_ceil(read.0))
            },
            |(report, read)| Ok((report.input_hash, read.0, cq_cost_model::record::sha256([read.0]))),
            |(input, _, output)| (input, output),
        )
    };
    let ((_, wide, _), receipt) = run(Mode::Search { limit: 2 }, 64, 8).unwrap();
    assert_eq!(wide, direct.0);
    let (_, receipt) = run(Mode::Replay(receipt), 64, 8).unwrap();
    assert_eq!(run(Mode::Replay(receipt), 32, 8).err().unwrap().to_string(), "no eligible plan");
    let ((_, narrow, _), _) = run(Mode::Search { limit: 2 }, 32, 8).unwrap();
    assert_eq!(narrow, 16);
    assert!(run(Mode::Search { limit: 2 }, 64, 4).err().unwrap().to_string().contains("wrong read width"));
}

#[test]
fn solved_join_refinements_compete_and_replay_with_their_parent() {
    use cq_cost::cost::formula::schedule::packages::JoinOrder;
    use cq_cost_model::record::Origin;

    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let planner = Planner { input: &input, evidence: &facts, profile: None, space: Default::default() };
    let mut lab = package().unwrap();
    assert!(lab.refine("size", |_| Ok(Vec::new())).is_err());
    lab.refine("order", |env| {
        let hole = &env.report.holes[0];
        let Origin::Rule { variant, .. } = hole.origin else { panic!("expected a rule") };
        let order = &hole.candidates[hole.selected].plan.order;
        assert_eq!(*order, env.planned.storage.seminaive.variants[variant].order);
        let pin = |order| Program::leaf(Statement::global::<JoinOrder>(variant, order));
        Ok(vec![
            ("keep".into(), pin(order.clone())),
            ("reverse".into(), pin(order.iter().rev().copied().collect())),
        ])
    }).unwrap();
    let mut library = Library::standard().unwrap();
    library.install("lab", lab).unwrap();
    let mut collision = Library::default();
    collision.propose("order", |_, _| Ok(Vec::new())).unwrap();
    assert!(library.install("lab", collision).is_err());

    let run = |text: &str, bind: Option<&str>, mode| {
        let mut pins = Pins::default();
        if let Some(binding) = bind {
            pins.bind(binding).unwrap();
        }
        let replay = matches!(mode, Mode::Replay(_));
        planner.select(
            &library, library.strategy(text).unwrap(), pins, mode,
            |env| {
                // Only a re-solved child may reach the compiler.
                assert_eq!(env.planned.storage.seminaive.variants[0].order, env.constraints().join_orders[&0]);
                compile(env)
            },
            |_| Ok(true),
            |plan| {
                assert!(!replay);
                let hole = &plan.report.holes[0];
                Ok((hole.candidates[hole.selected].plan.order[0], size(plan)))
            },
        )
    };
    // Two batch proposals, each with two orders, share one leaf budget.
    let limited = run("", None, Mode::Search { limit: 3 }).err().unwrap();
    assert!(limited.to_string().contains("more than 3 plans"));
    let (kept, _) = run("", Some("lab::order=keep"), Mode::Search { limit: 2 }).unwrap();
    assert_eq!(kept.tuning.join_orders[&0], [1, 0]);
    let (winner, receipt) = run("", None, Mode::Search { limit: 4 }).unwrap();
    assert_eq!(winner.tuning.join_orders[&0], [0, 1]);
    assert_eq!(size(&winner), 8);
    let (exact, receipt) = run("", None, Mode::Replay(receipt)).unwrap();
    assert_eq!(exact.pipeline, winner.pipeline);

    // The same reverse arm now contradicts the parent. Neither replay nor
    // a pin may discard that constraint to reproduce the old winner.
    for mode in [Mode::Replay(receipt), Mode::Search { limit: 2 }] {
        let err = run("require join_order == [R,S];", Some("lab::order=reverse"), mode).err().unwrap();
        assert!(err.to_string().contains("conflicting constraints"), "{err}");
    }
}

#[test]
fn solver_and_backend_choices_share_a_receipt_across_export() {
    use cq_cost::{cost::formula::schedule::packages::JoinOrder, selection::MacroPlanner};
    use cq_schedule::symbolic::Search;
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut rules = Library::standard().unwrap();
    rules.refine("order", |env| {
        let h = &env.report.holes[0];
        let order = &h.candidates[h.selected].plan.order;
        let term = |xs| Program::leaf(Statement::global::<JoinOrder>(0, xs));
        Ok(vec![
            ("current".into(), term(order.clone())),
            ("other".into(), term(order.iter().rev().copied().collect())),
        ])
    }).unwrap();
    // Inapplicable families must not introduce a receipt key.
    rules.refine("inactive", |_| Ok(Vec::new())).unwrap();
    let source = example("### Backend choices in the CLI");
    let (compiler, manual) = native::parse_with(
        Target::Cpu, source, &rules, &native::library().unwrap(),
    ).unwrap();
    let manual = manual.reusable();
    let planner = MacroPlanner {
        evidence: &facts, profile: None, space: Default::default(), library: rules, compiler,
    };
    let run = |pins, limit| planner.plan(&input, manual(), pins, Mode::Search { limit });
    assert!(run(Pins::default(), 3).err().unwrap().to_string().contains("more than 3 plans"));
    let mut pins = Pins::default();
    pins.bind("order=other").unwrap();
    pins.bind("assembly=fused").unwrap();
    let (winner, receipt) = run(pins, 1).unwrap();
    let direct = planner.library.compile(&input, "require join_order == [R,S];").unwrap()
        .plan(&input, &facts, None, Default::default()).unwrap();
    assert_eq!(winner.pipeline, direct.pipeline);
    let saved = serde_json::to_value(&receipt).unwrap();
    assert_eq!(saved["bindings"], serde_json::json!([["assembly","fused"],["order","other"]]));
    let (restored, _) = planner.plan_exports(
        Search::pure(input), manual(), Pins::default(), Mode::Replay(receipt),
    ).unwrap();
    assert_eq!(restored.pipeline, winner.pipeline);
}

#[test]
fn schedule_request_correspondence() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let mut library = Library::standard().unwrap();
    library.install("lab", package().unwrap()).unwrap();
    let planner = Planner {
        input: &input,
        evidence: &facts,
        profile: None,
        space: Default::default(),
    };
    let manual = library
        .compile(&input, example("An external batch policy"))
        .unwrap();
    let direct = manual
        .plan_with(&input, &facts, None, Default::default(), compile)
        .unwrap();
    assert_eq!(size(&direct), 32);
    let mut proof = String::from(
        "From Stdlib Require Import List.\nFrom Calculus Require Requests.\nImport ListNotations.\n",
    );
    // Include absent implementations, failed preconditions, disagreements,
    // repetitions, and both orders. Check the actual post-edit artifact.
    for a in [0, 8, 32] {
        for b in [0, 8, 32] {
            let text = format!("require lab::batch == {a}; require lab::batch == {b};");
            let solution = library.compile(&input, &text);
            for actual in [0, 8, 32] {
                let accepted = solution.as_ref().is_ok_and(|policy| {
                    policy
                        .plan_with(&input, &facts, None, Default::default(), |env| {
                            let mut output = env.standard()?;
                            set_batch(&mut output, actual);
                            Ok(output)
                        })
                        .is_ok()
                });
                assert_eq!(accepted, a > 0 && a == b && a == actual);
                writeln!(proof, "Example batch_{a}_{b}_{actual} : Requests.batch [{a};{b}] {actual} = {accepted}. Proof. reflexivity. Qed.").unwrap();
            }
        }
    }
    let search = |pins, mode| {
        planner.select(
            &library,
            library.strategy("").unwrap(),
            pins,
            mode,
            compile,
            |_| Ok(true),
            |plan| Ok(20usize.div_ceil(size(plan))),
        )
    };
    for (arm, n) in [("", 32), ("small", 8), ("wide", 32)] {
        let mut pins = Pins::default();
        if !arm.is_empty() {
            pins.bind(&format!("lab::size={arm}")).unwrap();
        }
        let (plan, receipt) = search(pins, Mode::Search { limit: 2 }).unwrap();
        assert_eq!(size(&plan), n);
        let r = serde_json::to_value(&receipt).unwrap();
        let label = r["bindings"][0][1].as_str().unwrap();
        assert_eq!(r["bindings"][0][0], "lab::size");
        let selected = match label {
            "small" => 8,
            "wide" => 32,
            _ => panic!("unknown label"),
        };
        let pin = if arm.is_empty() {
            "[]".into()
        } else {
            format!("[(0,{n})]")
        };
        writeln!(proof, "Example best_{arm} : Requests.best {pin} = inl (Some ({},[(0,{selected})],{})). Proof. reflexivity. Qed.", 20usize.div_ceil(size(&plan)), size(&plan)).unwrap();
        let (replay, _) = search(Pins::default(), Mode::Replay(receipt)).unwrap();
        assert_eq!(replay.pipeline, plan.pipeline);
        if n == 32 {
            assert_eq!(direct.pipeline, plan.pipeline);
        } else {
            assert_ne!(direct.pipeline, plan.pipeline);
        }
    }
    // Same export and compiler, but the available buffer shrank. Replaying
    // the old winner must fail rather than switch arms or trust its hash.
    let capped = |mode| {
        planner.select(
            &library,
            library.strategy("").unwrap(),
            Pins::default(),
            mode,
            compile,
            |plan| Ok(size(plan) <= 16),
            |plan| {
                assert_eq!(size(plan), 8);
                Ok(20usize.div_ceil(size(plan)))
            },
        )
    };
    let (_, wide) = search(Pins::default(), Mode::Search { limit: 2 }).unwrap();
    assert_eq!(capped(Mode::Replay(wide)).err().unwrap().to_string(), "no eligible plan");
    let (small, receipt) = capped(Mode::Search { limit: 2 }).unwrap();
    assert_eq!(size(&small), 8);
    assert_eq!(capped(Mode::Replay(receipt)).unwrap().0.pipeline, small.pipeline);
    let mut singleton = Pins::default();
    singleton.bind("lab::size=small").unwrap();
    let failed = planner.select(
        &library,
        library.strategy("").unwrap(),
        singleton,
        Mode::Search { limit: 1 },
        compile,
        |_| Ok(true),
        |_| Err::<usize, _>(ExportError("no cost".into())),
    );
    assert!(failed.err().unwrap().to_string().contains("no cost"));
    let (_, stale) = search(Pins::default(), Mode::Search { limit: 2 }).unwrap();
    let replay = planner.select(
        &library,
        library.strategy("require execution_model == push;").unwrap(),
        Pins::default(),
        Mode::Replay(stale),
        compile,
        |_| Ok(true),
        |_| -> Result<usize> { panic!("replay priced a plan") },
    );
    assert!(
        replay
            .err()
            .unwrap()
            .to_string()
            .contains("changed the residual")
    );
    let limited = search(Pins::default(), Mode::Search { limit: 1 })
        .err()
        .unwrap();
    assert!(limited.to_string().contains("more than 1 plans"));
    let mut collision = Library::default();
    collision.constant("extra", 3usize).unwrap();
    collision.propose("size", |_, _| Ok(Vec::new())).unwrap();
    assert!(library.install("lab", collision).is_err());
    assert!(!library.vocabulary().any(|name| name == "lab::extra"));
    if let Some(path) = std::env::var_os("CQ_ROCQ_REQUESTS") {
        std::fs::write(path, proof).unwrap();
    }
}
