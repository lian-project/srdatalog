//! A composition crate using only public APIs. The planner has no batch
//! field; the target already accepts MiniLinq's staging pass.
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
fn example(heading: &str) -> &'static str {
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

fn staging(n: usize) -> cq_stage::Invocation {
    let size = syn::Index::from(n);
    syn::parse_quote!(::mini_linq::passes::stage(batch(#size)))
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
        let expected = staging(self.0).to_token_stream().to_string();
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
    package.define("batch", |_, args| {
        Ok(Statement::global::<Batch>(
            (),
            syn::parse2::<syn::LitInt>(args)?.base10_parse()?,
        ))
    })?;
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
        queue.stage = Some(staging(n));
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
    // An implementation owns both its request and its output type. Its
    // residual here is the byte count of a vectorized read, not Rust code.
    #[derive(Default)]
    struct Lanes(u8);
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
    library.propose("lanes", |_, _| Ok([("narrow", 2), ("wide", 8)]
        .into_iter()
        .map(|(name, n)| (name.into(), Program::leaf(Statement::global::<Lanes>((), n))))
        .collect())).unwrap();
    let run = |mode: Mode, capacity, element_bytes| {
        let terms = candidates(&input, &facts, &library, library.strategy("").unwrap(), |record, term| {
            term.realize(record, &facts, None, Default::default(),
                |env| Ok(env.request::<Lanes>().unwrap().0),
                |n| Ok(Read(n * element_bytes)))
        }).unwrap();
        let replay = matches!(mode, Mode::Replay(_));
        mode.select(
            terms.constrain(Default::default()).unwrap(),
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
    assert_eq!(wide, 64);
    let (_, receipt) = run(Mode::Replay(receipt), 64, 8).unwrap();
    assert_eq!(run(Mode::Replay(receipt), 32, 8).err().unwrap().to_string(), "no eligible plan");
    let ((_, narrow, _), _) = run(Mode::Search { limit: 2 }, 32, 8).unwrap();
    assert_eq!(narrow, 16);
    assert!(run(Mode::Search { limit: 2 }, 64, 4).err().unwrap().to_string().contains("wrong read width"));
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
            let text = format!("lab::batch({a}); lab::batch({b});");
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
        library.strategy("execution_model(push);").unwrap(),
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
