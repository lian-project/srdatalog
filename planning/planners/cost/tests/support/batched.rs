//! One-rule vectorization package. No target registry or stock emitter.
use super::{Fixture, evidence, program, width::{Width, size, vectorize}};
use cq_cost::{
    cost::formula::{
        CodegenPlan, Column, LoweringContext, MacroAssembly, PlanDetails, PlanReport, PlanningContext, emit,
        native::{self, Incumbent, Provider},
        schedule::{Decisions, Domain, Library, Request, Requests, RuleProperty, Schedule, Statement},
    },
    selection::{MacroPlanner, Mode, Pins},
};
use cq_cost_model::record::{ExportError, PlannerInput, Result, Target};
use cq_schedule::{contract::Pass, symbolic::Search};
use cq_schedule_graph::Backend;
use cq_stage::Invocation;
use quote::ToTokens;
use std::rc::Rc;

struct Batched;

struct Batches {
    width: usize,
}

impl PlanReport for Batches {
    const COLUMNS: &'static [Column<Self>] = &[("batch_width", |b| &b.width)];

    fn tuning(requests: &Requests) -> Result<PlanDetails> {
        match requests.get::<LaneLimit>() {
            Some(limit) => PlanDetails::new(*limit),
            None => Ok(PlanDetails::default()),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct LaneLimit(usize);

impl PlanReport for LaneLimit {
    const COLUMNS: &'static [Column<Self>] = &[("lane_limit", |limit| &limit.0)];
}

impl Domain for LaneLimit {
    type Key = ();
    type Value = usize;
    const LOWER: Option<fn(&mut Requests, (), usize) -> Result<()>> = Some(|requests, (), n| {
        requests.require::<Self>().0 = n;
        Ok(())
    });

    fn meet(left: &usize, right: usize) -> Result<usize> { Ok(right.min(*left)) }
}

impl Request for LaneLimit {
    type Output = CodegenPlan;

    fn validate(&self, _: &PlannerInput) -> Result<()> {
        if self.0 < 8 { return Err(ExportError("no batch fits".into())); }
        Ok(())
    }

    fn check(&self, output: &CodegenPlan) -> Result<()> {
        if !Width::selected(output, 0).is_some_and(|n| n <= self.0) {
            return Err(ExportError("emitted batch exceeds lane limit".into()));
        }
        Ok(())
    }
}

impl Provider for Batched {
    fn check_input(input: &PlannerInput) -> Result<()> {
        if input.configuration.target != Target::Cpu || input.holes.len() != 1 {
            return Err(ExportError("expected one CPU join".into()));
        }
        Ok(())
    }

    fn check_incumbent(record: Incumbent<'_>) -> Result<()> {
        record.reconstruct(|actual, restored| {
            if actual != restored { return Err(ExportError("cannot replay this recording".into())); }
            Ok(())
        })
    }

    fn select(env: &PlanningContext<'_, '_>) -> Result<usize> {
        Ok(env.constraints().variants.get(&0).and_then(|row| row.get::<Width>()).copied().unwrap_or(8))
    }

    fn validate(env: &PlanningContext<'_, '_>, width: &usize) -> Result<()> {
        if !matches!(width, 8 | 32) || env.planned.storage.seminaive.variants.len() != 1 {
            return Err(ExportError("invalid batch plan".into()));
        }
        Ok(())
    }
}

impl Backend for Batched {
    type Error = ExportError;
    type Context<'a> = LoweringContext<'a>;
    type Goal = ();
    type Plan = usize;
    type Program = Invocation;
    type Output = CodegenPlan;
    const GOAL: () = ();
    const GRAPH: &'static str = "fn(n) { op <- batch(n); return op; }";

    fn check(op: &Invocation, width: &usize) -> Result<()> {
        if op.to_token_stream().to_string() != vectorize(*width).to_token_stream().to_string() {
            return Err(ExportError("wrong vectorization pass".into()));
        }
        Ok(())
    }

    fn emit(env: &LoweringContext<'_>, width: usize, op: Invocation) -> Result<CodegenPlan> {
        let mut assembly = emit::common(env)?;
        assembly.program_mut().cq.as_mut().unwrap().stage = Some(op);
        assembly.bind(Batches { width }, |selected, output, _| {
            let stage = output.queue(0).and_then(|q| q.stage.as_ref())
                .ok_or_else(|| ExportError("missing batch stage".into()))?;
            Batched::check(stage, &selected.width)
        })
    }
}

fn operations() -> Result<Library> {
    let mut lib = Library::default();
    lib.pass("batch", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        Ok(|_: &(), _: &mut Decisions| {
            Ok(Pass::<Rc<usize>, Invocation, (), ExportError>::checked(
                |_, width| Ok(**width),
                |width, _| Ok(vectorize(*width)),
                |_, width, op| Batched::check(op, width),
            ))
        })
    })?;
    Ok(lib)
}

fn rules() -> Result<Library> {
    let mut lib = Library::default();
    lib.rule_property::<Width>(None)?;
    lib.define("limit_lanes", |_, args| {
        let n = syn::parse2::<syn::LitInt>(args)?.base10_parse()?;
        Ok(Statement::global::<LaneLimit>((), n))
    })?;
    for (name, width) in [("narrow", 8), ("widen", 32)] {
        lib.define(name, move |_, args| {
            syn::parse2::<syn::parse::Nothing>(args)?;
            Ok(Statement::edit::<MacroAssembly>(move |_, ids, plan| {
                for &id in ids { plan.rule_pipeline(id).stage = Some(vectorize(width)); }
                Ok(())
            }))
        })?;
    }
    Ok(lib)
}

#[test]
fn private_macro_round_trips_the_selected_order_and_rejects_a_conflicting_edit() {
    let files = Fixture::new();
    let facts = evidence(&files);
    let input = program(&facts);
    let package = native::Package {
        provider: native::register::<Batched>(), rules, operations,
        print: |p| {
            p.global(|_, plan, out| {
                if let Some(limit) = plan.tuning.details.get::<LaneLimit>() {
                    out.push(format_args!("limit_lanes({})", limit.0));
                }
                Ok(())
            });
            p.rule(|rule, out| {
                let batches = rule.plan.details.get::<Batches>()
                    .ok_or_else(|| ExportError("expected batch decisions".into()))?;
                out.require("width", batches.width);
                Ok(())
            });
        },
    };
    let run = |source: &str, mode| {
        let (planner, manual) = MacroPlanner::link(package, &facts, None, Default::default(), source, Default::default())?;
        planner.plan_exports(Search::pure(input.clone()), manual, Pins::default(), mode)
    };
    let search = || Mode::Search { limit: 2 };
    let source = "drive <- {r, s}; require width == 32; limit_lanes(32); limit_lanes(64); match drive {
        r => { require join_order == [R, S]; }
        s => { require join_order == [S, R]; }
    }";
    let (plan, saved) = run(source, search()).unwrap();
    assert_eq!(size(&plan), 32);
    let json = serde_json::to_value(&plan).unwrap();
    assert_eq!(json["batch_width"], 32);
    assert_eq!(json["tuning"]["lane_limit"], 32);
    for key in ["sweep", "ratios", "host_rates"] {
        assert!(json["tuning"].get(key).is_none(), "foreign request field: {key}");
    }
    for key in ["serial", "parallel", "maintenance", "scheduling"] {
        assert!(json.get(key).is_none(), "foreign report field: {key}");
    }
    let recipe: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&plan.pipeline).unwrap();
    let round = cq_datalog_configuration::compile_round(
        &recipe.resolve_entry(false).unwrap(), input.source.parse().unwrap(),
    ).unwrap();
    assert_eq!(round.storage.seminaive.variants[0].order, plan.tuning.constraints.join_orders[&0]);
    let replay = run(source, Mode::Replay(saved)).unwrap().0;
    assert_eq!(replay.pipeline, plan.pipeline);
    assert_eq!(replay.details.get::<Batches>().unwrap().width, 32);
    let text = package.schedule(&input, &plan).unwrap();
    let edited = run(&text, search()).unwrap().0;
    assert_eq!(edited.pipeline, plan.pipeline);
    for output in [replay, edited] {
        assert_eq!(output.tuning.details.get::<LaneLimit>().unwrap().0, 32);
    }
    let conflict = run("require width == 32; limit_lanes(8);", search()).err().unwrap();
    assert!(conflict.to_string().contains("exceeds lane limit"), "{conflict}");
    let mut requests = Requests::default();
    requests.require::<LaneLimit>().0 = 4;
    let invalid = Schedule::from_requests(&input, requests).err().unwrap();
    assert!(invalid.to_string().contains("no batch fits"), "{invalid}");
    let error = run("require width == 32; narrow;", search()).err().unwrap();
    assert!(error.to_string().contains("width constraint"), "{error}");

    // No width request at all: only the provider knows the chosen width.
    // Check the final override, not the unchanged fallback or an intermediate edit.
    let (_, automatic) = run("", search()).unwrap();
    for mode in [search(), Mode::Replay(automatic)] {
        let error = run("widen;", mode).err().unwrap();
        assert!(error.to_string().contains("wrong vectorization pass"), "{error}");
    }
    let (repaired, receipt) = run("widen; narrow;", search()).unwrap();
    let (restored, _) = run("widen; narrow;", Mode::Replay(receipt)).unwrap();
    assert_eq!(repaired.pipeline, restored.pipeline);
    let recipe: cq_datalog_configuration::DatalogConfiguration = syn::parse_str(&restored.pipeline).unwrap();
    let round = cq_datalog_configuration::compile_round(
        &recipe.resolve_entry(false).unwrap(), input.source.parse().unwrap(),
    ).unwrap();
    let expected = vectorize(8).to_token_stream().to_string();
    assert!(round.holes[0].pipeline.passes.iter().any(|op| op.to_token_stream().to_string() == expected));
}

#[test]
fn report_columns_cannot_shadow_the_pipeline_or_each_other() {
    struct Shadow(usize);
    impl PlanReport for Shadow {
        const COLUMNS: &'static [Column<Self>] = &[("pipeline", |s| &s.0)];
    }
    struct Duplicate(usize, usize);
    impl PlanReport for Duplicate {
        const COLUMNS: &'static [Column<Self>] = &[("n", |d| &d.0), ("n", |d| &d.1)];
    }
    assert!(PlanDetails::new(Shadow(8)).is_err());
    assert!(PlanDetails::new(Duplicate(8, 32)).is_err());
}
