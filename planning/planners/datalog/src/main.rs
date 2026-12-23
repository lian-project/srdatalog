//! Direct graph replay, checked record export, or joint macro planning.
use cq_cost::{
    artifacts::publish_new,
    export::{CheckInput, consumed_configuration},
    selection::{self, Mode, Pins},
};
use cq_cost_model::record::Target;
use cq_datalog_schedules::{host, relational::Realization};
use cq_lang_datalog_round::{Program, seminaive::source};
use cq_stage::Language;
use proc_macro2::TokenStream;
use quote::ToTokens;
use std::{env, fs, path::Path, rc::Rc};

mod choose;
mod new_provider;

const USAGE: &str = "cq-compile new-provider NAME [--out DIR] [--srdatalog CHECKOUT]
cq-compile --inventory
cq-compile (--source QUERY | --physical PHYSICAL) --graph GRAPH --out FILE [--bind SITE=ARM ...] [--run PROFILE]
  --source: [--emit source|round|rust|plans|pipeline|program] (default round)
  plans, pipeline, program: --compiler-hash sha256:HEX [--target cpu|cpu-par|gpu]
  pipeline, program: [--schedule FILE] [--explore SITE ...] [--max-plans N | --anytime N | --replay-selection FILE]
  --anytime stops after N matching plans; cutoff_after in the selection marks an incomplete search.
            Reads the query's declared evidence; writes the selection JSON to stdout.
            program includes the selected source after the pipeline, for datalog! input.
  All other modes replay exactly; supply every active binding, or --choose to take the first option
  of every other site. It writes the bindings to stdout.
  --run: what QUERY printed with GPU_DATALOG_PROFILE=1. Orders the options of views::strides by cost.";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1).peekable();
    if args.next_if(|key| key == "new-provider").is_some() {
        return new_provider::create(args);
    }
    if args.len() == 1 && args.peek().is_some_and(|key| key == "--inventory") {
        use cq_cost::cost::formula::{native, schedule};
        let compiler = Rc::new(host::compiler()?);
        let library = cq_datalog_schedules::with_compiler(Rc::clone(&compiler))?;
        let inventory = serde_json::json!({
            "compiler": library.vocabulary().collect::<Vec<_>>(),
            "prefix": compiler.stages.paths().map(|p| p.to_token_stream().to_string()).collect::<Vec<_>>(),
            "schedule": schedule::Library::standard()?.vocabulary().collect::<Vec<_>>(),
            "backend": native::library()?.vocabulary().collect::<Vec<_>>(),
        });
        println!("{}", serde_json::to_string_pretty(&inventory)?);
        return Ok(());
    }
    enum Input {
        Datalog(String),
        Physical(String),
    }
    let (mut source, mut graph, mut out) = (None, None, None);
    let (mut emit, mut hash, mut schedule, mut mode) = (None, None, None, None);
    let mut target = None;
    let (mut run, mut choose) = (None, false);
    let mut pins = Pins::default();
    let mut sites = cq_cost::cost::formula::native::Exploration::default();
    while let Some(key) = args.next() {
        if key == "--help" || key == "-h" {
            println!("{USAGE}");
            return Ok(());
        }
        if key == "--choose" {
            choose = true;
            continue;
        }
        let value = args.next().ok_or(USAGE)?;
        match key.as_str() {
            "--source" if source.is_none() => source = Some(Input::Datalog(value)),
            "--physical" if source.is_none() => source = Some(Input::Physical(value)),
            "--emit" if emit.is_none() => emit = Some(value),
            "--graph" if graph.is_none() => graph = Some(value),
            "--out" if out.is_none() => out = Some(value),
            "--bind" => pins.bind(&value)?,
            "--run" if run.is_none() => {
                let parsed = cq_datalog_schedules::strides::Run::parse(&fs::read_to_string(value)?)?;
                run = Some(Rc::new(parsed));
            }
            "--explore" => sites.request(value)?,
            "--compiler-hash" if hash.is_none() => hash = Some(value),
            "--target" if target.is_none() => target = Some(match value.as_str() {
                "cpu" => Target::Cpu,
                "cpu-par" => Target::CpuPar,
                "gpu" => Target::Gpu,
                _ => return Err(USAGE.into()),
            }),
            "--schedule" if schedule.is_none() => schedule = Some(value),
            "--max-plans" if mode.is_none() => mode = Some(Mode::Search { limit: value.parse()? }),
            "--anytime" if mode.is_none() => mode = Some(Mode::Anytime { limit: value.parse()? }),
            "--replay-selection" if mode.is_none() => mode = Some(Mode::Replay(serde_json::from_slice(&fs::read(value)?)?)),
            _ => return Err(format!("unknown, conflicting or duplicate option {key}\n{USAGE}").into()),
        }
    }
    let emit = emit.as_deref();
    let planning = matches!(emit, Some("pipeline" | "program"));
    if (emit == Some("plans") || planning) != hash.is_some()
        || (target.is_some() && hash.is_none())
        || (!planning && (schedule.is_some() || mode.is_some() || !sites.is_empty()))
        || (planning && choose)
    {
        return Err(USAGE.into());
    }
    let path = Path::new(out.as_deref().ok_or(USAGE)?);
    let graph = fs::read_to_string(graph.ok_or(USAGE)?)?;
    let compiler = Rc::new(host::compiler()?);
    let lib = cq_datalog_schedules::with_run(Rc::clone(&compiler), run.clone())?;
    let run = run.as_deref();
    let artifact = match source.ok_or(USAGE)? {
        Input::Datalog(file) if emit == Some("source") => {
            let tokens: TokenStream = fs::read_to_string(file)?.parse()?;
            let plans = lib.search::<_, source::Program, _>((), &graph, || Ok(tokens.clone()))?;
            let program = choose::resolve(plans, pins.into_bindings(), choose, run)?;
            program.check()?;
            program.into_token_stream()
        }
        Input::Datalog(file) if emit == Some("rust") => {
            let tokens: TokenStream = fs::read_to_string(file)?.parse()?;
            let plans = lib.search::<_, syn::Expr, _>((), &graph, || Ok(tokens.clone()))?;
            choose::resolve(plans, pins.into_bindings(), choose, run)?.into_token_stream()
        }
        Input::Datalog(file) if planning || matches!(emit, None | Some("round" | "plans")) => {
            let source = fs::read_to_string(file)?;
            let tokens: TokenStream = source.parse()?;
            let target = target.unwrap_or(Target::Cpu);
            let input = || Ok(tokens.clone());
            let rounds = match target {
                Target::CpuPar => lib
                    .search::<_, cq_datalog_partition::ShardedProgram, _>((), &graph, input)?
                    .then(|tasks| {
                        // The record contains Round, not the enclosing certificate.
                        // Never forget a non-reconstructible wrapper on projection.
                        cq_cost::cost::formula::check_certificate(&tasks)?;
                        Ok(tasks.round)
                    }),
                Target::Cpu | Target::Gpu => lib.search::<_, Program, _>((), &graph, input)?,
            };
            if let Some(hash) = hash {
                let config = consumed_configuration("datalog", hash, target);
                let query = planning.then(|| syn::parse_str::<source::Program>(&source)).transpose()?;
                let inputs = rounds.then(|round| {
                    if emit != Some("program") {
                        return host::export(&compiler, &source, &round, config.clone());
                    }
                    // Only program mode publishes a replacement Source. Keep the
                    // interface and evidence, and let the planner replay all
                    // certified specialization and hoisting from that Source.
                    let recorded = &round.storage.seminaive.strata.source;
                    let authored = source::invariants::erase(&source::views::erase(recorded)?)?;
                    source::check_extension(query.as_ref().unwrap(), &authored)?;
                    host::export(&compiler, &authored.to_token_stream().to_string(), &round, config.clone())
                });
                if emit == Some("plans") {
                    let record = choose::resolve(inputs, pins.into_bindings(), choose, run)?;
                    record.check()?;
                    publish_new(path, record.to_stored()?.as_bytes())?;
                    println!("{}", record.input_hash);
                } else {
                    let mode = mode.unwrap_or(Mode::Search { limit: selection::DEFAULT_MAX_PLANS });
                    let manual = schedule.map(fs::read_to_string).transpose()?.unwrap_or_default();
                    let evidence = query.as_ref().unwrap().declared_evidence.as_ref()
                        .ok_or("planning requires declared_evidence")?;
                    let (planner, strategy) = selection::MacroPlanner::link(
                        target, &evidence.document, None, Default::default(), &manual, sites,
                    )?;
                    let ((plan, input), receipt) = planner.plan_with_input(inputs, strategy, pins, mode)?;
                    if let Some(n) = receipt.cutoff_after {
                        eprintln!("cq-compile: search stopped after {n} matching plans; returning the best checked so far");
                    }
                    let json = serde_json::to_string_pretty(&receipt)?;
                    let mut packet = plan.pipeline;
                    if emit == Some("program") {
                        let mut winner: source::Program = syn::parse_str(&input.source)?;
                        winner.declared_evidence = None;
                        packet.push('\n');
                        packet.push_str(&winner.into_token_stream().to_string());
                    }
                    publish_new(path, packet.as_bytes())?;
                    println!("{json}");
                }
                return Ok(());
            }
            let program = choose::resolve(rounds, pins.into_bindings(), choose, run)?;
            cq_lang_datalog_round::contract::check(&program)?;
            program.into_token_stream()
        }
        Input::Physical(file) if emit.is_none() => {
            let text = fs::read_to_string(file)?;
            let plans = lib.search::<Realization, Realization, _>((), &graph, || {
                let physical = syn::parse_str(&text)?;
                let structures = cq_structure_selection::compile(&physical)?;
                Ok(Realization::new(physical, structures))
            })?;
            let program = choose::resolve(plans, pins.into_bindings(), choose, run)?;
            program.check()?;
            program.into_token_stream()
        }
        _ => return Err(USAGE.into()),
    };
    publish_new(path, artifact.to_string().as_bytes())?;
    Ok(())
}
