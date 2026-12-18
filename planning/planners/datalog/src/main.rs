//! Direct graph replay, checked record export, or joint macro planning.
use cq_cost::{
    artifacts::publish_new,
    export::{CheckInput, consumed_configuration},
    selection::{self, Mode, Pins},
};
use cq_cost_model::record::Target;
use cq_datalog_schedules::{host, relational::Realization};
use cq_lang_datalog_round::{Program, incremental::source};
use cq_stage::Language;
use proc_macro2::TokenStream;
use quote::ToTokens;
use std::{env, fs, path::Path, rc::Rc};

mod new_provider;

const USAGE: &str = "cq-compile new-provider NAME [--out DIR] [--srdatalog CHECKOUT]
cq-compile --inventory
cq-compile (--source QUERY | --physical PHYSICAL) --graph GRAPH --out FILE [--bind SITE=ARM ...]
  --source: [--emit round|rust|plans|pipeline] (default round)
  plans, pipeline: --compiler-hash sha256:HEX [--target cpu|cpu-par|gpu]
  pipeline: [--schedule FILE] [--explore SITE ...] [--max-plans N | --replay-selection FILE]
            Reads the query's declared evidence; writes the selection JSON to stdout.
  All other modes replay exactly; supply every active binding.";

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
    let (mut emit, mut hash, mut schedule, mut limit, mut replay) = (None, None, None, None, None);
    let mut target = None;
    let mut pins = Pins::default();
    let mut sites = cq_cost::cost::formula::native::Exploration::default();
    while let Some(key) = args.next() {
        if key == "--help" || key == "-h" {
            println!("{USAGE}");
            return Ok(());
        }
        let value = args.next().ok_or(USAGE)?;
        match key.as_str() {
            "--source" if source.is_none() => source = Some(Input::Datalog(value)),
            "--physical" if source.is_none() => source = Some(Input::Physical(value)),
            "--emit" if emit.is_none() => emit = Some(value),
            "--graph" if graph.is_none() => graph = Some(value),
            "--out" if out.is_none() => out = Some(value),
            "--bind" => pins.bind(&value)?,
            "--explore" => sites.request(value)?,
            "--compiler-hash" if hash.is_none() => hash = Some(value),
            "--target" if target.is_none() => target = Some(match value.as_str() {
                "cpu" => Target::Cpu,
                "cpu-par" => Target::CpuPar,
                "gpu" => Target::Gpu,
                _ => return Err(USAGE.into()),
            }),
            "--schedule" if schedule.is_none() => schedule = Some(value),
            "--max-plans" if limit.is_none() && replay.is_none() => limit = Some(value.parse()?),
            "--replay-selection" if replay.is_none() && limit.is_none() => replay = Some(value),
            _ => return Err(format!("unknown, conflicting or duplicate option {key}\n{USAGE}").into()),
        }
    }
    let emit = emit.as_deref();
    if matches!(emit, Some("plans" | "pipeline")) != hash.is_some()
        || (target.is_some() && hash.is_none())
        || (emit != Some("pipeline") && (schedule.is_some() || limit.is_some() || replay.is_some() || !sites.is_empty()))
    {
        return Err(USAGE.into());
    }
    let path = Path::new(out.as_deref().ok_or(USAGE)?);
    let graph = fs::read_to_string(graph.ok_or(USAGE)?)?;
    let compiler = Rc::new(host::compiler()?);
    let lib = cq_datalog_schedules::with_compiler(Rc::clone(&compiler))?;
    let artifact = match source.ok_or(USAGE)? {
        Input::Datalog(file) if emit == Some("rust") => {
            let tokens: TokenStream = fs::read_to_string(file)?.parse()?;
            lib.search::<_, syn::Expr, _>((), &graph, || Ok(tokens.clone()))?
                .replay(&pins.into_bindings())?
                .into_token_stream()
        }
        Input::Datalog(file) if matches!(emit, None | Some("round" | "plans" | "pipeline")) => {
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
                let inputs = rounds.then(|round| host::export(&compiler, &source, &round, config.clone()));
                if emit == Some("plans") {
                    let record = inputs.replay(&pins.into_bindings())?;
                    record.check()?;
                    publish_new(path, record.to_stored()?.as_bytes())?;
                    println!("{}", record.input_hash);
                } else {
                    let mode = match replay {
                        Some(file) => Mode::Replay(serde_json::from_slice(&fs::read(file)?)?),
                        None => Mode::Search { limit: limit.unwrap_or(selection::DEFAULT_MAX_PLANS) },
                    };
                    let manual = schedule.map(fs::read_to_string).transpose()?.unwrap_or_default();
                    let query: source::Program = syn::parse_str(&source)?;
                    let evidence = query.declared_evidence.ok_or("pipeline requires declared_evidence")?;
                    let (planner, strategy) = selection::MacroPlanner::link(
                        target, &evidence.document, None, Default::default(), &manual, sites,
                    )?;
                    let (plan, receipt) = planner.plan_exports(inputs, strategy, pins, mode)?;
                    let json = serde_json::to_string_pretty(&receipt)?;
                    publish_new(path, plan.pipeline.as_bytes())?;
                    println!("{json}");
                }
                return Ok(());
            }
            let program = rounds.replay(&pins.into_bindings())?;
            cq_lang_datalog_round::contract::check(&program)?;
            program.into_token_stream()
        }
        Input::Physical(file) if emit.is_none() => {
            let text = fs::read_to_string(file)?;
            let program = lib
                .search::<Realization, Realization, _>((), &graph, || {
                    let physical = syn::parse_str(&text)?;
                    let structures = cq_structure_selection::compile(&physical)?;
                    Ok(Realization::new(physical, structures))
                })?
                .replay(&pins.into_bindings())?;
            program.check()?;
            program.into_token_stream()
        }
        _ => return Err(USAGE.into()),
    };
    publish_new(path, artifact.to_string().as_bytes())?;
    Ok(())
}
