//! File acquisition belongs to this explicit front end, never a compiler printer.
use cq_cost::{cost, export::{self, CheckInput}};
use cq_cost_model::record::{self, Configuration, Target};
use std::collections::BTreeMap;
use cq_cost::artifacts::publish;
use std::path::Path;

use cq_cost::selection::{self, Mode, DEFAULT_MAX_PLANS};

const USAGE: &str = "cq-cost export --language cq|datalog --source INPUT --compiler-hash sha256:HEX --out plans.json\n  [--target cpu|cpu-par|gpu]                            (default cpu)\n  [--plan-options 'order(...)']                        (CPU CQ compilation only)\n  [--cq NORMAL.cq --vo CHECKED.vo]                      (consumed backend-neutral CQ)\n  [--round CHECKED.round --cq HOLE0.cq --vo HOLE0.vo ...] (consumed target Datalog)\n\nEach consumed valuation requires its separately recorded normalized CQ, in the\nsame hole order. Without checked records, compile the common CPU route once\nusing the production parsers/passes. Non-CPU targets require consumed records.\nCQ VO is backend-neutral; Datalog targets must agree with recorded device,\nbatch and parallel execution facts. No dataset is opened and no cost/advice is\ngenerated. Evidence is the source's separate declared_evidence attachment, not\nplan evidence. The compiler hash is the caller's build identity; retain\ninput_hash and full Identity for later check_against. A self-hash is not\nauthentication.";

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

fn run() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let Some(command) = args.next() else { return Err(USAGE.into()); };
    if command == "--help" || command == "-h" {
        println!("cq-cost factorized_storage --requests products.jsonl --out storage.jsonl\n  Rank key factorizations by bytes saved from aligned product counts. Timing requires paired observations. No compiler directives are emitted.");
        println!("cq-cost compare --plans plans.json --runs campaign.json --out chosen.json --candidate incumbent.rs --candidate generated.rs ...\n  Compare complete same-input pipelines, incumbent first. Costs are per-program median elapsed ns.");
        println!("{USAGE}\n\ncq-cost check --plans plans.json\ncq-cost advise --plans plans.json --evidence evidence.json --target cpu|cpu-par|gpu --out costs.json --advice orders.dl\n  [--partial-reads rows|distinct]                      (default rows: a sub-atom read visits one frame per row;\n                                                         distinct declares that the adopting target enumerates each key once)\n  [--phased N]                                         (default 1: the most occurrences a candidate reads in phases;\n                                                         0 searches atom orders only)\ncq-cost bound --plans plans.json --evidence evidence.json --out bounds.json\n  Structural upper bounds of every derived Datalog relation from exact input facts; a worst case, not an estimate.");
        println!("cq-cost profile --plans plans.json --evidence evidence.json [--observed observed.json] [--calibrated facts.json] --out profile.json [--into profile0.json]\n  Add one example to a profile: what a completed run produced, beside the structural bounds of the same dataset.\n  --calibrated: the degree facts that run measured (the facts a calibrated run writes); advise --profile carries\n  them to a dataset it holds none of and plans its variable orders from them.\ncq-cost advise ... --profile profile.json\n  Read derived relations the evidence does not bind through estimates: this dataset's structural bound times the\n  profile's median observed/bound ratio. Decisions that rest on an estimate are marked predicted.");
        println!("cq-cost orders --plans plans.json --evidence facts.json [--advice orders.dl] [--requests requests.json]\n  Plan every rule as a variable order from the evidence's degree facts and print the directives production accepts;\n  --requests lists the degree facts planning this program asks for (a calibrated run collects them).");
        println!("cq-cost plan --plans plans.json --evidence evidence.json [--profile history.json] [--schedule strategy.dl] [--save-schedule selected.dl] --out decisions.json --pipeline pipeline.rs\n  --save-schedule writes editable rule execution plans for --schedule.\n  Replay pipeline.rs with the authored Source.\n  Example schedule: rule(Transitive) {{ delta(Reach@1) {{ require execution_model == push; }} }}");
        println!("  With --schedule or --explore SITE: [--bind SITE=ARM ...] [--max-plans N | --anytime N | --replay-selection FILE] [--save-selection FILE]\n  Repeat --explore for provider families, e.g. --explore delivery:0 --bind delivery:0=push.\n  Exhaustive search is limited to 64 plans by default. --anytime stops after N matching plans and reports a cutoff even at an exact fit. Exact replay checks input and pipeline identities.");
        return Ok(());
    }
    if command == "check" {
        if args.next().as_deref() != Some("--plans") {
            return Err("usage: cq-cost check --plans plans.json".into());
        }
        let path = args.next().ok_or("missing --plans path")?;
        if args.next().is_some() {
            return Err("unexpected check option".into());
        }
        let record = record::from_stored(&std::fs::read_to_string(path)?)?;
        record.check()?;
        println!("{}", record.input_hash);
        return Ok(());
    }
    if command == "compare" { return compare(args); }
    if command == "factorized_storage" { return factorized_storage(args); }
    if command == "advise" || command == "plan" { return advise(args, command == "plan"); }
    if command == "bound" { return bound(args); }
    if command == "profile" { return profile(args); }
    if command == "orders" { return orders(args); }
    if command != "export" { return Err(format!("expected export, check, compare, factorized_storage, advise, plan, orders, bound or profile\n{USAGE}").into()); }
    let mut flags = BTreeMap::new();
    let mut vos = Vec::new();
    let mut cqs = Vec::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--language" | "--target" | "--source" | "--compiler-hash" | "--out" | "--plan-options" | "--round" | "--cq" | "--vo") {
            return Err(format!("unknown export option {flag}").into());
        }
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flag == "--vo" { vos.push(value); }
        else if flag == "--cq" { cqs.push(value); }
        else if flags.insert(flag.clone(), value).is_some() { return Err(format!("duplicate {flag}").into()); }
    }
    let required = |flag: &str| -> Result<&str> {
        flags.get(flag).map(String::as_str).ok_or_else(|| format!("missing {flag}\n{USAGE}").into())
    };
    let language = required("--language")?;
    let target = match flags.get("--target").map(String::as_str).unwrap_or("cpu") {
        "cpu" => Target::Cpu,
        "cpu-par" => Target::CpuPar,
        "gpu" => Target::Gpu,
        _ => return Err("--target must be cpu, cpu-par or gpu".into()),
    };
    let source = std::fs::read_to_string(required("--source")?)?;
    let compiler_hash = required("--compiler-hash")?.to_owned();
    let out = required("--out")?;
    let options_text = flags.get("--plan-options").map(String::as_str).unwrap_or("");
    if cqs.len() != vos.len() { return Err("each --vo requires one separately recorded --cq".into()); }
    let plans = cqs.iter().zip(&vos).map(|(cq, vo)| -> Result<_> {
        let normal = syn::parse_str(&std::fs::read_to_string(cq)?)?;
        let valuation = syn::parse::Parser::parse_str(
            |input: syn::parse::ParseStream| cq_lang_vo::Program::parse(input, &normal),
            &std::fs::read_to_string(vo)?,
        )?;
        Ok((normal, valuation))
    }).collect::<Result<Vec<_>>>()?;
    let consumed = !plans.is_empty() || flags.contains_key("--round");
    if consumed && flags.contains_key("--plan-options") {
        return Err("consumed records cannot also request a new plan".into());
    }
    let configuration = if consumed {
        export::consumed_configuration(language, compiler_hash, target)
    } else {
        Configuration {
            compiler_hash, target,
            invocation: format!("cq-cost export {language}: production CPU default route; plan({options_text})"),
        }
    };
    let record = match language {
        "cq" => {
            if flags.contains_key("--round") { return Err("--round is Datalog-only".into()); }
            if consumed {
                if plans.len() != 1 { return Err("CQ export requires exactly one --vo".into()); }
                export::export_cq(&source, &plans[0].0, &plans[0].1, configuration)?
            } else {
                let options = syn::parse_str(options_text)?;
                export::compile_cq(&source, &options, configuration)?
            }
        }
        "datalog" => {
            if flags.contains_key("--plan-options") { return Err("Datalog advice must be supplied in consumed checked records".into()); }
            if consumed {
                let path = required("--round")?;
                let round = syn::parse_str(&std::fs::read_to_string(path)?)?;
                export::export_datalog(&source, &round, &plans, configuration)?
            } else {
                export::compile_datalog(&source, configuration)?
            }
        }
        _ => return Err("--language must be cq or datalog".into()),
    };
    // Validate completely in memory before opening the output. Rename publishes
    // either the complete document or nothing, even after an interrupted write.
    record.check()?;
    let json = record.to_stored()?;
    publish(Path::new(out), json.as_bytes())?;
    println!("{}", record.input_hash);
    Ok(())
}

fn factorized_storage(mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if !matches!(flag.as_str(), "--requests" | "--out") || flags.insert(flag.clone(), value).is_some() {
            return Err(format!("unknown or duplicate option {flag}").into());
        }
    }
    let requests = std::fs::read_to_string(flags.get("--requests").ok_or("missing --requests")?)?;
    let out = Path::new(flags.get("--out").ok_or("missing --out")?);
    let mut bytes = Vec::new();
    for (i, line) in requests.lines().enumerate() {
        let plan = cq_cost_model::factorized_storage::analyze_line(line)
            .map_err(|e| format!("factorized_storage request {}: {e}", i + 1))?;
        if i != 0 { bytes.push(b'\n'); }
        serde_json::to_writer(&mut bytes, &plan)?;
    }
    if bytes.is_empty() { return Err("missing factorized storage requests".into()); }
    cq_cost::artifacts::publish_new(out, &bytes)?;
    Ok(())
}

fn compare(mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut candidates = Vec::new();
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flag == "--candidate" {
            candidates.push(std::fs::read_to_string(value)?);
        } else if !matches!(flag.as_str(), "--plans" | "--runs" | "--out")
            || flags.insert(flag.clone(), value).is_some() {
            return Err(format!("unknown or duplicate option {flag}").into());
        }
    }
    let required = |key: &str| flags.get(key).ok_or_else(|| format!("missing {key}"));
    let input = record::from_stored(&std::fs::read_to_string(required("--plans")?)?)?;
    let campaign = serde_json::from_slice(&std::fs::read(required("--runs")?)?)?;
    let chosen = cost::formula::feedback::select(&input, &candidates, campaign)?;
    cq_cost::artifacts::publish_new(Path::new(required("--out")?), &serde_json::to_vec_pretty(&chosen)?)?;
    println!("selected={} pipeline={}", chosen.report.selected, chosen.pipeline_hash);
    Ok(())
}

fn advise(mut args: impl Iterator<Item = String>, emit_plan: bool) -> Result<()> {
    let mut flags = BTreeMap::new();
    let mut sites = cost::formula::native::Exploration::default();
    let mut pins = selection::Pins::default();
    while let Some(flag) = args.next() {
        if emit_plan && flag == "--explore" {
            sites.request(args.next().ok_or("missing SITE for --explore")?)?;
            continue;
        }
        if emit_plan && flag == "--bind" {
            let value = args.next().ok_or("missing SITE=ARM for --bind")?;
            pins.bind(&value)?;
            continue;
        }
        if !matches!(flag.as_str(), "--plans" | "--evidence" | "--out" | "--expected-input-hash" | "--partial-reads" | "--phased" | "--profile")
            && !(if emit_plan { matches!(flag.as_str(), "--pipeline" | "--schedule" | "--save-schedule" | "--save-selection" | "--replay-selection" | "--max-plans" | "--anytime") } else { matches!(flag.as_str(), "--advice" | "--target") }) {
            return Err(format!("unknown planning option {flag}").into());
        }
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flags.insert(flag.clone(), value).is_some() { return Err(format!("duplicate {flag}").into()); }
    }
    let required = |flag: &str| -> Result<&str> {
        flags.get(flag).map(String::as_str).ok_or_else(|| format!("missing {flag}").into())
    };
    let searching = flags.contains_key("--schedule") || !sites.is_empty();
    pins.validate(searching)?;
    if !searching
        && ["--save-selection", "--replay-selection", "--max-plans", "--anytime"].iter().any(|k| flags.contains_key(*k)) {
        return Err("selection options require --schedule".into());
    }
    if ["--replay-selection", "--max-plans", "--anytime"].into_iter().filter(|k| flags.contains_key(*k)).count() > 1 {
        return Err("--max-plans, --anytime and --replay-selection are mutually exclusive".into());
    }
    // analyze establishes the complete compiler-record contract once.
    let input = record::from_stored(&std::fs::read_to_string(required("--plans")?)?)?;
    if flags.get("--expected-input-hash").is_some_and(|hash| hash != &input.input_hash) {
        return Err("planner input differs from --expected-input-hash".into());
    }
    let evidence = cq_evidence::parse_bytes(&std::fs::read(required("--evidence")?)?)?;
    let output = Path::new(required("--out")?);
    let advice = Path::new(required(if emit_plan { "--pipeline" } else { "--advice" })?);
    let identity = |path: &Path| -> Result<std::path::PathBuf> {
        if path.exists() { return Ok(path.canonicalize()?); }
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        Ok(parent.canonicalize()?.join(path.file_name().ok_or("output must name a file")?))
    };
    let mut outputs = vec![identity(output)?, identity(advice)?];
    if outputs[0] == outputs[1] { return Err("report and advice need distinct output paths".into()); }
    for flag in ["--save-selection", "--save-schedule"] {
        let Some(path) = flags.get(flag) else { continue };
        let path = identity(Path::new(path))?;
        if outputs.contains(&path) { return Err(format!("{flag} needs a distinct output path").into()); }
        outputs.push(path);
    }
    for flag in ["--plans", "--evidence", "--profile", "--schedule", "--replay-selection"] {
        if flags.contains_key(flag) && outputs.contains(&Path::new(required(flag)?).canonicalize()?) {
            return Err("advice output would overwrite an input".into());
        }
    }
    let mut space = cq_cost_model::Space::default();
    if let Some(policy) = flags.get("--partial-reads") { space.partial_reads = policy.parse()?; }
    if let Some(bound) = flags.get("--phased") {
        space.phased = bound.parse().map_err(|_| "--phased takes a count of occurrences")?;
    }
    let profile = flags.get("--profile").map(|path| -> Result<cq_cost_model::estimate::Profile> {
        Ok(serde_json::from_slice(&std::fs::read(path)?)?)
    }).transpose()?;
    if emit_plan {
        let source = flags.get("--schedule").map(std::fs::read_to_string)
            .transpose()?.unwrap_or_default();
        let mode = match flags.get("--replay-selection") {
            Some(path) => Mode::Replay(serde_json::from_slice(&std::fs::read(path)?)?),
            None if flags.contains_key("--anytime") => Mode::Anytime { limit: required("--anytime")?.parse()? },
            None => Mode::Search {
                limit: flags.get("--max-plans").map_or(Ok(DEFAULT_MAX_PLANS), |n| n.parse())?,
            },
        };
        let (planner, manual) = selection::MacroPlanner::link(
            input.configuration.target, &evidence, profile.as_ref(), space, &source, sites,
        )?;
        let (result, receipt) = planner.plan(&input, manual, pins, mode)?;
        if let Some(n) = receipt.cutoff_after {
            eprintln!("cq-cost: search stopped after {n} matching plans; returning the best checked so far");
        }
        if let Some(path) = flags.get("--save-selection") {
            publish(Path::new(path), &serde_json::to_vec_pretty(&receipt)?)?;
        }
        if let Some(path) = flags.get("--save-schedule") {
            let source = cost::formula::native::schedule(&input, &result)?;
            publish(Path::new(path), source.as_bytes())?;
        }
        publish(output, &serde_json::to_vec_pretty(&result)?)?;
        publish(advice, result.pipeline.as_bytes())?;
        return Ok(());
    }
    let report = match profile {
        Some(profile) => cost::analyze_predicted(&input, &evidence, required("--target")?, space, &profile)?,
        None => cost::analyze_with(&input, &evidence, required("--target")?, space)?,
    };
    let json = serde_json::to_vec_pretty(&report)?;
    publish(output, &json)?;
    publish(advice, report.advice.as_bytes())?;
    let changed = report.holes.iter().filter(|hole| hole.decision == cq_cost_model::Decision::Changed).count();
    let unknown = report.holes.iter().filter(|hole| hole.decision == cq_cost_model::Decision::Unknown).count();
    let predicted = report.holes.iter().filter(|hole| hole.basis == cq_cost_model::Basis::Predicted).count();
    let measured = report.holes.iter().filter(|hole| hole.basis == cq_cost_model::Basis::Measured).count();
    println!("dataset={} holes={} changed={changed} unknown={unknown} predicted={predicted} measured={measured}", report.dataset_hash, report.holes.len());
    if !report.missing_relations.is_empty() {
        println!("missing estimate inputs: {}", report.missing_relations.iter().map(String::as_str).collect::<Vec<_>>().join("; "));
    }
    Ok(())
}

/// `cq-cost orders`: plan every rule as a variable order from the degree
/// facts of the evidence, or list the facts planning asks for.
fn orders(mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--plans" | "--evidence" | "--target" | "--advice" | "--requests") {
            return Err(format!("unknown orders option {flag}").into());
        }
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flags.insert(flag.clone(), value).is_some() { return Err(format!("duplicate {flag}").into()); }
    }
    let required = |flag: &str| -> Result<&str> {
        flags.get(flag).map(String::as_str).ok_or_else(|| format!("missing {flag}").into())
    };
    let input = record::from_stored(&std::fs::read_to_string(required("--plans")?)?)?;
    let evidence = cq_evidence::parse_bytes(&std::fs::read(required("--evidence")?)?)?;
    let planner = cq_cost_model::variables::Planner::new(&input, &evidence)?;
    if let Some(path) = flags.get("--requests") {
        let requests = planner.requests()?;
        publish(Path::new(path), &serde_json::to_vec_pretty(&requests)?)?;
        println!("requests={}", requests.len());
    }
    if let Some(path) = flags.get("--advice") {
        use quote::ToTokens;
        let advised = cost::advice::advise(&planner, required("--target")?)?;
        let text: String = advised.plans.iter().map(|plan| cost::advice::AdviceList(vec![plan.clone()]).to_token_stream().to_string() + "\n").collect();
        publish(Path::new(path), text.as_bytes())?;
        for (hole, reason) in &advised.rejected { eprintln!("hole {hole} keeps its own order: {reason}"); }
        println!("dataset={} adopted={} rejected={}", evidence.dataset.hash, advised.adopted.len(), advised.rejected.len());
    }
    if !flags.contains_key("--requests") && !flags.contains_key("--advice") { return Err("orders needs --advice or --requests".into()); }
    Ok(())
}

fn bound(mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--plans" | "--evidence" | "--out") {
            return Err(format!("unknown bound option {flag}").into());
        }
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flags.insert(flag.clone(), value).is_some() { return Err(format!("duplicate {flag}").into()); }
    }
    let required = |flag: &str| -> Result<&str> {
        flags.get(flag).map(String::as_str).ok_or_else(|| format!("missing {flag}").into())
    };
    let input = record::from_stored(&std::fs::read_to_string(required("--plans")?)?)?;
    let evidence = cq_evidence::parse_bytes(&std::fs::read(required("--evidence")?)?)?;
    let output = Path::new(required("--out")?);
    for flag in ["--plans", "--evidence"] {
        if output.exists() && output.canonicalize()? == Path::new(required(flag)?).canonicalize()? {
            return Err("bound output would overwrite an input".into());
        }
    }
    let report = cost::inferred::analyze(&input, &evidence)?;
    publish(output, &serde_json::to_vec_pretty(&report)?)?;
    let unknown = report.relations.iter().filter(|relation| relation.rows.is_none()).count();
    println!("dataset={} derived={} unknown={unknown}", report.dataset_hash, report.relations.len());
    Ok(())
}

fn profile(mut args: impl Iterator<Item = String>) -> Result<()> {
    use cq_cost_model::estimate;
    let mut flags = BTreeMap::new();
    while let Some(flag) = args.next() {
        if !matches!(flag.as_str(), "--plans" | "--evidence" | "--observed" | "--calibrated" | "--out" | "--into") {
            return Err(format!("unknown profile option {flag}").into());
        }
        let value = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
        if flags.insert(flag.clone(), value).is_some() { return Err(format!("duplicate {flag}").into()); }
    }
    let required = |flag: &str| -> Result<&str> {
        flags.get(flag).map(String::as_str).ok_or_else(|| format!("missing {flag}").into())
    };
    let input = record::from_stored(&std::fs::read_to_string(required("--plans")?)?)?;
    let evidence = cq_evidence::parse_bytes(&std::fs::read(required("--evidence")?)?)?;
    if !flags.contains_key("--observed") && !flags.contains_key("--calibrated") { return Err("profile needs --observed or --calibrated".into()); }
    // An example of degree facts alone observes no relation.
    let observed: estimate::Observed = match flags.get("--observed") {
        Some(path) => serde_json::from_slice(&std::fs::read(path)?)?,
        None => estimate::Observed { schema: estimate::OBSERVED_SCHEMA.into(), program_hash: input.identity.program_hash.clone(),
            dataset_hash: evidence.dataset.hash.clone(), relations: BTreeMap::new() },
    };
    let mut profile = match flags.get("--into") {
        Some(path) => serde_json::from_slice(&std::fs::read(path)?)?,
        None => estimate::Profile::new(input.identity.program_hash.clone()),
    };
    if profile.program_hash != input.identity.program_hash { return Err("the profile is of another program".into()); }
    let mut example = cost::estimate::example(&input, &evidence, &observed)?;
    if let Some(path) = flags.get("--calibrated") {
        example = estimate::with_degrees(example, &cq_evidence::parse_bytes(&std::fs::read(path)?)?)?;
    }
    let (relations, degrees) = (example.relations.len(), example.degrees.len());
    profile.add(example);
    publish(Path::new(required("--out")?), &serde_json::to_vec_pretty(&profile)?)?;
    println!("dataset={} relations={relations} degrees={degrees} examples={}", evidence.dataset.hash, profile.examples.len());
    Ok(())
}


fn main() {
    if let Err(error) = run() {
        eprintln!("cq-cost: {error}");
        std::process::exit(1);
    }
}
