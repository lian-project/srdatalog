//! The stock macro ABI. No candidate search or pricing takes place here.
use super::{
    CodegenPlan, DatalogConfiguration, LoweringContext, ParallelPlan, Result, error,
    native::{GpuPlan, GpuProgram, ParallelProgram, SerialPlans, SerialProgram},
    round,
};
use cq_datalog_configuration::passes;
use cq_stage::route::Route;
use cq_syntax::symbol_name;
use quote::quote;

fn common(env: &LoweringContext<'_>) -> Result<CodegenPlan> {
    let mut source: round::incremental::source::Program = syn::parse_str(env.source)?;
    source.declared_evidence = None;
    let hash = passes::shared_filter_hash(&source);
    let inc = &env.recorded.storage.incremental;
    let mut packet = passes::incremental_packet(inc.driver, env.orders);
    if !inc.strata.source.invariants.is_empty() {
        packet.extend(quote!(hoist_invariants;));
    }
    let mut program = DatalogConfiguration::defaults();
    program.stratify.as_mut().unwrap().arguments = quote!(source_hash(#hash));
    program.incremental.as_mut().unwrap().arguments = packet;
    program.cq = Some(cq_datalog_fork::cq_defaults());
    Ok(CodegenPlan {
        program,
        ..CodegenPlan::default()
    })
}

pub(super) fn serial(
    env: &LoweringContext<'_>,
    selected: SerialPlans,
    plan: SerialProgram,
) -> Result<CodegenPlan> {
    use round::storage::provider::Hasher;
    let mut assembly = common(env)?;
    let storage = &env.recorded.storage;
    if storage
        .layouts
        .iter()
        .chain(&storage.delta_layouts)
        .any(|l| l.hasher == Hasher::Keyed)
        || storage.negations.iter().any(|k| k.hasher == Hasher::Keyed)
    {
        assembly.program.storage_rewrites =
            Some(vec![syn::parse_quote!(::cq_datalog_hasher::hasher(keyed))]);
    }
    for variant in plan.push {
        let queue = assembly.rule_pipeline(variant);
        queue.sequence = None;
        queue.grade = None;
        queue.print_input = Some(cq_pipeline::PrintInput::Structures);
        queue.print = Some(syn::parse_quote!(::cq_datalog::passes::print_push));
    }
    assembly.serial = selected;
    Ok(assembly)
}

enum AdmittedSet {}
type Schedule = Route<round::Program, round::Program, AdmittedSet>;
type Shard = Route<round::Program, cq_datalog_partition::ShardedProgram, AdmittedSet>;

pub(super) fn parallel(
    env: &LoweringContext<'_>,
    policy: ParallelPlan,
    plan: ParallelProgram,
) -> Result<CodegenPlan> {
    let mut assembly = common(env)?;
    let recorded = env.recorded;
    let mut storage = Vec::new();
    if policy.keyed {
        storage.push(syn::parse_quote!(::cq_datalog_hasher::hasher(keyed)));
    }
    storage.push(match policy.layouts {
        "runs" => syn::parse_quote!(::cq_datalog_parallel::shard_storage(layouts(runs))),
        "canonical" => syn::parse_quote!(::cq_datalog_parallel::shard_storage),
        "sharded" => syn::parse_quote!(::cq_datalog_parallel::shard_storage(layouts(sharded))),
        _ => return Err(error("unknown parallel storage layout")),
    });
    assembly.program.storage_rewrites = Some(storage);
    let timing = &recorded.policy.timing;
    assembly.program.fork.as_mut().unwrap().arguments = quote!(timing = #timing;);
    let mut waves = Vec::new();
    for (component, current) in env.planned.schedule.strata.iter().enumerate() {
        let schedule = &recorded.schedule.strata[component];
        if schedule.waves != current.waves {
            let id = syn::Index::from(component);
            let groups = schedule.waves.iter().map(|wave| {
                let phase = &wave.phase;
                let indices = &wave.holes;
                quote!(#phase [#(#indices)*])
            });
            waves.push(quote!(#id { #(#groups)* }));
        }
    }
    let mut route = Schedule::id();
    if recorded.schedule.progress == round::schedule::RELATIONAL || !waves.is_empty() {
        let progress = &recorded.schedule.progress;
        let strata = (!waves.is_empty()).then(|| quote!(, strata(#(#waves),*)));
        route =
            Schedule::step(syn::parse_quote!(::cq_datalog_schedule::schedule(#progress #strata)))?;
    }
    if !policy.variants.is_empty() {
        let packet = policy.packet();
        route = route.then(Schedule::step(
            syn::parse_quote!(::cq_datalog_parallel::scan_policy(#packet)),
        )?);
    }
    let arguments = policy.partition(plan.budgets.into_iter());
    let partition = Shard::step(syn::parse_quote!(::cq_datalog_parallel::partition(#arguments)))?;
    assembly.program.round = Some(route.then(partition).into_passes());
    assembly.program.print = Some(syn::parse_quote!(::cq_datalog_parallel::print_rounds));
    assembly.parallel = Some(policy);
    Ok(assembly)
}

// An arena batch, admitted as a set by Round.
enum Batch {}
type Refined = cq_stage::Refinement<cq_lang_gpu::Base, cq_lang_gpu::Program>;
type Advice = Route<Refined, Refined, Batch>;

fn advice(previous: bool, spread: bool) -> Result<Advice> {
    let mut path = Advice::id();
    if previous {
        path = path.then(Advice::step(syn::parse_quote!(::cq_gpu_sequence::output(
            reserve_previous
        )))?);
    }
    if spread {
        path = path.then(Advice::step(syn::parse_quote!(::cq_gpu_sequence::roots(
            spread
        )))?);
    }
    Ok(path)
}

pub(super) fn device(
    env: &LoweringContext<'_>,
    selected: GpuPlan,
    plan: GpuProgram,
) -> Result<CodegenPlan> {
    let mut assembly = common(env)?;
    assembly.sweep = selected.driver();
    let device = env
        .recorded
        .storage
        .device
        .as_ref()
        .ok_or_else(|| error("missing device realization"))?;
    let source = &env.recorded.storage.incremental.strata.source;
    let symbols = device.symbols.iter().map(|s| {
        let logical = &s.logical;
        let codec = &s.codec;
        let id = s.logical_type_id.map(|id| {
            let i = id.0;
            quote!([#i])
        });
        let cid = s.codec_id.0;
        quote!(#id #logical => [#cid] #codec)
    });
    let ratio = device.ratio;
    let mut overrides = Vec::new();
    for (decl, stored) in source.declarations.iter().zip(&device.relations) {
        if source
            .views
            .iter()
            .any(|v| v.name == decl.name && v.predicates.is_empty() && v.repeats().is_empty())
        {
            continue;
        }
        let name = &decl.name;
        let r = if decl.value.is_none() {
            selected.maintenance[&symbol_name(name)].ratio
        } else {
            stored.ratio.unwrap_or(ratio)
        };
        if r != ratio {
            overrides.push(quote!(#name => #r));
        }
    }
    let storage = quote!(ratio(#ratio), ratios(#(#overrides),*), symbols(#(#symbols),*));
    let p = &mut assembly.program;
    p.storage_rewrites = Some(vec![
        syn::parse_quote!(::cq_datalog_canonical::canonical(ordered)),
        syn::parse_quote!(::cq_gpu_datalog::device_storage(#storage)),
    ]);
    let cq = p.cq.as_mut().unwrap();
    cq.physical = vec![syn::parse_quote!(::cq_gpu_sequence::capture_constants)];
    cq.structures = vec![
        syn::parse_quote!(::cq_gpu_datalog::bind_inputs),
        syn::parse_quote!(::cq_gpu_sequence::bind_runs),
        syn::parse_quote!(::cq_gpu_sequence::select_catalog),
    ];
    cq.stage = Some(syn::parse_quote!(::cq_gpu_sequence::stage));
    // Refinement and storage must agree on the recorded codec vocabulary.
    let mut decomposition: cq_stage::Invocation = syn::parse_quote!(::cq_gpu_sequence::decompose);
    if !device.symbols.is_empty() {
        let mut packets = env.recorded.holes.iter().map(|h| {
            let mut passes = h
                .pipeline
                .passes
                .iter()
                .filter(|p| p.path.segments == decomposition.path.segments);
            let pass = passes
                .next()
                .ok_or_else(|| error("symbol codecs require the recorded GPU decomposition"))?;
            if passes.next().is_some() {
                return Err(error("ambiguous GPU decomposition"));
            }
            Ok(&pass.arguments)
        });
        let packet = packets
            .next()
            .ok_or_else(|| error("no GPU codec packet"))??;
        let expected = packet.to_string();
        for packet in packets {
            if packet?.to_string() != expected {
                return Err(error(
                    "different GPU codec vocabularies require a custom composition",
                ));
            }
        }
        decomposition.arguments = packet.clone();
    }
    cq.decompose = vec![decomposition];
    cq.decompose.extend(advice(true, true)?.into_passes());
    cq.grade = Some(syn::parse_quote!(::cq_gpu_sequence::machine_grade));
    cq.print = Some(syn::parse_quote!(::cq_gpu_sequence::translate_arena));
    p.terminals = Some(syn::parse_quote!([::cq_gpu_sequence::translate_arena => batch]));
    p.round = Some(vec![syn::parse_quote!(::cq_gpu_datalog::bind_round(
        binding = ::cq_gpu_datalog::bind_inputs,
        head_cursor
    ))]);
    for v in plan.overrides {
        let s = &selected.scheduling[&v];
        let branch = assembly.rule_pipeline(v);
        branch.decompose.truncate(1);
        branch
            .decompose
            .extend(advice(s.reserve_previous_output, s.distribute_roots)?.into_passes());
    }
    let expansion = plan.expansion;
    if !expansion.factors.is_empty() {
        let factors = expansion.factors.into_iter().map(syn::Index::from);
        assembly
            .program
            .incremental
            .as_mut()
            .unwrap()
            .arguments
            .extend(quote!(factor_roots(#(#factors),*);));
    }
    let splits = expansion.splits.iter().map(|v| format!("#{v}"));
    let shares = expansion.shares.iter().map(|v| format!("#{v}"));
    let frontiers = expansion.frontiers.iter().map(|(v, n)| {
        let label = format!("#{v}");
        let passes = proc_macro2::Literal::u32_unsuffixed(*n);
        quote!(#label => #passes)
    });
    let sweep = if selected.sweep {
        quote!(recursion(sweep),)
    } else if !selected.adaptive.is_empty() {
        let adaptive = selected.adaptive.into_iter().map(syn::Index::from);
        quote!(recursion(adaptive, #(#adaptive),*),)
    } else {
        quote!(recursion(rounds),)
    };
    assembly.program.print = Some(
        syn::parse_quote!(::cq_gpu_datalog::print_rounds(#sweep frontier(#(#frontiers),*), split(#(#splits),*), share(#(#shares),*))),
    );
    assembly.scheduling = selected.scheduling;
    assembly.maintenance = selected.maintenance;
    Ok(assembly)
}
