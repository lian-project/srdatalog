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

/// Replay the solved logical program, including its specialization, driver,
/// adopted orders and invariant hoists. The caller owns the physical passes
/// and queues; the macro planner checks the completed assembly.
pub fn common(env: &LoweringContext<'_>) -> Result<CodegenPlan> {
    let inc = &env.recorded().storage.seminaive;
    let (mut source, specialization) = passes::replay_specialization(&inc.strata)?;
    source.declared_evidence = None;
    let hash = passes::shared_filter_hash(&source);
    let mut packet = passes::seminaive_packet(inc.driver, env.orders());
    if !inc.strata.source.invariants.is_empty() {
        packet.extend(quote!(hoist_invariants;));
    }
    let mut program = DatalogConfiguration::defaults();
    program.stratify.as_mut().unwrap().arguments = quote!(source_hash(#hash));
    program.specialize.as_mut().unwrap().arguments = specialization;
    program.seminaive.as_mut().unwrap().arguments = packet;
    program.cq = Some(cq_datalog_fork::cq_defaults());
    Ok(CodegenPlan {
        program,
        ..CodegenPlan::default()
    })
}

/// Start from the stock pull queue and replay the recorded host hasher.
pub fn serial_base(env: &LoweringContext<'_>) -> Result<CodegenPlan> {
    use round::storage::provider::Hasher;
    if env.target() != super::Target::Cpu {
        return Err(error("serial assembly requires a serial host target"));
    }
    let mut assembly = common(env)?;
    let storage = &env.recorded().storage;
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
    Ok(assembly)
}

pub(super) fn serial(
    env: &LoweringContext<'_>,
    selected: SerialPlans,
    plan: SerialProgram,
) -> Result<CodegenPlan> {
    let mut assembly = serial_base(env)?;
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
    assembly.program.storage_rewrites = Some(policy.storage.rewrites());
    assembly.program.fork.as_mut().unwrap().arguments = super::parallel::fork_packet(recorded);
    let mut route = Schedule::id();
    if let Some(packet) = super::parallel::schedule_packet(recorded, env.planned) {
        route = Schedule::step(syn::parse_quote!(::cq_datalog_schedule::schedule(#packet)))?;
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

fn advice(previous: bool, tile_roots_dynamically: bool) -> Result<Advice> {
    let mut path = Advice::id();
    if previous {
        path = path.then(Advice::step(syn::parse_quote!(::cq_gpu_sequence::output(
            reserve_previous
        )))?);
    }
    if tile_roots_dynamically {
        path = path.then(Advice::step(syn::parse_quote!(::cq_gpu_sequence::roots(
            spread
        )))?);
    }
    Ok(path)
}

/// The incumbent uses the stock route before scheduling, with recorded
/// maintenance ratios. Emission replaces those ratios and adds rule advice.
pub(super) fn device_route(
    p: &mut DatalogConfiguration,
    recorded: &round::Program,
    selected: Option<&GpuPlan>,
) -> Result<()> {
    let device = recorded
        .storage
        .device
        .as_ref()
        .ok_or_else(|| error("missing device realization"))?;
    let source = &recorded.storage.seminaive.strata.source;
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
        let r = match selected {
            Some(plan) if decl.value.is_none() => plan.maintenance[&symbol_name(name)].ratio,
            _ => stored.ratio.unwrap_or(ratio),
        };
        if r != ratio {
            overrides.push(quote!(#name => #r));
        }
    }
    let storage = quote!(ratio(#ratio), ratios(#(#overrides),*), symbols(#(#symbols),*));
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
        let mut packets = recorded.holes.iter().map(|h| {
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
    cq.grade = Some(syn::parse_quote!(::cq_gpu_sequence::machine_grade));
    cq.print = Some(syn::parse_quote!(::cq_gpu_sequence::translate_arena));
    p.terminals = Some(syn::parse_quote!([::cq_gpu_sequence::translate_arena => batch]));
    p.round = Some(vec![syn::parse_quote!(::cq_gpu_datalog::bind_round(
        binding = ::cq_gpu_datalog::bind_inputs,
        head_cursor
    ))]);
    Ok(())
}

pub(super) fn device(
    env: &LoweringContext<'_>,
    selected: GpuPlan,
    plan: GpuProgram,
) -> Result<CodegenPlan> {
    let mut assembly = common(env)?;
    assembly.sweep = selected.driver();
    device_route(&mut assembly.program, env.recorded, Some(&selected))?;
    assembly.program.cq.as_mut().unwrap().decompose.extend(advice(true, true)?.into_passes());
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
            .seminaive
            .as_mut()
            .unwrap()
            .arguments
            .extend(quote!(factorize_deltas(#(#factors),*);));
    }
    let splits = expansion.splits.iter().map(|v| format!("#{v}"));
    let shares = expansion.shares.iter().map(|v| format!("#{v}"));
    let resume_passes = expansion.resume_passes.iter().map(|(v, n)| {
        let label = format!("#{v}");
        let passes = proc_macro2::Literal::u32_unsuffixed(*n);
        quote!(#label => #passes)
    });
    let recursion = if selected.sweep {
        quote!(recursion(bitvector_closure),)
    } else if !selected.adaptive.is_empty() {
        let adaptive = selected.adaptive.into_iter().map(syn::Index::from);
        quote!(recursion(adaptive, #(#adaptive),*),)
    } else {
        quote!(recursion(rounds),)
    };
    assembly.program.print = Some(
        syn::parse_quote!(::cq_gpu_datalog::print_rounds(#recursion resume_passes(#(#resume_passes),*), balance_expansions(#(#splits),*), work_sharing(#(#shares),*))),
    );
    assembly.scheduling = selected.scheduling;
    assembly.maintenance = selected.maintenance;
    Ok(assembly)
}
