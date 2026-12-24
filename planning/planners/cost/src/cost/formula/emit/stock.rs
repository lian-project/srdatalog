//! Invocation queues for the stock macro providers.
use super::{common, common_with_roots};
use super::super::{
    CodegenPlan, DatalogConfiguration, ExecutionModel, LoweringContext, MacroAssembly, ParallelPlan, Result, Target, error,
    native::{GpuPlan, GpuProgram, ParallelProgram, SerialPlans, SerialProgram, StockReport},
    parallel, round,
};
use cq_stage::route::Route;
use cq_syntax::symbol_name;
use quote::quote;
use std::rc::Rc;

/// Start from the stock pull queue and replay the recorded host hasher.
pub fn serial_base(env: &LoweringContext<'_>) -> Result<MacroAssembly> {
    use round::storage::provider::Hasher;
    if env.target() != Target::Cpu {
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
        assembly.program_mut().storage_rewrites =
            Some(vec![syn::parse_quote!(::cq_datalog_hasher::hasher(keyed))]);
    }
    Ok(assembly)
}

pub(in super::super) fn serial(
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
    bind_serial(assembly, selected)
}

pub fn bind_serial(assembly: MacroAssembly, selected: SerialPlans) -> Result<CodegenPlan> {
    let report = StockReport { serial: selected, ..Default::default() };
    bind_target(assembly, report, |report, output, variants| {
        let terminals = output.program.terminals.as_ref().ok_or_else(|| error("missing serial terminals"))?;
        if report.serial.len() != variants {
            return Err(error("serial decision count differs from the emitted variants"));
        }
        let delivery = |queue: &cq_pipeline::Configuration| {
            let Some(print) = &queue.print else {
                return Ok(terminals.interface(&cq_datalog_fork::default_pipeline())?);
            };
            terminals.0.iter().find(|t| t.path == print.path).map(|t| t.interface)
                .ok_or_else(|| error("unregistered serial terminal"))
        };
        let fallback = delivery(output.program.cq.as_ref().ok_or_else(|| error("missing serial queue"))?)?;
        for (id, (&variant, plan)) in report.serial.iter().enumerate() {
            if id != variant {
                return Err(error(format!("missing serial decision for variant {id}")));
            }
            let actual = match output.routes.get(&id) {
                Some(queue) => delivery(queue)?,
                None => fallback,
            };
            let expected = match plan.execution_model {
                ExecutionModel::Pull => round::HoleInterface::Pull,
                ExecutionModel::Push => round::HoleInterface::Push,
            };
            if actual != expected {
                return Err(error(format!("emitted delivery differs for variant {id}")));
            }
        }
        Ok(())
    })
}

enum AdmittedSet {}
type Schedule = Route<round::Program, round::Program, AdmittedSet>;
type Shard = Route<round::Program, cq_datalog_partition::ShardedProgram, AdmittedSet>;

pub(in super::super) fn parallel(
    env: &LoweringContext<'_>,
    policy: ParallelPlan,
    plan: ParallelProgram,
) -> Result<CodegenPlan> {
    let mut assembly = common(env)?;
    let recorded = env.recorded;
    let outer = assembly.program_mut();
    outer.storage_rewrites = Some(policy.storage.rewrites());
    outer.fork.as_mut().unwrap().arguments = parallel::fork_packet(recorded);
    let mut route = Schedule::id();
    if let Some(packet) = parallel::schedule_packet(recorded, env.planned) {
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
    outer.round = Some(route.then(partition).into_passes());
    outer.print = Some(syn::parse_quote!(::cq_datalog_parallel::print_rounds));
    let report = StockReport { parallel: Some(policy), ..Default::default() };
    bind_target(assembly, report, |_, output, _| {
        let terminals = output.program.terminals.as_ref().ok_or_else(|| error("missing parallel terminals"))?;
        for queue in output.program.cq.iter().chain(output.routes.values()) {
            if let Some(print) = &queue.print {
                if !terminals.0.iter().any(|t| t.path == print.path && t.interface != round::HoleInterface::Batch) {
                    return Err(error("expected a parallel host terminal"));
                }
            }
        }
        Ok(())
    })
}

// An arena batch, admitted as a set by Round.
enum Batch {}
type Refined = cq_stage::Refinement<cq_lang_gpu::Base, cq_lang_gpu::Program>;
type Advice = Route<Refined, Refined, Batch>;

// One wire vocabulary per emission. The checker reads the edited queue
// independently of the producer's choice of overrides.
struct AdvicePass {
    path: syn::Path,
    argument: syn::Ident,
}

impl AdvicePass {
    fn step(&self) -> Result<Advice> {
        let argument = &self.argument;
        Ok(Advice::step(cq_stage::Invocation {
            path: self.path.clone(), arguments: quote!(#argument),
        })?)
    }

    fn matches(&self, pass: &cq_stage::Invocation) -> bool {
        if pass.path != self.path { return false; }
        let mut args = pass.arguments.clone().into_iter();
        matches!(args.next(), Some(proc_macro2::TokenTree::Ident(i)) if i == self.argument)
            && args.next().is_none()
    }
}

struct DeviceAdvice {
    reserve: AdvicePass,
    spread: AdvicePass,
}

impl DeviceAdvice {
    fn route(&self, previous: bool, dynamic: bool) -> Result<Advice> {
        let mut path = Advice::id();
        if previous { path = path.then(self.reserve.step()?); }
        if dynamic { path = path.then(self.spread.step()?); }
        Ok(path)
    }
}

/// The incumbent uses the stock route before scheduling, with recorded
/// maintenance ratios. Emission replaces those ratios and adds rule advice.
pub(in super::super) fn device_route(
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
    let first_launch = &device.scratch.first_launch;
    let storage = quote!(ratio(#ratio), ratios(#(#overrides),*), symbols(#(#symbols),*), first_launch(#first_launch));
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

pub(in super::super) fn device(
    env: &LoweringContext<'_>,
    selected: GpuPlan,
    plan: GpuProgram,
) -> Result<CodegenPlan> {
    let mut assembly = common_with_roots(env, Some(&plan.expansion.factors))?;
    let sweep = selected.driver();
    device_route(assembly.program_mut(), env.recorded, Some(&selected))?;
    let advice = DeviceAdvice {
        reserve: AdvicePass {
            path: syn::parse_quote!(::cq_gpu_sequence::output),
            argument: syn::parse_quote!(reserve_previous),
        },
        spread: AdvicePass {
            path: syn::parse_quote!(::cq_gpu_sequence::roots),
            argument: syn::parse_quote!(spread),
        },
    };
    assembly.program_mut().cq.as_mut().unwrap().decompose.extend(advice.route(true, true)?.into_passes());
    for v in plan.overrides {
        let s = &selected.scheduling[&v];
        let branch = assembly.rule_pipeline(v);
        branch.decompose.truncate(1);
        branch
            .decompose
            .extend(advice.route(s.reserve_previous_output, s.distribute_roots)?.into_passes());
    }
    let expansion = plan.expansion;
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
    assembly.program_mut().print = Some(
        syn::parse_quote!(::cq_gpu_datalog::print_rounds(#recursion resume_passes(#(#resume_passes),*), balance_expansions(#(#splits),*), work_sharing(#(#shares),*))),
    );
    bind_target(assembly, StockReport {
        sweep, scheduling: selected.scheduling, maintenance: selected.maintenance, ..Default::default()
    }, move |report, output, variants| check_device_queues(&advice, report, output, variants))
}

// Opaque stock packets are not editable policy fields. Compare them only
// if an edit actually touched the shared outer program, never per override.
fn bind_target(
    assembly: MacroAssembly, report: StockReport,
    check: impl FnOnce(&StockReport, &MacroAssembly, usize) -> Result<()> + 'static,
) -> Result<CodegenPlan> {
    fn packets(p: &DatalogConfiguration) -> String {
        let DatalogConfiguration {
            surface, stratify, specialize, seminaive, storage, storage_rewrites,
            fork, round, print, terminals, cq: _,
        } = p;
        let surface = surface.iter().flatten();
        let rewrites = storage_rewrites.iter().flatten();
        let rounds = round.iter().flatten();
        quote!([#(#surface),*] (#stratify) (#specialize) (#seminaive) (#storage)
            [#(#rewrites),*] (#fork) [#(#rounds),*] (#print) (#terminals)).to_string()
    }
    let original = Rc::clone(&assembly.program);
    assembly.bind(report, move |report, output, variants| {
        if !Rc::ptr_eq(&original, &output.program) && packets(&output.program) != packets(&original) {
            return Err(error("edited outer packet differs from the selected policy"));
        }
        check(report, output, variants)
    })
}

fn check_device_queues(
    advice: &DeviceAdvice, report: &StockReport, output: &MacroAssembly, variants: usize,
) -> Result<()> {
    if report.scheduling.len() != variants {
        return Err(error("device decision count differs from the emitted variants"));
    }
    let terminals = output.program.terminals.as_ref().ok_or_else(|| error("missing device terminals"))?;
    let decompose: syn::Path = syn::parse_quote!(::cq_gpu_sequence::decompose);
    let observe = |queue: &cq_pipeline::Configuration| {
        if !queue.print.as_ref().is_some_and(|print| {
            terminals.0.iter().any(|t| t.path == print.path && t.interface == round::HoleInterface::Batch)
        }) {
            return Err(error("expected a device batch terminal"));
        }
        let mut passes = queue.decompose.iter();
        if !passes.next().is_some_and(|p| p.path == decompose) {
            return Err(error("missing device decomposition"));
        }
        let mut passes = passes.peekable();
        let previous = passes.next_if(|p| advice.reserve.matches(p)).is_some();
        let roots = passes.next_if(|p| advice.spread.matches(p)).is_some();
        if passes.next().is_some() {
            return Err(error("unrecognized device advice"));
        }
        Ok((previous, roots))
    };
    let fallback = observe(output.program.cq.as_ref().ok_or_else(|| error("missing device queue"))?)?;
    for (id, (&variant, rule)) in report.scheduling.iter().enumerate() {
        if id != variant {
            return Err(error(format!("missing device rule for variant {id}")));
        }
        let actual = match output.routes.get(&id) {
            Some(queue) => observe(queue)?,
            None => fallback,
        };
        if actual != (rule.reserve_previous_output, rule.distribute_roots) {
            return Err(error(format!("emitted device advice differs for variant {id}")));
        }
    }
    Ok(())
}
