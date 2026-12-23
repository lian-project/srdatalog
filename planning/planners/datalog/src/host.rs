//! Stock compiler package. The registry contains no stock paths or codecs.
use crate::{compiler::Compiler, relational::Realization};
use cq_cost_model::record::{Configuration, ExportError, PlannerInput, Result, Target};
use cq_datalog_configuration::passes;
use cq_datalog_partition::ShardedProgram;
use cq_lang_datalog_round::{Program, demands};
use cq_lang_ix::{Program as Index, ra::Program as Algebra};
use cq_lang_structures::physical::Program as Physical;
use cq_schedule::symbolic::Search;
use cq_stage::{Invocation, planning::Planning};
use cq_stage_schedule::Boundary;
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::parse::{ParseStream, Parser};
pub struct PhysicalBoundary;
impl Boundary for PhysicalBoundary {
    type Program = Physical;
    fn path() -> syn::Path {
        syn::parse_quote!(::cq_datalog::passes::restore_physical)
    }
    fn fresh(input: &Self::Program) -> Self::Program {
        input.clone()
    }
    fn same(input: &Self::Program, other: &Self::Program) -> bool {
        input == other
    }
    fn packet(input: &Self::Program, output: &Self::Program) -> proc_macro2::TokenStream {
        let guard = passes::token_hash(passes::physical_schema(input).to_token_stream());
        let selected = passes::physical_schema(output);
        quote!(#guard; #selected)
    }
    fn restore(
        input: &Self::Program,
        args: proc_macro2::TokenStream,
    ) -> syn::Result<Self::Program> {
        passes::restore_physical(input, args)
    }
}

pub struct StructuresBoundary;
impl Boundary for StructuresBoundary {
    type Program = Realization;
    fn path() -> syn::Path {
        syn::parse_quote!(::cq_datalog::passes::restore_structures)
    }
    fn fresh(input: &Self::Program) -> Self::Program {
        Realization::new(input.physical.clone(), input.structures.clone())
    }
    fn same(input: &Self::Program, other: &Self::Program) -> bool {
        input.structures == other.structures && input.physical == other.physical
    }
    fn packet(input: &Self::Program, output: &Self::Program) -> proc_macro2::TokenStream {
        let guard = passes::structures_hash(input);
        let selected = &output.structures;
        quote!(#guard; #selected)
    }
    fn restore(
        input: &Self::Program,
        args: proc_macro2::TokenStream,
    ) -> syn::Result<Self::Program> {
        passes::restore_structures(input, args)
    }
}

/// Stock macro interpretations. Additional steps and interfaces are added
/// at the composition root, not in the evaluator or the choice language.
pub fn compiler() -> Result<Compiler> {
    let mut c = Compiler::default();
    c.stages.step(
        syn::parse_quote!(::mini_linq::passes::plan),
        |source, args, ctx| {
            let (algebra, cq, vo, steps) =
                cq_planning::compile_prefix_with_steps(source, &syn::parse2(args)?)?;
            ctx.report(|| demands::from_algebra(&algebra, &cq, &vo, &steps.0))?;
            ctx.planning = Some(Planning {
                reads: cq_planning::first_reads(&cq, &vo),
                steps: steps.0,
            });
            ctx.report(|| Ok(passes::Ordering::new(cq, vo)))?;
            Ok(algebra)
        },
    )?;
    c.stages.step(
        syn::parse_quote!(::mini_linq::passes::prefix_valuation),
        |source, args, _| {
            let (cq, vo) = cq_planning::prefix_valuation(source, &syn::parse2(args)?)?;
            Ok(passes::Ordering::new(cq, vo))
        },
    )?;
    c.stages.step(
        syn::parse_quote!(::cq_datalog::passes::lower_valuation),
        |source: &passes::Ordering, args, ctx| {
            let mut planning = None;
            let algebra = passes::lower_valuation(source, args, &mut planning)?;
            ctx.report(|| {
                let map = planning
                    .as_ref()
                    .expect("checked lowering publishes its step map");
                demands::from_algebra(&algebra, &source.cq, &source.valuation, &map.steps)
            })?;
            ctx.planning = planning;
            ctx.report_input::<passes::Ordering>()?;
            Ok(algebra)
        },
    )?;
    c.stages.step(
        syn::parse_quote!(::mini_linq::passes::index_demands),
        |source: &Algebra, args, _| {
            passes::no_arguments(args)?;
            let ix = cq_index_policy::compile(source)?;
            cq_index_policy::check(source, &ix)?;
            Ok(ix)
        },
    )?;
    c.stages.step(
        syn::parse_quote!(::mini_linq::passes::lower),
        |source: &Index, args, _| cq_physical_lowering::compile_with(source, args),
    )?;
    c.stages.step(
        syn::parse_quote!(::mini_linq::passes::select),
        |source: &Physical, args, ctx| {
            let (p, s) = cq_structure_selection::compile_with_consumer(
                source,
                args,
                ctx.bind_consumer().as_ref(),
            )?;
            Ok(Realization::new(p, s))
        },
    )?;
    c.stages.before(
        syn::parse_quote!(::cq_datalog::passes::min_driven_before),
        |args| {
            (|p: ParseStream| {
                let next = p.parse::<Invocation>()?;
                p.parse::<syn::Token![;]>()?;
                Ok((next, p.parse::<TokenStream>()?))
            })
            .parse2(args)
        },
        |source: &Physical, sites, planning| {
            let args = cq_stage::planning::resolve_min_driven(sites, planning)?;
            cq_rewrite_passes::min_driven_intersections(source, args)
        },
    )?;
    c.boundary::<PhysicalBoundary>("physical")?;
    c.boundary::<StructuresBoundary>("structures")?;
    Ok(c)
}

/// The stock record stores only Round. Do not discard a partition
/// certificate that the parallel planner cannot reconstruct.
pub fn project_sharded(tasks: ShardedProgram) -> Result<Program> {
    cq_cost::cost::formula::check_certificate(&tasks)?;
    Ok(tasks.round)
}

/// Stock graph endpoints for `cq-compile`. Applications with other output
/// representations supply their own projection to [`crate::search_rounds`].
pub fn search_rounds<'a, Input: 'static>(
    library: &crate::Library,
    graph: &str,
    input: impl Fn() -> Result<Input> + 'a,
    target: Target,
) -> Result<Search<'a, Program, ExportError>> {
    match target {
        Target::Cpu | Target::Gpu => crate::search_rounds(library, graph, input, Ok),
        Target::CpuPar => crate::search_rounds(library, graph, input, project_sharded),
    }
}

/// Observe every hole, including negative keys and view loads, on its
/// actual inputs (including partitioned scans). Only the registered
/// prefix runs; the target's checked queue and bindings remain intact.
pub fn export(
    compiler: &Compiler,
    source: &str,
    program: &Program,
    configuration: Configuration,
) -> Result<PlannerInput> {
    let mut plans = Vec::with_capacity(program.holes.len());
    for (id, hole) in program.holes.iter().enumerate() {
        if configuration.target != Target::Gpu && hole.binding.is_some() {
            return Err(ExportError(format!(
                "host Round hole {id} cannot have a device binding"
            )));
        }
        if hole.plan.is_none() {
            return Err(ExportError(format!(
                "Round hole {id} has no planning invocation"
            )));
        }
        if hole.lower >= hole.pipeline.passes.len() {
            return Err(ExportError(
                "export requires an Index prefix before physical lowering".into(),
            ));
        }
        let Some(plan) = compiler.stages.observe_as::<passes::Ordering, Index>(
            Compiler::queue(hole)?,
            hole.lower,
            hole.plan,
        )?
        else {
            return Err(ExportError(format!(
                "Round hole {id} did not report a checked valuation"
            )));
        };
        plans.push((plan.cq, plan.valuation));
    }
    // The exporter checks Round and the target's interface and execution
    // certificates first. Device packets additionally depend on the
    // checked storage ABI and each hole's own recorded binding slot.
    let input = cq_cost::export::export_datalog(source, program, &plans, configuration)?;
    if input.configuration.target == Target::Gpu {
        cq_gpu_datalog_core::storage::check_device(&program.storage)?;
        cq_gpu_datalog_core::bindings::check(program)?;
    }
    Ok(input)
}
