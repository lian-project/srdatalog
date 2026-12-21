//! Host realization of a checked diagonal-only closure. This is a terminal
//! choice, not a modification to the rule or schedule records.
use crate::{Hole, HoleInterface, Program, round};
use proc_macro2::TokenStream;
use quote::quote;
use round::storage::provider::{self, Spelling};

/// Emit the complete fresh seed for an eligible stratum. A parallel terminal
/// supplies its inline threshold. The caller owns the normal seed publication.
pub fn diagonal_seed(
    program: &Program,
    index: usize,
    parallel_threshold: Option<usize>,
) -> Option<TokenStream> {
    // The whole-fixpoint clock surrounds all strata, regardless of how they
    // execute. Per-phase timing and calibration need the original rounds.
    if super::calibrated()
        || program.policy.timing != "none"
        || program.schedule.progress != round::schedule::SYNCHRONOUS
    {
        return None;
    }
    let cycle = round::cycle::recognize(program, index)?;
    let context = &program.context;
    let stratum = &context.strata[index];
    let edge = &context.relations[cycle.paths.edge];
    let closure = &context.relations[cycle.paths.step.head];
    let layout = &context.layouts[edge.providers.canonical?];
    let spelling = provider::lookup(&program.storage.tokens, &layout.provider.token)
        .ok()?
        .spelling;
    if !program.schedule.strata[index].policy.is_empty()
        || !stratum.keys.is_empty()
        || cycle.paths.writers().into_iter().any(|rule| {
            !ordinary(&program.holes[rule.hole])
                || program.storage.seminaive.variants[rule.variant].difference.is_some()
        })
        || closure.providers.next.token != provider::ROWS_VEC
        || layout.columns != [0, 1]
        || !matches!(
            spelling,
            Spelling::StdSet | Spelling::StdMap | Spelling::Sharded | Spelling::Runs
        )
    {
        return None;
    }
    // Read the immutable full layout, never the input expression nor the last
    // delta. A completed derived edge and a loaded EDB have the same Rows API.
    let host = &layout.host;
    let edges = quote!(::cq_storage::rows::Rows::rows(&#host).map(|(&x, &y)| (x, y)));
    let rows = match parallel_threshold {
        Some(threshold) => quote!(::cq_storage::cycle::par_diagonal(#edges, #threshold)),
        None => quote!(::cq_storage::cycle::diagonal(#edges)),
    };
    let next = &closure.next;
    let ty = &closure.providers.next.ty;
    let init = &closure.providers.next_init;
    // The private relation starts empty and the kernel visits each vertex
    // once. No round-local admission set or committed probe is needed.
    Some(quote!(let mut #next: #ty = #init; #next.extend(#rows);))
}

// Only the built-in, uninstrumented CQ routes may disappear. In particular,
// a registered custom terminal's interface does not authorize skipping it.
fn ordinary(hole: &Hole) -> bool {
    const COMMON: [&str; 6] = [
        "plan", "index_demands", "lower", "select", "represent", "vectorize",
    ];
    let pipeline = &hole.pipeline;
    if pipeline.observer.is_some()
        || pipeline.output_consumer.is_some()
        || pipeline.planning.is_some()
        || hole.plan != Some(0)
        || hole.lower != 2
        || hole.binding.is_some()
        || hole.planning.as_ref().is_none_or(|plan| {
            plan.authored || !plan.min_driven.is_empty() || plan.shared_demand.is_some()
        })
    {
        return false;
    }
    let tail: &[&str] = match hole.interface {
        HoleInterface::Push => &["print_push"],
        HoleInterface::Pull => &["sequence", "sequential", "translate_pull"],
        HoleInterface::Batch => return false,
    };
    if pipeline.passes.len() != COMMON.len() + tail.len() {
        return false;
    }
    pipeline
        .passes
        .iter()
        .zip(COMMON.iter().chain(tail))
        .enumerate()
        .all(|(index, (pass, &name))| {
            let owner = if name == "print_push" { "cq_datalog" } else { "mini_linq" };
            (index == hole.lower || pass.arguments.is_empty())
                && pass.path.leading_colon.is_some()
                && pass.path.segments.len() == 3
                && pass.path.segments.iter().zip([owner, "passes", name]).all(
                    |(part, expected)| part.ident == expected && part.arguments.is_none(),
                )
        })
}
