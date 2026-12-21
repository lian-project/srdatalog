//! Single implementations for procedural macros and offline compilation.
#![forbid(unsafe_code)]
use cq_lang_datalog_round::{Program, propagation};
use cq_lang_datalog_storage as storage;
use proc_macro2::TokenStream;

mod canonical;
mod hasher;
mod schedule;

pub use schedule::schedule;

/// Physical eligibility shared by the offline planner and device printer.
/// Neither the mask representation nor the adaptive policy defines reachability.
pub struct Sweep {
    pub propagation: propagation::Propagation,
    pub guarded_input: bool,
}

pub fn sweep(program: &Program, index: usize) -> Option<Sweep> {
    let propagation = propagation::recognize(program, index)?;
    // The single mask starts with one positive guard (or all points)
    // and subtracts each negative guard. Seeds are never filtered.
    if propagation.guards.iter().filter(|g| g.positive).nth(1).is_some() {
        return None;
    }
    let guarded_input = program.context.relations[propagation.edge].declaration.value.is_some()
        && propagation.guards.first().is_some_and(|g| g.columns.len() > 1);
    Some(Sweep { propagation, guarded_input })
}

pub fn canonical(source: &storage::Program, args: TokenStream) -> syn::Result<storage::Program> {
    canonical::storage(source, syn::parse2(args)?)
}

pub fn hasher(source: &storage::Program, args: TokenStream) -> syn::Result<storage::Program> {
    hasher::storage(source, syn::parse2(args)?)
}
