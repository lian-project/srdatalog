//! A composition root, not a dependency of either the optimizer or the runtime.
#![forbid(unsafe_code)]
use cq_cost::cost::formula::schedule::Library;
use cq_cost_model::record::Result;

pub mod datalog;
pub mod execution;
mod focus;
pub mod relational;
pub mod waves;

pub fn library() -> Result<Library> {
    let mut lib = datalog::library()?;
    lib.install("", execution::library()?)?;
    lib.install("waves", waves::library()?)?;
    lib.install("cq", relational::library()?)?;
    focus::register(&mut lib)?;
    Ok(lib)
}
