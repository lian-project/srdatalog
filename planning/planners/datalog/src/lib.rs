//! A composition root, not a dependency of either the optimizer or the runtime.
#![forbid(unsafe_code)]
use cq_cost_model::record::{ExportError, Result};

/// Compiler graphs carry the export diagnostic type, not planner decisions.
/// Selection joins graph results to constraints only after checked export.
pub struct CompilerHost;
impl cq_schedule_graph::Host for CompilerHost {
    type Error = ExportError;
    type Facts = ();
    type Extension = std::convert::Infallible;

    fn with_facts<T>(f: impl FnOnce(&mut ()) -> Result<T>) -> Result<T> {
        f(&mut ())
    }
}
pub type Library = cq_schedule_graph::Library<CompilerHost>;

pub mod compiler;
pub mod datalog;
pub mod execution;
mod focus;
pub mod host;
pub mod relational;
pub mod strides;
pub mod views;
pub mod waves;

pub fn library() -> Result<Library> {
    with_compiler(host::compiler()?)
}

/// Share the same registry with `host::export` when the graph's Round
/// becomes the input to a later optimization.
pub fn with_compiler(compiler: impl Into<std::rc::Rc<compiler::Compiler>>) -> Result<Library> {
    with_run(compiler, None)
}

/// As [`with_compiler`], pricing `views::strides` from a run of the program.
pub fn with_run(
    compiler: impl Into<std::rc::Rc<compiler::Compiler>>,
    run: Option<std::rc::Rc<strides::Run>>,
) -> Result<Library> {
    let compiler = compiler.into();
    let mut lib = datalog::with_compiler(compiler.clone())?;
    lib.install("", execution::library()?)?;
    lib.install("views", views::library()?)?;
    lib.install("views", strides::library(run)?)?;
    lib.install("waves", waves::library()?)?;
    lib.install("cq", relational::library()?)?;
    lib.install("rule", compiler.library()?)?;
    Ok(lib)
}
