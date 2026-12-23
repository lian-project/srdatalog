//! Compile the same DDisasm slice in source order and two independently
//! replayed orders. `cargo test` runs the compiler checks and the CPU results.
#![forbid(unsafe_code)]

mod order;

use cq_cost_model::record::{ExportError, Result};
use cq_datalog_schedules::Library;
use cq_lang_datalog_source::Program;
use cq_schedule::symbolic::{Bindings, Search};
use proc_macro::TokenStream;
use quote::quote;
use std::rc::Rc;

fn slice() -> Result<Rc<Program>> {
    Ok(Rc::new(syn::parse_str(include_str!("slice.dl"))?))
}

fn search<'a>(lib: &'a Library, input: &'a Rc<Program>) -> Result<Search<'a, Program, ExportError>> {
    lib.search((), "fn(p) { q <- app::order(p); return q; }", || Ok(Rc::clone(input)))
}

fn pin() -> Bindings {
    Bindings::from([("JumpTableTarget".into(), "RelJumpTableEntryCandidate".into())])
}

fn compile(facts: syn::Expr) -> Result<TokenStream> {
    let mut lib = cq_datalog_schedules::datalog::library()?;
    lib.install("", cq_datalog_schedules::execution::library()?)?;
    lib.install("app", order::package()?)?;
    let emit = lib.compile_graph::<Program, syn::Expr, _>((), "fn(p) {
        s <- stratify(p); i <- seminaive(s); t <- storage(i);
        r <- fork(t); e <- emit_cpu(r); return e;
    }")?;
    let source = slice()?;
    let planned = |pins: &Bindings| -> Result<syn::Expr> {
        let (receipt, selected) = search(&lib, &source)?.select(pins, order::price)
            .map_err(|e| ExportError(e.to_string()))?;
        let replayed = search(&lib, &source)?.replay(&receipt)
            .map_err(|e| ExportError(e.to_string()))?;
        if selected != replayed {
            return Err(ExportError("replayed a different program".into()));
        }
        emit(replayed)
    };
    let automatic = planned(&Bindings::new())?;
    let pinned = planned(&pin())?;
    let original = emit(Rc::unwrap_or_clone(source))?;
    Ok(quote!({
        let facts = #facts;
        (#original, #automatic, #pinned)
    }).into())
}

/// Evaluate the unmodified, automatically ordered and partially pinned rules
/// on the same facts. The four fields are the EDBs in `src/slice.dl`.
#[proc_macro]
pub fn ddisasm(input: TokenStream) -> TokenStream {
    let facts = syn::parse_macro_input!(input as syn::Expr);
    let span = syn::spanned::Spanned::span(&facts);
    compile(facts).unwrap_or_else(|error| syn::Error::new(span, error).into_compile_error().into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use cq_schedule::symbolic::Error;

    #[test]
    fn pins_restrict_search_but_only_complete_receipts_replay() {
        let source = slice().unwrap();
        let mut lib = Library::default();
        lib.install("app", order::package().unwrap()).unwrap();
        let plans = || search(&lib, &source).unwrap();
        let (receipt, winner) = plans().select(&Bindings::new(), order::price).unwrap();
        assert_eq!(receipt["JumpTableTarget"], "JumpTableStart");
        assert_eq!(receipt["RegDefUseDefUsed"], "RegDefUseBlockLastDef");
        assert_eq!(plans().replay(&receipt).unwrap(), winner);
        let (mut completed, constrained) = plans().select(&pin(), order::price).unwrap();
        assert_eq!(completed["JumpTableTarget"], "RelJumpTableEntryCandidate");
        assert_eq!(completed["RegDefUseDefUsed"], receipt["RegDefUseDefUsed"]);
        assert!(order::price(&winner).unwrap() < order::price(&constrained).unwrap());
        assert_eq!(plans().replay(&completed).unwrap(), constrained);
        assert!(matches!(plans().replay(&pin()), Err(Error::Binding(_))));
        completed.insert("obsolete".into(), "old".into());
        assert!(matches!(plans().replay(&completed), Err(Error::Binding(_))));
    }
}
