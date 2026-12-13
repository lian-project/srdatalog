//! Thin Datalog wrappers: each pass compile owns its correspondence check.
//! The pass bodies live in `cq_datalog_configuration::passes`, shared with
//! the in-process `cq_datalog_configuration::compile_round`.
use cq_datalog_configuration::{DatalogConfiguration, passes};
use proc_macro::TokenStream;
use syn::Token;
use syn::parse::{Parse, ParseStream};

mod kw {
    syn::custom_keyword!(pipeline);
    syn::custom_keyword!(arguments);
    syn::custom_keyword!(context);
}

struct Entry {
    configuration: DatalogConfiguration,
    hoist_invariants: bool,
    source: proc_macro2::TokenStream,
}
impl Parse for Entry {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut hoist_invariants = false;
        if input.peek(kw::arguments) {
            input.parse::<kw::arguments>()?;
            let arguments;
            syn::braced!(arguments in input);
            hoist_invariants = passes::invariant_arguments(&arguments)?;
            input.parse::<Token![;]>()?;
        }
        let configuration = if input.peek(kw::pipeline) {
            let configuration = input.parse()?;
            if input.peek(Token![;]) {
                input.parse::<Token![;]>()?;
            }
            configuration
        } else {
            DatalogConfiguration::default()
        };
        Ok(Self {
            configuration,
            hoist_invariants,
            source: input.parse()?,
        })
    }
}

fn expand(input: proc_macro2::TokenStream) -> syn::Result<proc_macro2::TokenStream> {
    let entry: Entry = syn::parse2(input)?;
    let pipeline = entry.configuration.resolve_entry(entry.hoist_invariants)?;
    pipeline.start(entry.source)
}

/// Expand surface syntax and run the named checked Datalog pipeline.
#[proc_macro]
pub fn datalog(input: TokenStream) -> TokenStream {
    expand(input.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

fn surface_if_let_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<proc_macro2::TokenStream, proc_macro2::TokenStream>(input, passes::surface_if_let)
}
/// Surface tokens → Source tokens, expanding refutable bindings explicitly.
#[proc_macro]
pub fn surface_if_let(input: TokenStream) -> TokenStream {
    surface_if_let_tokens(input.into()).into()
}

fn stratify_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_source::Program, cq_lang_datalog_strata::Program>(input, passes::stratify)
}
/// Source → checked ordered components.
#[proc_macro]
pub fn stratify(input: TokenStream) -> TokenStream {
    stratify_tokens(input.into()).into()
}

fn specialize_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_strata::Program>(input, passes::specialize)
}
/// Strata → Strata: DL-Specialize filtered atoms into checked views.
#[proc_macro]
pub fn specialize(input: TokenStream) -> TokenStream {
    specialize_tokens(input.into()).into()
}

fn incremental_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_strata::Program, cq_lang_datalog_incremental::Program>(input, passes::incremental)
}
/// Strata → explicit covering variants and delta declarations.
#[proc_macro]
pub fn incremental(input: TokenStream) -> TokenStream {
    incremental_tokens(input.into()).into()
}

fn storage_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_incremental::Program, cq_lang_datalog_storage::Program>(
        input,
        cq_datalog_storage::compile_with,
    )
}
/// Incremental → explicit storage and read bindings, serving the lookups of
/// the holes Fork plans with the same `cq`/`lower`/`plan`/`terminals` arguments.
#[proc_macro]
pub fn storage(input: TokenStream) -> TokenStream {
    storage_tokens(input.into()).into()
}

fn fork_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_storage::Program, cq_lang_datalog_round::Program>(
        input,
        cq_datalog_fork::compile_with,
    )
}
/// Storage → rounds with checked CQ holes and recorded continuations.
#[proc_macro]
pub fn fork(input: TokenStream) -> TokenStream {
    fork_tokens(input.into()).into()
}

/// Checked Round → sequential Rust expression, expanding holes afterwards.
#[proc_macro]
pub fn print_rounds(input: TokenStream) -> TokenStream {
    cq_stage::pass::<cq_lang_datalog_round::Program, syn::Expr>(input.into(), |source, args| {
        passes::no_arguments(args)?;
        cq_datalog_print_rounds::compile(source)
    })
    .into()
}

#[cfg(test)]
mod tests;

/// Resolve this invocation's selectors from carried planning tables, preserving
/// queue ordinals without reconstructing CQ occurrences from Physical.
#[proc_macro]
pub fn smallest_before(input: TokenStream) -> TokenStream {
    use quote::quote;
    use syn::parse::Parser;
    let parser = |input: ParseStream<'_>| -> syn::Result<proc_macro2::TokenStream> {
        input.parse::<kw::arguments>()?;
        let arguments;
        syn::braced!(arguments in input);
        let next: cq_stage::Invocation = arguments.parse()?;
        arguments.parse::<Token![;]>()?;
        let sites: proc_macro2::TokenStream = arguments.parse()?;
        input.parse::<Token![;]>()?;
        let context = if input.peek(kw::context) {
            input.parse::<kw::context>()?;
            let body;
            syn::braced!(body in input);
            let body: proc_macro2::TokenStream = body.parse()?;
            input.parse::<Token![;]>()?;
            quote!(context { #body };)
        } else {
            proc_macro2::TokenStream::new()
        };
        let mut pipeline: cq_stage::Pipeline = input.parse()?;
        let sites = cq_stage::planning::resolve_smallest(sites, pipeline.planning.as_ref())?;
        input.parse::<Token![;]>()?;
        let program: proc_macro2::TokenStream = input.parse()?;
        pipeline.passes.insert(0, next);
        Ok(cq_stage::rewrite::<cq_lang_physical::Program>(
            quote!(arguments { #sites }; #context #pipeline; #program),
            cq_rewrite_passes::smallest_intersections,
        ))
    };
    parser
        .parse2(input.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
