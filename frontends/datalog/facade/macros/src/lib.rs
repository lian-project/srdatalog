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
    let Entry { configuration, hoist_invariants, source } = entry;
    if !exact_replay() && option_env!("CQ_DATALOG_CAPTURE").is_none() {
        return configuration.resolve_entry(hoist_invariants)?.start(source);
    }
    // Address a workload *and* its named variant. Different variants can
    // have identical declarations, even within the same compilation unit.
    let key = passes::token_hash(quote::quote!({ #source } { #configuration } #hoist_invariants));
    let pipeline = if exact_replay() {
        let text = frozen(&key).ok_or_else(|| syn::Error::new(
            proc_macro2::Span::call_site(), format!("no frozen Datalog route for {key}"),
        ))?;
        let route: cq_stage::Pipeline = syn::parse_str(text)?;
        eprintln!("cq-exact-replay: datalog {key}");
        route
    } else {
        let route = configuration.resolve_entry(hoist_invariants)?;
        // Freeze the complete residual, including storage/Fork, both CQ
        // continuations, extension packets and terminal implementation.
        let program = quote::quote!(#route).to_string();
        eprintln!("cq-capture: {}", serde_json::json!([key, program]));
        route
    };
    pipeline.start(source)
}

include!(concat!(env!("OUT_DIR"), "/replay.rs"));

fn exact_replay() -> bool {
    option_env!("CQ_EXACT_REPLAY") == Some("1")
}

include!(concat!(env!("OUT_DIR"), "/formulas.rs"));

/// Apply an offline-selected pipeline to a caller's continuation. Its prefix
/// and suffix are opaque: in particular no source clause is inspected or
/// spliced into a pass argument. Without a selection, use the incumbent.
#[proc_macro]
pub fn with_plan(input: TokenStream) -> TokenStream {
    planned(input.into(), formula).unwrap_or_else(syn::Error::into_compile_error).into()
}

fn planned(
    input: proc_macro2::TokenStream,
    lookup: fn(&str) -> Option<(&'static str, &'static str)>,
) -> syn::Result<proc_macro2::TokenStream> {
    use syn::parse::Parser;
    use quote::quote;
    let parse = |input: ParseStream<'_>| -> syn::Result<proc_macro2::TokenStream> {
        let target: syn::Ident = input.parse()?;
        input.parse::<Token![,]>()?;
        let slot = syn::punctuated::Punctuated::<syn::Ident, Token![.]>::parse_separated_nonempty(input)?;
        let name = slot.iter().map(ToString::to_string).collect::<Vec<_>>().join(".");
        input.parse::<Token![;]>()?;
        let callback: syn::Path = input.parse()?;
        let prefix;
        syn::parenthesized!(prefix in input);
        let prefix: proc_macro2::TokenStream = prefix.parse()?;
        let expected = match target.to_string().as_str() {
            "cpu" => "cpu", "cpu_par" => "cpu-par", "gpu" => "gpu",
            _ => return Err(syn::Error::new_spanned(target, "expected cpu, cpu_par or gpu")),
        };
        let selected = lookup(&name);
        let suffix = if input.peek(Token![else]) {
            input.parse::<Token![else]>()?;
            let alternative: syn::Macro = input.parse()?;
            if selected.is_none() {
                return Ok(quote!(#alternative));
            }
            proc_macro2::TokenStream::new()
        } else {
            let keyword: kw::pipeline = input.parse()?;
            let body;
            syn::braced!(body in input);
            let incumbent: proc_macro2::TokenStream = body.parse()?;
            let suffix: proc_macro2::TokenStream = input.parse()?;
            if selected.is_none() {
                return Ok(quote!(#callback! { #prefix #keyword { #incumbent } #suffix }));
            }
            suffix
        };
        let pipeline = {
            let (actual, program) = selected.unwrap();
            if actual != expected {
                return Err(syn::Error::new_spanned(slot, format!("{name}: expected {expected}, found {actual}")));
            }
            let selected: DatalogConfiguration = syn::parse_str(program)?;
            let guard = selected.stratify.as_ref().ok_or_else(|| input.error("formula lacks a source guard"))?;
            let hash = |args: ParseStream<'_>| -> syn::Result<()> {
                let arg: syn::Ident = args.parse()?;
                let value;
                syn::parenthesized!(value in args);
                let _: syn::LitStr = value.parse()?;
                if arg != "source_hash" || !value.is_empty() { return Err(args.error("expected source_hash")); }
                Ok(())
            };
            if guard.path != syn::parse_quote!(::cq_datalog::passes::stratify) {
                return Err(syn::Error::new_spanned(slot, "formula requires the checked stratify pass"));
            }
            hash.parse2(guard.arguments.clone())?;
            quote!(#selected)
        };
        Ok(quote!(#callback! { #prefix #pipeline #suffix }))
    };
    parse.parse2(input)
}

/// Bind the named callback sites in an existing declarative macro. Slots
/// may contain metavariables; `with_plan!` resolves them after substitution.
#[proc_macro_attribute]
pub fn plan_template(args: TokenStream, item: TokenStream) -> TokenStream {
    use syn::parse::Parser;
    let parse = |args: ParseStream<'_>| {
        let callback: syn::Path = args.parse()?;
        args.parse::<Token![,]>()?;
        let target: syn::Ident = args.parse()?;
        args.parse::<Token![,]>()?;
        let mut slots = std::collections::VecDeque::new();
        while !args.is_empty() {
            let slot;
            syn::bracketed!(slot in args);
            slots.push_back(slot.parse()?);
        }
        let result = bind_template(item.into(), &callback, &target, &mut slots)?;
        if !slots.is_empty() { return Err(args.error("no callback for requested slot")); }
        Ok(result)
    };
    parse.parse(args).unwrap_or_else(syn::Error::into_compile_error).into()
}

fn bind_template(
    body: proc_macro2::TokenStream, callback: &syn::Path, target: &syn::Ident,
    slots: &mut std::collections::VecDeque<proc_macro2::TokenStream>,
) -> syn::Result<proc_macro2::TokenStream> {
    use proc_macro2::{Group, TokenTree as T, TokenStream as Ts};
    use syn::parse::{Parser, discouraged::Speculative};
    use quote::quote;
    let visit = |input: ParseStream<'_>| {
        let mut out = Ts::new();
        while !input.is_empty() {
            let probe = input.fork();
            if probe.peek(syn::Ident) && probe.parse::<syn::Path>().is_ok_and(|p| p == *callback)
                && probe.peek(Token![!])
            {
                probe.parse::<Token![!]>()?;
                let call: Group = probe.parse()?;
                let slot = slots.pop_front().ok_or_else(|| input.error("no slot for callback"))?;
                let mut body = call.stream().into_iter().peekable();
                let prefix: Ts = std::iter::from_fn(|| match body.peek() {
                    Some(T::Ident(id)) if id == "pipeline" => None,
                    _ => body.next(),
                }).collect();
                let rest: Ts = body.collect();
                // Item macros with parentheses require their original `;`;
                // brace-delimited calls in expression position do not.
                let args = Group::new(call.delimiter(), quote!(#target, #slot; #callback(#prefix) #rest));
                out.extend(quote!(cq_datalog::with_plan! #args));
                input.advance_to(&probe);
                continue;
            }
            match input.parse::<T>()? {
                T::Group(g) => {
                    let mut nested = Group::new(g.delimiter(), bind_template(g.stream(), callback, target, slots)?);
                    nested.set_span(g.span());
                    out.extend([T::Group(nested)]);
                }
                token => out.extend([token]),
            }
        }
        Ok(out)
    };
    visit.parse2(body)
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

/// Source → Source: replace calls by definitions, to eliminate, unroll or inline a relation.
#[proc_macro]
pub fn unfold(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_source::Program>(input.into(), passes::unfold).into()
}

/// Source → Source: fold covered consumer rules into a projection.
#[proc_macro]
pub fn fold_projection(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<cq_lang_datalog_source::Program>(input.into(), passes::fold_projection).into()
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

fn seminaive_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_strata::Program, cq_lang_datalog_seminaive::Program>(input, passes::seminaive)
}
/// Strata → explicit covering variants and delta declarations.
#[proc_macro]
pub fn seminaive(input: TokenStream) -> TokenStream {
    seminaive_tokens(input.into()).into()
}

fn storage_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_seminaive::Program, cq_lang_datalog_storage::Program>(
        input,
        cq_datalog_storage::pass,
    )
}
/// Seminaive → explicit storage and read bindings, serving the lookups of
/// the holes Fork plans with the same `cq`/`lower`/`plan`/`terminals` arguments.
#[proc_macro]
pub fn storage(input: TokenStream) -> TokenStream {
    storage_tokens(input.into()).into()
}

fn fork_tokens(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    cq_stage::pass::<cq_lang_datalog_storage::Program, cq_lang_datalog_round::Program>(
        input,
        cq_datalog_fork::pass,
    )
}
/// Storage → rounds with checked CQ holes and recorded continuations.
#[proc_macro]
pub fn fork(input: TokenStream) -> TokenStream {
    fork_tokens(input.into()).into()
}

/// Complete the checked ordering → algebra translation and publish its tables.
#[proc_macro]
pub fn lower_valuation(input: TokenStream) -> TokenStream {
    cq_stage::pass_with_planning(input.into(), passes::lower_valuation).into()
}

/// Rebind the selected operators to the printer's live host expressions.
#[proc_macro]
pub fn restore_physical(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<cq_lang_physical::Program>(input.into(), passes::restore_physical).into()
}

/// Check a scheduled MiniLinq annotation at its original Structures boundary.
#[proc_macro]
pub fn restore_structures(input: TokenStream) -> TokenStream {
    cq_stage::rewrite::<passes::Realization>(input.into(), passes::restore_structures).into()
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
pub fn min_driven_before(input: TokenStream) -> TokenStream {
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
        let sites = cq_stage::planning::resolve_min_driven(sites, pipeline.planning.as_ref())?;
        input.parse::<Token![;]>()?;
        let program: proc_macro2::TokenStream = input.parse()?;
        pipeline.passes.insert(0, next);
        Ok(cq_stage::rewrite::<cq_lang_physical::Program>(
            quote!(arguments { #sites }; #context #pipeline; #program),
            cq_rewrite_passes::min_driven_intersections,
        ))
    };
    parser
        .parse2(input.into())
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
