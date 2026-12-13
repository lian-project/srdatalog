//! The bodies of the default Datalog passes. The `cq_datalog::passes` proc
//! macros and [`crate::compile_round`] both call these, so each pass has one
//! body whether it runs through macro expansion or in process.
use cq_lang_datalog_incremental as incremental;
use cq_lang_datalog_source as source;
use cq_lang_datalog_strata as strata;
use proc_macro2::TokenStream;
use syn::Token;
use syn::parse::ParseStream;

mod kw {
    syn::custom_keyword!(hoist_invariants);
    syn::custom_keyword!(shared_filters);
    syn::custom_keyword!(force);
    syn::custom_keyword!(factor_roots);
    syn::custom_keyword!(fan_back);
    syn::custom_keyword!(driver);
    syn::custom_keyword!(plan);
}

pub fn no_arguments(arguments: TokenStream) -> syn::Result<()> {
    if arguments.is_empty() {
        Ok(())
    } else {
        Err(syn::Error::new_spanned(
            arguments,
            "this default Datalog pass accepts no arguments",
        ))
    }
}

/// The `datalog!` entry packet `arguments { hoist_invariants; }`.
pub fn invariant_arguments(input: ParseStream<'_>) -> syn::Result<bool> {
    let enabled = input.peek(kw::hoist_invariants);
    if enabled {
        input.parse::<kw::hoist_invariants>()?;
        input.parse::<Token![;]>()?;
    }
    if !input.is_empty() {
        return Err(input.error("expected hoist_invariants;"));
    }
    Ok(enabled)
}

pub struct IncrementalArguments {
    pub hoist: bool,
    /// DL-FactorRoot: record every key-factored delta root (`factor_roots;`);
    /// `factor_roots(fan_back);` also applies DL-FanBack.
    pub factor: bool,
    pub fan_back: bool,
    pub driver: cq_datalog_incremental::DriverPolicy,
    pub plans: Vec<cq_datalog_incremental::RulePlan>,
}

pub fn incremental_arguments(input: ParseStream<'_>) -> syn::Result<IncrementalArguments> {
    let mut hoist = false;
    let mut factor = false;
    let mut fan_back = false;
    let mut driver = None;
    let mut plans = Vec::new();
    while !input.is_empty() {
        if input.peek(kw::hoist_invariants) {
            input.parse::<kw::hoist_invariants>()?;
            if hoist {
                return Err(input.error("duplicate hoist_invariants"));
            }
            hoist = true;
        } else if input.peek(kw::factor_roots) {
            input.parse::<kw::factor_roots>()?;
            if factor {
                return Err(input.error("duplicate factor_roots"));
            }
            factor = true;
            if input.peek(syn::token::Paren) {
                let argument;
                syn::parenthesized!(argument in input);
                argument.parse::<kw::fan_back>()?;
                fan_back = true;
            }
        } else if input.peek(kw::driver) {
            input.parse::<kw::driver>()?;
            let argument;
            syn::parenthesized!(argument in input);
            let name: syn::Ident = argument.parse()?;
            let policy = match name.to_string().as_str() {
                "written_order" => cq_datalog_incremental::DriverPolicy::WrittenOrder,
                "delta_first" => cq_datalog_incremental::DriverPolicy::DeltaFirst,
                _ => {
                    return Err(syn::Error::new_spanned(
                        name,
                        "expected written_order or delta_first",
                    ));
                }
            };
            if !argument.is_empty() {
                return Err(argument.error("expected one driver policy"));
            }
            if driver.replace(policy).is_some() {
                return Err(input.error("duplicate driver policy"));
            }
        } else if input.peek(kw::plan) {
            input.parse::<kw::plan>()?;
            let argument;
            syn::parenthesized!(argument in input);
            plans.push(argument.parse::<cq_datalog_incremental::RulePlan>()?);
        } else {
            return Err(
                input.error("expected hoist_invariants;, factor_roots[(fan_back)];, driver(delta_first); or plan(..);")
            );
        }
        input.parse::<Token![;]>()?;
    }
    Ok(IncrementalArguments {
        hoist,
        factor,
        fan_back,
        driver: driver.unwrap_or_default(),
        plans,
    })
}

/// The `driver(..); plan(..);…` incremental packet that [`incremental_arguments`] reads back.
pub fn incremental_packet(driver: cq_datalog_incremental::DriverPolicy, plans: &[cq_datalog_incremental::RulePlan]) -> TokenStream {
    let driver = match driver {
        cq_datalog_incremental::DriverPolicy::WrittenOrder => quote::quote!(written_order),
        cq_datalog_incremental::DriverPolicy::DeltaFirst => quote::quote!(delta_first),
    };
    quote::quote!(driver(#driver); #(plan(#plans);)*)
}

/// Surface tokens → Source tokens, expanding refutable bindings explicitly.
pub fn surface_if_let(source: &TokenStream, arguments: TokenStream) -> syn::Result<TokenStream> {
    no_arguments(arguments)?;
    cq_datalog_surface_if_let::compile(source)
}

/// The offline planner and macro replay bind both sides of the translation
/// to the same canonical Source, not file whitespace or volatile spans.
pub fn shared_filter_hash(program: &source::Program) -> String {
    use quote::ToTokens;
    use sha2::{Digest, Sha256};
    // rustc's and proc_macro2's stream printers can insert different spaces.
    // Frame leaves and group boundaries instead of hashing either rendering.
    fn tokens(hash: &mut Sha256, stream: TokenStream) {
        use proc_macro2::{Delimiter, TokenTree};
        for token in stream {
            match token {
                TokenTree::Group(group) => {
                    hash.update([match group.delimiter() {
                        Delimiter::Parenthesis => 1,
                        Delimiter::Brace => 2,
                        Delimiter::Bracket => 3,
                        Delimiter::None => 4,
                    }]);
                    tokens(hash, group.stream());
                    hash.update([0]);
                }
                TokenTree::Punct(p) => hash.update([5, p.as_char() as u8, p.spacing() as u8]),
                leaf => {
                    let text = leaf.to_string();
                    hash.update([if matches!(leaf, TokenTree::Ident(_)) { 6 } else { 7 }]);
                    hash.update((text.len() as u64).to_le_bytes());
                    hash.update(text.as_bytes());
                }
            }
        }
    }
    let mut hash = Sha256::new();
    tokens(&mut hash, program.to_token_stream());
    format!("sha256:{:x}", hash.finalize())
}

/// Source → checked ordered components.
pub fn stratify(source: &source::Program, arguments: TokenStream) -> syn::Result<strata::Program> {
    if arguments.is_empty() {
        return cq_datalog_stratify::compile(source);
    }
    use syn::parse::Parser;
    let parse = |input: ParseStream<'_>| {
        input.parse::<kw::shared_filters>()?;
        let body;
        syn::parenthesized!(body in input);
        let hashes = if body.peek(kw::force) {
            body.parse::<kw::force>()?;
            None
        } else {
            let before = body.parse::<syn::LitStr>()?;
            body.parse::<Token![,]>()?;
            Some((before, body.parse::<syn::LitStr>()?))
        };
        if !body.is_empty() { return Err(body.error("unexpected shared-filter argument")); }
        Ok(hashes)
    };
    let hashes = parse.parse2(arguments)?;
    if let Some((before, _)) = &hashes {
        if before.value() != shared_filter_hash(source) {
            return Err(syn::Error::new_spanned(before, "shared-filter source mismatch"));
        }
    }
    let result = cq_datalog_stratify::shared_filters::compile(source)?;
    if let Some((_, after)) = hashes {
        if after.value() != shared_filter_hash(&result.source) {
            return Err(syn::Error::new_spanned(after, "shared-filter target mismatch"));
        }
    }
    Ok(result)
}

/// Strata → Strata: DL-Specialize filtered atoms into checked views.
pub fn specialize(source: &strata::Program, arguments: TokenStream) -> syn::Result<strata::Program> {
    no_arguments(arguments)?;
    cq_datalog_specialize::compile(source)
}

/// Hoisting precedes DL-Specialize: hoist on the strata with their views
/// erased, then specialize the hoisted strata again.
pub fn hoist_invariants(source: &strata::Program) -> syn::Result<strata::Program> {
    if !source.source.specialized() {
        return cq_datalog_stratify::invariants::compile(source);
    }
    let unspecialized = strata::views::erase(source)?;
    let hoisted = cq_datalog_stratify::invariants::compile(&unspecialized)?;
    cq_datalog_specialize::compile(&hoisted)
}

/// Strata → explicit covering variants and delta declarations.
pub fn incremental(source: &strata::Program, arguments: TokenStream) -> syn::Result<incremental::Program> {
    use syn::parse::Parser;
    let arguments = incremental_arguments.parse2(arguments)?;
    let hoist = arguments.hoist || cfg!(feature = "hoist-invariants");
    let mut program = if hoist && source.source.invariants.is_empty() {
        let source = hoist_invariants(source)?;
        cq_datalog_incremental::compile_with_advice(&source, arguments.driver, &arguments.plans)?
    } else {
        cq_datalog_incremental::compile_with_advice(source, arguments.driver, &arguments.plans)?
    };
    if arguments.factor {
        incremental::factor_roots(&mut program, arguments.fan_back);
        // Diagnostic record of each DL-FactorRoot / DL-FanBack variant (build time).
        if let Some(path) = std::env::var_os("CQ_FACTOR_ROOTS_LOG") {
            use quote::ToTokens;
            use std::io::Write;
            if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                for variant in program.variants.iter().filter(|variant| variant.factor) {
                    let label = program.strata.source.labels[variant.rule]
                        .as_ref()
                        .map_or_else(String::new, ToString::to_string);
                    let _ = writeln!(
                        file,
                        "incremental\trule={}{label}\tdelta={:?}\tfanback={}\torder={:?}\t{}",
                        variant.rule,
                        variant.delta,
                        variant.fanback,
                        variant.order,
                        variant.query.to_token_stream(),
                    );
                }
            }
        }
    }
    Ok(program)
}
