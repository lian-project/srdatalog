//! Datalog-owned named phases, resolved into the ordinary checked pass queue.
use cq_lang_datalog_round::TerminalRegistry;
use cq_pipeline::Configuration;
use cq_stage::{Invocation, Language, Pipeline};
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::parse::{Parse, ParseStream};
use syn::{Token, braced, bracketed};

pub mod passes;

mod kw {
    syn::custom_keyword!(pipeline);
}

/// Named Datalog pipeline choices. `None` inherits a default; an explicit empty
/// list disables that phase's defaults. CQ choices belong to the fork arguments.
#[derive(Clone, Debug, Default)]
pub struct DatalogConfiguration {
    pub surface: Option<Vec<Invocation>>,
    pub stratify: Option<Invocation>,
    /// DL-Specialize, right after `stratify` (Strata → Strata).
    pub specialize: Option<Invocation>,
    pub incremental: Option<Invocation>,
    pub storage: Option<Invocation>,
    pub storage_rewrites: Option<Vec<Invocation>>,
    pub fork: Option<Invocation>,
    pub round: Option<Vec<Invocation>>,
    pub print: Option<Invocation>,
    pub cq: Option<Configuration>,
    /// Exact macro paths asserted to implement pull or push; an explicit list
    /// replaces the default terminal registry.
    pub terminals: Option<TerminalRegistry>,
}

 impl ToTokens for DatalogConfiguration {
     fn to_tokens(&self, out: &mut TokenStream) {
         let mut body = TokenStream::new();
         macro_rules! phase {
             ($field:ident) => {
                 if let Some(value) = &self.$field {
                     body.extend(quote!($field = #value;));
                 }
             };
             ([$field:ident]) => {
                 if let Some(values) = &self.$field {
                     body.extend(quote!($field = [#(#values),*];));
                 }
             };
         }
         phase!([surface]);
         phase!(stratify);
         phase!(specialize);
         phase!(incremental);
         phase!(storage);
         phase!([storage_rewrites]);
         phase!(cq);
         phase!(terminals);
         phase!(fork);
         phase!([round]);
         phase!(print);
         out.extend(quote!(pipeline { #body }));
     }
 }
 
impl Parse for DatalogConfiguration {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        input.parse::<kw::pipeline>()?;
        let body;
        braced!(body in input);
        let mut config = Self::default();
        let mut seen = std::collections::BTreeSet::new();
        while !body.is_empty() {
            let name: syn::Ident = body.parse()?;
            if !seen.insert(name.to_string()) {
                return Err(syn::Error::new_spanned(
                    name,
                    "duplicate Datalog pipeline phase",
                ));
            }
            body.parse::<Token![=]>()?;
            match name.to_string().as_str() {
                "stratify" => config.stratify = Some(body.parse()?),
                "specialize" => config.specialize = Some(body.parse()?),
                "incremental" => config.incremental = Some(body.parse()?),
                "storage" => config.storage = Some(body.parse()?),
                "fork" => config.fork = Some(body.parse()?),
                "print" => config.print = Some(body.parse()?),
                "cq" => config.cq = Some(body.parse()?),
                "terminals" => config.terminals = Some(body.parse()?),
                "surface" | "storage_rewrites" | "round" => {
                    let list;
                    bracketed!(list in body);
                    let entries = Some(
                        list.parse_terminated(Invocation::parse, Token![,])?
                            .into_iter()
                            .collect(),
                    );
                    match name.to_string().as_str() {
                        "surface" => config.surface = entries,
                        "storage_rewrites" => config.storage_rewrites = entries,
                        _ => config.round = entries,
                    }
                }
                _ => {
                    return Err(syn::Error::new_spanned(
                        name,
                        "unknown Datalog pipeline phase",
                    ));
                }
            }
            body.parse::<Token![;]>()?;
        }
        Ok(config)
    }
}

impl DatalogConfiguration {
    /// The base surface expander, checked translations and sequential printer.
    pub fn defaults() -> Self {
        let mut defaults: Self = syn::parse_quote! { pipeline {
            surface = [::cq_datalog::passes::surface_if_let];
            stratify = ::cq_datalog::passes::stratify;
            specialize = ::cq_datalog::passes::specialize;
            incremental = ::cq_datalog::passes::incremental;
            storage = ::cq_datalog::passes::storage;
            fork = ::cq_datalog::passes::fork;
            print = ::cq_datalog::passes::print_rounds;
        } };
        defaults.terminals = Some(TerminalRegistry::default());
        if cfg!(feature = "phase-timing") {
            defaults.fork.as_mut().unwrap().arguments = quote!(timing = phases;);
        }
        defaults
    }

    /// The `datalog!` entry: invariant hoisting, by the entry packet
    /// `arguments { hoist_invariants; }` or the `hoist-invariants` feature,
    /// adds `hoist_invariants;` to the incremental arguments; the phases
    /// then resolve against [`Self::defaults`].
    pub fn resolve_entry(mut self, hoist_invariants: bool) -> syn::Result<Pipeline> {
        if hoist_invariants || cfg!(feature = "hoist-invariants") {
            self.incremental
                .get_or_insert_with(|| syn::parse_quote!(::cq_datalog::passes::incremental))
                .arguments
                .extend(quote!(hoist_invariants;));
        }
        self.resolve(Self::defaults())
    }

    /// Resolve all phases and record the resolved CQ continuation and exact
    /// terminal interface declarations in fork args. Replacement fork passes receive
    /// `cq = pipeline { ... }; terminals = [path => pull, ...];` after authored arguments.
    /// The storage phase receives the same `cq`, `lower`, `plan` and
    /// `terminals` arguments: it binds the lookups of the holes Fork plans
    /// with them (DL-DemandLayout).
    pub fn resolve(self, defaults: Self) -> syn::Result<Pipeline> {
        let missing = || {
            syn::Error::new(
                proc_macro2::Span::call_site(),
                "missing Datalog pipeline default",
            )
        };
        let cq_configuration = self.cq.or(defaults.cq).unwrap_or_default();
        // CQ resolution orders surface passes, plan, ix, then lower. Retain the
        // named role so aliases receive the same context packet as default lower.
        let lower = syn::Index::from(cq_configuration.surface.len() + 2);
        let plan = syn::Index::from(cq_configuration.surface.len());
        let cq = cq_datalog_fork::resolve_cq(cq_configuration)?;
        let mut fork = self.fork.or(defaults.fork).ok_or_else(missing)?;
        let terminals = self.terminals.or(defaults.terminals).unwrap_or_default();
        terminals.check()?;
        let queue = quote!(cq = #cq; lower = #lower; plan = #plan; terminals = #terminals;);
        fork.arguments.extend(queue.clone());
        let mut storage = self.storage.or(defaults.storage).ok_or_else(missing)?;
        storage.arguments.extend(queue);
        let mut passes = self.surface.or(defaults.surface).unwrap_or_default();
        passes.push(self.stratify.or(defaults.stratify).ok_or_else(missing)?);
        passes.push(self.specialize.or(defaults.specialize).ok_or_else(missing)?);
        passes.push(
            self.incremental
                .or(defaults.incremental)
                .ok_or_else(missing)?,
        );
        passes.push(storage);
        passes.extend(
            self.storage_rewrites
                .or(defaults.storage_rewrites)
                .unwrap_or_default(),
        );
        passes.push(fork);
        passes.extend(self.round.or(defaults.round).unwrap_or_default());
        passes.push(self.print.or(defaults.print).ok_or_else(missing)?);
        Ok(Pipeline {
            passes,
            observer: None,
            output_consumer: None,
            planning: None,
        })
    }
}

/// Run a resolved Datalog pipeline in process up to its printer and return
/// the Round the printer receives. Each pass must be a default
/// `cq_datalog::passes` phase; it runs by the body its macro calls
/// ([`passes`], `cq_datalog_storage::compile_with`, `cq_datalog_fork::compile_with`)
/// under the macro protocol's checks (ST-Next): its payload is parsed from the
/// previous pass's printed continuation and checked, transformed, and the
/// target checked, with the language correspondence of a rewrite. A pass with
/// any other path is an error naming it: a custom queue's Round is consumed,
/// not reproduced here.
pub fn compile_round(pipeline: &Pipeline, program: TokenStream) -> syn::Result<cq_lang_datalog_round::Program> {
    use cq_lang_datalog_incremental as incremental;
    use cq_lang_datalog_source as source;
    use cq_lang_datalog_storage as storage;
    use cq_lang_datalog_strata as strata;
    let defaults = DatalogConfiguration::defaults();
    let name = |invocation: &Invocation| invocation.path.to_token_stream().to_string();
    let phase = |invocation: &Option<Invocation>| invocation.as_ref().map(name);
    let surface: Vec<String> = defaults.surface.iter().flatten().map(name).collect();
    let [stratify, specialize, incremental, storage, fork, print] = [
        &defaults.stratify, &defaults.specialize, &defaults.incremental,
        &defaults.storage, &defaults.fork, &defaults.print,
    ].map(phase);
    let mut tokens = program;
    for pass in &pipeline.passes {
        let path = Some(name(pass));
        let arguments = pass.arguments.clone();
        tokens = if surface.first() == path.as_ref() {
            step::<TokenStream, TokenStream>(tokens, arguments, passes::surface_if_let)?
        } else if path == stratify {
            step::<source::Program, strata::Program>(tokens, arguments, passes::stratify)?
        } else if path == specialize {
            rewrite::<strata::Program>(tokens, arguments, passes::specialize)?
        } else if path == incremental {
            step::<strata::Program, incremental::Program>(tokens, arguments, passes::incremental)?
        } else if path == storage {
            step::<incremental::Program, storage::Program>(tokens, arguments, cq_datalog_storage::compile_with)?
        } else if path == fork {
            step::<storage::Program, cq_lang_datalog_round::Program>(tokens, arguments, cq_datalog_fork::compile_with)?
        } else if path == print {
            // The printer's payload: the Round as the printer parses and checks it.
            let round: cq_lang_datalog_round::Program = syn::parse2(tokens)?;
            round.check()?;
            return Ok(round);
        } else {
            return Err(syn::Error::new_spanned(
                &pass.path,
                format!("`{}` is not a default Datalog pass; export the Round its pipeline records instead", name(pass)),
            ));
        };
    }
    Err(syn::Error::new(proc_macro2::Span::call_site(), "pipeline ended before its Rust printer"))
}

/// One `cq_stage::pass` in process: parse and check the payload, transform,
/// check the target; returns the printed continuation.
fn step<In: Language, Out: Language>(
    tokens: TokenStream,
    arguments: TokenStream,
    f: impl FnOnce(&In, TokenStream) -> syn::Result<Out>,
) -> syn::Result<TokenStream> {
    let source: In = syn::parse2(tokens)?;
    source.check()?;
    let target = f(&source, arguments)?;
    target.check()?;
    Ok(target.to_token_stream())
}

/// One `cq_stage::rewrite` in process: [`step`] plus the language's
/// correspondence check.
fn rewrite<L: Language>(
    tokens: TokenStream,
    arguments: TokenStream,
    f: impl FnOnce(&L, TokenStream) -> syn::Result<L>,
) -> syn::Result<TokenStream> {
    let source: L = syn::parse2(tokens)?;
    source.check()?;
    let target = f(&source, arguments)?;
    target.check()?;
    L::check_rewrite(&source, &target)?;
    Ok(target.to_token_stream())
}

#[cfg(test)]
mod tests;
