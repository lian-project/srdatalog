//! Interpret provider constants at MiniLinq's Physical / Structures boundary.
//! The package owns the requirements. No provider name enters the evaluator.
use super::Library;
use cq_stage_schedule::Stages;
use cq_cost_model::record::{ExportError, Result};
use cq_lang_structures::{
    self as ir, Declaration, Structure,
    provider::{Capability, base},
};
use cq_schedule::{
    contract::{Optimization, Pass},
    symbolic::{Expression, Search},
};
use cq_stage::Language;
use proc_macro2::TokenStream;
use quote::quote;
use std::rc::Rc;
use syn::{
    Ident, Token,
    parse::{ParseStream, Parser},
};

pub type Realization = cq_stage::Structures<ir::physical::Program, ir::Program>;

type Rewrite = Pass<Realization, Realization, (), ExportError>;

// Resolve and check the static argument even in alternatives not yet chosen.
// The actual reader, levels, native support and remaining uses are checked by
// MiniLinq at application time, not inferred from the identifier or Rust type.
fn replacement(
    declaration: &Declaration,
    required: Capability,
) -> Result<impl Fn(&Realization, TokenStream) -> Result<ir::Program> + Clone + use<>> {
    if declaration.facts.composition.is_some() || !declaration.facts.reads(&required) {
        return Err(ExportError(format!(
            "expected a standalone provider supporting {required:?}"
        )));
    }
    let instance = declaration.instance();
    let declarations = quote!(providers { #declaration });
    let token = declaration.token.clone();
    Ok(move |source: &Realization, at: TokenStream| {
        let result = cq_structure_selection::retype(
            &source.physical,
            &source.structures,
            quote!(#declarations #at => #instance),
        )?;
        if result.structures.providers.get(&token).is_none() {
            return Err(ExportError("selected provider missing from Structures".into()));
        }
        Ok(result)
    })
}

fn retype<F>(
    declaration: &Declaration,
    required: Capability,
    selector: F,
) -> Result<impl Fn(&(), &mut ()) -> Result<Rewrite> + use<F>>
where
    F: Fn(&Realization) -> Result<TokenStream> + Clone + 'static,
{
    let replace = replacement(declaration, required)?;
    Ok(move |_: &(), _: &mut ()| {
        let selector = selector.clone();
        let replace = replace.clone();
        Ok(Pass::checked(
            move |_, source: &Realization| {
                source.check()?;
                selector(source)
            },
            move |mut source, at: &TokenStream| {
                source.structures = replace(&source, at.clone())?;
                Ok(source)
            },
            |_, _, result| Ok(result.check()?),
        ))
    })
}

// Built storage is selected by key, not provider spelling. Host adapters
// name a reader; production retype also checks agreement on shared keys.
fn payload_entry(source: &Realization, reader: &str, rhs: &str) -> Result<syn::Index> {
    let facts = ir::contract::check(&source.physical, &source.structures)?;
    let graph = facts.executable(&source.physical);
    let missing = || ExportError(format!("no replaceable payload probe `{reader}` on `{rhs}`"));
    if !graph.program.definitions.iter().any(|d| {
        ir::symbol_name(&d.name) == reader
            && matches!(&d.operator, ir::physical::Operator::Probe(_, k)
                if ir::symbol_name(&k.right) == rhs)
    }) {
        return Err(missing());
    }
    let reads = facts.physical.keyed_reads.get(rhs).ok_or_else(missing)?;
    let (_, columns, _) = reads
        .iter()
        .find(|(name, key, _)| name == reader && !key.is_empty())
        .ok_or_else(missing)?;
    let levels = if facts.host_read(rhs) {
        None
    } else {
        // built_on returns a reference into built. Compare identity, since
        // two different keys can be backed by identical provider instances.
        let (selected, _) = facts.built_on(rhs, columns).ok_or_else(missing)?;
        if reads.iter().any(|(name, key, _)| {
            name != reader && facts.built_on(rhs, key)
                .is_some_and(|(provider, _)| std::ptr::eq(provider, selected))
        }) {
            return Err(ExportError(format!("`{reader}` uses shared storage on `{rhs}`")));
        }
        Some(&facts.built[rhs].iter()
            .find(|(_, provider)| std::ptr::eq(provider, selected))
            .ok_or_else(missing)?.0)
    };
    source.structures.structures.entries.iter().position(|entry| {
        ir::symbol_name(&entry.name) == rhs && match (&entry.structure, levels) {
            (Structure::Built { keyed, .. }, Some(levels)) => {
                keyed.membership.is_none() && keyed.level_names() == *levels
            }
            (Structure::Host { reader: ir::ReaderRef::Result(name), keyed, .. }, None) => {
                ir::symbol_name(name) == reader && keyed.membership.is_none()
                    && ir::prefix_depth(&keyed.level_names(), columns) == Some(keyed.levels.len())
            }
            _ => false,
        }
    }).map(syn::Index::from).ok_or_else(missing)
}

/// The caller supplies a checked realization, not a Datalog Round. An
/// application can install additional `Declaration` values under any names.
///
/// In a `Library::search` graph, `probe_provider[layout, joined, r,
/// indexed=hash, runs=sorted_run](x)` binds `layout` to `indexed` or `runs`.
/// `joined` names the executable probe result, `r` its right input. Each
/// arm resolves a provider constant (qualified paths are allowed). The
/// incoming realization determines the actual entry. Native reads, scans,
/// membership-only representations and shared builds cannot be individually
/// retyped. Use `probe_index` for a deliberate whole-program rewrite.
pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.constant("hash", base::declaration("hash_index"))?;
    lib.constant("sorted_run", base::declaration("sorted_run"))?;
    lib.constant("sort", base::declaration("sort"))?;
    lib.rewrite("materialize", cq_structure_selection::materialize_base_relations)?;
    lib.rewrite("lookahead", |input: &Realization, args| {
        let structures = cq_vectorize::compile_with(&input.physical, &input.structures, args)?;
        Ok(Realization::new(input.physical.clone(), structures))
    })?;
    lib.optimization::<Realization, Realization, ()>("probe_provider", |names, args| {
        let (site, reader, rhs, arms) = (|p: ParseStream| {
            let site = ir::symbol_name(&p.parse()?);
            p.parse::<Token![,]>()?;
            let reader = ir::symbol_name(&p.parse()?);
            p.parse::<Token![,]>()?;
            let rhs = ir::symbol_name(&p.parse()?);
            let mut arms = std::collections::BTreeMap::new();
            if p.is_empty() {
                return Err(p.error("a provider choice requires at least one arm"));
            }
            while !p.is_empty() {
                p.parse::<Token![,]>()?;
                let arm = p.parse::<Ident>()?;
                p.parse::<Token![=]>()?;
                let declaration = names.resolve::<Declaration>(p)?;
                if arms.insert(ir::symbol_name(&arm), declaration).is_some() {
                    return Err(syn::Error::new(arm.span(), format!("repeated arm `{arm}`")));
                }
            }
            Ok((site, reader, rhs, arms))
        }).parse2(args)?;
        let arms = Rc::new(arms.into_iter().map(|(arm, declaration)| {
            Ok((arm, Rc::new(declaration.instance()), replacement(declaration, Capability::Exact)?))
        }).collect::<Result<Vec<_>>>()?);
        let labels = Rc::clone(&arms);
        let expected = Rc::clone(&arms);
        Ok(Optimization::checked(
            move |_, source| payload_entry(source, &reader, &rhs),
            move |_, source, _| {
                let cases = labels.iter().enumerate().map(|(i, (arm, ..))| {
                    (arm.clone(), Expression::generate(move || Ok(i)))
                }).collect();
                let source = Rc::new(source);
                match Expression::choose(site.clone(), cases) {
                    Ok(choice) => choice.then(move |i| Ok((Rc::clone(&source), i))).into(),
                    Err(message) => Search::invalid(message),
                }
            },
            move |_, index, (_, i)| Ok((index.clone(), Rc::clone(&expected[*i].1))),
            move |(source, i), (index, _)| {
                let structures = arms[i].2(&source, quote!(entry(#index)))?;
                Ok(Realization::new(source.physical.clone(), structures))
            },
            |_, _, (index, expected), result| {
                result.check()?;
                let selected = result.structures.structures.entries.get(index.index as usize)
                    .and_then(|entry| entry.structure.provider());
                if !selected.is_some_and(|(provider, _)| provider == expected.as_ref()) {
                    return Err(ExportError("lowering did not realize the selected probe provider".into()));
                }
                Ok(())
            },
        ))
    })?;
    lib.pass("probe_index", |names, args| {
        retype(names.value::<Declaration>(args)?, Capability::Exact, |_| {
            Ok(quote!(kind(payload)))
        })
    })?;
    lib.pass("distinct_rows", |names, args| {
        let (result, declaration) = (|p: ParseStream| {
            let result = p.parse::<Ident>()?;
            p.parse::<Token![,]>()?;
            Ok((result, names.resolve::<Declaration>(p)?))
        }).parse2(args)?;
        retype(declaration, Capability::Distinct, move |source| {
            let table = &source.structures.structures;
            let index = table.entries.iter().position(|entry| {
                entry.name == result && matches!(&entry.structure, Structure::Rows { provider, .. }
                    if table.providers.facts(provider).is_some_and(|f| f.reads(&Capability::Distinct)))
            }).ok_or_else(|| ExportError(format!("`{result}` has no distinct row storage")))?;
            let index = syn::Index::from(index);
            Ok(quote!(entry(#index)))
        })
    })?;
    Ok(lib)
}
