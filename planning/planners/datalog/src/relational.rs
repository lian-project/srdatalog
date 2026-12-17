//! Interpret provider constants at MiniLinq's Physical / Structures boundary.
//! The package owns the requirements. No provider name enters the evaluator.
use super::Library;
use cq_cost::cost::formula::schedule::Decisions;
use cq_cost_model::record::{ExportError, Result};
use cq_lang_structures::{
    self as ir, Declaration, Structure,
    provider::{Capability, base},
};
use cq_schedule::contract::Pass;
use cq_stage::Language;
use proc_macro2::TokenStream;
use quote::quote;
use syn::{
    Ident, Token,
    parse::{ParseStream, Parser},
};

pub type Realization = cq_stage::Structures<ir::physical::Program, ir::Program>;

type Rewrite = Pass<Realization, Realization, (), ExportError>;

// Resolve and check the static argument even in alternatives not yet chosen.
// The actual reader, levels, native support and remaining uses are checked by
// MiniLinq at application time, not inferred from the identifier or Rust type.
fn retype<F>(
    declaration: &Declaration,
    required: Capability,
    selector: F,
) -> Result<impl Fn(&(), &mut Decisions) -> Result<Rewrite> + use<F>>
where
    F: Fn(&Realization) -> Result<TokenStream> + Clone + 'static,
{
    if declaration.facts.composition.is_some() || !declaration.facts.reads(&required) {
        return Err(ExportError(format!(
            "expected a standalone provider supporting {required:?}"
        )));
    }
    let instance = declaration.instance();
    let declarations = quote!(providers { #declaration });
    let token = declaration.token.clone();
    Ok(move |_: &(), _: &mut Decisions| {
        let selector = selector.clone();
        let declarations = declarations.clone();
        let token = token.clone();
        let instance = instance.clone();
        Ok(Pass::checked(
            move |_, source: &Realization| {
                source.check()?;
                let at = selector(source)?;
                Ok(quote!(#declarations #at => #instance))
            },
            |mut source, args: &TokenStream| {
                source.structures = cq_structure_selection::retype(
                    &source.physical,
                    &source.structures,
                    args.clone(),
                )?;
                Ok(source)
            },
            move |_, _, result| {
                if result.structures.structures.providers.get(&token).is_none() {
                    return Err(ExportError(
                        "selected provider missing from Structures".into(),
                    ));
                }
                Ok(())
            },
        ))
    })
}

/// The caller supplies a checked realization, not a Datalog Round. An
/// application can install additional `Declaration` values under any names.
pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.constant("hash", base::declaration("hash_index"))?;
    lib.constant("sorted_run", base::declaration("sorted_run"))?;
    lib.constant("sort", base::declaration("sort"))?;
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
