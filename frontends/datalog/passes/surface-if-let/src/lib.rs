//! Raw-token if-let expansion. Its meaning is the checked generator translation.
use cq_datalog_support::ensure;
use cq_lang_datalog_source::{self as source, BodyItem, Query};
use cq_syntax::rust;
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use syn::Expr;
// Only a refutable binding can change a query. Keep its original for
// independent checking; all other syntax stays in the parsed program.
fn expand_query(query: &mut Query) -> syn::Result<()> {
    let mut expanded = None;
    for (i, item) in query.body.iter().enumerate() {
        let BodyItem::Filter(filter) = item else {
            continue;
        };
        let Expr::Let(binding) = rust::unparen(&filter.condition) else {
            continue;
        };
        let pattern = &binding.pat;
        let expression = &binding.expr;
        let bindings = rust::bindings(pattern);
        expanded.get_or_insert_with(|| query.clone()).body[i] = syn::parse2(quote! {
            for (#(#bindings,)*) in match #expression {
                #pattern => ::core::option::Option::Some((#(#bindings,)*)),
                _ => ::core::option::Option::None,
            }
        })?;
    }
    if let Some(expanded) = expanded {
        // Reclassify predicates with the new bindings in scope.
        let after = syn::parse2(expanded.into_token_stream())?;
        check_query(query, &after)?;
        *query = after;
    }
    Ok(())
}

/// Typed translation. The stage runner must check the Source result.
pub fn translate(tokens: &TokenStream) -> syn::Result<source::Program> {
    let mut program: source::Program = syn::parse2(tokens.clone())?;
    for query in &mut program.rules {
        expand_query(query)?;
    }
    Ok(program)
}

pub fn compile(tokens: &TokenStream) -> syn::Result<TokenStream> {
    let program = translate(tokens)?;
    // The macro boundary carries tokens, not the typed program.
    let tokens = program.to_token_stream();
    let emitted = syn::parse2(tokens.clone())?;
    source::contract::check(&emitted)?;
    ensure(
        program == emitted,
        &emitted,
        "surface serialization changed Source",
    )?;
    Ok(tokens)
}

/// Validate each clause against the surface relation, without invoking expansion.
pub fn check(tokens: &TokenStream, target: &TokenStream) -> syn::Result<()> {
    let original: source::Program = syn::parse2(tokens.clone())?;
    let target: source::Program = syn::parse2(target.clone())?;
    source::contract::check(&target)?;
    ensure(
        original.name == target.name
            && original.declarations == target.declarations
            && original.outputs == target.outputs
            && original.observer == target.observer
            && original.models == target.models
            && original.labels == target.labels
            && original.evidence == target.evidence
            && original.declared_evidence == target.declared_evidence
            && original.invariants == target.invariants
            && original.views == target.views
            && original.specializations == target.specializations
            && original.rules.len() == target.rules.len(),
        &target,
        "surface expansion changed declarations or rule count",
    )?;
    for (before, after) in original.rules.iter().zip(&target.rules) {
        if before != after {
            check_query(before, after)?;
        }
    }
    Ok(())
}

fn check_query(before: &Query, after: &Query) -> syn::Result<()> {
    ensure(
        before.head == after.head && before.body.len() == after.body.len(),
        after,
        "surface expansion changed head or clause count",
    )?;
    let mut expected = before.clone();
    for (item, actual) in expected.body.iter_mut().zip(&after.body) {
        if let BodyItem::Filter(filter) = item {
            if let Expr::Let(binding) = rust::unparen(&filter.condition) {
                let pattern = &binding.pat;
                let expression = &binding.expr;
                let bindings = rust::bindings(pattern);
                let generator: BodyItem = syn::parse2(quote!(
                    for (#(#bindings,)*) in match #expression {
                        #pattern => ::core::option::Option::Some((#(#bindings,)*)),
                        _ => ::core::option::Option::None,
                    }
                ))?;
                ensure(
                    &generator == actual,
                    actual,
                    "if-let generator does not match pattern and expression",
                )?;
                *item = generator;
            }
        }
    }
    // Reclassification is syntax, not expansion: new binders can turn
    // subsequent CQ conditions into equalities or constraints.
    let expected: Query = syn::parse2(expected.to_token_stream())?;
    ensure(
        &expected == after,
        after,
        "surface expansion changed written clauses",
    )
}
