use cq_datalog_support::Fresh;
use cq_lang_datalog_source::{View, views};
use cq_lang_datalog_incremental as incremental;
use cq_syntax::symbol_name;
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::BTreeMap;

/// Execute the recorded covering variants, not a newly selected cover.
pub fn emit(program: &incremental::Program) -> syn::Result<TokenStream> {
    let analysis = incremental::contract::check(program)?;
    let source = &program.strata.source;
    let mut fresh = Fresh::new(program);
    let state = fresh.id("reference_state");
    let component = fresh.id("reference_component");
    let seed = fresh.id("reference_seed");
    let changed = fresh.id("reference_changed");
    let mut positions = analysis.positions.clone();
    let mut initial = Vec::new();
    let mut domains = super::reference::domains(&source.declarations);
    for declaration in &source.declarations {
        let types = declaration.columns.iter().map(|c| &c.ty);
        let tuple = quote!((#(#types,)*));
        initial.push(if let Some(value) = &declaration.value {
            let value = &value.expression;
            let row = fresh.id("reference_input");
            quote!(::std::iter::IntoIterator::into_iter(#value)
                .map(|#row| ::std::borrow::Borrow::<#tuple>::borrow(&#row).clone())
                .collect::<::std::collections::HashSet<#tuple>>())
        } else {
            quote!(::std::collections::HashSet::<#tuple>::new())
        });
    }
    for delta in &program.deltas {
        positions.insert(symbol_name(&delta.name), initial.len());
        let relation = domains[&symbol_name(&delta.relation)].clone();
        domains.insert(symbol_name(&delta.name), relation);
        let declaration = &source.declarations[analysis.positions[&symbol_name(&delta.relation)]];
        let types = declaration.columns.iter().map(|c| &c.ty);
        initial.push(quote!(::std::collections::HashSet::<(#(#types,)*)>::new()));
    }
    let inputs = super::reference::Inputs {
        state: &state,
        positions: &positions,
        domains: &domains,
        borrowed_negative_inputs: &[],
    };
    // DL-FilterView: a view heads no variant and is no component member. Its
    // state is its definition over its base's initial state, extended in the
    // base's publication by its definition over the base's new delta.
    let mut loads = Vec::new();
    for view in &source.views {
        let field = syn::Index::from(analysis.positions[&symbol_name(&view.name)]);
        let rows = view_rows(view, &view.base, source, inputs, &mut fresh)?;
        loads.push(quote!(#state.#field = #rows;));
    }
    let mut arms = Vec::new();
    for (index, members) in analysis.components.iter().enumerate() {
        let candidates: BTreeMap<_, _> = members
            .iter()
            .map(|i| (*i, fresh.id("reference_candidates")))
            .collect();
        let declarations = members.iter().map(|i| {
            let name = &candidates[i];
            let types = source.declarations[*i].columns.iter().map(|c| &c.ty);
            quote!(let mut #name = ::std::collections::HashSet::<(#(#types,)*)>::new();)
        });
        let mut variants = Vec::new();
        for variant in &program.variants {
            let head = analysis.positions[&symbol_name(&variant.query.head.relation)];
            if !members.contains(&head) {
                continue;
            }
            let is_seed = variant.delta.is_none();
            let body = super::reference::body(
                &variant.query.body.iter().collect::<Vec<_>>(),
                &variant.query.head.args.iter().collect::<Vec<_>>(),
                &candidates[&head],
                inputs,
                BTreeMap::new(),
                &mut fresh,
            )?;
            variants.push(quote!(if #seed == #is_seed { #body }));
        }
        let mut publication = Vec::new();
        for &i in members {
            let name = &source.declarations[i].name;
            let full = syn::Index::from(i);
            let delta = &analysis.deltas[&symbol_name(name)];
            let delta_field = syn::Index::from(positions[&symbol_name(delta)]);
            let candidates = &candidates[&i];
            publication.push(quote! {
                #candidates.retain(|row| !#state.#full.contains(row));
                #changed |= !#candidates.is_empty();
                #state.#full.extend(#candidates.iter().cloned());
                #state.#delta_field = #candidates;
            });
            for view in source.views.iter().filter(|view| symbol_name(&view.base) == symbol_name(name)) {
                let view_full = syn::Index::from(analysis.positions[&symbol_name(&view.name)]);
                let view_delta =
                    syn::Index::from(positions[&symbol_name(&analysis.deltas[&symbol_name(&view.name)])]);
                let rows = view_rows(view, delta, source, inputs, &mut fresh)?;
                publication.push(quote! {
                    #state.#view_delta = #rows;
                    #state.#view_full.extend(#state.#view_delta.iter().cloned());
                });
            }
        }
        arms.push(quote!(#index => {
            #(#declarations)*
            #(#variants)*
            let mut #changed = false;
            #(#publication)*
            #changed
        }));
    }
    let count = analysis.components.len();
    let outputs: Vec<_> = source
        .outputs
        .iter()
        .map(|name| {
            let field = syn::Index::from(analysis.positions[&symbol_name(name)]);
            quote!(#state.#field)
        })
        .collect();
    let answer = if outputs.len() == 1 {
        outputs[0].clone()
    } else {
        quote!((#(#outputs,)*))
    };
    Ok(quote!({
        let #state = ::cq_datalog_testkit::eval_incremental(
            || {
                #[allow(unused_mut)]
                let mut #state = (#(#initial,)*);
                #(#loads)*
                #state
            },
            #count,
            |#state, #component, #seed| match #component {
                #(#arms,)*
                _ => unreachable!("reference component index"),
            },
        );
        #answer
    }))
}

/// Formal rule DL-FilterView (Incremental reference): the rows of `view` over
/// the rows of `relation` (its base, or its base's delta), evaluated by the
/// reference body evaluator from the view's definition: one fresh variable
/// per base column, each constant `v == (c)`, each repeat `v_first ==
/// v_second`, each predicate renamed to the variables, the head projecting
/// the view's columns.
fn view_rows(
    view: &View,
    relation: &syn::Ident,
    source: &cq_lang_datalog_source::Program,
    inputs: super::reference::Inputs<'_>,
    fresh: &mut Fresh,
) -> syn::Result<TokenStream> {
    let variables: Vec<syn::Ident> =
        (0..view.args.len()).map(|_| fresh.id("reference_view_column")).collect();
    let constants = view.constants().into_iter().map(|(position, constant)| {
        let variable = &variables[position];
        quote!(where #variable == (#constant))
    });
    let repeats = view.repeats().into_iter().map(|(second, first)| {
        let (first, second) = (&variables[first], &variables[second]);
        quote!(where #first == #second)
    });
    let names = view
        .positions()
        .into_iter()
        .map(|(name, position)| (name, variables[position].clone()))
        .collect();
    let predicates = view.predicates.iter().map(|predicate| {
        views::rename(predicate, &names)
            .expect("checked view predicates name view columns")
            .cq_tokens()
    });
    let name = &view.name;
    let head = view.columns().into_iter().map(|column| &variables[column]);
    let query: cq_lang_datalog_source::Query = syn::parse2(quote!(
        #name(#(#head),*) :- #relation(#(#variables),*) #(, #constants)* #(, #repeats)* #(, where #predicates)*;
    ))?;
    let declaration = &source.declarations[inputs.positions[&symbol_name(name)]];
    let types = declaration.columns.iter().map(|column| &column.ty);
    let rows = fresh.id("reference_view_rows");
    let body = super::reference::body(
        &query.body.iter().collect::<Vec<_>>(),
        &query.head.args.iter().collect::<Vec<_>>(),
        &rows,
        inputs,
        BTreeMap::new(),
        fresh,
    )?;
    Ok(quote!({
        let mut #rows = ::std::collections::HashSet::<(#(#types,)*)>::new();
        #body
        #rows
    }))
}
