//! Run the same provider contracts with and without the stock backends.
#[path = "support/advice.rs"]
mod advice;
#[path = "support/provider.rs"]
mod provider;
#[path = "support/width.rs"]
mod width;
#[path = "support/batched.rs"]
mod batched;

use advice::{Fixture, config, evidence, program};
use cq_cost::{cost, export};
use cq_cost_model as model;
use quote::ToTokens;

#[test]
fn persistent_input_indexes_are_charged_once_across_strata() {
    let files = Fixture::new(); let evidence = evidence(&files); let input = program(&evidence);
    let mut source: cq_lang_datalog_round::seminaive::source::Program = syn::parse_str(&input.source).unwrap();
    let mut output = source.declarations[2].clone(); output.name = syn::parse_quote!(Out2);
    source.declarations.push(output);
    source.outputs.push(syn::parse_quote!(Out2));
    source.models.insert("Out2".into(), syn::parse_quote!(set));
    let mut query = source.rules[0].clone(); query.head.relation = syn::parse_quote!(Out2);
    source.rules.push(query); source.labels.push(Some(syn::parse_quote!(Second)));
    let input = export::compile_datalog(&source.to_token_stream().to_string(), config()).unwrap();
    let report = cost::analyze(&input, &evidence, "cpu").unwrap();
    assert_eq!(report.holes.len(), 2);
    let mut holes = report.holes.iter().collect::<Vec<_>>(); holes.sort_by_key(|h| h.planning_rank);
    assert_ne!(holes[0].origin, holes[1].origin);
    let first = &holes[0].candidates[holes[0].selected];
    let second = &holes[1].candidates[holes[1].selected];
    assert!(first.plan.demands.is_subset(&holes[1].shared_before));
    let upper = |cost: &model::LinearCost| model::bounds::upper(cost, &evidence).unwrap().unwrap().exact().unwrap();
    assert!(upper(first.cost.whole_run.as_ref().unwrap()) > upper(second.cost.whole_run.as_ref().unwrap()));
    #[cfg(feature = "stock")]
    provider::shared_indexes(input, &evidence);
}
