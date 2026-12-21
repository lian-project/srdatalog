//! Products of local view decisions, not vectors of transformed programs.
//! Only reached selections construct a Source or Strata.
use super::Library;
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_specialize::{Filter, Selection, Site, compile_selected, eligible, visit_filters};
use cq_datalog_stratify::{
    factor::{Discovery, FactorDomain, Factors},
    fold_projection::{ProjectionDomain, Projections},
};
use cq_lang_datalog_round::seminaive::source;
use cq_lang_datalog_round::seminaive::strata::{self, Program};
use cq_schedule::{
    contract::Optimization,
    symbolic::{Bindings, Expression, Search},
};
use cq_stage::Language;
use std::rc::Rc;

fn key(prefix: &str, source: &Program, site: Site) -> String {
    let rule = source.source.labels[site.rule]
        .as_ref()
        .map_or_else(|| site.rule.to_string(), ToString::to_string);
    let atom = source.source.rules[site.rule].body[site.clause]
        .atom()
        .expect("eligible filter is a positive atom");
    match site.filter {
        Filter::Pattern => format!("{prefix}.{rule}.{}@{}.pattern", atom.relation, site.clause),
        Filter::Predicate(p) => format!(
            "{prefix}.{rule}.{}@{}.where@{p}",
            atom.relation, site.clause
        ),
    }
}

/// Start from the stock policy without an exhaustive search. Remove just
/// the keys to tune, then pass the remaining pins to `Search::select`.
pub fn default_bindings(prefix: &syn::Ident, source: &Program) -> Result<Bindings> {
    let prefix = prefix.to_string();
    let mut bindings = Bindings::new();
    visit_filters(source, |site, selected| {
        let arm = if selected { "materialize" } else { "inline" };
        bindings.insert(key(&prefix, source, site), arm.into());
    })?;
    Ok(bindings)
}

fn placement(prefix: String) -> Optimization<Program, Program, (), ExportError> {
    Optimization::checked(
        |_, source| Ok(eligible(source)?),
        move |_, source, sites| {
            let mut choices = Vec::with_capacity(sites.len());
            for site in sites {
                let choice = Expression::choose(
                    key(&prefix, &source, *site),
                    vec![
                        ("inline".into(), Expression::generate(|| Ok(false))),
                        ("materialize".into(), Expression::generate(|| Ok(true))),
                    ],
                );
                match choice {
                    Ok(choice) => choices.push(choice),
                    Err(e) => return Search::invalid(e),
                }
            }
            let source = Rc::new(source);
            Expression::sequence(choices)
                .then(move |bits| Ok((Rc::clone(&source), bits)))
                .into()
        },
        |_, sites, (source, bits)| {
            let selection: Selection = sites
                .iter()
                .zip(bits)
                .filter_map(|(&site, &take)| take.then_some(site))
                .collect();
            Ok((Rc::clone(source), selection))
        },
        |(source, _), (_, selection)| Ok(compile_selected(&source, selection)?),
        |_, _, (source, _), output| {
            // The pass has checked exact substitution. Also require the same
            // Strata rewrite relation as the ordinary manual graph edge.
            strata::check_rewrite(source, output)?;
            Ok(())
        },
    )
}

// Each prefix exposes just the next consumer. The compiler, not the
// schedule language, determines which producers remain admissible.
fn projection_search(
    prefix: Rc<str>,
    space: Projections,
) -> Search<'static, Projections, ExportError> {
    let Some(consumer) = space.consumer() else {
        return Search::pure(space);
    };
    Search::trie(
        format!("{prefix}.{consumer}"),
        space.choices(),
        ProjectionDomain::expand,
    )
    .bind(move |next| projection_search(Rc::clone(&prefix), next))
}

fn projections(
    prefix: syn::Ident,
    producer: Option<syn::Ident>,
) -> Optimization<source::Program, source::Program, (), ExportError> {
    let prefix: Rc<str> = prefix.to_string().into();
    Optimization::nested(
        move |_, input| {
            let space = Projections::discover(input, producer.as_ref())?;
            Ok((Rc::clone(&prefix), space, ()))
        },
        projection_search,
        |_, (), space| Ok((space.finish()?, space)),
        |_, (), space, output| {
            output.check()?;
            source::Program::check_rewrite(space.source(), output)?;
            Ok(())
        },
    )
}

/// A site prefix and optional `subsets(width, limit)` or `unordered(width, limit)`.
pub struct FactorOptions {
    prefix: syn::Ident,
    discovery: Discovery,
}

impl syn::parse::Parse for FactorOptions {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let prefix = input.parse()?;
        let discovery = if input.is_empty() {
            Discovery::Intervals
        } else {
            input.parse::<syn::Token![,]>()?;
            let mode: syn::Ident = input.parse()?;
            if mode != "subsets" && mode != "unordered" {
                return Err(syn::Error::new(
                    mode.span(),
                    "expected subsets(width, limit) or unordered(width, limit)",
                ));
            }
            let bounds;
            syn::parenthesized!(bounds in input);
            let max_atoms = bounds.parse::<syn::LitInt>()?.base10_parse()?;
            bounds.parse::<syn::Token![,]>()?;
            let limit = bounds.parse::<syn::LitInt>()?.base10_parse()?;
            if !bounds.is_empty() {
                return Err(bounds.error("expected just width and limit"));
            }
            if mode == "unordered" {
                Discovery::Unordered { max_atoms, limit }
            } else {
                Discovery::Subsets { max_atoms, limit }
            }
        };
        Ok(Self { prefix, discovery })
    }
}

/// Complete a partial manual selection for one factor operation. A choice
/// can expose or hide later joins, so follow the selected branch rather
/// than editing the receipt of an all-inline (or all-shared) program.
pub fn factor_bindings(
    options: &FactorOptions,
    source: source::Program,
    mut edits: Bindings,
) -> Result<Bindings> {
    let prefix = &options.prefix;
    let mut space = Factors::discover_with(source, options.discovery)?;
    let mut bindings = Bindings::new();
    while let Some(site) = space.site() {
        let key = format!("{prefix}.{site}");
        if let Some(arm) = edits.remove(&key) {
            let request = Bindings::from([(key.clone(), arm)]);
            space = Search::<_, ExportError>::trie(key, space.choices(), FactorDomain::expand)
                .replay(&request)
                .map_err(|e| ExportError(e.to_string()))?;
            bindings.extend(request);
        } else {
            bindings.insert(key, "inline".into());
            space = space.choose(false)?;
        }
    }
    if let Some((key, _)) = edits.first_key_value() {
        return Err(ExportError(format!("unknown or inactive factor `{key}`")));
    }
    Ok(bindings)
}

fn factor_search(prefix: Rc<str>, space: Factors) -> Search<'static, Factors, ExportError> {
    let Some(site) = space.site() else {
        return Search::pure(space);
    };
    Search::trie(
        format!("{prefix}.{site}"),
        space.choices(),
        FactorDomain::expand,
    )
    .bind(move |next| factor_search(Rc::clone(&prefix), next))
}

pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.optimization("factor", |_, args| {
        let FactorOptions { prefix, discovery } = syn::parse2(args)?;
        let prefix: Rc<str> = prefix.to_string().into();
        Ok(Optimization::nested(
            move |_: &(), input| {
                Ok((
                    Rc::clone(&prefix),
                    Factors::discover_with(input, discovery)?,
                    (),
                ))
            },
            factor_search,
            |_, (), space| Ok((space.propose()?, space)),
            |_, (), space, output| {
                space.validate(output)?;
                Ok(())
            },
        ))
    })?;
    lib.optimization("projections", |_, args| {
        use syn::parse::Parser;
        let parse = |input: syn::parse::ParseStream<'_>| {
            let site = input.parse()?;
            let producer = if input.is_empty() {
                None
            } else {
                input.parse::<syn::Token![,]>()?;
                Some(input.parse()?)
            };
            Ok((site, producer))
        };
        let (site, producer) = parse.parse2(args)?;
        Ok(projections(site, producer))
    })?;
    lib.optimization("select", |_, args| {
        Ok(placement(syn::parse2::<syn::Ident>(args)?.to_string()))
    })?;
    Ok(lib)
}

#[cfg(test)]
mod tests {
    use cq_lang_datalog_round::{self as round, seminaive::source};
    use cq_schedule::symbolic::Bindings;

    #[test]
    fn stock_bindings_preserve_mixed_defaults_and_bound_the_search() {
        use cq_datalog_configuration::passes;
        use quote::quote;
        let query: source::Program = syn::parse_quote! {
            struct Paths;
            relation Edge(x:i32,y:i32,tag:i32) = (edges);
            relation R(x:i32,y:i32);
            output R;
            Seed: R(*x,*y) :- Edge(x,y,0i32), where x > 1i32;
            Step: R(*x,*z) :- R(x,y), Edge(y,z,_), where x != 7i32, where z < 20i32;
        };
        let strata = passes::stratify(&query, quote!()).unwrap();
        let mut pins = super::default_bindings(&syn::parse_quote!(filters), &strata).unwrap();
        let search = || super::placement("filters".into()).run(&(), strata.clone());
        let default = passes::specialize(&strata, quote!()).unwrap();
        assert_eq!(search().replay(&pins).unwrap(), default);
        assert_eq!(pins["filters.Seed.Edge@0.pattern"], "materialize");
        assert_eq!(pins["filters.Seed.Edge@0.where@1"], "inline");
        assert_eq!(pins["filters.Step.Edge@1.where@3"], "materialize");
        let delta = "filters.Step.R@0.where@2";
        assert_eq!(pins.remove(delta).unwrap(), "inline");
        let mut visited = 0;
        let (receipt, chosen) = search()
            .select(&pins, |candidate| {
                visited += 1;
                Ok(candidate.source.rules[1].body.len())
            })
            .unwrap();
        assert_eq!(visited, 2);
        assert_eq!(receipt[delta], "materialize");
        assert_eq!(chosen, passes::specialize(&strata, quote!(
            only(Seed, Edge@0, pattern); only(Step, R@0, where@2); only(Step, Edge@1, where@3);
        )).unwrap());
        assert!(
            search()
                .replay(&Bindings::from([(
                    "filters.Step.R@0".into(),
                    "materialize".into()
                )]))
                .is_err()
        );
    }

    #[test]
    fn guide_prices_realized_views_and_replays_a_partial_selection() {
        let query: source::Program = syn::parse_quote! {
            struct Closure;
            relation Edge(x:u32, y:u32) = (edges);
            relation Reach(x:u32, y:u32);
            output Reach;
            Seed: Reach(*x,*y) :- Edge(x,y);
            Step: Reach(*x,*z) :- Reach(x,y), Reach(y,z), where y > 3u32;
        };
        let graph = include_str!("../../../../doc/pipeline.md")
            .split_once("### Choosing filtered views")
            .unwrap()
            .1
            .split_once("```text\n")
            .unwrap()
            .1
            .split_once("\n```")
            .unwrap()
            .0;
        let library = crate::library().unwrap();
        let search = || {
            library
                .search::<_, round::Program, _>((), graph, || Ok(query.clone()))
                .unwrap()
        };
        let left = "filters.Step.Reach@0.where@2";
        let right = "filters.Step.Reach@1.where@2";
        let pins = Bindings::from([(left.into(), "materialize".into())]);
        let mut counts = Vec::new();
        let (receipt, selected) = search()
            .select(&pins, |p| {
                let count = p.context.views.len();
                counts.push(count);
                Ok(count)
            })
            .unwrap();
        counts.sort();
        assert_eq!(counts, [1, 2]);
        assert_eq!(receipt[right], "inline");
        assert_eq!(search().replay(&receipt).unwrap(), selected);
        assert!(search().replay(&pins).is_err());
        let manual = |op: &str| {
            let graph = graph.replace("views::select[filters]", op);
            library
                .compile_graph::<_, round::Program, _>((), &graph)
                .unwrap()(query.clone())
            .unwrap()
        };
        assert_eq!(selected, manual("specialize[only(Step, Reach@0);]"));
        for (arm, op) in [
            ("inline", "specialize[only();]"),
            ("materialize", "specialize"),
        ] {
            let both = Bindings::from([(left.into(), arm.into()), (right.into(), arm.into())]);
            assert_eq!(search().replay(&both).unwrap(), manual(op));
        }
    }
}
