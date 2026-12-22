//! Products of local view decisions, not vectors of transformed programs.
//! Only reached selections construct a Source or Strata.
use super::Library;
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_specialize::{Filter, Selection, Site, compile_selected, eligible, visit_filters};
use cq_datalog_stratify::{
    factor::{Discovery, FactorDomain, Factors, Sharing},
    fold_projection::{ProjectionDomain, Projections, maintenance},
};
use cq_lang_datalog_round::seminaive::source;
use cq_lang_datalog_round::seminaive::strata::{self, Program};
use cq_schedule::{
    contract::{Optimization, Pass},
    symbolic::{Bindings, Expression, Search},
};
use cq_stage::Language;
use cq_stage_schedule::Stages;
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

/// Bounded discovery may additionally request `within_rule` sharing.
pub struct FactorOptions {
    prefix: syn::Ident,
    discovery: Discovery,
    sharing: Sharing,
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
        let sharing = if input.is_empty() {
            Sharing::AcrossRules
        } else {
            input.parse::<syn::Token![,]>()?;
            let scope: syn::Ident = input.parse()?;
            if scope != "within_rule" {
                return Err(syn::Error::new(scope.span(), "expected within_rule"));
            }
            Sharing::AcrossOccurrences
        };
        Ok(Self {
            prefix,
            discovery,
            sharing,
        })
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
    let mut space = Factors::discover_sharing(source, options.discovery, options.sharing)?;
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

// One bit per *original* position. A predicate name or a set of clauses
// would confuse duplicates, and compacting after a deletion would make
// two different state interfaces share a receipt.
fn deletions(key: &str) -> impl Iterator<Item = String> + use<> {
    let bytes = key.as_bytes().to_vec();
    (0..bytes.len()).filter_map(move |i| {
        if bytes[i] == b'0' {
            return None;
        }
        let mut next = bytes.clone();
        next[i] = b'0';
        Some(String::from_utf8(next).unwrap())
    })
}

fn members(
    prefix: &str,
    limit: usize,
    domain: maintenance::Representations,
) -> Search<'static, maintenance::Representation, ExportError> {
    let width = domain.width();
    Search::group(
        format!("{prefix}.state"),
        "1".repeat(width),
        limit,
        move |raw| {
            let positions = raw.bytes().enumerate().filter_map(|(i, b)| (b == b'1').then_some(i));
            let Some(member) = domain.normalize(positions)? else {
                return Ok(None);
            };
            let mut mask = vec![b'0'; width];
            for &i in member.retained() {
                mask[i] = b'1';
            }
            Ok(Some((String::from_utf8(mask).unwrap(), member)))
        },
        deletions,
    )
}

/// A generated program with its feedback interface. Position i in
/// `retained()` names the original view supplying Old{i} and State{i}.
pub struct MaintenancePlan {
    pub program: source::Program,
    member: Rc<maintenance::Representation>,
}

impl MaintenancePlan {
    pub fn retained(&self) -> &[usize] {
        self.member.retained()
    }

    /// Attach statistics measured for the same previous snapshot and batch.
    /// OldN and optional StateN facts use original stored positions. BatchN
    /// and TempN keep their numbering. Never substitute input statistics
    /// for the result of a fixed point.
    pub fn with_evidence(
        mut self,
        evidence: &cq_syntax::declared_evidence::DeclaredEvidence,
    ) -> Result<source::Program> {
        use cq_syntax::declared_evidence::DeclaredEvidence;
        use quote::format_ident;
        let mut by_name = std::collections::BTreeMap::new();
        for b in &evidence.bindings {
            if by_name.insert(&b.relation, b).is_some() {
                return Err(ExportError(format!("duplicate maintenance evidence for {}", b.relation)));
            }
        }
        let mut bindings = Vec::new();
        let mut attach = |original: &syn::Ident, relation, required| -> Result<()> {
            if let Some(binding) = by_name.get(original) {
                bindings.push(cq_syntax::declared_evidence::RelationBinding {
                    relation, ..(**binding).clone()
                });
            } else if required {
                return Err(ExportError(format!("missing maintenance evidence for {original}")));
            }
            Ok(())
        };
        for (i, slot) in self.retained().iter().enumerate() {
            attach(&format_ident!("Old{slot}"), format_ident!("Old{i}"), true)?;
            attach(&format_ident!("State{slot}"), format_ident!("State{i}"), false)?;
        }
        // Synthesis emits a pair (Old, State) per slot, then the fixed
        // batch interface, optional temporaries and the query answer.
        for d in self.program.declarations.iter().skip(2 * self.retained().len()) {
            attach(&d.name, d.name.clone(), d.value.is_some())?;
        }
        self.program.declared_evidence = Some(DeclaredEvidence {
            document: evidence.document.clone(), bindings,
        });
        self.program.check()?;
        Ok(self.program)
    }
}

/// One observation, with a separate dense state interface per alternative.
/// Compose via `bind` with implementation rules for the actual generated
/// Source. Supply evidence for that layout, not the original predicates.
pub fn representations(
    prefix: &str,
    limit: usize,
    domain: maintenance::Representations,
) -> Search<'static, MaintenancePlan, ExportError> {
    let site = format!("{prefix}.round");
    members(prefix, limit, domain).bind(move |member| {
        let member = Rc::new(member);
        let mut arms = vec![("direct".into(), Expression::generate(|| Ok(false)))];
        if member.supports_factoring() {
            arms.push(("factored".into(), Expression::generate(|| Ok(true))));
        }
        match Expression::choose(site.clone(), arms) {
            Ok(choice) => choice.then(move |factored| Ok(MaintenancePlan {
                program: member.compile(factored)?,
                member: Rc::clone(&member),
            })).into(),
            Err(e) => Search::invalid(e),
        }
    })
}

fn representation_plans(
    prefix: String,
    limit: usize,
    request: maintenance::Request,
) -> Optimization<proc_macro2::TokenStream, source::Program, (), ExportError> {
    Optimization::nested(
        move |_, tokens| Ok(((), request.representations(syn::parse2(tokens)?)?, ())),
        move |(), domain| representations(&prefix, limit, domain),
        |_, (), plan| Ok((plan.program, plan.member)),
        |_, (), member, program| {
            // The compiler has checked each rule. The graph additionally
            // promises the ordered, dense feedback interface plus Answer.
            if program.outputs.len() != member.retained().len() + 1
                || program.outputs.last().unwrap() != "Answer"
                || program.outputs.iter().take(member.retained().len()).enumerate()
                    .any(|(i, name)| name != format!("State{i}").as_str())
            {
                return Err(ExportError("wrong maintenance output interface".into()));
            }
            Ok(())
        },
    )
}

pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    // This is a different input and output interface, not an endomorphism
    // of Source. Link it as a front end rather than a schedule rewrite.
    lib.translation::<proc_macro2::TokenStream, source::Program>("maintenance", |tokens, args| {
        let request: maintenance::Request = syn::parse2(args)?;
        request.compile(&syn::parse2(tokens.clone())?)
    })?;
    lib.optimization("representations", |_, args| {
        use syn::parse::Parser;
        let parse = |input: syn::parse::ParseStream<'_>| {
            let prefix: syn::Ident = input.parse()?;
            input.parse::<syn::Token![,]>()?;
            let limit = input.parse::<syn::LitInt>()?.base10_parse()?;
            input.parse::<syn::Token![,]>()?;
            Ok(representation_plans(prefix.to_string(), limit, input.parse()?))
        };
        Ok(parse.parse2(args)?)
    })?;
    lib.pass::<source::Program, source::Program, (), _>("require_maintenance", |_, args| {
        let request = Rc::new(syn::parse2::<maintenance::Request>(args)?);
        Ok(move |_: &(), _: &mut ()| {
            let request = Rc::clone(&request);
            Ok(Pass::require(move |_, input| {
                if request.select(input)?.feasible {
                    Ok(())
                } else {
                    Err(ExportError("no maintainable subset answers the query".into()))
                }
            }))
        })
    })?;
    lib.optimization("factor", |_, args| {
        let FactorOptions {
            prefix,
            discovery,
            sharing,
        } = syn::parse2(args)?;
        let prefix: Rc<str> = prefix.to_string().into();
        Ok(Optimization::nested(
            move |_: &(), input| {
                Ok((
                    Rc::clone(&prefix),
                    Factors::discover_sharing(input, discovery, sharing)?,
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
