//! Datalog graph edges. Pass packets belong to the compiler that consumes them.
use super::{Library, compiler::Compiler};
use cq_cost::cost::invariant_bridges;
use cq_cost_model::record::Result;
use cq_datalog_configuration::passes;
use cq_stage_schedule::Stages;
use cq_lang_datalog_round::{Hole, demands, seminaive::{self, source, strata}};
use proc_macro2::TokenStream;

/// Bridge orders are version-specific Seminaive advice, not a permutation
/// of already materialized layouts. Keep the ordinary driver, selector and
/// conflict checks for any additional Seminaive directives.
fn bridges(input: &strata::Program, arguments: TokenStream) -> syn::Result<seminaive::Program> {
    let plans = invariant_bridges::advise(input)
        .map_err(|error| syn::Error::new(input.source.name.span(), error))?;
    let mut packet = passes::seminaive_packet(seminaive::DriverPolicy::DeltaFirst, &plans);
    packet.extend(arguments);
    passes::seminaive(input, packet)
}

/// Installable independently of any cost model, planning policy or backend.
pub fn library() -> Result<Library> {
    with_compiler(std::rc::Rc::new(super::host::compiler()?))
}

fn requirements(compiler: &Compiler, hole: &Hole) -> syn::Result<Option<demands::Requirements>> {
    if hole.plan.is_none() {
        return Ok(None);
    }
    let report = compiler.stages.observe::<demands::Requirements>(
        Compiler::queue(hole)?, hole.lower, None,
    )?;
    if report.is_none() {
        return Err(syn::Error::new_spanned(
            &hole.pipeline, "selected prefix did not report lookup requirements",
        ));
    }
    Ok(report)
}

pub(super) fn with_compiler(compiler: std::rc::Rc<Compiler>) -> Result<Library> {
    let mut lib = Library::default();
    lib.translation::<TokenStream, source::Program>("surface_if_let", passes::surface_source)?;
    lib.rewrite("unfold", passes::unfold)?;
    lib.rewrite("fold_projection", passes::fold_projection)?;
    lib.translation("stratify", passes::stratify)?;
    lib.rewrite("hoist_invariants", |input, arguments| {
        passes::no_arguments(arguments)?;
        passes::hoist_invariants(input)
    })?;
    lib.rewrite("specialize", passes::specialize)?;
    lib.translation("seminaive", passes::seminaive)?;
    lib.translation("invariant_bridges", bridges)?;
    // Both consume Fork's packet (including its default CQ roles and terminal
    // registry). Fork checks the final holes against Storage's lookup demands.
    let observer = compiler.clone();
    lib.translation("storage", move |source, args| {
        cq_datalog_storage::compile_using(source, args, &|hole| requirements(&observer, hole))
    })?;
    lib.translation("fork", move |source, args| {
        cq_datalog_fork::compile_using(source, args, &|hole| requirements(&compiler, hole))
    })?;
    Ok(lib)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cq_lang_datalog_round as round;
    use quote::quote;

    #[test]
    fn composed_frontend_preserves_the_authored_rule_and_fork_context() -> Result<()> {
        let run = library()?.compile_graph::<TokenStream, round::Program, _>(
            (),
            "fn(tokens) {
                src <- surface_if_let(tokens);
                components <- stratify(src);
                frozen <- hoist_invariants(components);
                views <- specialize(frozen);
                variants <- seminaive[driver(delta_first); plan(Start, difference(at_merge));](views);
                layouts <- storage(variants);
                rounds <- fork(layouts);
                return rounds;
            }",
        )?;
        let program = run(quote! {
            struct Reachability;
            relation Seed(x:i32,y:Option<i32>) = (seed);
            relation Edge(k:u8,x:i32,y:i32) = (edges);
            relation Block(x:i32) = (blocked);
            relation Reach(x:i32,y:i32);
            output Reach;
            Start: Reach(*x,y) :- Seed(x,v), if let Some(y) = *v;
            Reach(*x,*z) :- Reach(x,y), Edge(1u8,y,z), !Block(z);
        })?;
        let variants = &program.storage.seminaive;
        assert_eq!(variants.variants[0].difference, Some(seminaive::Difference::AtMerge));
        assert_eq!(variants.strata.source.invariants[0].rule, 1);
        assert_eq!(program.context.views.len(), 1);
        let erased = strata::invariants::erase(&strata::views::erase(&variants.strata)?)?;
        assert_eq!(
            erased.source.rules[1],
            syn::parse_quote!(
                Reach(*x,*z) :- Reach(x,y), Edge(1u8,y,z), !Block(z);
            )
        );
        assert_eq!(program.terminals, round::TerminalRegistry::default());
        for hole in &program.holes {
            assert!(hole.plan.is_some_and(|plan| plan < hole.lower));
            assert!(hole.facts.consumer_canonical);
            assert_eq!(hole.interface, program.terminals.interface(&hole.pipeline)?);
        }
        Ok(())
    }

    #[test]
    fn seminaive_advice_and_root_choices_use_source_occurrences_and_variant_ids() -> Result<()> {
        let lib = library()?;
        let run = lib.compile_graph::<source::Program, seminaive::Program, _>((),
            "fn(src) {
                s <- stratify(src);
                i <- seminaive[
                    plan(Start, order(Edge@1, Seed@0), min_driven(Edge@1, Seed@0), difference(at(level 1)));
                    factorize_deltas(rejoin_payload, 1, 2);
                ](s);
                return i;
            }",
        )?;
        let input: source::Program = syn::parse_quote! {
            struct Dispatch;
            relation Seed(h:i32,v:i32) = (seed);
            relation Edge(x:i32,y:i32) = (edges);
            relation Tag(h:i32) = (tags);
            relation R(h:i32,v:i32);
            output R;
            Start: R(h,v) :- Seed(h,v), Edge(h,v);
            R(h,y) :- R(h,x), Edge(x,y);
            R(h,y) :- R(h,x), Edge(x,y), Tag(h);
        };
        let variants = run(input.clone())?.variants;
        assert_eq!(variants[0].order, [1, 0]);
        assert_eq!(variants[0].min_driven, [vec![1, 0]]);
        assert_eq!(variants[0].difference, Some(seminaive::Difference::At(1)));
        assert!(variants[1].factorize_delta && !variants[1].rejoin_payload);
        assert!(variants[2].factorize_delta && variants[2].rejoin_payload);
        let invalid = lib.compile_graph::<source::Program, seminaive::Program, _>((),
            "fn(src) { s <- stratify(src); i <- seminaive[factorize_deltas(0);](s); return i; }",
        )?;
        assert!(
            invalid(input)
                .unwrap_err()
                .to_string()
                .contains("ineligible")
        );
        Ok(())
    }

    #[test]
    fn bridge_orders_distinguish_two_deltas_of_the_same_relation() -> Result<()> {
        let run = library()?.compile_graph::<source::Program, seminaive::Program, _>(
            (),
            "fn(src) {
                s <- stratify(src);
                i <- invariant_bridges[plan(Start, difference(at_merge));](s);
                return i;
            }",
        )?;
        let result = run(syn::parse_quote! {
            struct Transfer;
            relation Seed(k:i32,x:i32,p:i32) = (seed);
            relation Map(x:i32,y:i32) = (map);
            relation R(k:i32,x:i32,p:i32);
            output R;
            Start: R(*k,*x,*p) :- Seed(k,x,p);
            Step: R(*k,*x,*q) :- R(k,x,p), R(k,y,q), Map(x,y);
        })?;
        assert_eq!(result.driver, seminaive::DriverPolicy::DeltaFirst);
        assert_eq!(result.variants[0].difference, Some(seminaive::Difference::AtMerge));
        for (delta, order) in [[0, 2, 1], [1, 2, 0]].into_iter().enumerate() {
            let version = &result.variants[delta + 1];
            assert_eq!(version.delta, Some(delta));
            assert_eq!(version.order, order);
        }
        Ok(())
    }

    #[test]
    fn shared_filter_replay_checks_the_translated_identity() -> Result<()> {
        let input: source::Program = syn::parse_quote! {
            struct Shared;
            relation Seed(x:i32) = (seed);
            relation T(x:i32,tag:i32) = (tags);
            relation A(x:i32);
            relation B(x:i32,y:i32);
            output A;
            A(x) :- Seed(x);
            B(x,*x+1) :- A(x);
            A(y) :- A(t), B(x,y), T(x,7);
            A(*b+1) :- A(t), T(a,7), B(a,b);
        };
        let lib = library()?;
        let run = lib.compile_graph::<source::Program, strata::Program, _>(
            (),
            "fn(src) { s <- stratify[shared_filters(force)](src); return s; }",
        )?;
        let translated = run(input.clone())?;
        let before = passes::shared_filter_hash(&input);
        let after = passes::shared_filter_hash(&translated.source);
        assert_ne!(before, after);
        let replay = |target: &str| {
            lib.compile_graph::<source::Program, strata::Program, _>((),
            &format!("fn(src) {{ s <- stratify[shared_filters(\"{before}\", \"{target}\")](src); return s; }}"),
        )
        };
        assert_eq!(replay(&after)?(input.clone())?, translated);
        assert!(
            replay(&before)?(input)
                .unwrap_err()
                .to_string()
                .contains("target mismatch")
        );
        Ok(())
    }

    #[test]
    fn fork_cannot_consume_strata() -> Result<()> {
        let error = library()?
            .compile_graph::<source::Program, round::Program, _>(
                (),
                "fn(src) { s <- stratify(src); r <- fork(s); return r; }",
            )
            .err()
            .expect("the graph must reject a missing Seminaive and Storage boundary");
        let message = error.to_string();
        assert!(
            message.contains(std::any::type_name::<round::storage::Program>()),
            "{message}"
        );
        assert!(
            message.contains(std::any::type_name::<strata::Program>()),
            "{message}"
        );
        Ok(())
    }
}
