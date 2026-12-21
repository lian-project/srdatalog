//! The bodies of the default Datalog passes. The `cq_datalog::passes` proc
//! macros and [`crate::compile_round`] both call these, so each pass has one
//! body whether it runs through macro expansion or in process.
use cq_lang_datalog_seminaive as seminaive;
use cq_lang_datalog_source as source;
use cq_lang_datalog_strata as strata;
use proc_macro2::TokenStream;
use syn::Token;
use syn::parse::ParseStream;

mod kw {
    syn::custom_keyword!(hoist_invariants);
    syn::custom_keyword!(source_hash);
    syn::custom_keyword!(shared_filters);
    syn::custom_keyword!(force);
    syn::custom_keyword!(factorize_deltas);
    syn::custom_keyword!(only);
    syn::custom_keyword!(rejoin_payload);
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

pub struct SeminaiveArguments {
    pub hoist: bool,
    /// `factorize_deltas;` or `factorize_deltas(rejoin_payload);` applies to all eligible variants.
    pub factorize_deltas: bool,
    pub rejoin_payload: bool,
    /// Nonempty for `factorize_deltas(3, 5);` or `factorize_deltas(rejoin_payload, 3, 5);`.
    /// Indices are zero-based positions in the compiled Seminaive variant list.
    pub factorize_variants: std::collections::BTreeMap<usize, proc_macro2::Span>,
    pub driver: cq_datalog_seminaive::DriverPolicy,
    pub plans: Vec<cq_datalog_seminaive::RulePlan>,
}

pub fn seminaive_arguments(input: ParseStream<'_>) -> syn::Result<SeminaiveArguments> {
    let mut hoist = false;
    let mut factorize_deltas = false;
    let mut rejoin_payload = false;
    let mut factorize_variants = std::collections::BTreeMap::new();
    let mut driver = None;
    let mut plans = Vec::new();
    while !input.is_empty() {
        if input.peek(kw::hoist_invariants) {
            input.parse::<kw::hoist_invariants>()?;
            if hoist {
                return Err(input.error("duplicate hoist_invariants"));
            }
            hoist = true;
        } else if input.peek(kw::factorize_deltas) {
            input.parse::<kw::factorize_deltas>()?;
            if factorize_deltas {
                return Err(input.error("duplicate factorize_deltas"));
            }
            factorize_deltas = true;
            if input.peek(syn::token::Paren) {
                let argument;
                syn::parenthesized!(argument in input);
                rejoin_payload = argument.peek(kw::rejoin_payload);
                if rejoin_payload {
                    argument.parse::<kw::rejoin_payload>()?;
                }
                if !rejoin_payload || !argument.is_empty() {
                    loop {
                        if rejoin_payload || !factorize_variants.is_empty() {
                            argument.parse::<Token![,]>()?;
                        }
                        let selector = argument.parse::<syn::LitInt>()?;
                        let index = selector.base10_parse::<usize>()?;
                        if factorize_variants.insert(index, selector.span()).is_some() {
                            return Err(syn::Error::new_spanned(
                                selector,
                                format!("duplicate factorize_deltas variant {index}"),
                            ));
                        }
                        if argument.is_empty() {
                            break;
                        }
                    }
                }
            }
        } else if input.peek(kw::driver) {
            input.parse::<kw::driver>()?;
            let argument;
            syn::parenthesized!(argument in input);
            let name: syn::Ident = argument.parse()?;
            let policy = match name.to_string().as_str() {
                "written_order" => cq_datalog_seminaive::DriverPolicy::WrittenOrder,
                "delta_first" => cq_datalog_seminaive::DriverPolicy::DeltaFirst,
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
            plans.push(argument.parse::<cq_datalog_seminaive::RulePlan>()?);
        } else {
            return Err(
                input.error("expected hoist_invariants;, factorize_deltas; or factorize_deltas(..);, driver(delta_first); or plan(..);")
            );
        }
        input.parse::<Token![;]>()?;
    }
    Ok(SeminaiveArguments {
        hoist,
        factorize_deltas,
        rejoin_payload,
        factorize_variants,
        driver: driver.unwrap_or_default(),
        plans,
    })
}

/// The `driver(..); plan(..);…` seminaive packet that [`seminaive_arguments`] reads back.
pub fn seminaive_packet(driver: cq_datalog_seminaive::DriverPolicy, plans: &[cq_datalog_seminaive::RulePlan]) -> TokenStream {
    let driver = match driver {
        cq_datalog_seminaive::DriverPolicy::WrittenOrder => quote::quote!(written_order),
        cq_datalog_seminaive::DriverPolicy::DeltaFirst => quote::quote!(delta_first),
    };
    quote::quote!(driver(#driver); #(plan(#plans);)*)
}

/// Typed surface translation for runners that validate the resulting Source.
pub fn surface_source(tokens: &TokenStream, arguments: TokenStream) -> syn::Result<source::Program> {
    no_arguments(arguments)?;
    cq_datalog_surface_if_let::translate(tokens)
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
    token_hash(program.to_token_stream())
}

/// Expose the intermediate ordering without changing the correspondence
/// or the side tables of MiniLinq's fused CQ → RA planner.
pub type Ordering = cq_stage::Valuation<cq_lang_vo::cq::Program, cq_lang_vo::Program>;

pub fn lower_valuation(
    input: &Ordering,
    arguments: TokenStream,
    planning: &mut Option<cq_stage::planning::Planning>,
) -> syn::Result<cq_lang_ix::ra::Program> {
    no_arguments(arguments)?;
    let (cq, vo) = (&input.cq, &input.valuation);
    let (target, steps) = cq_relational_lowering::compile(cq, vo)?;
    cq_relational_lowering::check(cq, vo, &target, &steps)?;
    *planning = Some(cq_stage::planning::Planning {
        reads: cq_planning::first_reads(cq, vo),
        steps: steps.0,
    });
    Ok(target)
}

type Physical = cq_lang_structures::physical::Program;
pub type Realization = cq_stage::Structures<Physical, cq_lang_structures::Program>;

/// The Round printer lambda-lifts storage hosts into codegen parameters.
/// A residual owns the operators and types but never a host expression.
pub fn physical_schema(input: &Physical) -> Physical {
    let mut schema = input.clone();
    for decl in &mut schema.program.declarations {
        decl.value = None;
    }
    schema
}

pub fn structures_hash(input: &Realization) -> String {
    let physical = physical_schema(&input.physical);
    let structures = &input.structures;
    token_hash(quote::quote!(#physical #structures))
}

pub fn restore_physical(source: &Physical, arguments: TokenStream) -> syn::Result<Physical> {
    use quote::ToTokens;
    use syn::parse::Parser;
    (|p: ParseStream| {
        let guard = p.parse::<syn::LitStr>()?;
        p.parse::<Token![;]>()?;
        let schema = physical_schema(source);
        if guard.value() != token_hash(schema.to_token_stream()) {
            return Err(syn::Error::new(guard.span(), "Physical input changed since scheduling"));
        }
        let mut selected = p.parse::<Physical>()?;
        if selected.program.declarations != schema.program.declarations {
            return Err(p.error("physical schedule cannot replace host declarations"));
        }
        selected.program.declarations.clone_from(&source.program.declarations);
        Ok(selected)
    }).parse2(arguments)
}

/// A residual carries only the new annotation. Parse it against the live
/// Physical program, not a second copy supplied by the schedule.
pub fn restore_structures(source: &Realization, arguments: TokenStream) -> syn::Result<Realization> {
    use syn::parse::Parser;
    let structures = (|p: ParseStream| {
        let guard = p.parse::<syn::LitStr>()?;
        p.parse::<Token![;]>()?;
        if guard.value() != structures_hash(source) {
            return Err(syn::Error::new(guard.span(), "Structures input changed since scheduling"));
        }
        cq_lang_structures::Program::parse(p, &source.physical)
    }).parse2(arguments)?;
    Ok(Realization::new(source.physical.clone(), structures))
}

/// Fingerprint the source and slot arguments without depending on spans.
pub fn token_hash(stream: TokenStream) -> String {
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
    tokens(&mut hash, stream);
    format!("sha256:{:x}", hash.finalize())
}

/// Source → Source stage callback, before SCC selection. Equations are ordered.
pub fn unfold(source: &source::Program, arguments: TokenStream) -> syn::Result<source::Program> {
    cq_datalog_stratify::unfold::rewrite(source, arguments)
}

/// Source → Source: reuse a complete projected union before SCC selection.
pub fn fold_projection(source: &source::Program, arguments: TokenStream) -> syn::Result<source::Program> {
    cq_datalog_stratify::fold_projection::rewrite(source, arguments)
}

/// Source → checked ordered components.
pub fn stratify(source: &source::Program, arguments: TokenStream) -> syn::Result<strata::Program> {
    if arguments.is_empty() {
        return cq_datalog_stratify::compile(source);
    }
    use syn::parse::Parser;
    enum Advice {
        Source(syn::LitStr),
        SharedFilters(Option<(syn::LitStr, syn::LitStr)>),
    }
    let parse = |input: ParseStream<'_>| {
        if input.peek(kw::source_hash) {
            input.parse::<kw::source_hash>()?;
            let body;
            syn::parenthesized!(body in input);
            let hash = body.parse::<syn::LitStr>()?;
            if !body.is_empty() {
                return Err(body.error("expected one source hash"));
            }
            return Ok(Advice::Source(hash));
        }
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
        Ok(Advice::SharedFilters(hashes))
    };
    let hashes = match parse.parse2(arguments)? {
        Advice::SharedFilters(hashes) => hashes,
        Advice::Source(hash) => {
            // Evidence can be attached at replay time. Exclude it from the
            // formula identity, but retain it in the stratified program.
            let actual = if source.declared_evidence.is_some() {
                let mut bare = source.clone();
                bare.declared_evidence = None;
                shared_filter_hash(&bare)
            } else {
                shared_filter_hash(source)
            };
            if hash.value() != actual {
                return Err(syn::Error::new_spanned(hash, "Datalog source hash mismatch"));
            }
            return cq_datalog_stratify::compile(source);
        }
    };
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
    use cq_datalog_specialize::{Filter, Selection, Site};
    use syn::parse::Parser;
    if arguments.is_empty() {
        return cq_datalog_specialize::compile(source);
    }
    let parse = |input: ParseStream<'_>| {
        let mut sites = Selection::new();
        let mut eligible = None;
        while !input.is_empty() {
            input.parse::<kw::only>()?;
            let args;
            syn::parenthesized!(args in input);
            input.parse::<Token![;]>()?;
            if args.is_empty() {
                if !sites.is_empty() || !input.is_empty() {
                    return Err(args.error("only() must stand alone"));
                }
                break;
            }
            let rule = if args.peek(syn::LitInt) {
                args.parse::<syn::LitInt>()?.base10_parse()?
            } else {
                let label: syn::Ident = args.parse()?;
                source.source.labels.iter().position(|name| name.as_ref() == Some(&label))
                    .ok_or_else(|| syn::Error::new_spanned(label, "unknown rule label"))?
            };
            args.parse::<Token![,]>()?;
            let relation: syn::Ident = args.parse()?;
            args.parse::<Token![@]>()?;
            let clause: usize = args.parse::<syn::LitInt>()?.base10_parse()?;
            let item = source.source.rules.get(rule).and_then(|r| r.body.iter().nth(clause));
            if !matches!(item, Some(source::BodyItem::Positive { atom }) if atom.relation == relation) {
                return Err(syn::Error::new_spanned(relation, "expected this positive relation at the selected clause"));
            }
            let mut insert = |site| {
                if !sites.insert(site) {
                    return Err(syn::Error::new_spanned(&relation, "duplicate filter assignment"));
                }
                Ok(())
            };
            if args.is_empty() {
                if eligible.is_none() {
                    eligible = Some(cq_datalog_specialize::eligible(source)?);
                }
                let start = Site { rule, clause, filter: Filter::Pattern };
                let mut matching = eligible.as_ref().unwrap().range(start..)
                    .take_while(|s| s.rule == rule && s.clause == clause).peekable();
                if matching.peek().is_none() {
                    return Err(syn::Error::new_spanned(relation, "no eligible filter at this occurrence"));
                }
                for &site in matching {
                    insert(site)?;
                }
            } else {
                args.parse::<Token![,]>()?;
                let filter = if args.peek(Token![where]) {
                    args.parse::<Token![where]>()?;
                    args.parse::<Token![@]>()?;
                    Filter::Predicate(args.parse::<syn::LitInt>()?.base10_parse()?)
                } else {
                    let name: syn::Ident = args.parse()?;
                    if name != "pattern" {
                        return Err(syn::Error::new_spanned(name, "expected pattern or where@clause"));
                    }
                    Filter::Pattern
                };
                if !args.is_empty() {
                    return Err(args.error("expected one filter selector"));
                }
                insert(Site { rule, clause, filter })?;
            }
        }
        Ok(sites)
    };
    cq_datalog_specialize::compile_selected(source, &parse.parse2(arguments)?)
}

/// The source and specialize arguments to replay a recorded Strata through
/// the stock macro. Empty arguments preserve the stock pipeline; `only();`
/// is distinct and keeps filters inline.
pub fn replay_specialization(recorded: &strata::Program) -> syn::Result<(source::Program, TokenStream)> {
    use cq_datalog_specialize::{Filter, Site};
    use quote::quote;
    let before = strata::views::erase(recorded)?;
    if !before.source.invariants.is_empty() {
        // Seminaive hoists AFTER the specialize packet. It either rebuilds
        // the stock views in helper coordinates, or hoists an inline program
        // unchanged. A post-hoist selection cannot be sent in old coordinates.
        let authored = strata::invariants::erase(&before)?;
        let replay = |args| hoist_invariants(&specialize(&authored, args)?);
        if replay(TokenStream::new())? == *recorded {
            return Ok((authored.source, TokenStream::new()));
        }
        if !recorded.source.specialized() && replay(quote!(only();))? == *recorded {
            return Ok((authored.source, quote!(only();)));
        }
        return Err(syn::Error::new_spanned(&recorded.source.name,
            "the stock macro cannot replay this filter selection with invariant hoisting"));
    }
    if cq_datalog_specialize::compile(&before)? == *recorded {
        return Ok((before.source, TokenStream::new()));
    }
    let selected = cq_datalog_specialize::recover_selection(&before, recorded)?;
    let mut packet = TokenStream::new();
    if selected.is_empty() {
        packet.extend(quote!(only();));
    }
    for Site { rule, clause, filter } in selected {
        let source::BodyItem::Positive { atom } = &before.source.rules[rule].body[clause] else {
            unreachable!("recovered site is a checked positive occurrence")
        };
        let relation = &atom.relation;
        let rule = syn::Index::from(rule);
        let clause = syn::Index::from(clause);
        let selector = match filter {
            Filter::Pattern => quote!(pattern),
            Filter::Predicate(position) => {
                let position = syn::Index::from(position);
                quote!(where @ #position)
            }
        };
        packet.extend(quote!(only(#rule, #relation @ #clause, #selector);));
    }
    Ok((before.source, packet))
}

/// Hoisting precedes DL-Specialize: hoist on the strata with their views
/// erased, then specialize the hoisted strata again.
pub fn hoist_invariants(source: &strata::Program) -> syn::Result<strata::Program> {
    if !source.source.specialized() {
        return cq_datalog_stratify::invariants::compile(source);
    }
    let unspecialized = strata::views::erase(source)?;
    // Hoisting can move atoms into new helper rules. Rebuilding all views
    // would silently discard a partial selection in the old coordinates.
    cq_datalog_specialize::check(&unspecialized, source).map_err(|mut error| {
        error.combine(syn::Error::new_spanned(&source.source.name,
            "hoist invariants before selecting filter occurrences"));
        error
    })?;
    let hoisted = cq_datalog_stratify::invariants::compile(&unspecialized)?;
    cq_datalog_specialize::compile(&hoisted)
}

/// Strata → explicit covering variants and delta declarations.
pub fn seminaive(source: &strata::Program, arguments: TokenStream) -> syn::Result<seminaive::Program> {
    use syn::parse::Parser;
    let arguments = seminaive_arguments.parse2(arguments)?;
    let hoist = arguments.hoist || cfg!(feature = "hoist-invariants");
    let mut program = if hoist && source.source.invariants.is_empty() {
        let source = hoist_invariants(source)?;
        cq_datalog_seminaive::compile_with_advice(&source, arguments.driver, &arguments.plans)?
    } else {
        cq_datalog_seminaive::compile_with_advice(source, arguments.driver, &arguments.plans)?
    };
    if arguments.factorize_deltas {
        if arguments.factorize_variants.is_empty() {
            seminaive::factorize_deltas(&mut program, arguments.rejoin_payload);
        } else {
            for (index, span) in arguments.factorize_variants {
                let variant = program.variants.get_mut(index).ok_or_else(|| {
                    syn::Error::new(span, format!("unknown factorize_deltas variant {index}"))
                })?;
                if !seminaive::factorize_delta(variant, &program.strata, arguments.rejoin_payload) {
                    return Err(syn::Error::new(
                        span,
                        format!("ineligible factorize_deltas variant {index}"),
                    ));
                }
            }
        }
        // Diagnostic record of each DL-KeyFactorization / DL-RejoinPayload variant (build time).
        if let Some(path) = std::env::var_os("CQ_FACTORIZE_DELTAS_LOG") {
            use quote::ToTokens;
            use std::io::Write;
            if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
                for variant in program.variants.iter().filter(|variant| variant.factorize_delta) {
                    let label = program.strata.source.labels[variant.rule]
                        .as_ref()
                        .map_or_else(String::new, ToString::to_string);
                    let _ = writeln!(
                        file,
                        "seminaive\trule={}{label}\tdelta={:?}\trejoin_payload={}\torder={:?}\t{}",
                        variant.rule,
                        variant.delta,
                        variant.rejoin_payload,
                        variant.order,
                        variant.query.to_token_stream(),
                    );
                }
            }
        }
    }
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;
    use quote::quote;

    #[test]
    fn patterns_and_predicates_can_be_selected_independently() {
        let strata = cq_datalog_stratify::compile(&syn::parse_quote! {
            struct Tests;
            relation E(a:u32,b:u32,c:u32) = (edges);
            relation R(x:u32);
            output R;
            Seed: R(*x) :- E(2u32,x,x), where x > 1u32, where x < 9u32;
        }).unwrap();
        let default = specialize(&strata, quote!()).unwrap();
        assert_eq!(default, specialize(&strata, quote!(only(Seed,E@0,pattern);)).unwrap());
        let one = specialize(&strata, quote!(only(Seed,E@0,where@2);)).unwrap();
        assert_eq!(one.source.rules[0], syn::parse_quote!(
            R(*x) :- __cq_view_E_0(2u32,x,x), where x > 1u32;
        ));
        assert_eq!(one.source.views[0], syn::parse_quote!(
            view __cq_view_E_0 = E(a,b,c) where b < 9u32;
        ));
        let both = specialize(&strata, quote!(only(Seed,E@0);)).unwrap();
        assert_eq!(both.source.rules[0], syn::parse_quote!(R(*x) :- __cq_view_E_0(x);));
        assert_eq!(both.source.views[0], syn::parse_quote!(
            view __cq_view_E_0 = E(2u32,b,b) where b > 1u32, where b < 9u32;
        ));
        assert_eq!(both, specialize(&strata, quote!(
            only(Seed,E@0,where@2); only(Seed,E@0,pattern); only(Seed,E@0,where@1);
        )).unwrap());
        for invalid in [
            quote!(only(Seed,E@0,where@0);), quote!(only(Seed,E@0,where@9);),
            quote!(only(Seed,E@0); only(Seed,E@0,pattern);),
            quote!(only(Seed,E@0,where@1); only(Seed,E@0);),
            quote!(only(Seed,E@0,pattern,where@1);),
        ] {
            assert!(specialize(&strata, invalid).is_err());
        }
    }

    #[test]
    fn specialization_packets_bind_checked_source_occurrences() {
        let strata = cq_datalog_stratify::compile(&syn::parse_quote! {
            struct Filter;
            relation E(k:u32,x:u32) = (edges);
            relation R(x:u32);
            output R;
            First: R(*x) :- E(1u32,x);
            Second: R(*x) :- E(2u32,x);
            Third: R(*x) :- E(_,x);
        }).unwrap();
        let selected = specialize(&strata, quote!(only(First, E@0);)).unwrap();
        assert_eq!(selected.source.views.len(), 1);
        assert_eq!(selected.source.rules[1], strata.source.rules[1]);
        assert!(hoist_invariants(&selected).is_err());
        assert_eq!(specialize(&strata, quote!(only();)).unwrap(), strata);
        assert_eq!(specialize(&strata, quote!(only(0, E@0); only(Second, E@0);)).unwrap(),
            specialize(&strata, quote!()).unwrap());
        for invalid in [
            quote!(only(First, R@0);), quote!(only(First, E@1);),
            quote!(only(Absent, E@0);), quote!(only(Third, E@0);),
            quote!(only(0, E@0); only(First, E@0);), quote!(only(); only(1, E@0);),
            quote!(only(First, E@0, E@0);), quote!(only(0, E@0); only();),
        ] {
            assert!(specialize(&strata, invalid).is_err());
        }
    }

    #[test]
    fn replay_uses_pre_hoist_coordinates_or_rejects_an_unrepresentable_selection() {
        let original = cq_datalog_stratify::compile(&syn::parse_quote! {
            struct Hoisted;
            relation Seed(x:i32,y:i32) = (seed);
            relation Edge(k:u8,x:i32,y:i32) = (edges);
            relation Reach(x:i32,y:i32);
            output Reach;
            Reach(*x,*y) :- Seed(x,y), where x > 1i32;
            Reach(*x,*z) :- Reach(x,y), Edge(1u8,y,z);
        }).unwrap();
        for packet in [quote!(), quote!(only();)] {
            let recorded = hoist_invariants(&specialize(&original, packet.clone()).unwrap()).unwrap();
            assert_eq!(recorded.source.invariants.len(), 1);
            let (authored, replay) = replay_specialization(&recorded).unwrap();
            assert_eq!(authored, original.source);
            assert_eq!(replay.is_empty(), packet.is_empty());
            assert_eq!(hoist_invariants(&specialize(&original, replay).unwrap()).unwrap(), recorded);
        }
        let hoisted = cq_datalog_stratify::invariants::compile(&original).unwrap();
        let selected = specialize(&hoisted, quote!(only(0, Seed@0, where@1);)).unwrap();
        let reason = replay_specialization(&selected).unwrap_err();
        assert!(reason.to_string().contains("invariant hoisting"), "{reason}");
    }

    #[test]
    fn source_hash_rejects_stale_or_malformed_advice() {
        let mut source: source::Program = syn::parse_quote! {
            struct Reach;
            relation E(a:i32,b:i32) = (edges);
            relation R(a:i32,b:i32);
            output R;
            R(*a,*b) :- E(a,b);
        };
        let hash = shared_filter_hash(&source);
        let advice = quote!(source_hash(#hash));
        let ordinary = cq_datalog_stratify::compile(&source).unwrap();
        assert_eq!(stratify(&source, advice.clone()).unwrap(), ordinary);
        for invalid in [
            quote!(source_hash()),
            quote!(source_hash("sha256:bad")),
            quote!(source_hash(#hash, #hash)),
            quote!(source_hash(#hash);),
        ] {
            assert!(stratify(&source, invalid).is_err());
        }
        source.rules[0] = syn::parse_quote!(R(*b,*a) :- E(a,b););
        let error = stratify(&source, advice).unwrap_err();
        assert!(error.to_string().contains("source hash mismatch"), "{error}");
    }

    #[test]
    fn factorize_deltas_selects_seminaive_variants_and_scopes_rejoin_payload() {
        let source: source::Program = syn::parse_quote! {
            struct Dispatch;
            relation Seed(h:i32,v:i32) = (seed);
            relation Edge(x:i32,y:i32) = (edge);
            relation Tag(h:i32) = (tags);
            relation R(h:i32,v:i32);
            output R;
            R(h,v) :- Seed(h,v);
            R(h,y) :- R(h,x), Edge(x,y);
            R(h,y) :- R(h,x), Edge(x,y), Tag(h);
            R(y,v) :- R(x,v), Edge(x,y);
        };
        let strata = cq_datalog_stratify::compile(&source).unwrap();
        let flags = |arguments| {
            let program = seminaive(&strata, arguments).unwrap();
            cq_datalog_seminaive::check(&program.strata, &program).unwrap();
            program.variants.iter().map(|v| (v.factorize_delta, v.rejoin_payload)).collect::<Vec<_>>()
        };
        let plain = (false, false);
        let factorized = (true, false);
        let back = (true, true);
        assert_eq!(flags(quote!(factorize_deltas(3);)), [plain, plain, plain, factorized]);
        assert_eq!(flags(quote!(factorize_deltas(rejoin_payload, 2, 1);)), [plain, factorized, back, plain]);
        assert_eq!(flags(quote!(factorize_deltas(rejoin_payload, 3);)), [plain, plain, plain, factorized]);
        assert_eq!(flags(quote!(factorize_deltas;)), [plain, factorized, plain, factorized]);
        assert_eq!(flags(quote!(factorize_deltas(rejoin_payload);)), [plain, factorized, back, factorized]);

        for (arguments, reason) in [
            (quote!(factorize_deltas(1, 1);), "duplicate"),
            (quote!(factorize_deltas(1); factorize_deltas(3);), "duplicate"),
            (quote!(factorize_deltas(rejoin_payload, 4);), "unknown"),
            (quote!(factorize_deltas(0);), "ineligible"),
            (quote!(factorize_deltas(1, 2);), "ineligible"),
        ] {
            let error = seminaive(&strata, arguments).unwrap_err();
            assert!(error.to_string().contains(reason), "{error}");
        }
        for arguments in [quote!(factorize_deltas();), quote!(factorize_deltas(rejoin_payload,);), quote!(factorize_deltas(1, rejoin_payload);)] {
            assert!(seminaive(&strata, arguments).is_err());
        }
    }
}
