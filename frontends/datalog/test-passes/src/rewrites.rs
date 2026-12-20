use cq_lang_datalog_source as source;
use cq_lang_datalog_storage as storage;
use cq_lang_datalog_strata as strata;
use cq_syntax::symbol_name;

pub fn deduplicate_source(source: &source::Program) -> syn::Result<source::Program> {
    source::contract::check(source)?;
    let mut target = source.clone();
    target.rules.clear();
    target.labels.clear();
    for (rule, label) in source.rules.iter().zip(&source.labels) {
        if !target.rules.contains(rule) {
            target.rules.push(rule.clone());
            target.labels.push(label.clone());
        }
    }
    Ok(target)
}

pub fn merge_strata(source: &strata::Program) -> syn::Result<strata::Program> {
    let analysis = strata::contract::check(source)?;
    let mut target = source.clone();
    let mut index = 0;
    while index + 1 < target.components.len() {
        let independent = target.components[index].iter().all(|left| {
            target.components[index + 1].iter().all(|right| {
                let l = analysis.positions[&symbol_name(left)];
                let r = analysis.positions[&symbol_name(right)];
                !analysis.graph.reach[l][r] && !analysis.graph.reach[r][l]
            })
        });
        if independent {
            let right = target.components.remove(index + 1);
            target.components[index].extend(right);
        } else {
            index += 1;
        }
    }
    Ok(target)
}

/// Rebind the first full read whose lookups (DL-LookupDemand) lead an
/// alternate column order to a key-zero layout in that order.
pub fn alternate_storage(source: &storage::Program) -> syn::Result<storage::Program> {
    storage::contract::check(source)?;
    let mut target = source.clone();
    let chosen = source.reads.iter().enumerate().find_map(|(index, read)| {
        if read.kind != "full" {
            return None;
        }
        let old = &source.layouts[read.index];
        let mut columns: Vec<_> = (0..old.columns.len()).rev().collect();
        if columns == old.columns && columns.len() > 1 {
            columns.rotate_left(1);
        }
        let lookups: Vec<&[usize]> = source.lookups(read.variant, read.position).collect();
        storage::leads(&columns, &lookups).then_some((index, columns))
    });
    if let Some((index, columns)) = chosen {
        let read = &mut target.reads[index];
        let old = &source.layouts[read.index];
        let declaration = source
            .seminaive
            .strata
            .source
            .declarations
            .iter()
            .find(|declaration| declaration.name == old.relation)
            .expect("checked layout relation");
        let (key, payload) = storage::layout_schema(declaration, &columns, 0);
        let token = storage::provider::hash_map();
        let layout = storage::Layout {
            relation: old.relation.clone(),
            columns: columns.clone(),
            key: 0,
            provider: storage::Provider {
                ty: storage::provider::spell(&token, &key, &payload, storage::Hasher::Keyed)?,
                token: token.token,
            },
            hasher: storage::Hasher::Keyed,
            maintenance: old.maintenance.clone(),
            protocol: storage::LayoutProtocol::GroupedMap,
            view: old.view.clone(),
        };
        // The fixed publication policy maintains every declared layout, even
        // one no longer referenced. A key-zero scan is legal at every binding.
        read.index = match target.layouts.iter().position(|l| l == &layout) {
            Some(index) => index,
            None => {
                let index = target.layouts.len();
                target.layouts.push(layout);
                index
            }
        };
        read.columns = columns;
        target.rebind_demands();
    }
    Ok(target)
}

/// Ordered layouts are authored tokens: verbatim spellings with the declared
/// set and grouped-map protocols of their hash counterparts (DL-LayoutProtocol).
pub fn ordered_storage(source: &storage::Program) -> syn::Result<storage::Program> {
    let analysis = storage::contract::check(source)?;
    let mut target = source.clone();
    // `BTreeSet<K>` answers membership and ordered reads; `BTreeMap<K, Vec<V>>`
    // also the grouped exact and candidate reads.
    let ordered = |name: &str, protocol, reads: &[storage::provider::HostRead]| {
        storage::provider::declared(
            name,
            storage::provider::Spelling::Verbatim,
            Some(protocol),
            storage::provider::Admission::None,
            false,
            storage::provider::TaskHasher::Fx,
            reads,
            &[],
        )
    };
    use storage::provider::HostRead::{Candidates, Exact, Membership, Ordered};
    let set = ordered(
        "ordered_set",
        storage::LayoutProtocol::Set,
        &[Membership, Ordered],
    );
    let map = ordered(
        "ordered_map",
        storage::LayoutProtocol::GroupedMap,
        &[Exact, Membership, Candidates, Ordered],
    );
    for layout in target.layouts.iter_mut().chain(&mut target.delta_layouts) {
        let declaration = &source.seminaive.strata.source.declarations
            [analysis.positions[&symbol_name(&layout.relation)]];
        let types: Vec<_> = layout
            .columns
            .iter()
            .map(|&i| &declaration.columns[i].ty)
            .collect();
        let (keys, values) = types.split_at(layout.key);
        let (token, ty, protocol) = if values.is_empty() {
            (
                &set,
                syn::parse_quote!(::std::collections::BTreeSet<(#(#keys,)*)>),
                storage::LayoutProtocol::Set,
            )
        } else {
            (
                &map,
                syn::parse_quote!(::std::collections::BTreeMap<(#(#keys,)*), ::std::vec::Vec<(#(#values,)*)>>),
                storage::LayoutProtocol::GroupedMap,
            )
        };
        layout.provider = storage::Provider {
            token: token.token.clone(),
            ty,
        };
        layout.hasher = storage::Hasher::None;
        layout.protocol = protocol;
    }
    target.tokens.extend([set, map]);
    Ok(target)
}

/// Read every later delta occurrence whose lookups lead the declaration
/// order (DL-LookupDemand) directly.
pub fn direct_later_delta(source: &storage::Program) -> syn::Result<storage::Program> {
    let analysis = storage::contract::check(source)?;
    let mut target = source.clone();
    for read in &mut target.reads {
        if read.kind == "delta" && read.position > 0 {
            let layout = &source.delta_layouts[read.index];
            let relation = analysis.positions[&symbol_name(&layout.relation)];
            let columns: Vec<usize> =
                (0..source.seminaive.strata.source.declarations[relation].arity()).collect();
            let lookups: Vec<&[usize]> = source.lookups(read.variant, read.position).collect();
            if !storage::leads(&columns, &lookups) {
                continue;
            }
            read.kind = syn::parse_quote!(direct);
            read.index = relation;
            read.columns = columns;
        }
    }
    target.rebind_demands();
    Ok(target)
}

pub fn reverse_publication(
    source: &cq_lang_datalog_round::Program,
) -> syn::Result<cq_lang_datalog_round::Program> {
    cq_lang_datalog_round::contract::check(source)?;
    let mut target = source.clone();
    for component in &mut target.context.strata {
        component.publication.reverse();
    }
    Ok(target)
}

struct HoleChoices {
    batch: syn::LitInt,
    positions: syn::LitInt,
}

impl syn::parse::Parse for HoleChoices {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let batch = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let positions = input.parse()?;
        Ok(Self { batch, positions })
    }
}

/// Only invocation arguments change; CQ, interfaces, and the registry stay fixed.
pub fn per_hole_pipeline(
    source: &cq_lang_datalog_round::Program,
    arguments: proc_macro2::TokenStream,
) -> syn::Result<cq_lang_datalog_round::Program> {
    use cq_lang_datalog_round::{HoleInterface, contract};
    contract::check(source)?;
    let choices: HoleChoices = syn::parse2(arguments)?;
    let batch = choices.batch.base10_parse::<usize>()?;
    let positions = choices.positions.base10_parse::<usize>()?;
    if batch == positions {
        return Err(syn::Error::new_spanned(
            choices.positions,
            "choose two distinct rule holes",
        ));
    }
    let mut target = source.clone();
    for (index, literal, absolute, relative, arguments) in [
        (
            batch,
            choices.batch,
            syn::parse_quote!(::mini_linq::passes::vectorize),
            syn::parse_quote!(mini_linq::passes::vectorize),
            quote::quote!(batch(64)),
        ),
        (
            positions,
            choices.positions,
            syn::parse_quote!(::mini_linq::passes::represent),
            syn::parse_quote!(mini_linq::passes::represent),
            quote::quote!(positions),
        ),
    ] {
        let is_rule = source.context.strata.iter().any(|component| {
            component
                .seeds
                .iter()
                .chain(&component.steps)
                .any(|rule| rule.hole == index)
        });
        if !is_rule {
            return Err(syn::Error::new_spanned(
                literal,
                "expected a rule hole index",
            ));
        }
        let hole = &mut target.holes[index];
        if hole.interface != HoleInterface::Pull {
            return Err(syn::Error::new_spanned(
                literal,
                "example requires pull holes",
            ));
        }
        let pass = hole
            .pipeline
            .passes
            .iter_mut()
            .find(|pass| pass.path == absolute || pass.path == relative)
            .ok_or_else(|| {
                syn::Error::new_spanned(
                    literal,
                    "selected hole does not contain the standard requested CQ pass",
                )
            })?;
        pass.arguments = arguments;
    }
    contract::check(&target)?;
    cq_lang_datalog_round::check_rewrite(source, &target)?;
    Ok(target)
}

#[cfg(test)]
mod tests;
