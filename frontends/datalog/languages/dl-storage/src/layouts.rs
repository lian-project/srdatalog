use crate::{Analysis, BodyItem, Program};
use cq_datalog_support::{available, columns, ensure, equalities, filters};
use cq_syntax::symbol_name;
use std::collections::{BTreeMap, BTreeSet};

/// Check declared representations and each recorded occurrence binding.
/// Per-layout maintenance covers even unused extra layouts.
/// Occurrence positions refer to emitted variant order; source positions and
/// delta identity are recovered only from the independently checked driver.
pub(crate) fn check(program: &Program, analysis: &Analysis) -> syn::Result<()> {
    let source = &program.seminaive.strata.source;
    for (layout, delta) in program
        .layouts
        .iter()
        .map(|layout| (layout, false))
        .chain(program.delta_layouts.iter().map(|layout| (layout, true)))
    {
        let maintenance = match (&layout.view, delta) {
            (Some(_), _) => crate::VIEW_OF_BASE,
            (None, false) => "admitted_rows",
            (None, true) => "replace_each_run",
        };
        ensure(
            layout.maintenance == maintenance,
            &layout.maintenance,
            "layout maintenance differs from its full or delta lifetime, or a view layout is not maintained with its base",
        )?;
        // DL-ViewGuard: a zero-column view is a proposition with nothing to look up.
        ensure(
            !source.guard(&layout.relation),
            &layout.relation,
            "a zero-column view has no layouts; its occurrences are guard reads",
        )?;
        let index = analysis
            .positions
            .get(&symbol_name(&layout.relation))
            .ok_or_else(|| {
                syn::Error::new_spanned(&layout.relation, "layout relation is not declared")
            })?;
        let arity = program.seminaive.strata.source.declarations[*index].arity();
        let columns: BTreeSet<_> = layout.columns.iter().copied().collect();
        ensure(
            layout.columns.len() == arity
                && columns.len() == arity
                && columns.iter().copied().eq(0..arity),
            &layout.relation,
            "layout columns must be a complete column permutation",
        )?;
        ensure(
            layout.key <= arity,
            &layout.relation,
            "layout key exceeds relation arity",
        )?;
        // A set layout has no payload: every column is part of its key.
        ensure(
            layout.protocol != crate::LayoutProtocol::Set || layout.key == arity,
            &layout.relation,
            "set layouts must be keyed by every column",
        )?;
        // Formal rule DL-LayoutProtocol: the token declares the protocol the
        // layout records; the spelling is the token's spelling of its schema.
        let declaration = &program.seminaive.strata.source.declarations[*index];
        let (key, payload) = crate::layout_schema(declaration, &layout.columns, layout.key);
        let token = crate::provider::check_instance(
            &program.tokens,
            &layout.provider,
            &key,
            &payload,
            layout.hasher,
        )?;
        ensure(
            token.protocol == Some(layout.protocol),
            &layout.relation,
            "layout protocol differs from its provider token's declared protocol",
        )?;
        check_view(program, layout, delta)?;
    }
    for layout in &program.delta_layouts {
        let index = analysis.positions[&symbol_name(&layout.relation)];
        ensure(
            crate::seminaive::has_delta(source, &source.declarations[index]),
            &layout.relation,
            "delta layout must name a base IDB relation or a view of one",
        )?;
    }
    let mut reads = BTreeMap::new();
    for read in &program.reads {
        ensure(
            reads.insert((read.variant, read.position), read).is_none(),
            program,
            "duplicate storage read binding",
        )?;
    }
    let mut negations = Vec::new();
    for (variant_index, variant) in program.seminaive.variants.iter().enumerate() {
        let query = &program.seminaive.strata.source.rules[variant.rule];
        let head = analysis.positions[&symbol_name(&query.head.relation)];
        let component = analysis.component[head].expect("checked IDB component");
        crate::walk(query, variant, |position, entry, item, bound| {
            match item {
                BodyItem::Positive { atom } => {
                    let read = reads.remove(&(variant_index, position)).ok_or_else(|| {
                        syn::Error::new_spanned(atom, "storage omitted a read binding")
                    })?;
                    let is_delta = variant.reads_delta(entry);
                    let key = if source.guard(&atom.relation) {
                        // DL-ViewGuard (Storage): a zero-column view
                        // occurrence is a guard read of the view, delta exactly
                        // at the variant's delta position, with no layout.
                        ensure(
                            read.kind == crate::guard_kind(is_delta)
                                && read.index == analysis.positions[&symbol_name(&atom.relation)]
                                && read.columns.is_empty(),
                            atom,
                            "a zero-column view occurrence must be a guard read of the view, delta exactly at the delta position",
                        )?;
                        None
                    } else if read.kind == "direct" {
                        ensure(
                            is_delta
                                && read.index == analysis.positions[&symbol_name(&atom.relation)]
                                && read.columns.iter().copied().eq(0..atom.args.len()),
                            atom,
                            "direct read must scan its delta relation in declaration order",
                        )?;
                        Some(0)
                    } else {
                        ensure(
                            if is_delta {
                                read.kind == "delta"
                            } else {
                                read.kind == "full"
                            },
                            atom,
                            "read kind differs from its recorded variant occurrence",
                        )?;
                        let layouts = if is_delta {
                            &program.delta_layouts
                        } else {
                            &program.layouts
                        };
                        let layout = layouts.get(read.index).ok_or_else(|| {
                            syn::Error::new_spanned(atom, "read names an undeclared layout")
                        })?;
                        ensure(
                            layout.relation == atom.relation && read.columns == layout.columns,
                            atom,
                            "read relation or column permutation differs from its layout",
                        )?;
                        for &column in &layout.columns[..layout.key] {
                            let arg = &atom.args[column];
                            ensure(
                                available(arg, bound),
                                arg,
                                "layout key column must be bound before this occurrence or constant",
                            )?;
                        }
                        Some(layout.key)
                    };
                    // DL-KeyFactorization constrains the scan order, even when
                    // no layout was allocated. J is not a bound lookup key.
                    if position == 0 && variant.factorize_delta {
                        ensure(
                            is_delta
                                && key == Some(0)
                                && crate::seminaive::factorized_delta(variant).as_ref() == Some(&read.columns),
                            atom,
                            "a factored delta root reads its unkeyed J ++ P delta layout",
                        )?;
                    }
                }
                BodyItem::Negation(negative) => {
                    let atom = &negative.atom;
                    let entry = (
                        component,
                        analysis.positions[&symbol_name(&atom.relation)],
                        columns(atom),
                        filters(atom),
                        equalities(atom),
                    );
                    if !negations.contains(&entry) {
                        negations.push(entry);
                    }
                }
                _ => {}
            }
            Ok(())
        })?;
    }
    ensure(
        reads.is_empty(),
        program,
        "storage read binding does not name a positive occurrence",
    )?;
    ensure(
        program.negations.len() == negations.len()
            && program.negations.iter().zip(&negations).all(
                |(recorded, (component, relation, columns, filters, equalities))| {
                    recorded.component == *component
                        && recorded.relation == *relation
                        && recorded.columns == *columns
                        && recorded.filters == *filters
                        && recorded.equalities == *equalities
                },
            ),
        program,
        "storage negative projection coverage changed",
    )?;
    // Formal rule DL-LookupDemand: each recorded lookup demand copies the
    // full, delta or direct binding of a non-guard read and names its
    // relation; its key set (sorted, distinct source columns) is exactly the
    // leading columns of the bound layout (declaration order for a direct
    // read). Demands are listed once each, in order.
    ensure(
        program.demands.windows(2).all(|pair| pair[0] < pair[1]),
        program,
        "lookup demands must be listed once each, in order",
    )?;
    let bindings: BTreeMap<_, _> = program
        .reads
        .iter()
        .map(|read| ((read.variant, read.position), read))
        .collect();
    for demand in &program.demands {
        let read = bindings
            .get(&(demand.variant, demand.position))
            .filter(|read| {
                read.kind == demand.kind
                    && read.index == demand.index
                    && crate::guard_read(&read.kind).is_none()
            })
            .ok_or_else(|| {
                syn::Error::new_spanned(
                    demand,
                    "lookup demand must copy the full, delta or direct binding of its read",
                )
            })?;
        let (relation, columns) = match &read.kind {
            kind if kind == "direct" => (&source.declarations[read.index].name, &read.columns),
            kind => {
                let layout = if kind == "delta" {
                    &program.delta_layouts[read.index]
                } else {
                    &program.layouts[read.index]
                };
                (&layout.relation, &layout.columns)
            }
        };
        ensure(
            symbol_name(relation) == symbol_name(&demand.relation),
            demand,
            "lookup demand names a relation other than its read's",
        )?;
        ensure(
            !demand.columns.is_empty()
                && demand.columns.windows(2).all(|pair| pair[0] < pair[1])
                && crate::leads(columns, &[demand.columns.as_slice()]),
            demand,
            "a lookup demand's key set must be the leading columns of its bound layout",
        )?;
    }
    // Formal rule DL-LayoutProtocol: a negation key set is a payload-free set
    // of projected keys; its token declares that protocol and its spelling is
    // the token's spelling of the recorded hasher over the inferred key row.
    let (key, payload) = crate::negative_schema();
    for negative in &program.negations {
        let token = crate::provider::check_instance(
            &program.tokens,
            &negative.provider,
            &key,
            &payload,
            negative.hasher,
        )?;
        ensure(
            token.protocol == Some(crate::LayoutProtocol::Set)
                || (program.device.is_some()
                    && token.protocol == Some(crate::LayoutProtocol::Bulk)),
            &negative.provider.token,
            "negation key set provider token must declare set protocol (or bulk for device storage)",
        )?;
    }
    Ok(())
}

/// Formal rule DL-SubtreeView: a layout records `view` exactly when its
/// relation is a DL-Specialize view. A view layout realized as a subtree of
/// its base's layout `b` (`base: Some`) requires a view whose pattern has
/// constants only (no repeat, no predicate) and `b` to be a layout of the
/// view's base relation (of the same lifetime) ordered P-first: its columns
/// are the view's constant positions followed by the view layout's columns
/// mapped back to base positions, and its key covers at least that prefix.
/// A filtered layout (`base: None`) has no precondition: the view's holes
/// feed it from its base's rows (DL-FilterView).
fn check_view(program: &Program, layout: &crate::Layout, delta: bool) -> syn::Result<()> {
    let view = program.seminaive.strata.source.view(&layout.relation);
    ensure(
        layout.view.is_some() == view.is_some(),
        &layout.relation,
        "a layout records a view realization exactly when its relation is a view",
    )?;
    let (Some(view), Some(crate::ViewLayout { base: Some(base) })) = (view, &layout.view) else {
        return Ok(());
    };
    let layouts = if delta {
        &program.delta_layouts
    } else {
        &program.layouts
    };
    let base = layouts.get(*base).ok_or_else(|| {
        syn::Error::new_spanned(&layout.relation, "view layout names an absent base layout")
    })?;
    ensure(
        view.repeats().is_empty() && view.predicates.is_empty(),
        &layout.relation,
        "only a view of constants (no repeat, no predicate) can be a subtree of its base",
    )?;
    let fixed = view.fixed();
    let columns = view.columns();
    let expected: Vec<usize> = fixed
        .iter()
        .copied()
        .chain(layout.columns.iter().map(|&column| columns[column]))
        .collect();
    ensure(
        symbol_name(&base.relation) == symbol_name(&view.base)
            && base.view.is_none()
            && base.columns == expected
            && base.key >= fixed.len(),
        &layout.relation,
        "a subtree view layout's base must be a layout of the view's base ordered by the fixed positions, then the view columns, keyed by at least the fixed prefix",
    )
}
