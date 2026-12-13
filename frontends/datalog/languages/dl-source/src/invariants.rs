//! Independent checking and erasure of bounded frozen-filter certificates.
//! DESIGN contract7-invariant-projection
//! Contract 7, doc/PLANNING-REDESIGN.md and DL-InvariantProjection:
//! helpers project relational variables; DL-AnswerOwnership owns realization.
//! DO NOT choose copy syntax from host types or recognize Rust copy expressions.
//!
//! A certificate factors one frozen positive atom of a recursive rule, with its
//! closed selection constants and locally bound frozen negations, into a helper.
//! Each helper has at most as many tuples as its positive input. A rule may carry
//! one certificate per frozen positive atom; frozen joins are never materialized.
use super::*;

/// Bare variables of every positive and negative body atom.
pub fn rule_variables(query: &Query) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for item in &query.body {
        match item {
            BodyItem::Positive { atom } => names.extend(atom.variables().map(symbol_name)),
            BodyItem::Negation(negative) => {
                names.extend(negative.atom.variables().map(symbol_name))
            }
            _ => {}
        }
    }
    names
}

/// A selection constant: neither a variable nor `_`, and transparent Rust whose
/// value names no rule variable, so it is the same in every evaluation step.
pub fn constant(argument: &Expr, rule: &BTreeSet<String>) -> bool {
    if matches!(argument, Expr::Infer(_)) || rust::variable(argument).is_some() {
        return false;
    }
    let free = rust::free_variables(argument);
    !free.opaque && free.names.is_disjoint(rule)
}

/// Every argument is a variable of `names`, `_`, or a selection constant.
pub fn locally_bound(
    atom: &cq_syntax::Atom,
    names: &BTreeSet<String>,
    rule: &BTreeSet<String>,
) -> bool {
    atom.args
        .iter()
        .all(|argument| match rust::variable(argument) {
            Some(variable) => names.contains(&symbol_name(variable)),
            None => matches!(argument, Expr::Infer(_)) || constant(argument, rule),
        })
}

/// Erase helpers and restore the certified source rules. Callers must check first.
pub fn erase(program: &Program) -> syn::Result<Program> {
    let mut original = program.clone();
    let helpers: BTreeSet<_> = program
        .invariants
        .iter()
        .map(|h| symbol_name(&h.helper))
        .collect();
    for entry in &program.invariants {
        ensure(
            entry.rule < original.rules.len(),
            program,
            "invalid invariant rule",
        )?;
        original.rules[entry.rule] = entry.source.clone();
    }
    let kept: Vec<_> = original
        .rules
        .iter()
        .map(|q| !helpers.contains(&symbol_name(&q.head.relation)))
        .collect();
    let mut keep = kept.iter().copied();
    original.rules.retain(|_| keep.next().unwrap_or(true));
    let mut keep = kept.iter().copied();
    original.labels.retain(|_| keep.next().unwrap_or(true));
    original
        .declarations
        .retain(|d| !helpers.contains(&symbol_name(&d.name)));
    original.models.retain(|name, _| !helpers.contains(name));
    original.invariants.clear();
    Ok(original)
}

/// One checked certificate: its helper atom and the source positions it replaces.
struct Factor {
    first: usize,
    positions: Vec<usize>,
    names: BTreeSet<String>,
    replacement: BodyItem,
}

pub fn check(program: &Program) -> syn::Result<()> {
    if program.invariants.is_empty() {
        return Ok(());
    }
    let original = erase(program)?;
    let analysis = contract::check(&original)?;
    let mut helpers = BTreeSet::new();
    let mut groups: BTreeMap<usize, Vec<&Invariant>> = BTreeMap::new();
    for entry in &program.invariants {
        ensure(
            entry.rule < original.rules.len() && helpers.insert(symbol_name(&entry.helper)),
            program,
            "duplicate invariant certificate",
        )?;
        groups.entry(entry.rule).or_default().push(entry);
    }
    for (&rule, entries) in &groups {
        let source = &entries[0].source;
        ensure(
            entries.iter().all(|entry| entry.source == *source),
            program,
            "invariant certificates of one rule disagree on its source",
        )?;
        let head = analysis.positions[&symbol_name(&source.head.relation)];
        // An input outside the consumer SCC is frozen in the source fixpoint.
        // DL-Strata separately checks that its recorded component finishes first.
        let frozen = |id: &Ident| {
            analysis.positions.get(&symbol_name(id)).is_some_and(|&i| {
                original.declarations[i].value.is_some()
                    || (i != head && !analysis.graph.reach[i][head])
            })
        };
        let changing_positions: Vec<_> = source
            .body
            .iter()
            .enumerate()
            .filter_map(|(i, item)| match item {
                BodyItem::Positive { atom } if !frozen(&atom.relation) => Some(i),
                _ => None,
            })
            .collect();
        ensure(
            !changing_positions.is_empty(),
            program,
            "invariant consumer must be recursive",
        )?;
        // No opaque clause may be crossed by moving a filter into a helper.
        ensure(
            source
                .body
                .iter()
                .all(|item| matches!(item, BodyItem::Positive { .. } | BodyItem::Negation(_))),
            program,
            "invariant would cross an opaque clause",
        )?;
        let rule_vars = rule_variables(source);
        let mut used = BTreeSet::new();
        let mut factors = Vec::new();
        for entry in entries {
            let factor = check_entry(
                program,
                entry,
                &original,
                &analysis,
                &frozen,
                &changing_positions,
                &rule_vars,
                &mut used,
            )?;
            factors.push(factor);
        }
        factors.sort_by_key(|factor| factor.first);
        // Maximal filters: each frozen negation bound by a factored atom belongs
        // to the first such atom, so certificates are canonical.
        for (i, item) in source.body.iter().enumerate() {
            let BodyItem::Negation(negative) = item else {
                continue;
            };
            if !frozen(&negative.atom.relation) {
                continue;
            }
            if let Some(owner) = factors
                .iter()
                .find(|factor| locally_bound(&negative.atom, &factor.names, &rule_vars))
            {
                ensure(
                    owner.positions.contains(&i),
                    program,
                    "invariant omitted a locally bound frozen negative filter",
                )?;
            }
        }
        let mut rewritten = source.clone();
        rewritten.body = source
            .body
            .iter()
            .enumerate()
            .filter_map(|(i, item)| {
                match factors.iter().find(|factor| factor.positions.contains(&i)) {
                    Some(factor) if factor.first == i => Some(factor.replacement.clone()),
                    Some(_) => None,
                    None => Some(item.clone()),
                }
            })
            .collect();
        ensure(
            program.rules[rule] == rewritten,
            program,
            "invariant replacement changed variable bindings or residual body",
        )?;
    }
    // The enclosing language contract checks the factored source independently;
    // DL-Strata additionally checks helper order and the erased partition.
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_entry(
    program: &Program,
    entry: &Invariant,
    original: &Program,
    analysis: &Analysis,
    frozen: &dyn Fn(&Ident) -> bool,
    changing_positions: &[usize],
    rule_vars: &BTreeSet<String>,
    used: &mut BTreeSet<usize>,
) -> syn::Result<Factor> {
    ensure(
        !analysis.positions.contains_key(&symbol_name(&entry.helper))
            && !program.outputs.contains(&entry.helper),
        program,
        "invariant helper is not private and fresh",
    )?;
    let definitions: Vec<_> = program
        .rules
        .iter()
        .filter(|q| q.head.relation == entry.helper)
        .collect();
    ensure(
        definitions.len() == 1,
        program,
        "invariant requires exactly one definition",
    )?;
    let definition = definitions[0];
    let Some(BodyItem::Positive { atom: input }) = definition.body.first() else {
        return Err(syn::Error::new_spanned(
            program,
            "invariant must start with one frozen positive atom",
        ));
    };
    let vars: Vec<_> = input.variables().collect();
    let names: BTreeSet<_> = vars.iter().map(|v| symbol_name(v)).collect();
    ensure(
        vars.len() == names.len()
            && !vars.is_empty()
            && frozen(&input.relation)
            && locally_bound(input, &names, rule_vars),
        program,
        "invariant positive input must be frozen with distinct named columns and closed constants",
    )?;
    ensure(
        definition.body.len() > 1 || input.args.iter().any(|arg| constant(arg, rule_vars)),
        program,
        "invariant must perform a filter",
    )?;
    for item in definition.body.iter().skip(1) {
        let BodyItem::Negation(negative) = item else {
            return Err(syn::Error::new_spanned(
                program,
                "bounded invariant permits only one positive input",
            ));
        };
        ensure(
            frozen(&negative.atom.relation) && locally_bound(&negative.atom, &names, rule_vars),
            program,
            "invariant negation is not frozen and locally bound",
        )?;
    }
    let input_decl = &original.declarations[analysis.positions[&symbol_name(&input.relation)]];
    // The helper records relational projection, not a Rust copy expression.
    // DL-AnswerOwnership realizes the declared-owned result downstream.
    // Formal rule DL-InvariantProjection: preserve positive-input variables
    // in column order, as relational head variables rather than Rust copies.
    let expected_head = input
        .args
        .iter()
        .filter(|arg| rust::variable(arg).is_some());
    ensure(
        definition.head.args.iter().eq(expected_head),
        program,
        "invariant must preserve all positive bindings",
    )?;
    let mut positions = Vec::new();
    for item in &definition.body {
        let candidate = entry
            .source
            .body
            .iter()
            .enumerate()
            .find(|(i, source)| !positions.contains(i) && !used.contains(i) && *source == item)
            .map(|(i, _)| i);
        let Some(candidate) = candidate else {
            return Err(syn::Error::new_spanned(
                program,
                "invariant body is not a disjoint source sub-body",
            ));
        };
        positions.push(candidate);
    }
    ensure(
        positions[1..].windows(2).all(|p| p[0] < p[1]),
        program,
        "invariant changed filter order",
    )?;
    used.extend(positions.iter().copied());
    let first = positions[0];
    let mut prior = BTreeSet::new();
    for item in entry.source.body.iter().take(first) {
        if let BodyItem::Positive { atom } = item {
            prior.extend(atom.variables().map(symbol_name));
        }
    }
    ensure(
        changing_positions.iter().any(|&i| i < first) && names.iter().any(|v| prior.contains(v)),
        program,
        "invariant must be a keyed side after a changing driver",
    )?;
    let helper = &entry.helper;
    // Check exact projected schema, independently of Rust's later type checking.
    let columns: Vec<_> = input
        .args
        .iter()
        .zip(input_decl.columns.iter())
        .filter_map(|(arg, col)| {
            rust::variable(arg).map(|var| {
                let mut column = col.clone();
                column.name = var.clone();
                column
            })
        })
        .collect();
    let expected: RelationDecl = syn::parse2(quote!(relation #helper(#(#columns),*);))?;
    ensure(
        program
            .declarations
            .iter()
            .filter(|d| d.name == *helper)
            .eq(std::iter::once(&expected)),
        program,
        "invariant helper schema changed",
    )?;
    ensure(
        program.rules.iter().enumerate().all(|(i, q)| {
            i == entry.rule
                || q.body.iter().all(|item| match item {
                    BodyItem::Positive { atom } => atom.relation != *helper,
                    BodyItem::Negation(n) => n.atom.relation != *helper,
                    _ => true,
                })
        }),
        program,
        "invariant helper has an uncertified consumer",
    )?;
    Ok(Factor {
        first,
        positions,
        names,
        replacement: syn::parse2(quote!(#helper(#(#vars),*)))?,
    })
}
