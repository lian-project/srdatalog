//! The native lookups of every planned rule hole, in Storage terms.
//! A hole whose queue starts with its planning invocation and whose arguments
//! are Plan-Prefix options is planned exactly as its queue will plan it
//! (`cq_planning`, with the hole's serialized invocation arguments); any other
//! hole is planned by no derivable planner and records no demand, and a hole
//! the planner rejects has no plan: its queue reports that error.
//! IX names each keyed read of the
//! plan (`cq_lang_ix::read_demand`); a parent-stream read whose right side is a
//! projection or selection of an occurrence's rename is a lookup of that
//! occurrence's read on the renamed key columns, its constants and its point
//! selections. The relational lowering's step table maps the rename to its
//! occurrence; normalization keeps positive occurrences in hole order, and
//! a hole's positive occurrences are its variant's non-guard reads in order.
use crate::{Program, storage};
use cq_datalog_support::ensure;
use cq_lang_ix::ra;
use cq_syntax::symbol_name;
use std::collections::{BTreeMap, BTreeSet};

/// Formal rule DL-LookupDemand (derivation): the lookup key sets of every
/// planned rule hole's positive occurrences, bound like their reads, sorted
/// and listed once each.
pub fn derive(program: &Program) -> syn::Result<Vec<storage::Demand>> {
    let storage = &program.storage;
    let declarations = &storage.incremental.strata.source.declarations;
    let mut demands = Vec::new();
    for rule in program
        .context
        .strata
        .iter()
        .flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps))
    {
        let hole = &program.holes[rule.hole];
        let Some(plan) = hole.plan.filter(|&plan| plan == 0) else {
            continue;
        };
        let pipeline = hole.invocation_pipeline()?;
        let Some(invocation) = pipeline.passes.get(plan) else {
            continue;
        };
        let Ok(options) = syn::parse2::<cq_planning::PlanOptions>(invocation.arguments.clone())
        else {
            continue;
        };
        let Ok((ra, normal, valuation, steps)) =
            cq_planning::compile_prefix_with_steps(&hole.cq, &options)
        else {
            continue;
        };
        let info = ra::contract::check(&ra)?;
        let mut reads: Vec<&storage::Read> = storage
            .reads
            .iter()
            .filter(|read| {
                read.variant == rule.variant && storage::guard_read(&read.kind).is_none()
            })
            .collect();
        reads.sort_by_key(|read| read.position);
        let clauses: Vec<usize> = normal
            .query
            .body
            .iter()
            .enumerate()
            .filter_map(|(clause, item)| {
                matches!(item, crate::cq::BodyItem::Positive { .. }).then_some(clause)
            })
            .collect();
        ensure(
            clauses.len() == reads.len(),
            &hole.cq,
            "DL-LookupDemand: the planned hole's positive occurrences must be its variant's reads",
        )?;
        let definitions: BTreeMap<String, &ra::Operator> = ra
            .plan
            .definitions
            .iter()
            .map(|definition| (symbol_name(&definition.result), &definition.operator))
            .collect();
        for definition in &ra.plan.definitions {
            // Closed selections and unit-root bounds do not probe from a parent.
            match &definition.operator {
                ra::Operator::NaturalJoin(_) | ra::Operator::Semijoin(_) | ra::Operator::Anti(_) => {}
                ra::Operator::Bounded(b) if b.left.is_some() => {}
                _ => continue,
            }
            let demand = cq_lang_ix::read_demand(&definition.operator, &info).expect("stream read");
            let (_, columns, _) = &demand.signature;
            let heading = &info[&symbol_name(demand.relation)].heading;
            let mut names: BTreeSet<&String> = heading
                .iter()
                .enumerate()
                .filter_map(|(index, name)| columns.contains(&index).then_some(name))
                .collect();
            let mut result = symbol_name(demand.relation);
            let rename = loop {
                match definitions.get(&result) {
                    Some(ra::Operator::Project(project)) => result = symbol_name(&project.input),
                    Some(ra::Operator::Bounded(b)) if b.left.is_none() && !b.membership => {
                        result = symbol_name(&b.right);
                    }
                    Some(ra::Operator::Select(select)) => {
                        let points = select.condition.point_columns().unwrap_or_default();
                        names.extend(
                            info[&result]
                                .heading
                                .iter()
                                .filter(|name| points.contains(*name)),
                        );
                        result = symbol_name(&select.input);
                    }
                    Some(ra::Operator::Rename(rename)) => break Some(rename),
                    _ => break None,
                }
            };
            let Some(rename) = rename else {
                continue;
            };
            // Negation renames name their negation step; only positive
            // occurrences are reads.
            let Some(&[step]) = steps.0.get(&result).map(Vec::as_slice) else {
                continue;
            };
            let Some(cq_lang_vo::Step::Atom(subatom, _)) = valuation.valuation.steps.get(step)
            else {
                continue;
            };
            let occurrence = clauses
                .iter()
                .position(|&clause| clause == subatom.clause())
                .ok_or_else(|| {
                    syn::Error::new_spanned(
                        &rename.relation,
                        "DL-LookupDemand: a planned read names no positive occurrence",
                    )
                })?;
            let read = reads[occurrence];
            let relation = if read.kind == "direct" {
                &declarations[read.index].name
            } else if read.kind == "delta" {
                &storage.delta_layouts[read.index].relation
            } else {
                &storage.layouts[read.index].relation
            };
            let declaration = declarations
                .iter()
                .find(|declaration| symbol_name(&declaration.name) == symbol_name(relation))
                .expect("checked read relation");
            let ordinal = |column: &syn::Ident| {
                declaration
                    .columns
                    .iter()
                    .position(|declared| declared.name == *column)
                    .ok_or_else(|| {
                        syn::Error::new_spanned(
                            column,
                            "DL-LookupDemand: a renamed column is no column of the read relation",
                        )
                    })
            };
            let mut key = BTreeSet::new();
            for mapping in &rename.mapping {
                if names.contains(&symbol_name(&mapping.target)) {
                    key.insert(ordinal(&mapping.source)?);
                }
            }
            for constant in rename.constants.iter().flat_map(|constants| &constants.bindings) {
                key.insert(ordinal(&constant.column)?);
            }
            if key.is_empty() {
                continue;
            }
            demands.push(storage::Demand {
                variant: rule.variant,
                position: read.position,
                kind: read.kind.clone(),
                index: read.index,
                relation: relation.clone(),
                columns: key.into_iter().collect(),
            });
        }
    }
    demands.sort();
    demands.dedup();
    Ok(demands)
}

/// Formal rule CK-DL-LookupDemand: every lookup of every planned rule hole is
/// a recorded Storage demand with its read's binding; DL-LookupDemand makes it
/// a leading-prefix read of that layout.
pub fn check(program: &Program) -> syn::Result<()> {
    for demand in derive(program)? {
        ensure(
            program.storage.demands.binary_search(&demand).is_ok(),
            &demand,
            "CK-DL-LookupDemand: a planned hole looks up a read on a key set Storage did not record for its layout",
        )?;
    }
    Ok(())
}
