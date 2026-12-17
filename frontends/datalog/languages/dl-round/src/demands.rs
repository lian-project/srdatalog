//! The native lookups of every planned rule hole, in Storage terms.
//! A linked compiler reports lookup keys in source names. Only this layer
//! maps occurrences to the current read, lifetime, layout and column ordinals.
//! The standalone macro adapter knows only the Plan-Prefix argument ABI.
//! IX names each keyed read of the
//! plan (`cq_lang_ix::read_demand`); a parent-stream read whose right side is a
//! projection or selection of an occurrence's rename is a lookup of that
//! occurrence's read on the renamed key columns, its constants and its point
//! selections. The relational lowering's step table maps the rename to its
//! occurrence; normalization keeps positive occurrences in hole order, and
//! a hole's positive occurrences are its variant's non-guard reads in order.
use crate::{Hole, Program, storage};
use cq_datalog_support::ensure;
use cq_lang_ix::ra;
use cq_syntax::symbol_name;
use std::collections::{BTreeMap, BTreeSet};

/// Index among the rule's positive, non-guard reads, not a layout number.
/// Each separate lookup requests one nonempty set of source column names.
pub struct Lookup {
    pub occurrence: usize,
    pub columns: Vec<syn::Ident>,
}

/// Even scans contribute to `occurrences`. An empty set of lookups is a
/// valid observation; failure to interpret a registered prefix is an error.
pub struct Requirements {
    pub occurrences: usize,
    pub lookups: Vec<Lookup>,
}

/// `None` denotes an opaque prefix outside the adapter's interpretation.
pub type Analysis<'a> = dyn Fn(&Hole) -> syn::Result<Option<Requirements>> + 'a;

/// The macro ABI has no runtime registry. Only a plan in the first slot
/// can consume the original CQ directly. Opaque queues own their checks.
pub fn plan_prefix(hole: &Hole) -> syn::Result<Option<Requirements>> {
    if hole.plan != Some(0) {
        return Ok(None);
    }
    let pipeline = hole.invocation_pipeline()?;
    let Some(invocation) = pipeline.passes.first() else {
        return Ok(None);
    };
    let Ok(options) = syn::parse2::<cq_planning::PlanOptions>(invocation.arguments.clone()) else {
        return Ok(None);
    };
    let Ok((ra, normal, valuation, steps)) =
        cq_planning::compile_prefix_with_steps(&hole.cq, &options)
    else {
        return Ok(None);
    };
    from_algebra(&ra, &normal, &valuation, &steps.0).map(Some)
}

/// Observe the actual lowering, not a second invocation of the planner.
/// The lowering owns the CQ/valuation/step correspondence.
pub fn from_algebra(
    ra: &ra::Program,
    normal: &crate::cq::Program,
    valuation: &cq_lang_vo::Program,
    steps: &BTreeMap<String, Vec<usize>>,
) -> syn::Result<Requirements> {
    let info = ra::contract::check(ra)?;
    let mut lookups = Vec::new();
    let clauses: Vec<usize> = normal
        .query
        .body
        .iter()
        .enumerate()
        .filter_map(|(clause, item)| {
            matches!(item, crate::cq::BodyItem::Positive { .. }).then_some(clause)
        })
        .collect();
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
        let Some(&[step]) = steps.get(&result).map(Vec::as_slice) else {
            continue;
        };
        let Some(cq_lang_vo::Step::Atom(subatom, _)) = valuation.valuation.steps.get(step) else {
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
        let mut columns: Vec<_> = rename
            .mapping
            .iter()
            .filter(|mapping| names.contains(&symbol_name(&mapping.target)))
            .map(|mapping| mapping.source.clone())
            .collect();
        columns.extend(
            rename
                .constants
                .iter()
                .flat_map(|c| &c.bindings)
                .map(|constant| constant.column.clone()),
        );
        if !columns.is_empty() {
            lookups.push(Lookup {
                occurrence,
                columns,
            });
        }
    }
    Ok(Requirements {
        occurrences: clauses.len(),
        lookups,
    })
}

/// Formal rule DL-LookupDemand (derivation): bind source keys to the
/// current variant's actual reads. The observation cannot supply a physical
/// layout number, a relation substitution or a different delta lifetime.
pub fn derive_with(program: &Program, analyze: &Analysis<'_>) -> syn::Result<Vec<storage::Demand>> {
    let storage = &program.storage;
    let declarations = &storage.incremental.strata.source.declarations;
    let mut demands = Vec::new();
    for rule in program
        .context
        .strata
        .iter()
        .flat_map(|s| s.seeds.iter().chain(&s.steps))
    {
        let hole = &program.holes[rule.hole];
        let Some(requirements) = analyze(hole)? else {
            continue;
        };
        let mut reads: Vec<_> = storage
            .reads
            .iter()
            .filter(|read| {
                read.variant == rule.variant && storage::guard_read(&read.kind).is_none()
            })
            .collect();
        ensure(
            requirements.occurrences == reads.len(),
            &hole.cq,
            "DL-LookupDemand: the planned hole's positive occurrences must be its variant's reads",
        )?;
        reads.sort_by_key(|read| read.position);
        for lookup in requirements.lookups {
            let read = reads.get(lookup.occurrence).ok_or_else(|| {
                syn::Error::new_spanned(&hole.cq, "DL-LookupDemand: unknown positive occurrence")
            })?;
            ensure(
                !lookup.columns.is_empty(),
                &hole.cq,
                "DL-LookupDemand: empty lookup key",
            )?;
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
            let mut key = lookup
                .columns
                .iter()
                .map(ordinal)
                .collect::<syn::Result<Vec<_>>>()?;
            key.sort_unstable();
            key.dedup();
            demands.push(storage::Demand {
                variant: rule.variant,
                position: read.position,
                kind: read.kind.clone(),
                index: read.index,
                relation: relation.clone(),
                columns: key,
            });
        }
    }
    demands.sort();
    demands.dedup();
    Ok(demands)
}

pub fn derive(program: &Program) -> syn::Result<Vec<storage::Demand>> {
    derive_with(program, &plan_prefix)
}

pub fn check(program: &Program) -> syn::Result<()> {
    check_with(program, &plan_prefix)
}

/// Formal rule CK-DL-LookupDemand: every lookup of every planned rule hole is
/// a recorded Storage demand with its read's binding; DL-LookupDemand makes it
/// a leading-prefix read of that layout.
pub fn check_with(program: &Program, analyze: &Analysis<'_>) -> syn::Result<()> {
    for demand in derive_with(program, analyze)? {
        ensure(
            program.storage.demands.binary_search(&demand).is_ok(),
            &demand,
            "CK-DL-LookupDemand: a planned hole looks up a read on a key set Storage did not record for its layout",
        )?;
    }
    Ok(())
}
