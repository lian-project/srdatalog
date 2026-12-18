//! Both parsing and printing use the authored rule, not a physical index,
//! a generated view or the position of a read in a chosen execution plan.
use super::{Domain, Origin, PlannerInput, Result, RuleSource, Statement, error};
use crate::cost::advice;
use cq_datalog_incremental::OrderAtom;
use cq_syntax::symbol_name;
use proc_macro2::TokenStream;
use std::collections::BTreeMap;
use syn::{Token, parse::Parser, punctuated::Punctuated};

pub struct JoinOrder;
impl Domain for JoinOrder {
    type Key = usize;
    type Value = Vec<usize>;
    const LOWER: Option<fn(&mut super::Requests, usize, Vec<usize>) -> Result<()>> =
        Some(|requests, variant, order| {
            requests
                .require::<super::super::PlanConstraints>()
                .join_orders
                .insert(variant, order);
            Ok(())
        });
}

// Keyed by the occurrence in the specialized rule. The external name and
// ordinal instead belong to the source *before* view specialization.
#[derive(Default)]
struct RuleBody(BTreeMap<usize, OrderAtom>);
impl RuleBody {
    fn resolve(&self, atom: &OrderAtom) -> Result<usize> {
        let name = symbol_name(&atom.relation);
        let mut matching = self.0.iter().filter(|(_, a)| {
            symbol_name(&a.relation) == name
                && (atom.occurrence.is_none() || atom.occurrence == a.occurrence)
        });
        let Some((&position, _)) = matching.next() else {
            return Err(error(format!(
                "no positive occurrence of `{name}` matches this rule"
            )));
        };
        if matching.next().is_some() {
            return Err(error(format!(
                "ambiguous `{name}`; use {name}@clause to identify the occurrence"
            )));
        }
        Ok(position)
    }

    fn display(&self, position: usize) -> Result<String> {
        let atom = self
            .0
            .get(&position)
            .ok_or_else(|| error("missing source atom for join order"))?;
        let name = atom.relation.to_string();
        if self
            .0
            .values()
            .any(|a| a.relation == atom.relation && a.occurrence != atom.occurrence)
        {
            Ok(format!(
                "{name}@{}",
                atom.occurrence.expect("source selector")
            ))
        } else {
            Ok(name)
        }
    }
}

pub(in crate::cost::formula) struct Relations {
    rules: BTreeMap<usize, RuleBody>,
    variants: BTreeMap<usize, usize>,
}
impl Relations {
    pub(in crate::cost::formula) fn new(input: &PlannerInput) -> Result<Self> {
        let recorded = advice::recorded(input)?;
        let erased = advice::erased(&recorded)?;
        let source = &recorded.storage.incremental.strata.source;
        let mut rules = BTreeMap::new();
        let mut variants = BTreeMap::new();
        for h in &input.holes {
            let Origin::Rule {
                source_rule,
                variant,
                original_delta,
                ..
            } = h.origin
            else {
                continue;
            };
            variants.insert(variant, source_rule);
            let body: &mut RuleBody = rules.entry(source_rule).or_default();
            let query = source
                .rules
                .get(source_rule)
                .ok_or_else(|| error("unknown source rule"))?;
            let authored = erased.as_ref().map(|p| &p.source.rules[source_rule]);
            for position in h
                .occurrences
                .iter()
                .filter_map(|o| o.source_path.first().copied())
                .chain(original_delta)
            {
                if let std::collections::btree_map::Entry::Vacant(entry) = body.0.entry(position) {
                    entry.insert(advice::selector(query, authored, position)?);
                }
            }
        }
        Ok(Self { rules, variants })
    }
    fn body(&self, variant: usize) -> Result<&RuleBody> {
        self.variants
            .get(&variant)
            .and_then(|rule| self.rules.get(rule))
            .ok_or_else(|| error("missing rule version"))
    }
    pub(in crate::cost::formula) fn display(
        &self,
        variant: usize,
        position: usize,
    ) -> Result<String> {
        self.body(variant)?.display(position)
    }
}

impl<'a> RuleSource<'a> {
    /// Resolve an authored name and optional clause ordinal to the
    /// specialized clause position. Ambiguous occurrences are errors.
    pub fn resolve(self, variant: usize, atom: &OrderAtom) -> Result<usize> {
        check_atom(atom)?;
        self.rules.relations()?.body(variant)?.resolve(atom)
    }

    /// Recover the authored occurrence of a specialized clause, if indexed.
    pub fn occurrence(self, variant: usize, position: usize) -> Result<Option<&'a OrderAtom>> {
        Ok(self.rules.relations()?.body(variant)?.0.get(&position))
    }
}

fn check_atom(a: &OrderAtom) -> Result<()> {
    if a.columns.is_some() {
        return Err(error(
            "expected a relation name or Relation@clause, not a column list",
        ));
    }
    Ok(())
}

pub(super) fn delta(args: TokenStream) -> Result<Statement> {
    let selected = syn::parse2::<OrderAtom>(args)?;
    check_atom(&selected)?;
    Ok(Statement::focus_with(move |source, origin| {
        let Origin::Rule { variant, original_delta: Some(delta), .. } = *origin else {
            return Ok(false);
        };
        let Some(actual) = source.occurrence(variant, delta)? else {
            return Ok(false);
        };
        if symbol_name(&actual.relation) != symbol_name(&selected.relation) {
            return Ok(false);
        }
        Ok(source.resolve(variant, &selected)? == delta)
    }))
}

pub(super) fn join_order(args: TokenStream) -> Result<Statement> {
    let atoms = Punctuated::<OrderAtom, Token![,]>::parse_terminated.parse2(args)?;
    atoms.iter().try_for_each(check_atom)?;
    if atoms.is_empty() {
        return Err(error("join_order needs at least one positive atom"));
    }
    Ok(Statement::constrain_with::<JoinOrder>(move |source, variant| {
        let mut order = Vec::with_capacity(atoms.len());
        for a in &atoms {
            let id = source.resolve(variant, a)?;
            if order.contains(&id) {
                return Err(error("duplicate occurrence in join_order"));
            }
            order.push(id);
        }
        Ok(order)
    }))
}
