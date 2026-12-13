//! Translation choice `recursion(sweep)`: a stratum of the linear shape
//!
//! `R(k̄, x) :- R(k̄, y), E(y, x), G(k̄, x)…, !N(k̄, x)…` (or `E(x, y)`)
//!
//! — one member, one recursive rule whose only recursive atom differs from its
//! head in exactly one variable, joined through a two-column edge relation of
//! an earlier stratum, every other atom a guard on exactly the head's
//! variables — is evaluated by `gpu_datalog_runtime::sweep::closure` (per-key
//! reverse-postorder sweep) instead of semi-naive rounds. The selection reads
//! only the rule's shape; whether it pays off on a given input is not asked.
//! The runtime may still decline (unsupported packing, matrix budget) and the
//! ordinary rounds run instead.
use cq_lang_datalog_round::{Program, cq::BodyItem};
use cq_syntax::{Atom, rust, symbol_name};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

fn variables(atom: &Atom) -> Option<Vec<String>> {
    let names: Vec<String> = atom.args.iter().map(|arg| rust::variable(arg).map(symbol_name)).collect::<Option<_>>()?;
    let mut distinct = names.clone();
    distinct.sort();
    distinct.dedup();
    (distinct.len() == names.len()).then_some(names)
}

/// The closure call for stratum `index`, binding `__cq_gpu_sweep`, and the
/// member relation it closes; `None` when the stratum lacks the shape.
pub(crate) fn plan(program: &Program, index: usize) -> Option<(usize, TokenStream)> {
    let context = &program.context;
    let stratum = &context.strata[index];
    let ([relation], [step]) = (&stratum.members[..], &stratum.steps[..]) else { return None };
    let relation = *relation;
    if step.head != relation {
        return None;
    }
    let variant = &program.storage.incremental.variants[step.variant];
    let rule = &program.storage.incremental.strata.source.rules[variant.rule];
    if rule.group.is_some() {
        return None;
    }
    let find = |name: &syn::Ident| {
        context.relations.iter().position(|candidate| symbol_name(&candidate.declaration.name) == symbol_name(name))
    };
    if find(&rule.head.relation)? != relation {
        return None;
    }
    let head = variables(&rule.head)?;
    let mut recursive = None;
    let mut others = Vec::new();
    for item in &rule.body {
        let (atom, positive) = match item {
            BodyItem::Positive { atom } => (atom, true),
            BodyItem::Negation(negation) => (&negation.atom, false),
            _ => return None,
        };
        let target = find(&atom.relation)?;
        // A view occurrence reads a fixed-prefix subtree, not a plain layout.
        if context.view(target).is_some() {
            return None;
        }
        let names = variables(atom)?;
        if target == relation {
            if !positive || recursive.is_some() {
                return None;
            }
            recursive = Some(names);
        } else {
            others.push((target, names, positive));
        }
    }
    let body = recursive?;
    if body.len() != head.len() {
        return None;
    }
    let differing: Vec<usize> = (0..head.len()).filter(|&i| head[i] != body[i]).collect();
    let [point] = differing[..] else { return None };
    let (x, y) = (&head[point], &body[point]);
    if head.contains(y) || body.contains(x) {
        return None;
    }
    // Field index, in a relation's canonical layout, of its column `column`.
    let field = |relation: usize, column: usize| {
        let canonical = context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
        context.layouts[canonical].columns.iter().position(|&c| c == column)
    };
    let host = |relation: usize| &context.layouts[context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].host;
    let point_field = field(relation, point)?;
    // Key fields in the closed relation's packed order, with their variables.
    let fields = context.layouts[context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].columns.len();
    let keys: Vec<(usize, &String)> = (0..fields)
        .filter(|&f| f != point_field)
        .map(|f| {
            let column = context.layouts[context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout")].columns[f];
            (f, &head[column])
        })
        .collect();
    let mut edges = None;
    let mut guards = Vec::new();
    for (target, names, positive) in &others {
        let position = |name: &String| names.iter().position(|n| n == name);
        if names.len() == 2 && position(x).is_some() && position(y).is_some() {
            if !*positive || edges.is_some() {
                return None;
            }
            let (from, to) = (field(*target, position(y)?)?, field(*target, position(x)?)?);
            let rows = host(*target);
            edges = Some(quote!(::gpu_datalog_runtime::sweep::Edges { rows: &#rows, from: #from, to: #to }));
            continue;
        }
        if names.len() != keys.len() + 1 || position(y).is_some() {
            return None;
        }
        let key_fields = keys
            .iter()
            .map(|(_, name)| field(*target, position(name)?))
            .collect::<Option<Vec<_>>>()?;
        let guard_point = field(*target, position(x)?)?;
        let rows = host(*target);
        guards.push(quote!(::gpu_datalog_runtime::sweep::Guard {
            rows: &#rows, keys: ::std::vec![#(#key_fields),*], point: #guard_point, positive: #positive,
        }));
    }
    let edges = edges?;
    let canonical = context.relations[relation].providers.canonical.expect("WF-DL-Storage: a non-view relation has a canonical layout");
    let state = format_ident!("__cq_gpu_layout_{}", canonical);
    let rows = host(relation);
    let key_fields = keys.iter().map(|(f, _)| *f);
    Some((relation, quote!(
        let __cq_gpu_sweep = ::gpu_datalog_runtime::sweep::closure(
            &#state, &#rows, &[#(#key_fields),*], #point_field, #edges, &[#(#guards),*],
        )?;
    )))
}
