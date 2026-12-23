//! Extra consequences of one linear rule, not a replacement for any writer.
//! Each hop is justified by the same rule on a departing row. Even a changing
//! edge supplies sound witnesses; its later additions still run through the
//! ordinary delta variants. Guards, by contrast, must be frozen.
use super::{BodyItem, Program, RelationDecl, cq, propagation::direct, rust, symbol_name};
use syn::{Expr, Ident};

#[derive(Debug)]
pub struct Guard {
    pub relation: usize,
    /// For each guard column, its column in the departing recursive row.
    pub columns: Vec<usize>,
    pub positive: bool,
}

/// All column positions are in declaration order, before layout permutations.
#[derive(Debug)]
pub struct Walk {
    pub point: usize,
    pub edge: usize,
    pub from: usize,
    pub to: usize,
    pub guards: Vec<Guard>,
    /// Round hole IDs of every variant of this rule, in step order.
    pub holes: Vec<usize>,
}

fn shape<'a>(
    rule: &cq::Query,
    members: &[usize],
    resolve: impl Fn(&Ident) -> Option<(usize, &'a RelationDecl)>,
) -> Option<Walk> {
    if rule.group.is_some() || !rule.captures.items.is_empty() {
        return None;
    }
    let (receiver, row) = resolve(&rule.head.relation)?;
    let name = symbol_name(&rule.head.relation);
    let (read, recursive) = rule.body.iter().enumerate().find_map(|(i, item)| match item {
        BodyItem::Positive { atom } if symbol_name(&atom.relation) == name => Some((i, atom)),
        _ => None,
    })?;

    // A single fresh destination replaces one variable. Every other binding
    // must copy its own column, and the recursive read imposes no equalities.
    let mut names = Vec::with_capacity(row.arity());
    let mut changed = None;
    for (i, (input, output)) in recursive.args.iter().zip(&rule.head.args).enumerate() {
        let old = symbol_name(rust::variable(input)?);
        let new = symbol_name(direct(output)?);
        if names.contains(&old) || (old != new && changed.replace((i, new)).is_some()) {
            return None;
        }
        names.push(old);
    }
    let (point, destination) = changed?;
    if names.contains(&destination) {
        return None;
    }

    let mut edge = None;
    let mut guards = Vec::new();
    for (i, item) in rule.body.iter().enumerate() {
        if i == read {
            continue;
        }
        let (atom, positive) = match item {
            BodyItem::Positive { atom } => (atom, true),
            BodyItem::Negation(n) => (&n.atom, false),
            _ => return None,
        };
        let (relation, decl) = resolve(&atom.relation)?;
        if relation == receiver {
            return None;
        }
        let mut from = None;
        let mut to = None;
        let mut columns = Vec::with_capacity(decl.arity());
        for (j, arg) in atom.args.iter().enumerate() {
            if matches!(arg, Expr::Infer(_)) {
                continue;
            }
            let name = symbol_name(rust::variable(arg)?);
            let column = if name == destination {
                if to.replace(j).is_some() {
                    return None;
                }
                point
            } else {
                let column = names.iter().position(|n| *n == name)?;
                if columns.contains(&column) {
                    return None;
                }
                if column == point {
                    from = Some(j);
                }
                columns.push(column);
                column
            };
            let (a, b) = (&decl.columns[j], &row.columns[column]);
            if a.logical_type_id != b.logical_type_id || a.ty != b.ty {
                return None;
            }
        }
        let from = from?;
        if let Some(to) = to {
            // Only the endpoints are read. A carried key here would constrain
            // which edges are usable and cannot be dropped like a wildcard.
            if !positive || columns.len() != 1 || edge.replace((relation, from, to)).is_some() {
                return None;
            }
        } else {
            if members.contains(&relation) || columns.len() != decl.arity() {
                return None;
            }
            guards.push(Guard { relation, columns, positive });
        }
    }
    let (edge, from, to) = edge?;
    Some(Walk { point, edge, from, to, guards, holes: Vec::new() })
}

/// Find one rule in a checked Round, preferring a guarded walk to an
/// unguarded shortcut. Other rules (including other heads) remain independent.
pub fn recognize(program: &Program, index: usize, relation: usize) -> Option<Walk> {
    let ctx = &program.context;
    let stratum = ctx.strata.get(index)?;
    if ctx.observer.is_some()
        || program.policy.timing != "none"
        || !stratum.members.contains(&relation)
    {
        return None;
    }
    let resolve = |name: &Ident| {
        let r = ctx.position(name)?;
        ctx.view(r).is_none().then_some((r, &ctx.relations[r].declaration))
    };
    let inc = &program.storage.seminaive;
    let mut shortcut = None;
    'rules: for step in &stratum.steps {
        if step.head != relation || !step.guards.is_empty() {
            continue;
        }
        let variant = &inc.variants[step.variant];
        let rule = &inc.strata.source.rules[variant.rule];
        // The covering scheme includes this read even when the edge also
        // changes. Recognize from that variant, never from physical CQ order.
        let BodyItem::Positive { atom } = &rule.body[variant.delta?] else { continue };
        if symbol_name(&atom.relation) != symbol_name(&rule.head.relation) {
            continue;
        }
        let Some(mut walk) = shape(rule, &stratum.members, resolve) else { continue };
        if walk.guards.is_empty() && shortcut.is_some() {
            continue;
        }
        for sibling in &stratum.steps {
            if inc.variants[sibling.variant].rule == variant.rule {
                if !sibling.guards.is_empty() {
                    continue 'rules;
                }
                walk.holes.push(sibling.hole);
            }
        }
        if !walk.guards.is_empty() {
            return Some(walk);
        }
        shortcut = Some(walk);
    }
    shortcut
}

/// The first variant and walk with the required full-state inputs already
/// available. Planning and realization must agree on this layout premise.
pub fn eligible(program: &Program, index: usize, relation: usize) -> Option<(usize, Walk)> {
    let walk = recognize(program, index, relation)?;
    let ctx = &program.context;
    ctx.relations[relation].providers.canonical?;
    for guard in &walk.guards {
        ctx.relations[guard.relation].providers.canonical?;
    }
    if !ctx.layouts.iter().any(|layout| {
        layout.relation == walk.edge && layout.columns.first() == Some(&walk.from)
    }) {
        return None;
    }
    let first = *walk.holes.first()?;
    let step = ctx.strata[index].steps.iter().find(|step| step.hole == first)?;
    Some((step.variant, walk))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn walk(rule: cq::Query, members: &[usize]) -> Option<Walk> {
        let source: crate::seminaive::source::Program = syn::parse_quote! {
            struct Paths;
            relation Live(k:u32,p:u32,r:u32,s:i32);
            relation Edge(q:u32,label:u32,p:u32);
            relation Stop(s:i32,r:u32,p:u32);
            relation Allow(p:u32,r:u32);
            relation Next(p:u32,q:u32);
            output Live;
            #rule
        };
        shape(&source.rules[0], members, |name| {
            source.declarations.iter().enumerate().find(|(_, decl)| decl.name == *name)
        })
    }

    #[test]
    fn guards_project_the_departing_row_even_when_the_edge_changes() {
        let w = walk(syn::parse_quote! {
            Live(*k,*q,*r,*s) :- Edge(q,_,p), Live(k,p,r,s), !Stop(s,r,p), Allow(p,r);
        }, &[0, 1]).unwrap();
        assert_eq!((w.point, w.edge, w.from, w.to), (1, 1, 2, 0));
        let [stop, allow] = &w.guards[..] else { panic!("missing guards") };
        assert_eq!((stop.relation, stop.positive), (2, false));
        assert_eq!(stop.columns, [3, 2, 1]);
        assert_eq!((allow.relation, allow.positive), (3, true));
        assert_eq!(allow.columns, [1, 2]);
    }

    #[test]
    fn binary_step_needs_no_guard_but_cannot_drop_conditions() {
        let w = walk(syn::parse_quote! {
            Live(k,q,r,s) :- Live(k,p,r,s), Next(p,q);
        }, &[0]).unwrap();
        assert_eq!((w.point, w.edge, w.from, w.to), (1, 4, 0, 1));
        assert!(w.guards.is_empty());
        for rule in [
            syn::parse_quote!(Live(k,q,r,s) :- Live(k,p,r,s), Next(p,q), !Stop(s,r,q);),
            syn::parse_quote!(Live(k,q,r,s) :- Live(k,p,r,s), Next(p,q), Allow(p,r);),
            syn::parse_quote!(Live(k,q,r,s) :- Live(k,p,r,s), Edge(q,k,p);),
            syn::parse_quote!(Live(k,q,r,s) :- Live(k,p,r,s), Edge(q,p,p);),
            syn::parse_quote!(Live(k,q,r,s) :- Live(k,p,r,s), Next(p,q), where p != q;),
            syn::parse_quote!(Live(k,*q + 1,r,s) :- Live(k,p,r,s), Next(p,q);),
            syn::parse_quote!(Live(k,q,k,s) :- Live(k,p,k,s), Next(p,q);),
        ] {
            assert!(walk(rule, &[0, 3]).is_none());
        }
    }
}
