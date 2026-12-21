//! DL-DiagonalClosure: a checked alternative to a private positive closure.
//! The certificate identifies two components, not names or estimated costs.
//! Erasure borrows the unchanged Round, including every original CQ and view.
use super::{BodyItem, Program, propagation::{TransitiveClosure, direct, single, transitive_closure}, rust, symbol_name};
use syn::Type;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Certificate {
    pub producer: usize,
    pub consumer: usize,
}

/// The only rows of `closure` observable outside its component are (v,v).
/// A realization may publish just these pairs and use the normal view and
/// consumer, or publish the corresponding unary result at the consumer.
#[derive(Debug)]
pub struct CycleMembers<'a> {
    original: &'a Program,
    pub paths: TransitiveClosure<'a>,
    pub result: usize,
    pub consumer: usize,
}

impl<'a> CycleMembers<'a> {
    pub fn erase(&self) -> &'a Program {
        self.original
    }
}

fn u32_columns(p: &Program, relation: usize, arity: usize) -> bool {
    let decl = &p.context.relations[relation].declaration;
    decl.arity() == arity
        && decl
            .columns
            .iter()
            .all(|c| matches!(&c.ty, Type::Path(t) if t.qself.is_none() && t.path.is_ident("u32")))
}

impl Certificate {
    /// Check against a well-formed Round. Reconstruct the writers from its
    /// complete seed/step cover and check *all* source reads, including negative
    /// uses and specialized views. No uniqueness or degree evidence is trusted.
    pub fn check(self, p: &Program) -> Option<CycleMembers<'_>> {
        let ctx = &p.context;
        if ctx.observer.is_some() || self.consumer <= self.producer {
            return None;
        }
        let consumer = ctx.strata.get(self.consumer)?;
        let ([observe], [result], []) = (
            consumer.seeds.as_slice(),
            consumer.members.as_slice(),
            consumer.steps.as_slice(),
        ) else {
            return None;
        };
        let paths = transitive_closure(p, self.producer)?;
        let closure = paths.step.head;
        if !u32_columns(p, closure, 2)
            || !u32_columns(p, paths.edge, 2)
            || !u32_columns(p, *result, 1)
            || ctx
                .outputs
                .iter()
                .any(|out| ctx.owner(out.relation) == closure)
        {
            return None;
        }
        let inc = &p.storage.seminaive;
        let source = &inc.strata.source;
        let use_rule = inc.variants[observe.variant].rule;
        let diagonal = &source.rules[use_rule];
        let read = single(diagonal)?;
        let base = ctx.position(&read.relation)?;
        let v = direct(&diagonal.head.args[0])?;
        if rust::variable(read.args.first()?)? != v {
            return None;
        }
        if base == closure {
            if rust::variable(&read.args[1])? != v {
                return None;
            }
        } else {
            // DL-Specialize can turn P(x,x) into a unary view V(x).
            let (view, owner) = ctx.view(base)?;
            if owner != closure || !view.predicates.is_empty() || view.repeats() != [(1, 0)] {
                return None;
            }
        }
        let name = symbol_name(&ctx.relations[closure].declaration.name);
        let observed = symbol_name(&read.relation);
        if ctx
            .views
            .iter()
            .any(|view| symbol_name(&view.base) == name && symbol_name(&view.name) != observed)
        {
            return None;
        }
        let step_rule = inc.variants[paths.step.variant].rule;
        for (i, rule) in source.rules.iter().enumerate() {
            if i == use_rule || i == step_rule {
                continue;
            }
            for item in &rule.body {
                let atom = match item {
                    BodyItem::Positive { atom } => atom,
                    BodyItem::Negation(n) => &n.atom,
                    _ => continue,
                };
                let relation = symbol_name(&atom.relation);
                if relation == name || relation == observed {
                    return None;
                }
            }
        }
        Some(CycleMembers {
            original: p,
            paths,
            result: *result,
            consumer: self.consumer,
        })
    }
}

/// Propose by use, independently of the checker's proof of the recurrence.
/// The common case (no singleton binary recursion) never scans consumers.
pub fn recognize(p: &Program, index: usize) -> Option<CycleMembers<'_>> {
    let ctx = &p.context;
    let s = ctx.strata.get(index)?;
    let ([closure], [_], [_]) = (s.members.as_slice(), s.seeds.as_slice(), s.steps.as_slice())
    else {
        return None;
    };
    if !u32_columns(p, *closure, 2) || ctx.observer.is_some() {
        return None;
    }
    let inc = &p.storage.seminaive;
    let name = symbol_name(&ctx.relations[*closure].declaration.name);
    let consumer = ctx
        .strata
        .iter()
        .enumerate()
        .skip(index + 1)
        .find_map(|(i, s)| {
            let [seed] = s.seeds.as_slice() else {
                return None;
            };
            let rule = &inc.strata.source.rules[inc.variants[seed.variant].rule];
            if rule.head.args.len() != 1 {
                return None;
            }
            let read = single(rule)?;
            (symbol_name(&read.relation) == name
                || ctx
                    .views
                    .iter()
                    .any(|view| view.name == read.relation && symbol_name(&view.base) == name))
            .then_some(i)
        })?;
    Certificate {
        producer: index,
        consumer,
    }
    .check(p)
}
