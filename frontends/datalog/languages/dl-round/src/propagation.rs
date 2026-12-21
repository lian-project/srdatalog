//! A logical property of a checked Round stratum, independent of its layout,
//! join order and execution strategy. All column numbers are declaration positions.
use super::{BodyItem, Program, RuleHole, rust, symbol_name};
use cq_syntax::Atom;

pub struct Guard {
    pub relation: usize,
    /// For each head column, the guard column with the same variable.
    pub columns: Vec<usize>,
    pub positive: bool,
}

pub struct Propagation {
    pub variant: usize,
    pub relation: usize,
    pub point: usize,
    pub edge: usize,
    pub from: usize,
    pub to: usize,
    pub guards: Vec<Guard>,
}

fn variables(atom: &Atom, head: bool) -> Option<Vec<String>> {
    let mut names = Vec::with_capacity(atom.args.len());
    for arg in &atom.args {
        // Only direct scalar copies, never a computed head or body term.
        let term = match arg {
            syn::Expr::Unary(u) if head && matches!(u.op, syn::UnOp::Deref(_)) => &*u.expr,
            _ => arg,
        };
        let name = symbol_name(rust::variable(term)?);
        if names.contains(&name) { return None; }
        names.push(name);
    }
    Some(names)
}

/// Recognize R(k,x) :- R(k,y), E(y,x), G(k,x)..., !N(k,x)... with
/// arbitrary column permutations on nonrecursive atoms. No other writer or
/// residual predicate may affect the recursive step.
pub fn recognize(program: &Program, index: usize) -> Option<Propagation> {
    let context = &program.context;
    let stratum = context.strata.get(index)?;
    let ([relation], [step]) = (&stratum.members[..], &stratum.steps[..]) else { return None };
    let relation = *relation;
    if step.head != relation || context.view(relation).is_some() || !step.guards.is_empty() {
        return None;
    }
    let inc = &program.storage.seminaive;
    let rule = &inc.strata.source.rules[inc.variants[step.variant].rule];
    if rule.group.is_some() || context.position(&rule.head.relation)? != relation { return None; }
    let head = variables(&rule.head, true)?;
    let mut recursive = None;
    let mut others = Vec::new();
    for item in &rule.body {
        let (atom, positive) = match item {
            BodyItem::Positive { atom } => (atom, true),
            BodyItem::Negation(n) => (&n.atom, false),
            _ => return None,
        };
        let target = context.position(&atom.relation)?;
        if context.view(target).is_some() { return None; }
        let names = variables(atom, false)?;
        if target == relation {
            if !positive || recursive.replace(names).is_some() { return None; }
        } else {
            others.push((target, names, positive));
        }
    }
    let body = recursive?;
    if head.len() != body.len() { return None; }
    let mut changed = (0..head.len()).filter(|&i| head[i] != body[i]);
    let point = changed.next()?;
    let (x, y) = (&head[point], &body[point]);
    if changed.next().is_some() || head.contains(y) || body.contains(x) { return None; }
    let mut edge = None;
    let mut guards = Vec::new();
    for (target, names, positive) in others {
        let position = |name: &String| names.iter().position(|n| n == name);
        if let Some(from) = position(y) {
            if !positive || edge.is_some() || names.len() != 2 { return None; }
            edge = Some((target, from, position(x)?));
        } else {
            if names.len() != head.len() { return None; }
            let columns = head.iter().map(position).collect::<Option<Vec<_>>>()?;
            guards.push(Guard { relation: target, columns, positive });
        }
    }
    let (edge, from, to) = edge?;
    Some(Propagation { variant: step.variant, relation, point, edge, from, to, guards })
}

impl Propagation {
    /// Source evidence records the edge's `from` column as a key, so a point
    /// has at most one successor and an unguarded step is a filter read
    /// (DL-Fanout) whatever its join order. Evidence has no denotation: a
    /// realization that relies on it checks the edges it reads.
    pub fn functional(&self, program: &Program) -> bool {
        let source = &program.storage.seminaive.strata.source;
        self.guards.is_empty()
            && source
                .keys(&program.context.relations[self.edge].declaration.name)
                .iter()
                .any(|key| key[..] == [self.from])
    }

    /// Outside its own step the closed relation is read by no rule or view:
    /// its rows are observable only where the program returns them.
    pub fn unread(&self, program: &Program) -> bool {
        let context = &program.context;
        let seminaive = &program.storage.seminaive;
        let source = &seminaive.strata.source;
        let name = symbol_name(&context.relations[self.relation].declaration.name);
        let step = seminaive.variants[self.variant].rule;
        context.observer.is_none()
            && !context.views.iter().any(|view| symbol_name(&view.base) == name)
            && source.rules.iter().enumerate().all(|(index, rule)| {
                index == step
                    || rule.body.iter().all(|item| match item {
                        BodyItem::Positive { atom } => symbol_name(&atom.relation) != name,
                        BodyItem::Negation(negation) => symbol_name(&negation.atom.relation) != name,
                        _ => true,
                    })
            })
    }

    pub fn guarded_input(&self, program: &Program) -> bool {
        program.context.relations[self.edge].declaration.value.is_some()
            && self.guards.first().is_some_and(|g| g.columns.len() > 1)
    }
}

pub(super) fn direct(term: &syn::Expr) -> Option<&syn::Ident> {
    match rust::unparen(term) {
        syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => rust::variable(&u.expr),
        term => rust::variable(term),
    }
}

pub(super) fn single(rule: &super::cq::Query) -> Option<&Atom> {
    let mut items = rule.body.iter();
    match (items.next(), items.next(), &rule.group) {
        (Some(BodyItem::Positive { atom }), None, None) => Some(atom),
        _ => None,
    }
}

/// Both writers of E⁺. No claim about which rows are observable or how
/// vertices are represented. `step.head` is the computed relation.
#[derive(Debug)]
pub struct TransitiveClosure<'a> {
    pub edge: usize,
    pub seed: &'a RuleHole,
    pub step: &'a RuleHole,
}

impl<'a> TransitiveClosure<'a> {
    pub fn writers(&self) -> [&'a RuleHole; 2] {
        [self.seed, self.step]
    }
}

/// Propagation.v: positive_paths. Seed with the edge itself, not its
/// transpose. Changing endpoint 1 extends right; changing 0 extends left
/// along the reversed edge. The destination must be the changed column.
pub fn transitive_closure(p: &Program, index: usize) -> Option<TransitiveClosure<'_>> {
    let ctx = &p.context;
    let stratum = ctx.strata.get(index)?;
    let ([seed], [step]) = (&stratum.seeds[..], &stratum.steps[..]) else { return None };
    if ctx.relations[step.head].declaration.arity() != 2 { return None; }
    let shape = recognize(p, index)?;
    if !shape.guards.is_empty() || shape.point != shape.to { return None; }

    let inc = &p.storage.seminaive;
    let init = &inc.strata.source.rules[inc.variants[seed.variant].rule];
    let input = single(init)?;
    if ctx.position(&input.relation)? != shape.edge { return None; }
    let x = rust::variable(&input.args[0])?;
    let y = rust::variable(&input.args[1])?;
    if symbol_name(x) == symbol_name(y)
        || direct(&init.head.args[0])? != x
        || direct(&init.head.args[1])? != y
    {
        return None;
    }
    Some(TransitiveClosure { edge: shape.edge, seed, step })
}
