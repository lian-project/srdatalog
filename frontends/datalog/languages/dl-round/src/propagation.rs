//! A logical property of a checked Round stratum, independent of its layout,
//! join order and execution strategy. All column numbers are declaration positions.
use super::{BodyItem, Program, rust, symbol_name};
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
    let find = |name: &syn::Ident| {
        let name = symbol_name(name);
        context.relations.iter().position(|r| symbol_name(&r.declaration.name) == name)
    };
    if rule.group.is_some() || find(&rule.head.relation)? != relation { return None; }
    let head = variables(&rule.head, true)?;
    let mut recursive = None;
    let mut others = Vec::new();
    for item in &rule.body {
        let (atom, positive) = match item {
            BodyItem::Positive { atom } => (atom, true),
            BodyItem::Negation(n) => (&n.atom, false),
            _ => return None,
        };
        let target = find(&atom.relation)?;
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
