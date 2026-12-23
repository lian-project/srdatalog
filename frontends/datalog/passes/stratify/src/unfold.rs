//! Replace positive calls to one equation by all of its definitions. The final
//! sets do not depend on which calls are replaced (`Unrolling.unfold_anywhere`),
//! so the dependency graph picks the useful ones, see `Calls`.
//! The definition stays only while an output or another rule can observe it.
use crate::projection;
use crate::source::{self, BodyItem, Graph, Program, Query, views};
use cq_datalog_support::{Fresh, collect_names, ensure};
use cq_syntax::{Atom, Equality, EqualityValue, Let, constraint::Term, rust, symbol_name};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, Ident, Pat};

/// Which calls to replace. Every choice keeps the final sets, none the rounds.
#[derive(Clone, Copy)]
enum Calls {
    /// Recursive only through other relations: every call in the component.
    /// The equation leaves the recursion (`Elimination.elimination_iff`).
    Component,
    /// Directly self-dependent: the calls in its own rules, once. This is loop
    /// unrolling: `x = s + x e` becomes `x = s + s e + x e e`. A round then
    /// takes two steps, and four if the equation is named again.
    Own,
    /// Not recursive: every call in the program. This is inlining.
    Program,
}

impl Calls {
    fn select(graph: &Graph, relation: &Ident) -> syn::Result<Self> {
        let y = graph.index(relation)?;
        Ok(if graph.edges.iter().any(|&(h, b, _)| h == y && b == y) {
            Self::Own
        } else if graph.reach[y][y] {
            Self::Component
        } else {
            Self::Program
        })
    }

    fn include(self, graph: &Graph, y: usize, head: usize) -> bool {
        match self {
            Self::Component => graph.reach[y][head],
            Self::Own => head == y,
            Self::Program => true,
        }
    }

    /// Own calls return with the substituted definitions. No other call may.
    fn replaced(self, graph: &Graph, relation: &Ident) -> syn::Result<()> {
        let y = graph.index(relation)?;
        ensure(
            match self {
                Self::Component => !graph.reach[y][y],
                Self::Own => true,
                Self::Program => !graph.edges.iter().any(|&(_, b, strict)| b == y && !strict),
            },
            relation,
            "a call to the unfolded equation remains",
        )
    }
}

fn call<'a>(item: &'a BodyItem, name: &str) -> Option<&'a Atom> {
    match item {
        BodyItem::Positive { atom } if symbol_name(&atom.relation) == name => Some(atom),
        _ => None,
    }
}

// Substitution is for conjunctions of row predicates, not grouped answers.
// A macro in the continuation can hide a use of a name we are introducing
// or removing. Token-level freshening cannot establish its free variables.
fn relational(rule: &Query) -> syn::Result<()> {
    ensure(
        rule.group.is_none() && rule.captures.items.is_empty(),
        rule,
        "unfolding requires ungrouped relational clauses without captures",
    )?;
    for arg in &rule.head.args {
        ensure(
            source::group::aggregate(arg)?.is_none() && !rust::free_variables(arg).opaque,
            arg,
            "unfolding requires nonaggregate heads with visible free variables",
        )?;
    }
    let visible = |atom: &Atom| {
        atom.args
            .iter()
            .all(|arg| !rust::free_variables(arg).opaque)
    };
    for item in &rule.body {
        let transparent = match item {
            BodyItem::Positive { atom } => visible(atom),
            BodyItem::Negation(n) => visible(&n.atom),
            BodyItem::Constraint(predicate) => predicate
                .parameters()
                .all(|arg| !rust::free_variables(arg).opaque),
            BodyItem::Equality(_) => true,
            BodyItem::Let(binding) => computed(binding),
            _ => false,
        };
        ensure(
            transparent,
            item,
            "unfolding requires transparent relational clauses",
        )?;
    }
    Ok(())
}

// `let y = e` can move into another rule if y is a plain variable and e
// introduces no names of its own: every plain path in e is then a free use.
fn computed(binding: &Let) -> bool {
    struct Binders(bool);
    impl<'a> Visit<'a> for Binders {
        fn visit_pat(&mut self, _: &'a Pat) {
            self.0 = true;
        }
    }
    let mut binders = Binders(false);
    binders.visit_expr(&binding.expression);
    !binders.0
        && !rust::free_variables(&binding.expression).opaque
        && binding.capture.is_none()
        && matches!(&binding.pattern, Pat::Ident(id)
            if id.attrs.is_empty() && id.by_ref.is_none() && id.mutability.is_none() && id.subpat.is_none())
}

// A closed output such as k.t can be forwarded to a projection, but is not a
// binder. Substituting it for a join key would silently drop an equality test.
fn forward(
    head: &mut Atom,
    rule: &Query,
    position: usize,
    actual: &Ident,
    value: &Expr,
) -> syn::Result<()> {
    let mut used = BTreeSet::new();
    for (i, item) in rule.body.iter().enumerate() {
        if i != position {
            collect_names(item.to_token_stream(), &mut used);
        }
    }
    let name = symbol_name(actual);
    ensure(
        !used.contains(&name),
        actual,
        "closed output is used by another clause",
    )?;
    for arg in &mut head.args {
        if projection(arg).is_some_and(|id| symbol_name(id) == name) {
            *arg = value.clone();
        } else {
            let free = rust::free_variables(arg);
            ensure(
                !free.opaque && !free.names.contains(&name),
                &*arg,
                "closed output requires a direct projection",
            )?;
        }
    }
    Ok(())
}

/// A scope moved into another rule: what its variables are called there, and
/// the variables of that rule, which none of its host names may meet.
#[derive(Clone, Copy)]
struct Renaming<'a> {
    names: &'a BTreeMap<String, Ident>,
    taken: &'a BTreeSet<String>,
}

impl Renaming<'_> {
    fn read(&self, id: &mut Ident) {
        if let Some(name) = self.names.get(&symbol_name(id)) {
            *id = name.clone();
        }
    }

    // Atom and predicate operands other than variables keep their text.
    fn closed(&self, arg: &Expr) -> bool {
        let free = rust::free_variables(arg);
        let known = |name| self.names.contains_key(name) || self.taken.contains(name);
        !free.opaque && !free.names.iter().any(known)
    }

    fn clause(&self, item: &BodyItem) -> syn::Result<BodyItem> {
        let mut renamed = item.clone();
        let atom = match &mut renamed {
            BodyItem::Positive { atom } => atom,
            BodyItem::Negation(n) => &mut n.atom,
            BodyItem::Equality(eq) => {
                self.read(&mut eq.left);
                if let EqualityValue::Variable(right) = &mut eq.right {
                    self.read(right);
                }
                return Ok(renamed);
            }
            BodyItem::Constraint(predicate) => {
                ensure(
                    predicate.parameters().all(|arg| self.closed(arg)),
                    item,
                    "unfolding would capture a predicate parameter",
                )?;
                predicate.map_terms(&mut |term| {
                    if let Term::Variable(id) = term {
                        self.read(id);
                    }
                });
                return Ok(renamed);
            }
            // `computed` holds. Rust clauses see every variable, computed or
            // not, as a reference, so renaming leaves `*x` well typed.
            BodyItem::Let(binding) => {
                let free = rust::free_variables(&binding.expression).names;
                let captured = |name| !self.names.contains_key(name) && self.taken.contains(name);
                ensure(
                    !free.iter().any(captured),
                    item,
                    "unfolding would capture a name in a computed value",
                )?;
                if let Pat::Ident(variable) = &mut binding.pattern {
                    self.read(&mut variable.ident);
                }
                let mut scope = *self;
                scope.visit_expr_mut(&mut binding.expression);
                return Ok(renamed);
            }
            _ => {
                return Err(syn::Error::new_spanned(
                    item,
                    "unfolding requires relational clauses",
                ));
            }
        };
        for arg in &mut atom.args {
            if let Expr::Path(path) = arg {
                if path.qself.is_none() && path.path.get_ident().is_some() {
                    self.read(&mut path.path.segments[0].ident);
                    continue;
                }
            }
            ensure(
                self.closed(arg),
                &*arg,
                "unfolding would capture an atom parameter",
            )?;
        }
        Ok(renamed)
    }
}

impl VisitMut for Renaming<'_> {
    fn visit_expr_path_mut(&mut self, path: &mut syn::ExprPath) {
        if path.qself.is_none() && path.path.get_ident().is_some() {
            self.read(&mut path.path.segments[0].ident);
        }
        visit_mut::visit_expr_path_mut(self, path);
    }

    // `S { x }` abbreviates `S { x: x }`: the field keeps its name.
    fn visit_field_value_mut(&mut self, field: &mut syn::FieldValue) {
        field.colon_token.get_or_insert_with(Default::default);
        visit_mut::visit_field_value_mut(self, field);
    }
}

fn binders(item: &BodyItem) -> Vec<Ident> {
    match item {
        BodyItem::Positive { atom } => atom.variables().cloned().collect(),
        BodyItem::Let(binding) => rust::bindings(&binding.pattern),
        _ => Vec::new(),
    }
}

struct Definition {
    rule: Query,
    locals: BTreeSet<String>,
}

// Substitution.unfold_occurrence: one fresh existential per producer-local
// variable per occurrence. Keep repeated arguments correlated,
// including those appearing in lower-stratum negation and comparisons.
// Return the new rule and the position after the substituted body.
fn instantiate(
    rule: &Query,
    position: usize,
    atom: &Atom,
    definition: &Definition,
    caller: &BTreeSet<String>,
    fresh: &mut Fresh,
) -> syn::Result<(Query, usize)> {
    let locals = &definition.locals;
    let definition = &definition.rule;
    let mut head = rule.head.clone();
    let mut names = BTreeMap::new();
    let mut actuals = BTreeSet::new();
    let mut equal = BTreeMap::new();
    for (term, arg) in definition.head.args.iter().zip(&atom.args) {
        let actual = rust::variable(arg);
        ensure(
            match actual {
                Some(id) => actuals.insert(symbol_name(id)),
                None => matches!(rust::unparen(arg), Expr::Infer(_)),
            },
            arg,
            "unfolding requires distinct variables or wildcards at the call",
        )?;
        if let Some(id) = projection(term).filter(|id| locals.contains(&symbol_name(id))) {
            // Substitution.repeated_output: A(x,x) equates two arguments of
            // A(u,v). The caller reads v as u in all its other clauses.
            if let Some(actual) = actual {
                if let Some(first) = names.get(&symbol_name(id)) {
                    equal.insert(symbol_name(actual), Ident::clone(first));
                } else {
                    names.insert(symbol_name(id), actual.clone());
                }
            }
        } else {
            ensure(
                views::closed(term, locals) && views::closed(term, caller),
                term,
                "unfolded head requires projections or capture-free constants",
            )?;
            if let Some(actual) = actual {
                forward(&mut head, rule, position, actual, term)?;
            }
        }
    }
    for name in locals {
        names
            .entry(name.clone())
            .or_insert_with(|| fresh.id("unfold"));
    }
    // Substitution.apart_output: a `let` cannot define a variable that the
    // caller has bound before the call. Compute a fresh one and compare.
    let bound: BTreeSet<_> = (rule.body.iter().take(position).flat_map(binders))
        .map(|id| symbol_name(equal.get(&symbol_name(&id)).unwrap_or(&id)))
        .collect();
    let mut compared = Vec::new();
    for item in &definition.body {
        let BodyItem::Let(binding) = item else {
            continue;
        };
        for id in rust::bindings(&binding.pattern) {
            let name = names.get_mut(&symbol_name(&id)).expect("a local");
            if bound.contains(&symbol_name(name)) {
                let left = fresh.id("unfold");
                compared.push(BodyItem::Equality(Equality {
                    left: left.clone(),
                    eq_token: Default::default(),
                    right: EqualityValue::Variable(std::mem::replace(name, left)),
                }));
            }
        }
    }
    // All prior existential names are globally fresh, so no producer
    // parameter can mention them. Check the two original scopes only.
    let producer = Renaming {
        names: &names,
        taken: caller,
    };
    let consumer = Renaming {
        names: &equal,
        taken: &BTreeSet::new(),
    };
    for arg in &mut head.args {
        if let Some(first) = projection(arg).and_then(|id| equal.get(&symbol_name(id))) {
            *arg = syn::parse_quote!(#first);
        } else {
            ensure(
                consumer.closed(arg),
                &*arg,
                "equated output requires a direct projection",
            )?;
        }
    }
    let mut body = Vec::with_capacity(rule.body.len() + definition.body.len());
    let mut next = 0;
    for (i, item) in rule.body.iter().enumerate() {
        if i == position {
            for item in &definition.body {
                body.push(producer.clause(item)?);
            }
            body.append(&mut compared);
            next = body.len();
        } else {
            let item = consumer.clause(item)?;
            if equal.is_empty() || !views::reflexive(&item) {
                body.push(item);
            }
        }
    }
    let rule = Query {
        head,
        body: body.into_iter().collect(),
        group: None,
        captures: rule.captures.clone(),
        colon_token: rule.colon_token,
        minus_token: rule.minus_token,
        semi_token: rule.semi_token,
    };
    Ok((rule, next))
}

/// Standalone entry: unlike a stage runner, the caller owes no checks.
pub fn compile(source: &Program, relation: &Ident) -> syn::Result<Program> {
    let graph = source::contract::check(source)?.graph;
    let calls = Calls::select(&graph, relation)?;
    let target = expand(source.clone(), &graph, relation, calls, None)?;
    calls.replaced(&source::contract::check(&target)?.graph, relation)?;
    Ok(target)
}

/// Stage callback. Both runners check the input and final output. Between
/// them the schema, models, evidence and outputs are invariant. Only new
/// rules need scope/type checking; a labelled rule can never split. Each new
/// dependency shortcuts an old path, so no frozen IDB can become recursive.
/// Rebuild the signed graph after every step, including the last.
pub fn rewrite(source: &Program, arguments: proc_macro2::TokenStream) -> syn::Result<Program> {
    use syn::{Token, parse::Parser, punctuated::Punctuated};
    let equations = Punctuated::<Ident, Token![,]>::parse_separated_nonempty.parse2(arguments)?;
    let mut checker =
        (equations.len() > 1).then(|| source::QueryChecker::new(source, &source.declarations));
    let mut graph = Graph::new(source)?;
    let mut target = source.clone();
    let mut steps = equations.iter().peekable();
    while let Some(relation) = steps.next() {
        let intermediate = if steps.peek().is_some() {
            checker.as_mut()
        } else {
            None
        };
        let calls = Calls::select(&graph, relation)?;
        target = expand(target, &graph, relation, calls, intermediate)?;
        graph = Graph::new(&target)?;
        calls.replaced(&graph, relation)?;
    }
    Ok(target)
}

/// Formal rule DL-Unfold: replace the selected calls by all definitions.
fn expand(
    source: Program,
    graph: &Graph,
    relation: &Ident,
    calls: Calls,
    mut intermediate: Option<&mut source::QueryChecker<'_>>,
) -> syn::Result<Program> {
    ensure(
        source.observer.is_none(),
        relation,
        "unfolding changes observed rounds",
    )?;
    ensure(
        !source.specialized() && source.invariants.is_empty(),
        relation,
        "unfold before specialization and invariant selection",
    )?;
    let y = graph.index(relation)?;
    ensure(
        source.declarations[y].value.is_none(),
        relation,
        "unfolding requires a derived relation",
    )?;
    ensure(
        graph.edges.iter().any(|&(_, b, strict)| b == y && !strict),
        relation,
        "no rule calls the unfolded relation",
    )?;
    let name = &graph.names[y];
    let definitions: Vec<_> = source
        .rules
        .iter()
        .filter(|q| symbol_name(&q.head.relation) == *name)
        .map(|q| {
            relational(q)?;
            Ok(Definition {
                rule: q.clone(),
                locals: views::rule_variables(q),
            })
        })
        .collect::<syn::Result<_>>()?;
    // Keep only the definitions available for substitution. Move all
    // unaffected rules, declarations and evidence through the whole list.
    let mut fresh = Fresh::new(&source);
    let mut target = source;
    let mut rules = Vec::with_capacity(target.rules.len());
    let mut labels = Vec::with_capacity(target.labels.len());
    std::mem::swap(&mut rules, &mut target.rules);
    std::mem::swap(&mut labels, &mut target.labels);
    for (rule, label) in rules.into_iter().zip(labels) {
        if !rule.body.iter().any(|i| call(i, name).is_some())
            || !calls.include(graph, y, graph.index(&rule.head.relation)?)
        {
            target.rules.push(rule);
            target.labels.push(label);
            continue;
        }
        ensure(
            label.is_none() || definitions.len() == 1,
            &rule,
            "unfolding would split a labelled rule",
        )?;
        relational(&rule)?;
        let caller = views::rule_variables(&rule);
        // Unfolding.product: independent disjunction per occurrence, never
        // zip alternatives or remove repeated conjunctions. The scan resumes
        // after each substituted body, so its own calls are not replaced.
        let mut pending = vec![(rule, 0)];
        while let Some((q, start)) = pending.pop() {
            let Some((i, atom)) = q
                .body
                .iter()
                .enumerate()
                .skip(start)
                .find_map(|(i, item)| call(item, name).map(|a| (i, a)))
            else {
                if let Some(checker) = intermediate.as_deref_mut() {
                    checker.check(&q)?;
                }
                target.rules.push(q);
                target.labels.push(label.clone());
                continue;
            };
            for definition in definitions.iter().rev() {
                pending.push(instantiate(&q, i, atom, definition, &caller, &mut fresh)?);
            }
        }
    }
    // Unrolling.unread_definition: nothing can observe the facts of a relation
    // that is neither an output nor read any more. Do not compute them.
    let observed = |id: &Ident| symbol_name(id) == *name;
    if !target.outputs.iter().any(observed)
        && !target.rules.iter().any(|q| {
            q.body.iter().any(|item| match item {
                BodyItem::Positive { atom } => observed(&atom.relation),
                BodyItem::Negation(n) => observed(&n.atom.relation),
                _ => false,
            })
        })
    {
        (target.rules, target.labels) = std::mem::take(&mut target.rules)
            .into_iter()
            .zip(std::mem::take(&mut target.labels))
            .filter(|(q, _)| !observed(&q.head.relation))
            .unzip();
    }
    Ok(target)
}
