//! Formal rule DL-Specialize: explicit filter views
//! `view R_P = R(a₁…aₙ) where p₁, where p₂;`.
//!
//! A view names a derived relation `R_P = { proj(t) | t ∈ R, t matches P }`.
//! Its pattern P classifies each argument: a constant (neither a variable nor
//! `_`), a repeat (a later occurrence of a variable within the arguments,
//! equal to its first occurrence), or a column (a first occurrence or `_`),
//! and adds its predicates: relational `where` predicates over the view's
//! argument variables and closed parameters only (hoisted H-Local predicates).
//! `R_P` keeps exactly R's column declarations at the column positions, in R's
//! order, so the projection is injective on the matching rows. A view is an
//! invariant, not a rule: `R_P` heads no rule and is read only positively.
//!
//! A specialized rule changed beyond its view reads (DL-Reflexive drops,
//! hoisted predicates) records its unspecialized rule as a
//! [`Specialization`]. Erasure replaces such a rule by its source, substitutes
//! every other `R_P(b̄)` back to `R(a₁…aₙ)`, and removes the views.
use super::*;
use cq_syntax::constraint::{Comparison, Term};
use cq_syntax::{CommaList, Constraint, EqualityValue};

/// `view NAME = BASE(args) where p, …;`: `NAME` is the declared view relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    pub name: Ident,
    pub base: Ident,
    pub args: CommaList<Expr>,
    /// Hoisted local predicates, in their rule's body order, over the view's
    /// argument variables and closed parameters.
    pub predicates: Vec<Constraint>,
}

/// DL-Specialize: rule `rule` changed beyond its view reads; `source` is the
/// rule before specialization, restored by erasure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Specialization {
    pub rule: usize,
    pub source: Query,
}

/// One argument position of a view pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    /// A column of the view: a first variable occurrence or `_`.
    Column,
    /// A fixed value, compared as its expression tokens.
    Constant(Expr),
    /// Equal to the column at the given earlier position (the variable's first occurrence).
    Repeat(usize),
}

impl Parse for View {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        input.parse::<kw::view>()?;
        let name = input.parse()?;
        input.parse::<Token![=]>()?;
        let base = input.parse()?;
        let args;
        syn::parenthesized!(args in input);
        let args = args.parse_terminated(Expr::parse, Token![,])?;
        let mut predicates = Vec::new();
        while input.peek(Token![where]) {
            input.parse::<Token![where]>()?;
            predicates.push(cq_syntax::constraint::parse_where(input)?);
            if !input.peek(Token![,]) {
                break;
            }
            input.parse::<Token![,]>()?;
        }
        input.parse::<Token![;]>()?;
        let mut view = Self {
            name,
            base,
            args,
            predicates,
        };
        // Resolve operands exactly as a rule body does: a name other than a
        // view argument variable is a closed parameter.
        let variables = view.variables();
        for predicate in &mut view.predicates {
            predicate.resolve(&variables);
        }
        Ok(view)
    }
}

impl ToTokens for View {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let Self {
            name,
            base,
            args,
            predicates,
        } = self;
        let predicates = predicates.iter().map(Constraint::cq_tokens);
        tokens.extend(quote!(view #name = #base(#args) #(where #predicates),*;));
    }
}

impl ToTokens for Specialization {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let rule = syn::Index::from(self.rule);
        let source = &self.source;
        tokens.extend(quote!(rule #rule { #source }));
    }
}

fn wildcard(argument: &Expr) -> bool {
    matches!(rust::unparen(argument), Expr::Infer(_))
}

impl View {
    /// The view's own pattern: every non-variable, non-`_` argument is a constant.
    pub fn slots(&self) -> Vec<Slot> {
        classify(&self.args, |_| true)
    }
    /// Whether the view filters its base: a constant, a repeat or a predicate.
    pub fn filters(&self) -> bool {
        filters(&self.slots()) || !self.predicates.is_empty()
    }
    /// The view's argument variables (its named columns).
    pub fn variables(&self) -> BTreeSet<String> {
        self.args
            .iter()
            .filter_map(rust::variable)
            .map(symbol_name)
            .collect()
    }
    /// Base positions that are columns of the view, in base order.
    pub fn columns(&self) -> Vec<usize> {
        columns(&self.slots())
    }
    /// Constant positions with their expressions, in base order.
    pub fn constants(&self) -> Vec<(usize, &Expr)> {
        self.slots()
            .iter()
            .enumerate()
            .filter_map(|(position, slot)| {
                matches!(slot, Slot::Constant(_)).then(|| (position, &self.args[position]))
            })
            .collect()
    }
    /// Repeat positions `(second, first)`, in base order of the second occurrence.
    pub fn repeats(&self) -> Vec<(usize, usize)> {
        self.slots()
            .iter()
            .enumerate()
            .filter_map(|(position, slot)| match slot {
                Slot::Repeat(first) => Some((position, *first)),
                _ => None,
            })
            .collect()
    }
    /// The fixed base positions in pattern order: constants, then repeat seconds.
    pub fn fixed(&self) -> Vec<usize> {
        let mut fixed: Vec<_> = self.constants().iter().map(|(position, _)| *position).collect();
        fixed.extend(self.repeats().iter().map(|(second, _)| *second));
        fixed
    }
    /// The base position naming each argument variable (its first occurrence).
    pub fn positions(&self) -> BTreeMap<String, usize> {
        let mut positions = BTreeMap::new();
        for (position, argument) in self.args.iter().enumerate() {
            if let Some(variable) = rust::variable(argument) {
                positions.entry(symbol_name(variable)).or_insert(position);
            }
        }
        positions
    }
    /// Rebuild the base atom's arguments from a view read's arguments.
    pub fn restore(&self, read: &CommaList<Expr>) -> syn::Result<CommaList<Expr>> {
        let slots = self.slots();
        ensure(
            read.len() == columns(&slots).len(),
            read,
            "view read arity mismatch",
        )?;
        let mut read = read.iter();
        let mut restored: Vec<Expr> = Vec::with_capacity(slots.len());
        for slot in &slots {
            let argument = match slot {
                Slot::Column => read.next().expect("checked view read arity").clone(),
                Slot::Constant(constant) => constant.clone(),
                Slot::Repeat(first) => restored[*first].clone(),
            };
            restored.push(argument);
        }
        Ok(restored.into_iter().collect())
    }
}

/// Classify arguments; `constant` decides whether a non-variable, non-`_`
/// argument is fixed (otherwise it stays a column).
fn classify(args: &CommaList<Expr>, constant: impl Fn(&Expr) -> bool) -> Vec<Slot> {
    let mut first = BTreeMap::new();
    args.iter()
        .enumerate()
        .map(|(position, argument)| {
            if let Some(variable) = rust::variable(argument) {
                match first.get(&symbol_name(variable)) {
                    Some(&earlier) => Slot::Repeat(earlier),
                    None => {
                        first.insert(symbol_name(variable), position);
                        Slot::Column
                    }
                }
            } else if wildcard(argument) || !constant(argument) {
                Slot::Column
            } else {
                Slot::Constant(argument.clone())
            }
        })
        .collect()
}

/// Column positions of a pattern.
pub fn columns(slots: &[Slot]) -> Vec<usize> {
    slots
        .iter()
        .enumerate()
        .filter_map(|(position, slot)| matches!(slot, Slot::Column).then_some(position))
        .collect()
}

/// Whether a slot pattern filters (has a constant or a repeat).
pub fn filters(slots: &[Slot]) -> bool {
    slots.iter().any(|slot| !matches!(slot, Slot::Column))
}

/// The arguments of the view read replacing an atom: those at the column positions.
pub fn project(slots: &[Slot], args: &CommaList<Expr>) -> CommaList<Expr> {
    columns(slots).into_iter().map(|position| args[position].clone()).collect()
}

/// Every name a rule body binds or reads as a variable, in any clause.
pub fn rule_variables(query: &Query) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = cq_lang_cq::blocks::bound(&query.body).into_keys().collect();
    for item in cq_lang_cq::blocks::walk(&query.body) {
        match item {
            BodyItem::Positive { atom } => names.extend(atom.variables().map(symbol_name)),
            BodyItem::Negation(negative) => {
                names.extend(negative.atom.variables().map(symbol_name))
            }
            BodyItem::Let(binding) => {
                names.extend(rust::bindings(&binding.pattern).iter().map(symbol_name))
            }
            BodyItem::For(binding) => {
                names.extend(rust::bindings(&binding.pattern).iter().map(symbol_name))
            }
            _ => {}
        }
    }
    names
}

/// A value the same in every evaluation: transparent Rust naming none of `names`.
pub fn closed(expression: &Expr, names: &BTreeSet<String>) -> bool {
    let free = rust::free_variables(expression);
    !free.opaque && free.names.is_disjoint(names)
}

/// Formal rule DL-Specialize: the pattern of a positive body atom. A constant
/// is a non-variable, non-`_` argument whose value is the same in every
/// evaluation: transparent Rust naming no variable of its rule (`rule`).
/// Any other expression argument stays a column of the view.
pub fn pattern(atom: &cq_syntax::Atom, rule: &BTreeSet<String>) -> Vec<Slot> {
    classify(&atom.args, |argument| closed(argument, rule))
}

/// Formal rule DL-Reflexive: `x <= x`, `x >= x` and `x == x` (one variable on
/// both sides) hold for every value and are dropped. The irreflexive forms
/// `x < x`, `x > x`, `x != x` are no reflexive clause.
pub fn reflexive(item: &BodyItem) -> bool {
    match item {
        BodyItem::Equality(equality) => matches!(&equality.right,
            EqualityValue::Variable(right) if symbol_name(right) == symbol_name(&equality.left)),
        BodyItem::Constraint(Constraint::Compare {
            left: Term::Variable(left),
            comparison: Comparison::Le(_) | Comparison::Ge(_) | Comparison::Eq(_),
            right: Term::Variable(right),
        }) => symbol_name(left) == symbol_name(right),
        _ => false,
    }
}

/// Formal rule DL-Specialize (hoisting): the written H-Local predicates of a
/// top-level body ([`cq_lang_cq::hypergraph::local_predicates`]) with a
/// nonempty target set whose closed parameters are closed in the rule
/// (`rule`, as view constants). Every target is a top-level positive atom.
pub fn hoisted(
    body: &CommaList<BodyItem>,
    rule: &BTreeSet<String>,
) -> Vec<cq_lang_cq::hypergraph::LocalPredicate> {
    cq_lang_cq::hypergraph::local_predicates(body)
        .into_iter()
        .filter(|local| {
            local.written
                && !local.targets.is_empty()
                && local
                    .targets
                    .iter()
                    .all(|&target| matches!(body[target], BodyItem::Positive { .. }))
                && local.predicate.parameters().all(|parameter| closed(parameter, rule))
        })
        .collect()
}

/// Rename a predicate's variables by `names`; `None` if one is unmapped.
pub fn rename(predicate: &Constraint, names: &BTreeMap<String, Ident>) -> Option<Constraint> {
    let mut renamed = predicate.clone();
    let mut complete = true;
    renamed.map_terms(&mut |term| {
        if let Term::Variable(variable) = term {
            match names.get(&symbol_name(variable)) {
                Some(name) => *variable = name.clone(),
                None => complete = false,
            }
        }
    });
    complete.then_some(renamed)
}

/// The target clause of each clause of an unspecialized rule `source`, for its
/// specialized rule `target`: the target body is the source body without its
/// dropped and hoisted `where` clauses, its positive atoms in place (each
/// possibly read through a view). Removed clauses map to `None`.
pub fn clause_map(source: &Query, target: &Query) -> Vec<Option<usize>> {
    let mut next = 0;
    source
        .body
        .iter()
        .map(|item| {
            let kept = target.body.iter().nth(next).is_some_and(|candidate| match item {
                BodyItem::Positive { .. } => matches!(candidate, BodyItem::Positive { .. }),
                _ => candidate == item,
            });
            kept.then(|| {
                next += 1;
                next - 1
            })
        })
        .collect()
}

impl Program {
    /// The view defining a relation, if it is one.
    pub fn view(&self, relation: &Ident) -> Option<&View> {
        let name = symbol_name(relation);
        self.views.iter().find(|view| symbol_name(&view.name) == name)
    }
    /// DL-ViewGuard: whether `relation` is a zero-column view, a
    /// proposition "some base row matches the pattern". Its occurrences never
    /// reach CQ: each becomes a hole guard tested on the host.
    pub fn guard(&self, relation: &Ident) -> bool {
        self.view(relation).is_some_and(|view| view.columns().is_empty())
    }
    /// Whether DL-Specialize has run: the program has views or specialized rules.
    pub fn specialized(&self) -> bool {
        !self.views.is_empty() || !self.specializations.is_empty()
    }
}

fn declaration<'a>(program: &'a Program, relation: &Ident) -> syn::Result<&'a RelationDecl> {
    let name = symbol_name(relation);
    program
        .declarations
        .iter()
        .find(|declaration| symbol_name(&declaration.name) == name)
        .ok_or_else(|| syn::Error::new_spanned(relation, "undeclared relation"))
}

/// Formal rule DL-Specialize (view well-formedness), checked before the graph.
/// A view's predicates name only its argument variables (at least one) and
/// closed parameters, and its definition `R_P(columns) :- R(args), where p…`
/// passes the rule checker. Specializations name distinct rules in ascending
/// order, keep their heads and read no view.
pub fn check(program: &Program) -> syn::Result<()> {
    let mut names = BTreeSet::new();
    let mut queries = None;
    for view in &program.views {
        ensure(
            names.insert(symbol_name(&view.name)),
            &view.name,
            "duplicate view",
        )?;
        let declared = declaration(program, &view.name)?;
        let base = declaration(program, &view.base)?;
        ensure(
            program.view(&view.base).is_none(),
            &view.base,
            "a view's base must be a declared relation, not a view",
        )?;
        ensure(
            view.args.len() == base.arity(),
            &view.base,
            "view arity mismatch",
        )?;
        let slots = view.slots();
        ensure(
            view.filters(),
            &view.name,
            "a view must fix a constant or a repeated variable, or carry a predicate",
        )?;
        let variables = view.variables();
        for (_, constant) in view.constants() {
            ensure(
                closed(constant, &variables),
                constant,
                "view constants must be closed and name no view variable",
            )?;
        }
        ensure(
            declared.value.is_none()
                && declared.hosts.is_empty()
                && declared
                    .columns
                    .iter()
                    .eq(columns(&slots).into_iter().map(|position| &base.columns[position])),
            declared,
            "a view declares exactly its base's column declarations at the non-fixed positions, in base order",
        )?;
        ensure(
            !program.outputs.iter().any(|output| symbol_name(output) == symbol_name(&view.name)),
            &view.name,
            "a view is not an output",
        )?;
        if view.predicates.is_empty() {
            continue;
        }
        let columns = view.columns();
        ensure(
            columns.iter().all(|&position| rust::variable(&view.args[position]).is_some()),
            &view.name,
            "a view with predicates names every column by a variable",
        )?;
        for predicate in &view.predicates {
            predicate.check()?;
            let mut named = predicate.variables().peekable();
            ensure(
                named.peek().is_some(),
                predicate,
                "a view predicate names at least one view column",
            )?;
            for variable in named {
                ensure(
                    variables.contains(&symbol_name(variable)),
                    variable,
                    "a view predicate names only view argument variables",
                )?;
            }
            for parameter in predicate.parameters() {
                ensure(
                    closed(parameter, &variables),
                    parameter,
                    "view predicate parameters must be closed and name no view variable",
                )?;
            }
        }
        let (name, relation, args) = (&view.name, &view.base, &view.args);
        let head = columns.iter().map(|&position| &view.args[position]);
        let predicates = view.predicates.iter().map(Constraint::cq_tokens);
        let definition: Query =
            syn::parse2(quote!(#name(#(#head),*) :- #relation(#args) #(, where #predicates)*;))?;
        queries
            .get_or_insert_with(|| QueryChecker::new(program, &program.declarations))
            .check(&definition)?;
    }
    for rule in &program.rules {
        ensure(
            program.view(&rule.head.relation).is_none(),
            &rule.head,
            "a view is not the head of any rule",
        )?;
        for item in cq_lang_cq::blocks::walk(&rule.body) {
            if let BodyItem::Negation(negative) = item {
                ensure(
                    program.view(&negative.atom.relation).is_none(),
                    item,
                    "a view is read only by positive atoms",
                )?;
            }
        }
    }
    let mut previous = None;
    for entry in &program.specializations {
        ensure(
            previous.is_none_or(|previous| previous < entry.rule)
                && entry.rule < program.rules.len(),
            &entry.source,
            "specializations name distinct rules in ascending order",
        )?;
        previous = Some(entry.rule);
        ensure(
            entry.source.head == program.rules[entry.rule].head,
            &entry.source,
            "a specialization keeps its rule's head",
        )?;
        for item in cq_lang_cq::blocks::walk(&entry.source.body) {
            if let Some(atom) = item.atom() {
                ensure(
                    program.view(&atom.relation).is_none(),
                    item,
                    "a specialization source is unspecialized and reads no view",
                )?;
            }
        }
    }
    Ok(())
}

/// Replace every specialized rule by its source, substitute every other view
/// read back to its base atom, and remove the views and specializations.
/// Callers must check the views first; erasure only rejects malformed reads.
pub fn erase(program: &Program) -> syn::Result<Program> {
    let mut original = program.clone();
    if !program.specialized() {
        return Ok(original);
    }
    for (index, rule) in original.rules.iter_mut().enumerate() {
        if let Some(entry) = program.specializations.iter().find(|entry| entry.rule == index) {
            *rule = entry.source.clone();
            continue;
        }
        for item in rule.body.iter_mut() {
            if let BodyItem::Positive { atom } = item
                && let Some(view) = program.view(&atom.relation)
            {
                atom.args = view.restore(&atom.args)?;
                atom.relation = view.base.clone();
            }
        }
    }
    let views: BTreeSet<_> = program.views.iter().map(|view| symbol_name(&view.name)).collect();
    original
        .declarations
        .retain(|declaration| !views.contains(&symbol_name(&declaration.name)));
    original.models.retain(|name, _| !views.contains(name));
    original.views.clear();
    original.specializations.clear();
    Ok(original)
}
