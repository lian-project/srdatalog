//! DL-Source denotes the stratified least fixpoint of set-valued relations.
//! Rust clauses are opaque, pure and total by premise. Relational `where`
//! clauses use CQ predicates; parsing, printing and checking share its language.
//! Optional `invariants { hoist N using Helper { original_rule; } }` after
//! the rules records bounded frozen filters and their independently checked
//! erasure. Each helper preserves one positive input's bindings and
//! cardinality; a rule may carry one helper per frozen positive atom.
//! A rule may carry an optional label, `Label: head :- body;`. Labels are
//! names for advice only: they are unique, have no denotation, and rewrites
//! that add rules leave the new rules unlabelled.
//! Optional `evidence from "provenance" { key R [c, ...]; }` after the models
//! records asserted keys of declared relations (the CQ evidence `key`
//! grammar); the provenance names how each was checked (for a derived
//! relation, on the inputs of its rules). Evidence has no denotation: it only
//! feeds DL-Fanout, which chooses where a checked plan discharges admission,
//! so a false key changes speed, never answers.
//! A separate `declared_evidence "<JSON>" { R = "dataset_R" full [c = "column"]; }`
//! after key evidence records dataset-scoped statistics and explicit mappings.
//! Importing it selects no order and never upgrades a key to a semantic premise.
//! Optional `view R_P = R(a₁…aₙ) where p, …;` entries after the invariants
//! define derived filter views (DL-Specialize, see [`views`]); an optional
//! `specializations { rule N { original_rule; } }` between them records each
//! rule specialization changed beyond its view reads. The invariants are
//! certified on the program with its views erased.
use cq_datalog_support::{Fresh, ensure};
pub use cq_lang_cq::{BodyItem, Query, group};
use cq_stage::Language;
use cq_syntax::{RelationDecl, rust, symbol_name};
use proc_macro2::TokenStream;
use quote::{ToTokens, quote};
use std::collections::{BTreeMap, BTreeSet};
use syn::{
    Expr, Ident, Token,
    parse::{Parse, ParseStream},
};
pub mod invariants;
pub mod views;
pub use views::{Specialization, View};
pub mod kw {
    syn::custom_keyword!(output);
    syn::custom_keyword!(observe);
    syn::custom_keyword!(model);
    syn::custom_keyword!(invariants);
    syn::custom_keyword!(hoist);
    syn::custom_keyword!(using);
    syn::custom_keyword!(evidence);
    syn::custom_keyword!(from);
    syn::custom_keyword!(key);
    syn::custom_keyword!(view);
    syn::custom_keyword!(specializations);
    syn::custom_keyword!(rule);
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub name: Ident,
    pub declarations: Vec<RelationDecl>,
    pub outputs: Vec<Ident>,
    pub rules: Vec<Query>,
    /// Optional advice label per rule, parallel to `rules`.
    pub labels: Vec<Option<Ident>>,
    pub observer: Option<Expr>,
    pub models: BTreeMap<String, Ident>,
    pub invariants: Vec<Invariant>,
    pub evidence: Option<Evidence>,
    /// Dataset-scoped numerical facts; importing these performs no planning.
    pub declared_evidence: Option<cq_syntax::declared_evidence::DeclaredEvidence>,
    /// DL-Specialize filter views; each names a declared relation with no rules.
    pub views: Vec<View>,
    /// DL-Specialize: the unspecialized source of each rule changed beyond
    /// its view reads, in ascending rule order.
    pub specializations: Vec<Specialization>,
}
/// A checked frozen-filter factorization retaining the original rule for erasure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invariant {
    pub rule: usize,
    pub helper: Ident,
    pub source: Query,
}
/// Asserted keys and where they came from: `R` has at most one row per
/// value of each key's declared columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub provenance: syn::LitStr,
    pub keys: Vec<(Ident, Vec<Ident>)>,
}
impl Parse for Evidence {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        input.parse::<kw::evidence>()?;
        input.parse::<kw::from>()?;
        let provenance = input.parse()?;
        let body;
        syn::braced!(body in input);
        let mut keys = Vec::new();
        while !body.is_empty() {
            body.parse::<kw::key>()?;
            let relation = body.parse()?;
            let columns;
            syn::bracketed!(columns in body);
            let columns = columns.parse_terminated(Ident::parse, Token![,])?;
            body.parse::<Token![;]>()?;
            keys.push((relation, columns.into_iter().collect()));
        }
        Ok(Self { provenance, keys })
    }
}
impl ToTokens for Evidence {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let provenance = &self.provenance;
        let keys = self
            .keys
            .iter()
            .map(|(relation, columns)| quote!(key #relation [#(#columns),*];));
        tokens.extend(quote!(evidence from #provenance { #(#keys)* }));
    }
}
impl Program {
    /// The recorded keys of a relation as declared column positions.
    pub fn keys(&self, relation: &Ident) -> Vec<Vec<usize>> {
        let Some(evidence) = &self.evidence else {
            return Vec::new();
        };
        let name = symbol_name(relation);
        let Some(declaration) = self
            .declarations
            .iter()
            .find(|d| symbol_name(&d.name) == name)
        else {
            return Vec::new();
        };
        evidence
            .keys
            .iter()
            .filter(|(subject, _)| symbol_name(subject) == name)
            .map(|(_, columns)| {
                columns
                    .iter()
                    .map(|column| {
                        declaration
                            .columns
                            .iter()
                            .position(|declared| declared.name == *column)
                            .expect("checked evidence key column")
                    })
                    .collect()
            })
            .collect()
    }
}
impl Parse for Program {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let observer = if input.peek(kw::observe) {
            input.parse::<kw::observe>()?;
            input.parse::<Token![=]>()?;
            let e = input.parse()?;
            input.parse::<Token![;]>()?;
            Some(e)
        } else {
            None
        };
        input.parse::<Token![struct]>()?;
        let name = input.parse()?;
        input.parse::<Token![;]>()?;
        let mut declarations = Vec::new();
        while input.peek(cq_syntax::kw::relation) {
            declarations.push(input.parse()?);
        }
        cq_syntax::intern_domains(&mut declarations)?;
        cq_syntax::intern_logical_types(&mut declarations)?;
        let mut models: BTreeMap<String, Ident> = declarations
            .iter()
            .map(|d: &RelationDecl| (symbol_name(&d.name), syn::parse_quote!(set)))
            .collect();
        let mut explicit = BTreeSet::new();
        while input.peek(kw::model) {
            input.parse::<kw::model>()?;
            let relation: Ident = input.parse()?;
            let model: Ident = input.parse()?;
            input.parse::<Token![;]>()?;
            ensure(
                models.contains_key(&symbol_name(&relation)),
                &relation,
                "undeclared model relation",
            )?;
            ensure(
                explicit.insert(symbol_name(&relation)),
                &relation,
                "duplicate relation model",
            )?;
            models.insert(symbol_name(&relation), model);
        }
        let evidence = if input.peek(kw::evidence) {
            Some(input.parse()?)
        } else {
            None
        };
        let declared_evidence = cq_syntax::declared_evidence::parse_optional(input)?;
        input.parse::<kw::output>()?;
        let mut outputs = vec![input.parse()?];
        while input.peek(Token![,]) {
            input.parse::<Token![,]>()?;
            outputs.push(input.parse()?);
        }
        input.parse::<Token![;]>()?;
        let mut rules = Vec::new();
        let mut labels = Vec::new();
        loop {
            let label = if input.peek(Ident) && input.peek2(Token![:]) && !input.peek2(Token![::]) {
                let label = input.parse()?;
                input.parse::<Token![:]>()?;
                Some(label)
            } else if input.peek(Ident) && input.peek2(syn::token::Paren) {
                None
            } else {
                break;
            };
            rules.push(input.parse()?);
            labels.push(label);
        }
        let mut invariants = Vec::new();
        if input.peek(kw::invariants) {
            input.parse::<kw::invariants>()?;
            let body;
            syn::braced!(body in input);
            while !body.is_empty() {
                body.parse::<kw::hoist>()?;
                let rule = body.parse::<syn::LitInt>()?.base10_parse()?;
                body.parse::<kw::using>()?;
                let helper = body.parse()?;
                let original;
                syn::braced!(original in body);
                let source = original.parse()?;
                if !original.is_empty() {
                    return Err(original.error("unexpected invariant source text"));
                }
                invariants.push(Invariant {
                    rule,
                    helper,
                    source,
                });
            }
        }
        let mut specializations = Vec::new();
        if input.peek(kw::specializations) {
            input.parse::<kw::specializations>()?;
            let body;
            syn::braced!(body in input);
            while !body.is_empty() {
                body.parse::<kw::rule>()?;
                let rule = body.parse::<syn::LitInt>()?.base10_parse()?;
                let original;
                syn::braced!(original in body);
                let source = original.parse()?;
                if !original.is_empty() {
                    return Err(original.error("unexpected specialization source text"));
                }
                specializations.push(Specialization { rule, source });
            }
        }
        let mut views = Vec::new();
        while input.peek(kw::view) {
            views.push(input.parse()?);
        }
        Ok(Self {
            name,
            declarations,
            outputs,
            rules,
            labels,
            observer,
            models,
            invariants,
            evidence,
            declared_evidence,
            views,
            specializations,
        })
    }
}
impl ToTokens for Program {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let Self {
            name,
            declarations,
            outputs,
            rules,
            labels,
            observer,
            models,
            invariants,
            evidence,
            declared_evidence,
            views,
            specializations,
        } = self;
        if let Some(e) = observer {
            tokens.extend(quote!(observe = #e;));
        }
        tokens.extend(quote!(struct #name; #(#declarations)*));
        for declaration in declarations {
            let relation = &declaration.name;
            if let Some(model) = models.get(&symbol_name(relation)) {
                tokens.extend(quote!(model #relation #model;));
            }
        }
        tokens.extend(quote!(#evidence #declared_evidence));
        let rules = rules.iter().zip(labels).map(|(rule, label)| match label {
            Some(label) => quote!(#label: #rule),
            None => quote!(#rule),
        });
        tokens.extend(quote!(output #(#outputs),*; #(#rules)*));
        if !invariants.is_empty() {
            let entries = invariants.iter().map(|entry| {
                let rule = syn::Index::from(entry.rule);
                let helper = &entry.helper;
                let source = &entry.source;
                quote!(hoist #rule using #helper { #source })
            });
            tokens.extend(quote!(invariants { #(#entries)* }));
        }
        if !specializations.is_empty() {
            tokens.extend(quote!(specializations { #(#specializations)* }));
        }
        tokens.extend(quote!(#(#views)*));
    }
}
/// Dependency graph indexed by declaration order; an edge is (head, input, negative).
/// A view contributes the positive edge (view, base, false).
#[derive(Clone, Debug)]
pub struct Graph {
    pub names: Vec<String>,
    pub edges: Vec<(usize, usize, bool)>,
    pub reach: Vec<Vec<bool>>,
}
impl Graph {
    pub fn index(&self, id: &Ident) -> syn::Result<usize> {
        let name = symbol_name(id);
        self.names
            .iter()
            .position(|s| *s == name)
            .ok_or_else(|| syn::Error::new_spanned(id, "undeclared relation"))
    }
    pub fn new(p: &Program) -> syn::Result<Self> {
        // DL-ViewGuard: a zero-column view is a proposition, never a CQ input.
        cq_syntax::check_input_declarations(
            p.declarations.iter().filter(|declaration| !p.guard(&declaration.name)),
        )?;
        let names: Vec<_> = p
            .declarations
            .iter()
            .map(|d| symbol_name(&d.name))
            .collect();
        let mut g = Self {
            reach: vec![vec![false; names.len()]; names.len()],
            names,
            edges: Vec::new(),
        };
        // Include guards too: they bypass CQ's declaration check.
        let mut positions = BTreeMap::new();
        for (index, name) in g.names.iter().enumerate() {
            ensure(
                positions.insert(name.as_str(), index).is_none(),
                &p.declarations[index].name,
                "relation is declared more than once",
            )?;
        }
        let index = |id: &Ident| {
            positions
                .get(symbol_name(id).as_str())
                .copied()
                .ok_or_else(|| syn::Error::new_spanned(id, "undeclared relation"))
        };
        for q in &p.rules {
            let head = index(&q.head.relation)?;
            ensure(
                p.declarations[head].value.is_none(),
                &q.head,
                "EDB relations cannot have rules",
            )?;
            for item in &q.body {
                let atom = match item {
                    BodyItem::Positive { atom } => Some((atom, false)),
                    BodyItem::Filter(_)
                    | BodyItem::Let(_)
                    | BodyItem::For(_)
                    | BodyItem::Equality(_)
                    | BodyItem::Constraint(_) => None,
                    BodyItem::Negation(negation) => Some((&negation.atom, true)),
                    _ => {
                        return Err(syn::Error::new_spanned(
                            item,
                            "Datalog bodies support positive atoms, Rust clauses, where predicates and !R atoms; extensions, aggregates and nested blocks are not supported",
                        ));
                    }
                };
                if let Some((atom, strict)) = atom {
                    let input = index(&atom.relation)?;
                    ensure(
                        atom.args.len() == p.declarations[input].arity(),
                        atom,
                        "atom arity mismatch",
                    )?;
                    g.edges.push((head, input, strict));
                }
            }
        }
        for view in &p.views {
            g.edges.push((index(&view.name)?, index(&view.base)?, false));
        }
        // Nonempty-path reachability: only cycles make the diagonal true.
        // Reuse a DFS stack rather than scanning every triple of declarations.
        let mut successors = vec![Vec::new(); g.names.len()];
        for &(head, input, _) in &g.edges {
            successors[head].push(input);
        }
        let mut stack = Vec::new();
        for (start, reached) in g.reach.iter_mut().enumerate() {
            stack.extend(successors[start].iter().copied());
            while let Some(node) = stack.pop() {
                if !reached[node] {
                    reached[node] = true;
                    stack.extend(successors[node].iter().copied());
                }
            }
        }
        for &(h, b, strict) in &g.edges {
            ensure(
                !strict || !g.reach[b][h],
                &p.name,
                "unstratified negative dependency inside an SCC",
            )?;
        }
        Ok(g)
    }
}
fn check_source(p: &Program) -> syn::Result<Graph> {
    let g = Graph::new(p)?;
    ensure(
        !p.rules.is_empty() || p.declarations.iter().all(|d| d.value.is_some()),
        &p.name,
        "Datalog requires at least one rule when IDBs are declared",
    )?;
    ensure(
        !p.outputs.is_empty(),
        &p.name,
        "Datalog requires at least one output",
    )?;
    let mut outputs = BTreeSet::new();
    for output in &p.outputs {
        ensure(
            outputs.insert(symbol_name(output)),
            output,
            "duplicate output relation",
        )?;
        g.index(output)?;
    }
    ensure(
        p.labels.len() == p.rules.len(),
        &p.name,
        "rule labels must be parallel to rules",
    )?;
    let mut labels = BTreeSet::new();
    for label in p.labels.iter().flatten() {
        ensure(
            labels.insert(symbol_name(label)),
            label,
            "duplicate rule label",
        )?;
    }
    let mut queries = QueryChecker::new(p, &p.declarations);
    for q in &p.rules {
        queries.check(q)?;
    }
    Ok(g)
}
#[derive(Clone, Debug)]
pub struct Analysis {
    pub graph: Graph,
    pub positions: BTreeMap<String, usize>,
    pub dependencies: Vec<(usize, usize, bool)>,
}
pub mod contract {
    use super::*;
    /// Formal rule WF-DL-Source: check schemas, scope, models and stratifiability.
    /// Views are checked by DL-Specialize; invariants are certified on the
    /// program with its views erased (specialization follows hoisting).
    pub fn check(program: &Program) -> syn::Result<Analysis> {
        views::check(program)?;
        if !program.specialized() {
            invariants::check(program)?;
        } else if !program.invariants.is_empty() {
            invariants::check(&views::erase(program)?)?;
        }
        let graph = check_source(program)?;
        ensure(
            program.models.len() == program.declarations.len(),
            program,
            "models must cover exactly the declared relations",
        )?;
        for declaration in &program.declarations {
            ensure(
                program
                    .models
                    .get(&symbol_name(&declaration.name))
                    .is_some_and(|m| m == "set"),
                declaration,
                "base Datalog supports only the set relation model",
            )?;
        }
        if let Some(evidence) = &program.evidence {
            check_evidence(program, evidence)?;
        }
        if let Some(evidence) = &program.declared_evidence {
            evidence.check(&program.declarations)?;
            for binding in &evidence.bindings {
                let position = graph.index(&binding.relation)?;
                let declaration = &program.declarations[position];
                let facts = &evidence.document.relations[&binding.source];
                use cq_evidence::RelationScope;
                // Source can rule out EDB/IDB and intrinsic-recursion mistakes,
                // but cannot yet know which acyclic IDBs a later union of SCCs
                // will iterate. Round checks that recorded component boundary.
                let scope_allowed = if declaration.value.is_some() {
                    facts.scope == RelationScope::Input
                } else if graph.reach[position][position] {
                    facts.scope == RelationScope::RecursiveFinal
                } else {
                    matches!(facts.scope, RelationScope::Frozen | RelationScope::RecursiveFinal)
                };
                ensure(
                    scope_allowed,
                    binding,
                    "declared evidence scope disagrees with the source input/derived/recursive relation",
                )?;
                ensure(
                    binding.view != cq_syntax::declared_evidence::EvidenceView::Delta,
                    binding,
                    "source evidence cannot name a round-local delta view",
                )?;
            }
        }
        let positions = graph
            .names
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect();
        Ok(Analysis {
            dependencies: graph.edges.clone(),
            graph,
            positions,
        })
    }
    /// Formal rule WF-DL-Evidence: evidence names its provenance; each key
    /// names a declared relation and distinct declared columns, and keys of
    /// one relation are distinct.
    fn check_evidence(program: &Program, evidence: &Evidence) -> syn::Result<()> {
        ensure(
            !evidence.provenance.value().trim().is_empty(),
            &evidence.provenance,
            "evidence must record its provenance",
        )?;
        let mut keys = BTreeSet::new();
        for (relation, columns) in &evidence.keys {
            let declaration = program
                .declarations
                .iter()
                .find(|declaration| declaration.name == *relation)
                .ok_or_else(|| {
                    syn::Error::new_spanned(relation, "evidence names no declared relation")
                })?;
            let mut names = BTreeSet::new();
            for column in columns {
                ensure(
                    declaration
                        .columns
                        .iter()
                        .any(|declared| declared.name == *column)
                        && names.insert(symbol_name(column)),
                    column,
                    "evidence key columns must be distinct declared columns",
                )?;
            }
            ensure(
                !names.is_empty() && keys.insert((symbol_name(relation), names)),
                relation,
                "evidence keys must be nonempty and distinct",
            )?;
        }
        Ok(())
    }
}
/// Check source well-formedness and preserve its externally visible interface.
///
/// Rules may change. The rewrite author must separately establish denotational
/// refinement: the target returns the same output sets under the pure, total
/// Rust premise and the column representation's equality/order laws.
/// This structural check cannot prove equivalence of opaque Rust computations.
pub fn check_rewrite(source: &Program, target: &Program) -> syn::Result<()> {
    contract::check(source)?;
    contract::check(target)?;
    check_rewrite_admitted(source, target)
}

/// Publication boundary for a new, self-contained program. Unlike an
/// in-place rewrite it may append private set IDBs. It must not add host
/// inputs, change existing declarations, or expose extra results or rounds.
/// As with `check_rewrite`, the provider must establish semantic equivalence.
pub fn check_extension(source: &Program, target: &Program) -> syn::Result<()> {
    if target.declarations.len() <= source.declarations.len() {
        return check_rewrite(source, target);
    }
    contract::check(source)?;
    contract::check(target)?;
    ensure(
        !source.specialized()
            && !target.specialized()
            && source.invariants.is_empty()
            && target.invariants.is_empty()
            && source.observer.is_none()
            && target.observer.is_none()
            && source.name == target.name
            && target.declarations.starts_with(&source.declarations)
            && target.declarations[source.declarations.len()..]
                .iter()
                .all(|d| d.value.is_none())
            && source.outputs == target.outputs
            && source.evidence == target.evidence
            && source.declared_evidence == target.declared_evidence,
        target,
        "expected only private derived relations in a Source extension",
    )
}

// The stage runner has already checked both operands.
fn check_rewrite_admitted(source: &Program, target: &Program) -> syn::Result<()> {
    // DL-Specialize: views are definitional, so a rewrite that adds them is
    // admitted exactly when erasing them restores the source.
    if source.specialized() || target.specialized() {
        ensure(
            !source.specialized()
                || (source.views == target.views
                    && source.specializations == target.specializations),
            target,
            "Datalog rewrite changed existing view decisions",
        )?;
        return check_rewrite_admitted(&views::erase(source)?, &views::erase(target)?);
    }
    if !source.invariants.is_empty() || !target.invariants.is_empty() {
        ensure(
            source.invariants.is_empty() || source.invariants == target.invariants,
            target,
            "Datalog rewrite changed existing invariant decisions",
        )?;
        return check_rewrite_admitted(&invariants::erase(source)?, &invariants::erase(target)?);
    }
    ensure(
        source.name == target.name
            && source.declarations == target.declarations
            && source.outputs == target.outputs
            && source.models == target.models
            && source.observer == target.observer
            && source.evidence == target.evidence
            && source.declared_evidence == target.declared_evidence,
        target,
        "Datalog rewrite changed name, declarations, EDB bindings, outputs, models, observer or evidence",
    )
}
/// The rewrite callback assumes `cq_stage::run` checked both contracts.
/// Standalone callers must use the public free [`check_rewrite`] function.
impl Language for Program {
    fn check(&self) -> syn::Result<()> {
        contract::check(self).map(|_| ())
    }
    fn check_rewrite(source: &Self, target: &Self) -> syn::Result<()> {
        check_rewrite_admitted(source, target)
    }
}
/// Validate the entire schema once, then project each rule directly into
/// typed CQ. CQ still checks scope, predicates and the referenced schemas.
pub struct QueryChecker<'a> {
    name: &'a Ident,
    checked_head: Ident,
    declarations: BTreeMap<String, (usize, &'a RelationDecl)>,
    declaration_check: syn::Result<()>,
    /// DL-ViewGuard: zero-column views and their zero-column deltas (caller
    /// declarations the source does not declare), removed before CQ.
    guards: BTreeSet<String>,
}

impl<'a> QueryChecker<'a> {
    pub fn new(p: &'a Program, declarations: &'a [RelationDecl]) -> Self {
        // DL-ViewGuard: a zero-column view, and a zero-column declaration the
        // caller adds for one (its delta), is a proposition and never reaches CQ.
        let guards: BTreeSet<String> = declarations
            .iter()
            .filter(|declaration| {
                declaration.columns.is_empty()
                    && (p.guard(&declaration.name)
                        || !p.declarations.iter().any(|source| {
                            symbol_name(&source.name) == symbol_name(&declaration.name)
                        }))
                    && p.views.iter().any(|view| view.columns().is_empty())
            })
            .map(|declaration| symbol_name(&declaration.name))
            .collect();
        let declaration_check = cq_syntax::check_input_declarations(
            declarations
                .iter()
                .filter(|declaration| !guards.contains(&symbol_name(&declaration.name))),
        )
        .map(|_| ());
        let mut context = BTreeMap::new();
        for (index, declaration) in declarations.iter().enumerate() {
            if guards.contains(&symbol_name(&declaration.name)) {
                continue;
            }
            context
                .entry(symbol_name(&declaration.name))
                .or_insert((index, declaration));
        }
        // Only relation names share the synthetic head's namespace. For a
        // separately supplied schema retain the standalone collision check:
        // its extra declarations did not participate in source freshening.
        let checked_head = if std::ptr::eq(declarations, p.declarations.as_slice()) {
            let names = p.declarations.iter().map(|d| &d.name);
            Fresh::new(quote!(#(#names)*)).id("checked_head")
        } else {
            Fresh::new(p).id("checked_head")
        };
        Self {
            name: &p.name,
            checked_head,
            declarations: context,
            declaration_check,
            guards,
        }
    }

    /// Check a rule independently of other rules, retaining standalone errors.
    pub fn check(&mut self, q: &Query) -> syn::Result<()> {
        let head = self
            .declarations
            .get(&symbol_name(&q.head.relation))
            .map(|(_, declaration)| *declaration)
            .ok_or_else(|| syn::Error::new_spanned(&q.head, "undeclared rule head"))?;
        ensure(
            q.head.args.len() == head.arity(),
            &q.head,
            "head arity mismatch",
        )?;
        let mut negative = false;
        let mut resolve = false;
        for item in &q.body {
            negative |= matches!(item, BodyItem::Negation(_));
            resolve |= matches!(
                item,
                BodyItem::Constraint(_) | BodyItem::Equality(_) | BodyItem::Block(_)
            );
            if let BodyItem::Filter(filter) = item {
                ensure(
                    !matches!(rust::unparen(&filter.condition), Expr::Let(_)),
                    item,
                    "if let requires a surface expansion before DL-Source",
                )?;
            }
        }
        let bound = cq_lang_cq::blocks::bound(&q.body);
        // Bare names must be bound. Other expressions may also read host
        // values. Of the rule names, only negative and branch-local ones
        // can be missing from `bound`; CQ checks branch escape separately.
        for arg in &q.head.args {
            if let Some(id) = rust::variable(arg) {
                ensure(
                    bound.contains_key(&symbol_name(id)),
                    arg,
                    "head variable must be range restricted",
                )?;
            }
        }
        let mut query = q.clone();
        query.head.relation = self.checked_head.clone();
        let mut output = head.clone();
        output.name = self.checked_head.clone();
        if negative {
            let locals = bound.into_keys().collect();
            let mut scope = BTreeSet::new();
            for item in &mut query.body {
                match item {
                    BodyItem::Negation(negative) => {
                        for arg in &negative.atom.args {
                            if matches!(rust::unparen(arg), Expr::Infer(_)) {
                                continue;
                            }
                            if let Some(id) = rust::variable(arg) {
                                ensure(
                                    scope.contains(&symbol_name(id)),
                                    arg,
                                    "negation variable must be bound before the clause",
                                )?;
                            } else {
                                let free = rust::free_variables(arg);
                                ensure(
                                    !free.opaque && free.dependencies(&locals).is_empty(),
                                    arg,
                                    "negation constants must not depend on rule-local bindings",
                                )?;
                            }
                        }
                        *item = BodyItem::Positive {
                            atom: negative.atom.clone(),
                        };
                    }
                    BodyItem::Positive { atom } => scope.extend(atom.variables().map(symbol_name)),
                    BodyItem::Let(binding) => {
                        scope.extend(rust::bindings(&binding.pattern).iter().map(symbol_name))
                    }
                    BodyItem::For(binding) => {
                        scope.extend(rust::bindings(&binding.pattern).iter().map(symbol_name))
                    }
                    _ => {}
                }
            }
        }
        self.declaration_check.clone()?;
        // DL-ViewGuard: a guard occurrence is a positive, argument-free test of
        // a proposition; it binds nothing and is not part of the CQ projection.
        if !self.guards.is_empty() {
            let mut retained = Vec::with_capacity(query.body.len());
            for item in std::mem::take(&mut query.body) {
                match &item {
                    BodyItem::Positive { atom }
                        if self.guards.contains(&symbol_name(&atom.relation)) =>
                    {
                        ensure(
                            atom.args.is_empty(),
                            atom,
                            "a zero-column view takes no arguments",
                        )?;
                    }
                    _ => retained.push(item),
                }
            }
            query.body = retained.into_iter().collect();
        }
        // Only predicate parsing resolves names against the current body
        // (including captures). Re-run it for rewritten predicate syntax,
        // without round-tripping any relation types, host values or domains.
        if resolve {
            query = syn::parse2(query.into_token_stream())?;
        }
        let mut declarations = Vec::with_capacity(query.body.len() + 1);
        let mut include = |id: &Ident| {
            if let Some(&entry) = self.declarations.get(&symbol_name(id)) {
                declarations.push(entry);
            }
        };
        // Preserve duplicate-head detection for caller-supplied schemas.
        include(&output.name);
        for item in cq_lang_cq::blocks::walk(&query.body) {
            if let Some(atom) = item.atom() {
                include(&atom.relation);
            }
        }
        declarations.sort_unstable_by_key(|&(index, _)| index);
        declarations.dedup_by_key(|(index, _)| *index);
        let mut declarations: Vec<_> = declarations
            .into_iter()
            .map(|(_, declaration)| declaration.clone())
            .chain(std::iter::once(output))
            .collect();
        // Same declaration boundary as CQ parse_single, including schemas
        // assembled by callers rather than parsed as part of this Source.
        cq_syntax::intern_domains(&mut declarations)?;
        cq_syntax::intern_logical_types(&mut declarations)?;
        cq_lang_cq::contract::check(&cq_lang_cq::Program {
            visibility: syn::Visibility::Inherited,
            struct_token: Default::default(),
            name: self.name.clone(),
            declaration_semi: Default::default(),
            declared_evidence: None,
            declarations,
            query,
        })
    }
}

// A negative atom contributes no bindings. Once its safety is established,
// its positive validation projection exercises CQ declaration, arity and scope
// obligations. Rust types remain checked by rustc on the emitted CQ holes.
pub fn check_query(p: &Program, q: &Query, declarations: &[RelationDecl]) -> syn::Result<()> {
    QueryChecker::new(p, declarations).check(q)
}
