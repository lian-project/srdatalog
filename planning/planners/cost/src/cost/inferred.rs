//! Project checked Datalog declarations, rules and bindings to the structural model.
use std::collections::{BTreeMap, BTreeSet};
use cq_evidence::DatasetEvidence;
use cq_lang_cq::BodyItem;
use cq_lang_datalog_round as round;
use cq_syntax::{declared_evidence::EvidenceView, equality::EqualityValue, rust, symbol_name};
use round::incremental::source as dl;
use cq_cost_model::{bounds, inferred::{self, Argument, Atom, Inferred, InferredReport, InputFacts, Relation, Rule}};
use cq_cost_model::record::{CheckedIr, ExportError, PlannerInput, Result};
use crate::export::CheckInput;

fn error(message: impl Into<String>) -> ExportError { ExportError(message.into()) }

/// A head argument that copies one query variable: `x` or `*x`.
fn copied(expression: &syn::Expr) -> Option<&syn::Ident> {
    match expression {
        syn::Expr::Unary(syn::ExprUnary { op: syn::UnOp::Deref(_), expr, .. }) => copied(expr),
        syn::Expr::Paren(inner) => copied(&inner.expr),
        other => rust::variable(other),
    }
}

/// Lower the source's rules to structural transfer inputs, including its views.
pub fn project(program: &dl::Program) -> Result<Inferred> {
    let relations: Vec<Relation> = program.declarations.iter().map(|declaration| Relation {
        name: symbol_name(&declaration.name), input: declaration.value.is_some(),
        columns: declaration.columns.iter().map(|column| symbol_name(&column.name)).collect(),
    }).collect();
    let index = |name: &syn::Ident| {
        let name = symbol_name(name);
        relations.iter().position(|known| known.name == name)
            .ok_or_else(|| error(format!("rule reads undeclared relation {name}")))
    };
    let mut rules = Vec::new();
    for (at, query) in program.rules.iter().enumerate() {
        let captures = query.captures.names();
        let mut atoms = Vec::new();
        let mut bound = BTreeSet::new();
        for item in query.body.iter() {
            let BodyItem::Positive { atom } = item else { continue; };
            let columns: Vec<Option<String>> = atom.args.iter().map(|argument| rust::variable(argument)
                .map(symbol_name).filter(|name| !captures.contains(name))).collect();
            bound.extend(columns.iter().flatten().cloned());
            atoms.push(Atom { relation: index(&atom.relation)?, columns });
        }
        // A variable equated to a bound variable copies it; one equated to
        // a literal is closed.
        let mut alias = BTreeMap::new();
        let mut closed = BTreeSet::new();
        for item in query.body.iter() {
            let BodyItem::Equality(equality) = item else { continue; };
            let left = symbol_name(&equality.left);
            match &equality.right {
                EqualityValue::Variable(right) => {
                    let right = symbol_name(right);
                    if bound.contains(&right) && !bound.contains(&left) { alias.insert(left, right); }
                    else if bound.contains(&left) && !bound.contains(&right) { alias.insert(right, left); }
                }
                EqualityValue::Literal(_) => { if !bound.contains(&left) { closed.insert(left); } }
            }
        }
        let variables = dl::views::rule_variables(query);
        let arguments = query.head.args.iter().map(|argument| {
            if let Some(name) = copied(argument).map(symbol_name).filter(|name| !captures.contains(name)) {
                let name = alias.get(&name).cloned().unwrap_or(name);
                if closed.contains(&name) { return Argument::Constant; }
                return Argument::Variable(name);
            }
            if dl::views::closed(argument, &variables) { Argument::Constant } else { Argument::Computed }
        }).collect();
        let head = index(&query.head.relation)?;
        let name = program.labels.get(at).and_then(Option::as_ref).map_or_else(|| format!("rule {at}"), symbol_name);
        rules.push(Rule { head, arguments, atoms, name });
    }
    // A specialized view has no authored rule, but is not the empty set.
    // Dropping its selection and projecting its kept base columns is a
    // sound relaxation, also when a later rule reads the view recursively.
    for view in &program.views {
        let base = index(&view.base)?;
        let head = index(&view.name)?;
        let columns: Vec<_> = (0..program.declarations[base].columns.len()).map(|i| Some(i.to_string())).collect();
        let arguments = view.columns().into_iter().map(|i| Argument::Variable(i.to_string())).collect();
        rules.push(Rule { head, arguments, atoms: vec![Atom { relation: base, columns }], name: relations[head].name.clone() });
    }
    Inferred::new(relations, rules)
}

/// The facts of the input relations the program's evidence attachment
/// binds in full.
pub(super) fn bound(program: &dl::Program, evidence: &DatasetEvidence) -> Result<InputFacts> {
    let attachment = program.declared_evidence.as_ref().ok_or_else(|| error("the program has no evidence attachment"))?;
    let mut facts = InputFacts::default();
    for binding in attachment.bindings.iter().filter(|binding| binding.view == EvidenceView::Full) {
        let name = symbol_name(&binding.relation);
        let Some(relation) = program.declarations.iter().position(|declaration| symbol_name(&declaration.name) == name) else {
            return Err(error(format!("evidence binds undeclared relation {name}")));
        };
        if program.declarations[relation].value.is_none() { continue; }
        let recorded = evidence.relations.get(&binding.source)
            .ok_or_else(|| error("explicit evidence binding names an absent dataset relation"))?;
        if let Some(fact) = &recorded.rows {
            if let Some(&rows) = bounds::safe_upper(fact) { facts.rows.insert(relation, (rows, fact.id.clone())); }
        }
        for column in &binding.columns {
            let held = symbol_name(&column.column);
            let Some(at) = program.declarations[relation].columns.iter().position(|declared| symbol_name(&declared.name) == held) else {
                return Err(error(format!("evidence binds undeclared column {name}.{held}")));
            };
            let recorded = recorded.columns.get(&column.source)
                .ok_or_else(|| error("explicit evidence binding names an absent dataset column"))?;
            if let Some(fact) = &recorded.distinct {
                if let Some(&distinct) = bounds::safe_upper(fact) { facts.distinct.insert((relation, at), (distinct, fact.id.clone())); }
            }
            if let Some(fact) = &recorded.max_degree {
                if let Some(&degree) = bounds::safe_upper(fact) { facts.degree.insert((relation, at), (degree, fact.id.clone())); }
            }
        }
    }
    Ok(facts)
}

/// Structural bounds of every derived relation of a checked Datalog input,
/// from the exact facts of its bound inputs.
pub fn analyze(input: &PlannerInput, evidence: &DatasetEvidence) -> Result<InferredReport> {
    input.check()?;
    super::dataset(input, evidence)?;
    let CheckedIr::Datalog { round: recorded, .. } = &input.checked_ir else { return Err(error("structural bounds need a recorded Datalog Round")); };
    let program: round::Program = syn::parse_str(recorded)?;
    let source = &program.storage.incremental.strata.source;
    let facts = bound(source, evidence)?;
    inferred::analyze(input, evidence, project(source)?, &facts)
}
