//! Compile a separate insertion interface. Old and batch are immutable
//! inputs, never aliases for the recursively updated State relations.
use super::{Arm, Budget, Problem, Program, Request, Tuple, source};
use crate::{factor, fold_projection::compatible};
use cq_datalog_support::ensure;
use cq_syntax::RelationDecl;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::{cell::RefCell, rc::Rc};
use syn::{Ident, Result};

pub(super) struct Clause {
    pub calls: Vec<Tuple>,
    pub head: Vec<usize>,
}

// One union per output, in catalogue order. An empty union is meaningful:
// in the direct plan a frozen relation has no recursive producer.
#[derive(Default)]
pub(super) struct Block(Vec<Vec<Clause>>);
impl Block {
    pub fn relation(&mut self) -> &mut Vec<Clause> {
        self.0.push(Vec::new());
        self.0.last_mut().unwrap()
    }

    fn emit(&self, inputs: &[Ident], outputs: &[Ident], rules: &mut TokenStream) {
        assert_eq!(self.0.len(), outputs.len());
        for (union, owner) in self.0.iter().zip(outputs) {
            emit_union(union, inputs, owner, rules);
        }
    }
}

#[derive(Default)]
pub(super) struct Equations {
    pub updates: Block,
    pub temporary: Block,
    pub recursive: Block,
    pub reader: Vec<Clause>,
}

fn emit_union(arms: &[Clause], inputs: &[Ident], owner: &Ident, rules: &mut TokenStream) {
    let variable = |x: &usize| format_ident!("v{x}");
    for arm in arms {
        let body = arm.calls.iter().map(|(i, xs)| {
            let relation = &inputs[*i];
            if xs.is_empty() {
                return quote!(#relation(_));
            }
            let args = xs.iter().map(variable);
            quote!(#relation(#(#args),*))
        });
        let head = if arm.head.is_empty() {
            quote!(())
        } else {
            let args = arm.head.iter().map(variable);
            quote!(#(#args),*)
        };
        rules.extend(quote!(#owner(#head) :- #(#body),*;));
    }
}

// Infer types from actual bindings, not the request's local head names.
// Every projected variable occurs in the body by construction of Arm.
fn schema(source: &Program, name: &Ident, view: &Arm) -> Result<RelationDecl> {
    let mut bindings = vec![None; view.variables];
    for (i, args) in &view.body {
        for (column, &x) in args.iter().enumerate() {
            let (r, c) = *bindings[x].get_or_insert((*i, column));
            if (r, c) != (*i, column) {
                let other = &source.declarations[*i].columns[column];
                ensure(
                    compatible(&source.declarations[r].columns[c], other),
                    other,
                    "maintenance join requires matching column types and domains",
                )?;
            }
        }
    }
    if view.output.is_empty() {
        // Source relations have positive arity. Presence of the sole unit
        // tuple represents truth; no artificial join key is introduced.
        return Ok(syn::parse_quote!(relation #name(c0: ());));
    }
    Ok(factor::schema(
        source,
        name,
        view.output.iter().map(|&x| bindings[x].unwrap()),
    ))
}

impl Problem {
    fn compile(&self, source: &Program, limit: usize) -> Result<Program> {
        let mut code = Equations::default();
        let selected = self.solve(limit, Some(&mut code))?;
        ensure(
            selected.feasible,
            &source.name,
            "no maintainable subset answers the query",
        )?;
        self.emit(
            source,
            &selected.retained,
            &code,
            selected.factored.then_some(&code.temporary),
            &code.recursive,
        )
    }

    fn emit(
        &self,
        source: &Program,
        retained: &[usize],
        code: &Equations,
        first: Option<&Block>,
        last: &Block,
    ) -> Result<Program> {
        let mut declarations = Vec::new();
        let mut inputs = Vec::new();
        let mut state = Vec::new();
        let mut temporary = Vec::new();
        for (i, &original) in retained.iter().enumerate() {
            let name = format_ident!("State{i}");
            let decl = schema(source, &name, &self.stored[original])?;
            let mut old = decl.clone();
            old.name = format_ident!("Old{i}");
            let value = format_ident!("old_{i}");
            old.value = Some(syn::parse_quote!(= (#value)));
            inputs.push(old.name.clone());
            declarations.push(old);
            state.push(name);
            declarations.push(decl);
        }
        for (i, view) in self.incoming.iter().enumerate() {
            let name = format_ident!("Batch{i}");
            let value = format_ident!("batch_{i}");
            let mut decl = schema(source, &name, view)?;
            decl.value = Some(syn::parse_quote!(= (#value)));
            inputs.push(name);
            declarations.push(decl);
        }
        if first.is_some() {
            for (i, view) in self.temporary.iter().enumerate() {
                let name = format_ident!("Temp{i}");
                declarations.push(schema(source, &name, view)?);
                temporary.push(name);
            }
        }
        let answer: Ident = syn::parse_quote!(Answer);
        let result = schema(source, &answer, &self.query[0])?;
        for arm in &self.query[1..] {
            ensure(
                schema(source, &answer, arm)? == result,
                &source.name,
                "maintenance query arms have incompatible output schemas",
            )?;
        }
        declarations.push(result);

        // BatchRewriting.execute_views uses [old; incoming] for every seed.
        // The private predicates realize the two stages as simultaneous
        // positive equations, so only the least model is observable.
        let mut rules = TokenStream::new();
        code.updates.emit(&inputs, &state, &mut rules);
        if let Some(first) = first {
            first.emit(&state, &temporary, &mut rules);
            last.emit(&temporary, &state, &mut rules);
        } else {
            last.emit(&state, &state, &mut rules);
        }
        emit_union(&code.reader, &state, &answer, &mut rules);
        let program = syn::parse2(quote! {
            struct Maintenance;
            #(#declarations)*
            output #(#state,)* #answer;
            #rules
        })?;
        source::contract::check(&program)?;
        Ok(program)
    }
}

// One optimization invocation. The tagged inputs and work allowance are
// shared by all subcatalogues; no work counter crosses a replay boundary.
struct Domain {
    source: Program,
    problem: Problem,
    inputs: Vec<Arm>,
    budget: RefCell<Budget>,
}

pub struct Representations(Rc<Domain>);

/// Evidence for one feasible fixed point. Only the positions are public;
/// equations refer to this specific dense numbering, never a sibling's.
pub struct Representation {
    domain: Rc<Domain>,
    retained: Vec<usize>,
    code: Equations,
    factored: bool,
}

impl Representations {
    pub fn width(&self) -> usize {
        self.0.problem.stored.len()
    }

    /// Source declaration and column ordinals for a single unconstrained
    /// projection, indexed before normalization. All inferred slots have
    /// this form. Zero columns means presence, not an absent relation.
    pub fn projection(&self, slot: usize) -> Option<(usize, &[usize])> {
        let v = self.0.problem.stored.get(slot)?;
        let [(relation, args)] = v.body.as_slice() else {
            return None;
        };
        args.iter()
            .copied()
            .eq(0..args.len())
            .then_some((*relation, &v.output))
    }

    /// RepresentationSearch.normalize. The caller keeps the original
    /// positions even when two clauses are syntactically identical.
    pub fn normalize(
        &self,
        positions: impl Iterator<Item = usize>,
    ) -> Result<Option<Representation>> {
        let domain = &self.0;
        let mut views = Vec::new();
        let mut next = 0;
        for i in positions {
            ensure(
                i >= next && i < self.width(),
                &domain.source.name,
                "expected increasing stored view positions",
            )?;
            views.push(&domain.problem.stored[i]);
            next = i + 1;
        }
        let mut code = Equations::default();
        let selected = domain.problem.solve_subset(
            views,
            &domain.inputs,
            &mut domain.budget.borrow_mut(),
            Some(&mut code),
        )?;
        Ok(selected.feasible.then(|| Representation {
            domain: Rc::clone(domain),
            retained: selected.retained,
            code,
            factored: selected.factored,
        }))
    }
}

impl Representation {
    pub fn retained(&self) -> &[usize] {
        &self.retained
    }

    pub fn supports_factoring(&self) -> bool {
        self.factored
    }

    pub fn compile(&self, factored: bool) -> Result<Program> {
        let Domain {
            source,
            problem,
            budget,
            ..
        } = &*self.domain;
        ensure(
            !factored || self.factored,
            &source.name,
            "unsupported temporary views",
        )?;
        // FactoredRound.sufficient guarantees a direct implementation too.
        // Delay its product until requested. Keep the already checked batch
        // updates and reader; only the recursive equations change.
        let mut direct = Block::default();
        let last = if self.factored && !factored {
            let views: Vec<_> = self.retained.iter().map(|&i| &problem.stored[i]).collect();
            let mut budget = budget.borrow_mut();
            for v in &views {
                ensure(
                    problem.round(&views, v, &mut budget, Some(direct.relation()), false)?,
                    &source.name,
                    "factored and direct maintenance disagree",
                )?;
            }
            &direct
        } else {
            &self.code.recursive
        };
        problem.emit(
            source,
            &self.retained,
            &self.code,
            factored.then_some(&self.code.temporary),
            last,
        )
    }
}

impl Request {
    /// Start one bounded search, fixing the original program, the external
    /// insertion interface and the observation for every implementation.
    pub fn representations(&self, source: Program) -> Result<Representations> {
        let problem = self.resolve(&source, &[])?;
        let inputs = problem.tagged_inputs();
        Ok(Representations(Rc::new(Domain {
            source,
            problem,
            inputs,
            budget: RefCell::new(Budget(self.limit)),
        })))
    }

    /// Compile the selected catalogue into a new program, not a rewrite of
    /// `source`. Supply old_0, ... in retained order and batch_0, ... in
    /// incoming order. Outputs are State0, ... in retained order, then Answer.
    pub fn compile(&self, source: &Program) -> Result<Program> {
        self.resolve(source, &[])?.compile(source, self.limit)
    }

    /// As `compile`, including the checked private proposals used by
    /// `select_factored`. A rejected proposal leaves no temporary predicates.
    pub fn compile_factored(&self, source: &Program, target: &Program) -> Result<Program> {
        self.factored(source, target)?.compile(source, self.limit)
    }
}
