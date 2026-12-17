//! Offline Datalog interpretation of `cq_schedule`. A proof selects restrictions
//! and ordered refinements. Neither syntax nor checker is linked into a query.
use super::{
    CodegenPlan, MacroProgram, Origin, PhysicalPlan, PlannerInput, PlanningContext, Profile,
    Result, Space, Target, error,
};
use cq_cost_model::record::ExportError;
use cq_evidence::DatasetEvidence;
use cq_schedule::{
    Derivation, Theory,
    contract::Pass,
    policy::Residualize,
    replay,
    symbolic::{Bindings, Expression},
};
use proc_macro2::TokenStream;
use std::{
    any::{Any, TypeId},
    rc::Rc,
};
use syn::{
    Token,
    parse::{ParseStream, Parser},
};

mod chain;
pub use chain::{Backend, TargetContext};
mod domain;
pub use domain::{Decisions, Domain, Request, Requests};
mod orders;
pub mod packages;
pub use orders::OrderPolicy;
pub(super) use orders::OrderSearch;
mod relations;
pub(super) use relations::Relations;

/// An open strategy can be produced directly in Rust, without the text reader.
pub type Program = Derivation<Statement>;
/// A typed family of derivations. Symbolic decisions are erased before
/// the inference rules run, not encoded as Datalog operations.
pub type Strategy = Expression<'static, Program, ExportError>;
type Predicate = dyn Fn(&Rules<'_>, &Origin) -> Result<bool>;
type Edit = dyn Fn(&PlanningContext<'_, '_>, &mut CodegenPlan) -> Result<()>;
type Constraint = dyn Fn(&Rules<'_>, &Scope, &mut Decisions) -> Result<()>;
type Elaborate = dyn Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<Rc<Edit>>;
type ParseRule = dyn Fn(Names<'_>, TokenStream) -> Result<Statement>;
use cq_schedule_graph::{Host, Parameters, cases, identifier, parameters, qualified};

/// The graph language knows nothing about Datalog constraints. This adapter
/// owns their accounting and supplies the additional statement forms.
pub struct Datalog;
#[doc(hidden)]
pub enum Definition {
    Rule(Box<ParseRule>),
    Property(Option<Box<ParseRule>>, Statement),
}
impl Host for Datalog {
    type Facts = Decisions;
    type Extension = Definition;
    type Error = ExportError;
    fn with_facts<T>(f: impl FnOnce(&mut Decisions) -> Result<T>) -> Result<T> {
        let mut facts = Decisions::new();
        let result = f(&mut facts)?;
        facts.finish()?;
        Ok(result)
    }
}
pub type Names<'a> = cq_schedule_graph::Names<'a, Datalog>;

/// A scope contains only rule variants. Keys, maintenance views and hole
/// positions must never be reinterpreted as variants.
#[derive(Clone)]
struct Scope(Option<Rc<[usize]>>);

impl Scope {
    fn ids(&self, rules: &Rules<'_>) -> Result<Rc<[usize]>> {
        match &self.0 {
            Some(ids) => Ok(ids.clone()),
            None => rules.select(self, &|_, _| Ok(true)),
        }
    }
    fn includes(&self, id: usize) -> bool {
        self.0
            .as_ref()
            .is_none_or(|ids| ids.binary_search(&id).is_ok())
    }
}

/// A route extension gets an owned queue and an immutable goal, never
/// mutable access to the fallback, global passes or another variant.
#[derive(Clone, Copy)]
pub struct RuleContext {
    pub target: Target,
    pub variant: usize,
}

#[derive(Clone)]
enum Action {
    Assert(Rc<Constraint>),
    Edit(Rc<Elaborate>),
    Offer(Offer),
}
type Clauses = Vec<(Scope, Action)>;

/// Only structural forms are part of the interpreter. Each leaf supplies
/// its own judgment, not a tag for a target-specific dispatcher.
#[derive(Clone)]
pub struct Statement(Operation);

#[derive(Clone)]
enum Operation {
    Sequence(usize),
    Focus(Rc<Predicate>),
    Leaf(Action),
}

impl Statement {
    pub fn focus(predicate: impl Fn(&Origin) -> bool + 'static) -> Self {
        Self(Operation::Focus(Rc::new(move |_, origin| {
            Ok(predicate(origin))
        })))
    }

    /// A variant coordinate is supplied by the checker, not a text argument.
    pub fn constrain<D: Domain<Key = usize>>(value: D::Value) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |rules, scope, facts| {
                for &id in scope.ids(rules)?.iter() {
                    facts.assert::<D>(id, value.clone())?;
                }
                Ok(())
            },
        ))))
    }

    /// Lift an observation of the input into a pointwise equality. Each
    /// selected version gets its own value, not the first version's value.
    pub fn project<D: Domain<Key = usize>>(
        read: impl Fn(&PlannerInput, &cq_cost_model::record::Hole) -> Result<D::Value> + 'static,
    ) -> Self {
        Self::project_with::<D, _>(|_| Ok(()), move |input, _, hole| read(input, hole))
    }

    /// Share an analysis of the input across all versions in this scope.
    pub fn project_with<D: Domain<Key = usize>, A: 'static>(
        prepare: impl Fn(&PlannerInput) -> Result<A> + 'static,
        read: impl Fn(&PlannerInput, &A, &cq_cost_model::record::Hole) -> Result<D::Value> + 'static,
    ) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |rules, scope, facts| {
                let analysis = prepare(rules.0)?;
                let mut matched = false;
                for hole in &rules.0.holes {
                    if let Origin::Rule { variant, .. } = hole.origin {
                        if scope.includes(variant) {
                            facts.assert::<D>(variant, read(rules.0, &analysis, hole)?)?;
                            matched = true;
                        }
                    }
                }
                if !matched {
                    return Err(error("projection matches no rule variant"));
                }
                Ok(())
            },
        ))))
    }

    pub fn global<D: Domain>(key: D::Key, value: D::Value) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |_, scope, facts| {
                if scope.0.is_some() {
                    return Err(error("whole-program constraint inside a variant scope"));
                }
                facts.assert::<D>(key.clone(), value.clone())
            },
        ))))
    }

    fn elaborate(
        make: impl Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<Rc<Edit>> + 'static,
    ) -> Self {
        Self(Operation::Leaf(Action::Edit(Rc::new(make))))
    }

    pub fn pipeline(
        pass: Pass<
            cq_pipeline::Configuration,
            cq_pipeline::Configuration,
            RuleContext,
            ExportError,
        >,
    ) -> Self {
        Self::refine(move |env, ids, assembly| {
            for &variant in ids {
                let goal = RuleContext {
                    target: env.input.configuration.target,
                    variant,
                };
                let slot = assembly.rule_pipeline(variant);
                *slot = pass.run(&goal, std::mem::take(slot))?;
            }
            Ok(())
        })
    }

    // Only the owning compiler can mutate shared assembly state, e.g. to
    // regenerate the program-level partition packet after a local update.
    fn refine(
        edit: impl Fn(&PlanningContext<'_, '_>, &[usize], &mut CodegenPlan) -> Result<()> + 'static,
    ) -> Self {
        let edit = Rc::new(edit);
        Self::elaborate(move |_, ids, _| {
            let edit = edit.clone();
            Ok(Rc::new(move |env, assembly| edit(env, &ids, assembly)))
        })
    }
}

pub fn sequence(children: Vec<Program>) -> Program {
    Derivation {
        rule: Statement(Operation::Sequence(children.len())),
        children,
    }
}

/// Checked constraints are applied BEFORE search. Refinements run AFTER search
/// on the one owned assembly, in source order, before the final ABI checks.
#[derive(Default)]
pub struct Schedule {
    input_hash: Option<String>,
    requests: Requests,
    offers: Vec<Offer>,
    edits: Vec<Rc<Edit>>,
}

impl Schedule {
    pub fn request<T: Request>(&self) -> Option<&T> {
        self.requests.get()
    }

    /// Run the Datalog solver and an arbitrary typed implementation. Edited
    /// assemblies are checked *after* the last transformation. No implicit
    /// dependency on the macro output type for other implementations.
    pub fn realize<A: 'static, B: 'static>(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        lower: impl FnOnce(&PlanningContext<'_, '_>) -> Result<A>,
        transform: impl FnOnce(A) -> Result<B>,
    ) -> Result<(cq_cost_model::AdviceReport, B)> {
        if self
            .input_hash
            .as_ref()
            .is_some_and(|h| *h != input.input_hash)
        {
            return Err(error("tuning requires the matching input_hash"));
        }
        if !self.edits.is_empty() && TypeId::of::<A>() != TypeId::of::<CodegenPlan>() {
            return Err(error("assembly edits require an Assembly input port"));
        }
        super::solve_with(
            input,
            evidence,
            profile,
            space,
            super::Inputs::Linked(self),
            |env| {
                let mut artifact = lower(env)?;
                if !self.edits.is_empty() {
                    let assembly = (&mut artifact as &mut dyn Any)
                        .downcast_mut()
                        .expect("checked edit boundary");
                    self.apply(env, assembly)?;
                }
                let output = transform(artifact)?;
                self.requests.check(&output)?;
                Ok(output)
            },
        )
    }

    pub fn plan(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
    ) -> Result<PhysicalPlan> {
        self.plan_with(input, evidence, profile, space, |env| env.standard())
    }

    /// An application can provide its own compiler/runtime composition.
    pub fn plan_with(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
    ) -> Result<PhysicalPlan> {
        self.prepare_with(input, evidence, profile, space, compose)?
            .residualize()
    }

    /// Check the complete Datalog macro ABI before ranking. Only the
    /// selected program needs a publication fingerprint.
    pub fn prepare_with(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
    ) -> Result<MacroProgram> {
        let mut variants = 0;
        let (report, assembly) = self.realize(
            input,
            evidence,
            profile,
            space,
            |env| {
                variants = env.planned.storage.incremental.variants.len();
                compose(env)
            },
            Ok,
        )?;
        super::macro_plan(
            report,
            assembly,
            variants,
            self.request(),
            self.input_hash.as_deref(),
        )
    }

    fn apply(&self, env: &PlanningContext<'_, '_>, assembly: &mut CodegenPlan) -> Result<()> {
        for edit in &self.edits {
            edit(env, assembly)?;
        }
        Ok(())
    }
}

struct Rules<'a>(&'a PlannerInput, std::cell::OnceCell<Result<Relations>>);

impl<'a> Rules<'a> {
    fn new(input: &'a PlannerInput) -> Self {
        Self(input, Default::default())
    }

    fn relations(&self) -> Result<&Relations> {
        self.1
            .get_or_init(|| Relations::new(self.0))
            .as_ref()
            .map_err(|e| error(e.to_string()))
    }
}

impl Rules<'_> {
    fn select(&self, scope: &Scope, include: &Predicate) -> Result<Rc<[usize]>> {
        let mut ids = Vec::new();
        for h in &self.0.holes {
            if let Origin::Rule { variant, .. } = h.origin {
                if scope.includes(variant) && include(self, &h.origin)? {
                    ids.push(variant);
                }
            }
        }
        if ids.is_empty() {
            return Err(error("schedule matches no rule variant in this scope"));
        }
        ids.sort_unstable();
        Ok(ids.into())
    }
}

impl Theory for Rules<'_> {
    type Goal = Scope;
    type Rule = Statement;
    type Artifact = Clauses;
    type Error = ExportError;

    fn premises(&self, scope: &Scope, step: &Statement) -> Result<Vec<Scope>> {
        match &step.0 {
            Operation::Sequence(n) => Ok(vec![scope.clone(); *n]),
            Operation::Focus(predicate) => {
                Ok(vec![Scope(Some(self.select(scope, predicate.as_ref())?))])
            }
            Operation::Leaf(_) => Ok(Vec::new()),
        }
    }

    fn conclude(&self, scope: &Scope, step: &Statement, children: Vec<Clauses>) -> Result<Clauses> {
        match &step.0 {
            Operation::Leaf(leaf) => Ok(vec![(scope.clone(), leaf.clone())]),
            Operation::Sequence(_) | Operation::Focus(_) => {
                Ok(children.into_iter().flatten().collect())
            }
        }
    }
}

/// Bind the program to this exact export. An empty schedule leaves even the
/// report identical to ordinary automatic planning.
pub fn check(input: &PlannerInput, program: &Program) -> Result<Schedule> {
    let policy =
        replay(&Rules::new(input), &Scope(None), program).map_err(|e| error(e.to_string()))?;
    bind(input, policy)
}

/// Rank complete implementations, not independently priced fragments. Keep
/// the winning derivation and its already materialized formula together.
pub fn search<C: PartialOrd>(
    input: &PlannerInput,
    evidence: &DatasetEvidence,
    profile: Option<&Profile>,
    space: Space,
    alternatives: impl IntoIterator<Item = Program>,
    mut price: impl FnMut(&PhysicalPlan) -> Result<C>,
) -> Result<Option<(Program, PhysicalPlan)>> {
    cq_schedule::select(&Rules::new(input), &Scope(None), alternatives, |policy| {
        let formula = bind(input, policy)?.plan(input, evidence, profile, space)?;
        Ok((price(&formula)?, formula))
    })
    .map_err(|e| error(e.to_string()))
}

fn bind(input: &PlannerInput, clauses: Clauses) -> Result<Schedule> {
    bind_with(input, clauses, |_| Ok(())).map(|(policy, ())| policy)
}

fn bind_with<T>(
    input: &PlannerInput,
    clauses: Clauses,
    specialize: impl FnOnce(&mut Decisions) -> Result<T>,
) -> Result<(Schedule, T)> {
    let rules = Rules::new(input);
    let mut facts = Decisions::new();
    for (scope, leaf) in &clauses {
        if let Action::Assert(assert) = leaf {
            assert(&rules, scope, &mut facts)?;
        }
    }
    let mut edits = Vec::new();
    let mut offers = Vec::new();
    for (scope, leaf) in clauses {
        match leaf {
            Action::Assert(_) => (),
            Action::Edit(prepare) => edits.push(prepare(input, scope.ids(&rules)?, &mut facts)?),
            Action::Offer(offer) => offer.link(&mut offers),
        }
    }
    let residualizer = specialize(&mut facts)?;
    // Requests.lower_exact: every domain contributes through the same
    // interface. The elaborator neither extracts nor interprets stock pins.
    let mut requests = facts.finish()?;
    requests.bind(input)?;
    let bound = !requests.is_empty() || !edits.is_empty() || !offers.is_empty();
    Ok((
        Schedule {
            input_hash: bound.then(|| input.input_hash.clone()),
            requests,
            offers,
            edits,
        },
        residualizer,
    ))
}

fn arguments(p: ParseStream) -> syn::Result<TokenStream> {
    if p.peek(syn::token::Paren) {
        let inner;
        syn::parenthesized!(inner in p);
        inner.parse()
    } else {
        Ok(TokenStream::new())
    }
}

fn projection(names: Names<'_>, args: TokenStream) -> Result<Statement> {
    match names.extension(args)? {
        Definition::Property(_, projection) => Ok(projection.clone()),
        Definition::Rule(_) => Err(error("expected a property with an input projection")),
    }
}
type Proposer = dyn Fn(&PlannerInput, &DatasetEvidence) -> Result<Vec<(String, Program)>>;

// A typed extension of a live decision, not a parameter product at the
// export boundary. Registration couples the downcasts to the domain index.
#[derive(Clone)]
struct Offer {
    domain: TypeId,
    append: Rc<dyn Fn(&PlannerInput, &dyn Any, &mut dyn Any) -> Result<()>>,
}

impl Offer {
    fn link(self, into: &mut Vec<Self>) {
        // Composing two programs linked in one environment must not run
        // the same producer twice. Distinct producers retain import order.
        if !into
            .iter()
            .any(|other| Rc::ptr_eq(&other.append, &self.append))
        {
            into.push(self);
        }
    }
}

impl Schedule {
    pub(super) fn offered<D: Domain>(
        &self,
        input: &PlannerInput,
        key: &D::Key,
    ) -> Result<Vec<D::Value>> {
        let mut values = Vec::new();
        for offer in &self.offers {
            if offer.domain == TypeId::of::<D>() {
                (offer.append)(input, key, &mut values)?;
            }
        }
        Ok(values)
    }
}

/// A proposer supplies program terms, not checked evidence or a cost.
/// Registration order is composition order for noncommuting edits.
#[derive(Default)]
pub struct Library(
    cq_schedule_graph::Library<Datalog>,
    Vec<(String, Box<Proposer>)>,
    Vec<Offer>,
);

impl std::ops::Deref for Library {
    type Target = cq_schedule_graph::Library<Datalog>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for Library {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl Library {
    pub fn define(
        &mut self,
        name: &str,
        make: impl Fn(Names<'_>, TokenStream) -> Result<Statement> + 'static,
    ) -> Result<()> {
        self.0.extend(name, Definition::Rule(Box::new(make)))
    }

    /// Register a property with an optional literal syntax and a projection
    /// on the original input. Both forms contribute ordinary constraints.
    pub fn property(
        &mut self,
        name: &str,
        literal: Option<fn(Names<'_>, TokenStream) -> Result<Statement>>,
        original: Statement,
    ) -> Result<()> {
        if !matches!(original.0, Operation::Leaf(Action::Assert(_))) {
            return Err(error("a projection must produce a constraint"));
        }
        self.0.extend(
            name,
            Definition::Property(
                literal.map(|parse| Box::new(parse) as Box<ParseRule>),
                original,
            ),
        )
    }

    /// Add candidates for a live compiler coordinate. The owner still
    /// checks eligibility and prices them under the same model as its own.
    pub fn offer<D: Domain>(
        &mut self,
        make: impl Fn(&PlannerInput, &D::Key) -> Result<Vec<D::Value>> + 'static,
    ) {
        self.2.push(Offer {
            domain: TypeId::of::<D>(),
            append: Rc::new(move |input, key, out| {
                let key = key.downcast_ref::<D::Key>().expect("typed offer key");
                let values = out
                    .downcast_mut::<Vec<D::Value>>()
                    .expect("typed offer values");
                let more = make(input, key)?;
                if values.is_empty() {
                    *values = more;
                } else {
                    values.extend(more);
                }
                Ok(())
            }),
        });
    }

    fn link_offers(&self, strategy: Strategy) -> Strategy {
        if self.2.is_empty() {
            return strategy;
        }
        let offers = self.2.clone();
        strategy.then(move |program| {
            let mut terms = Vec::with_capacity(offers.len() + 1);
            terms.push(program);
            terms.extend(
                offers
                    .iter()
                    .cloned()
                    .map(|offer| Program::leaf(Statement(Operation::Leaf(Action::Offer(offer))))),
            );
            Ok(sequence(terms))
        })
    }

    /// Install a finite, input-dependent parameter. An empty list means
    /// inapplicable (no site), not a failed implementation check.
    pub fn propose(
        &mut self,
        site: &str,
        alternatives: impl Fn(&PlannerInput, &DatasetEvidence) -> Result<Vec<(String, Program)>>
        + 'static,
    ) -> Result<()> {
        identifier(site)?;
        if self.1.iter().any(|(key, _)| key == site) {
            return Err(error(format!("duplicate proposal site `{site}`")));
        }
        self.1.push((site.into(), Box::new(alternatives)));
        Ok(())
    }

    /// Parameters.parameter + Parameters.subst: enumerate each installed
    /// family once; sequencing the terms does not run any of their passes.
    pub fn proposals(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        manual: Strategy,
    ) -> Result<Strategy> {
        let manual = self.link_offers(manual);
        if self.1.is_empty() {
            return Ok(manual);
        }
        let mut terms = Vec::with_capacity(1 + self.1.len());
        terms.push(manual);
        for (site, propose) in &self.1 {
            let alternatives = propose(input, evidence)?;
            if alternatives.is_empty() {
                continue;
            }
            let mut cases = Vec::with_capacity(alternatives.len());
            for (label, term) in alternatives {
                identifier(&label)?;
                cases.push((label, Strategy::generate(move || Ok(term.clone()))));
            }
            terms.push(Strategy::choose(site.clone(), cases).map_err(error)?);
        }
        Ok(if terms.len() == 1 {
            terms.pop().unwrap()
        } else {
            Expression::sequence(terms).then(|items| Ok(sequence(items)))
        })
    }

    /// Link an entire vocabulary or none of it. Empty prefix imports the
    /// words directly. A nonempty prefix creates a qualified namespace.
    pub fn install(&mut self, prefix: &str, package: Library) -> Result<()> {
        let mut proposals = package.1;
        for (site, _) in &mut proposals {
            if !prefix.is_empty() {
                *site = format!("{prefix}::{site}");
            }
            if self.1.iter().any(|(key, _)| key == site) {
                return Err(error(format!("duplicate proposal site `{site}`")));
            }
        }
        self.0.install(prefix, package.0)?;
        self.1.extend(proposals);
        self.2.extend(package.2);
        Ok(())
    }

    pub fn standard() -> Result<Self> {
        let mut lib = packages::core()?;
        lib.install("", packages::serial()?)?;
        lib.install("", packages::parallel()?)?;
        lib.install("", packages::device()?)?;
        Ok(lib)
    }

    pub fn parse(&self, source: &str) -> Result<Program> {
        self.strategy(source)?
            .constrain(Bindings::new())
            .map_err(error)?
            .replay(&Bindings::new())
            .map_err(|e| error(e.to_string()))
    }

    /// Parse once. Each proposal must still pass `check` and the target's
    /// materialization checks. A name alone never licenses a compiler pass.
    pub fn strategy(&self, source: &str) -> Result<Strategy> {
        (|p: ParseStream| self.block(p, 0, &[]))
            .parse_str(source)
            .map_err(Into::into)
    }

    pub(super) fn block(
        &self,
        p: ParseStream,
        depth: usize,
        outer: &Parameters,
    ) -> syn::Result<Strategy> {
        if depth > 64 {
            return Err(p.error("schedule nesting exceeds 64"));
        }
        let body = parameters(p, outer, |scope| self.statements(p, depth, scope))?;
        Ok(if depth == 0 {
            self.link_offers(body)
        } else {
            body
        })
    }

    fn statements(
        &self,
        p: ParseStream,
        depth: usize,
        scope: &Parameters,
    ) -> syn::Result<Strategy> {
        let mut children = Vec::new();
        while !p.is_empty() {
            if p.peek(Token![match]) {
                children.push(cases(p, scope, |body| self.block(body, depth + 1, scope))?);
                continue;
            }
            let span = p.span();
            let name = qualified(p)?;
            if name == "fn" {
                let chain = self.pass_pipeline(p, scope)?;
                children.push(Expression::generate(move || {
                    Ok(Derivation::leaf(chain.clone()))
                }));
                continue;
            }
            let make = match self.0.extension(&name)? {
                Some(Definition::Rule(make) | Definition::Property(Some(make), _)) => make,
                Some(Definition::Property(None, _)) => {
                    return Err(syn::Error::new(
                        span,
                        format!("`{name}` has no literal syntax"),
                    ));
                }
                None => {
                    return Err(syn::Error::new(
                        span,
                        format!("unknown schedule statement `{name}`"),
                    ));
                }
            };
            let op = make(self.names(&name, scope), arguments(p)?)
                .map_err(|e| syn::Error::new(span, format!("{name}: {e}")))?;
            children.push(if p.peek(syn::token::Brace) {
                let inner;
                syn::braced!(inner in p);
                if inner.is_empty() {
                    return Err(inner.error("empty schedule scope"));
                }
                self.block(&inner, depth + 1, scope)?
                    .then(move |body| Ok(body.under(op.clone())))
            } else {
                p.parse::<Token![;]>()?;
                Expression::generate(move || Ok(Derivation::leaf(op.clone())))
            });
        }
        Ok(Expression::sequence(children).then(|items| Ok(sequence(items))))
    }

    pub fn compile(&self, input: &PlannerInput, source: &str) -> Result<Schedule> {
        check(input, &self.parse(source)?)
    }
}
