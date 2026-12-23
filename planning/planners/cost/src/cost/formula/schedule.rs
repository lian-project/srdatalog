//! Offline Datalog interpretation of `cq_schedule`. A proof selects restrictions
//! and ordered refinements. Neither syntax nor checker is linked into a query.
use super::{
    CodegenPlan, MacroAssembly, MacroProgram, Origin, PhysicalPlan, PlannerInput, PlanningContext, Profile, Result, Space, Target, error,
};
use cq_cost_model::record::ExportError;
use cq_evidence::DatasetEvidence;
use cq_schedule::{
    Derivation, Theory,
    contract::Pass,
    policy::Residualize,
    replay,
    symbolic::{Bindings, Expression, Search},
};
use proc_macro2::TokenStream;
use std::{
    any::{Any, TypeId, type_name},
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
mod property;
pub use property::{RuleConstraints, RuleProperty};
pub(super) use orders::OrderSearch;
mod relations;
pub(super) use relations::Relations;

/// An open strategy can be produced directly in Rust, without the text reader.
pub type Program = Derivation<Statement>;
/// A typed family of derivations. Symbolic decisions are erased before
/// the inference rules run, not encoded as Datalog operations.
pub type Strategy = Expression<'static, Program, ExportError>;
type Predicate = dyn Fn(&Rules<'_>, &Origin) -> Result<bool>;
type Constraint = dyn Fn(&Rules<'_>, &Scope, &mut Decisions) -> Result<()>;
type Elaborate = dyn Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<Edit>;
type ParseRule = dyn Fn(Names<'_>, TokenStream) -> Result<Statement>;
type ParseEquality = dyn Fn(Names<'_>, ParseStream) -> Result<Statement>;
use cq_schedule_graph::{Host, Parameters, ValueTerm, cases, identifier, parameters, qualified};

/// The graph language knows nothing about Datalog constraints. This adapter
/// owns their accounting and supplies the additional statement forms.
pub struct Datalog;
/// Only the typed registration methods construct a property parser.
pub struct Definition(Word);

enum Word {
    Rule(Box<ParseRule>),
    Property {
        equality: Option<Box<ParseEquality>>,
        original: Option<Statement>,
    },
}
impl Host for Datalog {
    const RESERVED: &'static [&'static str] = &["require"];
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

/// An assembly edit sees the recording and bound requests, not prices or
/// candidate generators. The same edit can run after selection without
/// recreating a solver or keeping its borrowed proposals alive.
pub struct EditContext<'a> {
    pub input: &'a PlannerInput,
    requests: &'a Requests,
}

impl EditContext<'_> {
    pub fn request<T: Request>(&self) -> Option<&T> {
        self.requests.get()
    }
}

struct Edit {
    input: TypeId,
    name: &'static str,
    apply: Box<dyn Fn(&EditContext<'_>, &mut dyn Any) -> Result<()>>,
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

/// The same immutable export and lazy occurrence index for all packages.
/// Neither the selected scope nor the decision table is mutable by a reader.
#[derive(Clone, Copy)]
pub struct RuleSource<'a> {
    rules: &'a Rules<'a>,
}

impl<'a> RuleSource<'a> {
    pub fn input(self) -> &'a PlannerInput {
        self.rules.0
    }
}

impl Statement {
    pub fn focus(predicate: impl Fn(&Origin) -> bool + 'static) -> Self {
        Self::focus_with(move |_, origin| Ok(predicate(origin)))
    }

    /// Select origins inside the current scope. A lookup error is not a miss.
    pub fn focus_with(
        predicate: impl Fn(RuleSource<'_>, &Origin) -> Result<bool> + 'static,
    ) -> Self {
        Self(Operation::Focus(Rc::new(move |rules, origin| {
            predicate(RuleSource { rules }, origin)
        })))
    }

    /// A variant coordinate is supplied by the checker, not a text argument.
    pub fn constrain<D: Domain<Key = usize>>(value: D::Value) -> Self {
        Self::constrain_with::<D>(move |_, _| Ok(value.clone()))
    }

    /// Resolve the value once per selected variant. Only the interpreter
    /// chooses the assertion key and intersects it with previous assertions.
    pub fn constrain_with<D: Domain<Key = usize>>(
        read: impl Fn(RuleSource<'_>, usize) -> Result<D::Value> + 'static,
    ) -> Self {
        Self(Operation::Leaf(Action::Assert(Rc::new(
            move |rules, scope, facts| {
                for &id in scope.ids(rules)?.iter() {
                    facts.assert::<D>(id, read(RuleSource { rules }, id)?)?;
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

    /// Refine the assembly produced by `lower`, before the backend graph
    /// runs. The checker supplies the variant ids selected by this scope.
    pub fn edit<A: 'static>(
        edit: impl Fn(&EditContext<'_>, &[usize], &mut A) -> Result<()> + 'static,
    ) -> Self {
        let edit = Rc::new(edit);
        Self::edit_with(move |_, ids, _| {
            let edit = Rc::clone(&edit);
            Ok(move |env: &EditContext<'_>, assembly: &mut A| edit(env, &ids, assembly))
        })
    }

    /// Specialize an edit at link time against the solved decisions. Only
    /// the resulting typed function runs on the owned assembly after search.
    pub fn edit_with<A: 'static, E>(
        make: impl Fn(&PlannerInput, Rc<[usize]>, &mut Decisions) -> Result<E> + 'static,
    ) -> Self
    where
        E: Fn(&EditContext<'_>, &mut A) -> Result<()> + 'static,
    {
        Self(Operation::Leaf(Action::Edit(Rc::new(move |input, ids, facts| {
            let edit = make(input, ids, facts)?;
            Ok(Edit {
                input: TypeId::of::<A>(),
                name: type_name::<A>(),
                apply: Box::new(move |env, assembly| {
                    let assembly = assembly.downcast_mut::<A>().ok_or_else(|| {
                        error(format!("assembly edit requires input {}", type_name::<A>()))
                    })?;
                    edit(env, assembly)
                }),
            })
        }))))
    }

    pub fn pipeline(
        pass: Pass<
            cq_pipeline::Configuration,
            cq_pipeline::Configuration,
            RuleContext,
            ExportError,
        >,
    ) -> Self {
        Self::edit::<MacroAssembly>(move |env, ids, assembly| {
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
    edits: Vec<Edit>,
}

impl Schedule {
    /// Bind an already assembled set of typed requests without parsing text.
    pub fn from_requests(input: &PlannerInput, requests: Requests) -> Result<Self> {
        Self::bind(input, requests, Vec::new(), Vec::new())
    }

    fn bind(input: &PlannerInput, mut requests: Requests, offers: Vec<Offer>, edits: Vec<Edit>) -> Result<Self> {
        requests.bind(input)?;
        let bound = !requests.is_empty() || !edits.is_empty() || !offers.is_empty();
        Ok(Self { input_hash: bound.then(|| input.input_hash.clone()), requests, offers, edits })
    }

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
        self.check_input::<A>(input)?;
        let analysis = super::Analysis::new(super::Recording::new(input), evidence, profile, space);
        let (solution, output) = super::solve_with(
            &analysis.session(),
            super::Inputs::Linked(self),
            |env| {
                let mut artifact = lower(env)?;
                self.apply(input, &mut artifact)?;
                let output = transform(artifact)?;
                self.requests.check(&output)?;
                Ok(output)
            },
        )?;
        Ok((solution.report, output))
    }

    pub(super) fn check_output<T: 'static>(&self, output: &T) -> Result<()> {
        self.requests.check(output)
    }

    #[cfg(feature = "stock")]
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
        let analysis = super::Analysis::new(super::Recording::new(input), evidence, profile, space);
        self.prepare_in(&analysis.session(), compose)
    }

    pub(crate) fn prepare_in(
        &self,
        session: &super::Session<'_>,
        compose: impl FnOnce(&PlanningContext<'_, '_>) -> Result<CodegenPlan>,
    ) -> Result<MacroProgram> {
        let input = session.input();
        self.check_input::<MacroAssembly>(input)?;
        let (solution, assembly) = super::solve_with(session, super::Inputs::Linked(self), compose)?;
        let variants = solution.compiled.planned.storage.seminaive.variants.len();
        self.finish_macro(input, solution.report, variants, assembly)
    }

    pub(super) fn check_input<A: 'static>(&self, input: &PlannerInput) -> Result<()> {
        if self.input_hash.as_ref().is_some_and(|h| *h != input.input_hash) {
            return Err(error("tuning requires the matching input_hash"));
        }
        self.check_edits::<A>()
    }

    pub(super) fn apply(&self, input: &PlannerInput, artifact: &mut dyn Any) -> Result<()> {
        let context = EditContext { input, requests: &self.requests };
        for edit in &self.edits {
            (edit.apply)(&context, artifact)?;
        }
        Ok(())
    }

    pub(super) fn finish_macro(
        &self,
        input: &PlannerInput,
        report: cq_cost_model::AdviceReport,
        variants: usize,
        mut code: CodegenPlan,
    ) -> Result<MacroProgram> {
        self.apply(input, &mut code.assembly)?;
        self.requests.check(&code)?;
        self.encode(report, variants, code, self.input_hash.as_deref())
    }

    pub(super) fn encode(
        &self, report: cq_cost_model::AdviceReport, variants: usize,
        assembly: CodegenPlan, bound: Option<&str>,
    ) -> Result<MacroProgram> {
        let mut constraints = self.request::<super::PlanConstraints>().cloned().unwrap_or_default();
        if constraints.input_hash.is_none() {
            constraints.input_hash = bound.map(str::to_owned);
        }
        super::macro_plan(report, assembly, variants, constraints, &self.requests)
    }

    fn check_edits<A: 'static>(&self) -> Result<()> {
        if let Some(edit) = self.edits.iter().find(|edit| edit.input != TypeId::of::<A>()) {
            return Err(error(format!(
                "assembly edit requires input {}, got {}",
                edit.name,
                type_name::<A>()
            )));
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

/// Keep the resolved scopes, not the parent's derived plan or cost. Bind
/// the conjunction in a fresh decision table for every reached child.
pub(crate) struct Parent(Clauses);

impl Parent {
    pub(crate) fn check(input: &PlannerInput, program: &Program) -> Result<(Self, Schedule)> {
        let clauses = replay(&Rules::new(input), &Scope(None), program)
            .map_err(|e| error(e.to_string()))?;
        let schedule = bind(input, clauses.clone())?;
        Ok((Self(clauses), schedule))
    }

    pub(crate) fn refine(&self, input: &PlannerInput, child: &Program) -> Result<Schedule> {
        let extra = replay(&Rules::new(input), &Scope(None), child)
            .map_err(|e| error(e.to_string()))?;
        let mut clauses = Vec::with_capacity(self.0.len() + extra.len());
        clauses.extend_from_slice(&self.0);
        clauses.extend(extra);
        bind(input, clauses)
    }
}

/// Rank complete implementations, not independently priced fragments. Keep
/// the winning derivation and its already materialized formula together.
#[cfg(feature = "stock")]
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
    Ok((Schedule::bind(input, facts.finish()?, offers, edits)?, residualizer))
}

impl Statement {
    fn check_assertion(&self) -> Result<()> {
        if matches!(self.0, Operation::Leaf(Action::Assert(_))) {
            Ok(())
        } else {
            Err(error("a property must produce a constraint"))
        }
    }
}

fn property_index<K: syn::parse::Parse>(p: ParseStream) -> syn::Result<K> {
    let key;
    syn::parenthesized!(key in p);
    let index = key.parse()?;
    if !key.is_empty() {
        return Err(key.error("expected one property index"));
    }
    Ok(index)
}

fn reference_list<A: syn::parse::Parse>(p: ParseStream) -> syn::Result<Vec<A>> {
    p.parse::<Token![==]>()?;
    let list;
    syn::bracketed!(list in p);
    let items = list.parse_terminated(A::parse, Token![,])?;
    p.parse::<Token![;]>()?;
    Ok(items.into_iter().collect())
}

fn equality_rhs(p: ParseStream) -> syn::Result<ValueTerm> {
    p.parse::<Token![==]>()?;
    let term = p.parse()?;
    p.parse::<Token![;]>()?;
    Ok(term)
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

/// Resolve a registered input projection in the calling package's namespace.
pub fn projection(names: Names<'_>, args: TokenStream) -> Result<Statement> {
    match &names.extension(args)?.0 {
        Word::Property { original: Some(projection), .. } => Ok(projection.clone()),
        _ => Err(error("expected a property with an input projection")),
    }
}
type Arms = Vec<(String, Program)>;

enum Proposer {
    Input(Box<dyn Fn(&PlannerInput, &DatasetEvidence) -> Result<Arms>>),
    Solution(Box<dyn Fn(&PlanningContext<'_, '_>) -> Result<Arms>>),
}

// Both stages introduce the same finite, named parameters. An inapplicable
// family adds no site; a malformed family is never an empty search.
fn family(site: &str, arms: Arms) -> Result<Option<Strategy>> {
    if arms.is_empty() {
        return Ok(None);
    }
    let mut cases = Vec::with_capacity(arms.len());
    for (label, term) in arms {
        identifier(&label)?;
        cases.push((label, Strategy::generate(move || Ok(term.clone()))));
    }
    Strategy::choose(site.into(), cases).map(Some).map_err(error)
}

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
    Vec<(String, Proposer)>,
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
        self.0.extend(name, Definition(Word::Rule(Box::new(make))))
    }

    /// `require name == term;` checks the RHS at the property's value type.
    /// Only constraints, never edits or selectors, can implement an equality.
    pub fn property<T: Clone + 'static>(
        &mut self,
        name: &str,
        original: Option<Statement>,
        bind: impl Fn(T) -> Result<Statement> + 'static,
    ) -> Result<()> {
        self.register_property(name, original, Some(Box::new(move |names, p| {
            bind(names.evaluate_term(equality_rhs(p)?)?)
        })))
    }

    /// The key denotes a source coordinate, not a value in the package.
    pub fn indexed_property<K: syn::parse::Parse, T: Clone + 'static>(
        &mut self,
        name: &str,
        bind: impl Fn(K, T) -> Result<Statement> + 'static,
    ) -> Result<()> {
        self.register_property(name, None, Some(Box::new(move |names, p| {
            bind(property_index(p)?, names.evaluate_term(equality_rhs(p)?)?)
        })))
    }

    /// Ordered source references are resolved in the selected rule, not
    /// by lexical lookup of constants. The package supplies the atom type.
    pub fn list_property<A: syn::parse::Parse>(
        &mut self,
        name: &str,
        original: Option<Statement>,
        bind: impl Fn(Vec<A>) -> Result<Statement> + 'static,
    ) -> Result<()> {
        self.register_property(name, original, Some(Box::new(move |_, p| {
            bind(reference_list(p)?)
        })))
    }

    pub fn projection(&mut self, name: &str, original: Statement) -> Result<()> {
        self.register_property(name, Some(original), None)
    }

    fn register_property(
        &mut self,
        name: &str,
        original: Option<Statement>,
        equality: Option<Box<ParseEquality>>,
    ) -> Result<()> {
        if let Some(projection) = &original {
            projection.check_assertion()?;
        }
        self.0.extend(name, Definition(Word::Property { equality, original }))
    }

    fn requirement(&self, p: ParseStream, scope: &Parameters) -> syn::Result<Statement> {
        let span = p.span();
        let property = qualified(p)?;
        let Some(Definition(Word::Property { equality: Some(parse), .. })) =
            self.0.extension(&property)?
        else {
            return Err(syn::Error::new(
                span, format!("expected a property accepting equality, found `{property}`"),
            ));
        };
        // A requirement elaborates to a scoped assertion, never a generator.
        // bind_with intersects these assertions before specializing any edit.
        let op = parse(self.names(&property, scope), p)
            .map_err(|e| syn::Error::new(span, format!("{property}: {e}")))?;
        op.check_assertion().map_err(|e| syn::Error::new(span, e))?;
        Ok(op)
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
        self.register_site(site, Proposer::Input(Box::new(alternatives)))
    }

    /// Generate additional schedule constraints from the solved parent.
    /// All refiners observe that same parent, not each other's choices.
    /// Each nonempty family contributes one site to the enclosing search.
    /// The parent is not an alternative unless a family offers identity.
    pub fn refine(
        &mut self,
        site: &str,
        alternatives: impl Fn(&PlanningContext<'_, '_>) -> Result<Vec<(String, Program)>> + 'static,
    ) -> Result<()> {
        self.register_site(site, Proposer::Solution(Box::new(alternatives)))
    }

    fn register_site(&mut self, site: &str, proposer: Proposer) -> Result<()> {
        identifier(site)?;
        if self.1.iter().any(|(key, _)| key == site) {
            return Err(error(format!("duplicate proposal site `{site}`")));
        }
        self.1.push((site.into(), proposer));
        Ok(())
    }

    /// The static prefix only. `selection::candidates` also binds refinements
    /// whose domains are not known until this prefix has a solution.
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
            if let Proposer::Input(make) = propose {
                if let Some(term) = family(site, make(input, evidence)?)? {
                    terms.push(term);
                }
            }
        }
        Ok(if terms.len() == 1 {
            terms.pop().unwrap()
        } else {
            Expression::sequence(terms).then(|items| Ok(sequence(items)))
        })
    }

    pub(crate) fn has_refinements(&self) -> bool {
        self.1.iter().any(|(_, p)| matches!(p, Proposer::Solution(_)))
    }

    pub(crate) fn refinements(
        &self,
        session: &super::Session<'_>,
        parent: &Schedule,
    ) -> Result<Option<Search<'static, Program, ExportError>>> {
        // Only owned terms escape the discovery solve. Do not price the
        // parent, run assembly edits, or pass its report to a child solver.
        let (_, terms) = super::solve_with(
            session, super::Inputs::Linked(parent), |env| {
                Ok(self.refinement_terms(env))
            },
        )?;
        Ok(match terms {
            Ok(children) => children.map(Search::from),
            Err(e) => Some(Search::invalid(e.0)),
        })
    }

    fn refinement_terms(&self, env: &PlanningContext<'_, '_>) -> Result<Option<Strategy>> {
        let mut terms = Vec::new();
        for (site, proposer) in &self.1 {
            if let Proposer::Solution(make) = proposer {
                if let Some(term) = family(site, make(env)?)? {
                    terms.push(term);
                }
            }
        }
        Ok(match terms.len() {
            0 => None,
            1 => terms.pop(),
            _ => Some(Expression::sequence(terms).then(|xs| Ok(sequence(xs)))),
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
            if name == "require" {
                let op = self.requirement(p, scope)?;
                children.push(Expression::generate(move || Ok(Derivation::leaf(op.clone()))));
                continue;
            }
            let make = match self.0.extension(&name)? {
                Some(Definition(Word::Rule(make))) => make,
                Some(Definition(Word::Property { .. })) => {
                    return Err(syn::Error::new(
                        span, format!("`{name}` is a property, not a statement; use `require` or `original`"),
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
