//! Compiler input is a solved plan, never a partially filled macro configuration.
//! The stock operations are ordinary library entries, not syntax. A compiler
//! can add intermediate representations without changing the interpreter.
use crate::cost::{OrderPolicy, Recording as Export, advice::Production};

use super::{
    CodegenPlan, LoweringContext, PhysicalPlan, PlanningContext, Result, error, round,
    schedule::{Library, Schedule, Strategy, packages},
};
use cq_cost_model::record::{ExportError, PlannerInput};
use cq_schedule::symbolic::{Completed, Scope, Search};
use cq_schedule_graph::{Backend, CheckedProgram};
use std::{
    any::{Any, TypeId},
    borrow::Borrow,
    collections::BTreeSet,
    rc::Rc,
};
use syn::parse::{ParseStream, Parser};

#[cfg(feature = "stock")]
mod stock;
#[cfg(feature = "stock")]
pub use stock::*;

/// Validated graph export. Reconstructing the authored Round is one
/// implementation of the replay obligation, not a law of all providers.
pub struct Incumbent<'a>(&'a PlannerInput, Option<&'a Production>);

impl<'a> Incumbent<'a> {
    pub fn input(&self) -> &'a PlannerInput { self.0 }

    pub fn reconstruct(
        self,
        compare: impl FnOnce(&round::Program, &round::Program) -> Result<()>,
    ) -> Result<()> {
        crate::cost::advice::check_incumbent(self.0, self.1, compare)
    }
}

/// A compiler supplies both ends of a typed graph. Only selection and
/// validation see planning facts. The graph gets `Rc<Plan>` and must return
/// a `Program` implementing that exact decision, without retaining it.
///
/// `Contracts.v:checked` also requires a local preservation law. Rust checks
/// acceptance, not that law: the provider must justify its representation
/// and emitter, and must not mutate the shared decision through interior state.
pub trait Provider: for<'a> Backend<Context<'a> = LoweringContext<'a>, Error = ExportError> {
    /// Check compatibility before any input-dependent proposal or selection.
    fn check_input(input: &PlannerInput) -> Result<()>;
    /// Name of this provider's optional top-level function definition.
    const ENTRY: &'static str = "backend";

    /// Joint search must not discard graph-only transformations. Providers
    /// with a distinct physical representation must reconstruct and check it
    /// against the entire recording, not just the logical source.
    fn check_incumbent(record: Incumbent<'_>) -> Result<()>;

    fn select(env: &PlanningContext<'_, '_>) -> Result<Self::Plan>;
    /// The optional macro front end asks the provider for named families.
    /// The ordinal is a secondary preference, not a cross-machine time.
    /// Private objectives and packets can use `PlanSearch` directly.
    fn alternatives<'s>(
        _env: &'s PlanningContext<'_, '_>, _sites: &'s Exploration,
    ) -> Result<Search<'s, (Self::Plan, usize), ExportError>> {
        Err(error("this provider has no registered physical families"))
    }
    fn validate(env: &PlanningContext<'_, '_>, plan: &Self::Plan) -> Result<()>;
}

/// The provider identity matters even when two validators use the same
/// payload type. Neither another validator nor another solution may vouch
/// for a plan passed to a compiled graph.
pub struct Resolved {
    solution: Rc<()>,
    provider: TypeId,
    plan: Rc<dyn Any>,
}

impl Resolved {
    /// Supply a decision directly, subject to the provider's full contract.
    pub fn new<P: Provider>(env: &PlanningContext<'_, '_>, plan: P::Plan) -> Result<Self> {
        Self::resolve::<P>(env, |_| Ok(plan))
    }

    fn resolve<P: Provider>(
        env: &PlanningContext<'_, '_>,
        select: impl FnOnce(&PlanningContext<'_, '_>) -> Result<P::Plan>,
    ) -> Result<Self> {
        P::check_input(env.input)?;
        let plan = select(env)?;
        P::validate(env, &plan)?;
        Ok(Self {
            solution: Rc::clone(&env.solution),
            provider: TypeId::of::<P>(),
            plan: Rc::new(plan),
        })
    }

    fn require_provider<P: Provider>(&self) -> Result<()> {
        if self.provider != TypeId::of::<P>() {
            return Err(error("physical plan belongs to another compiler provider"));
        }
        Ok(())
    }

    pub fn plan<P: Provider>(&self) -> Result<&P::Plan> {
        self.require_provider::<P>()?;
        Ok(self.plan.downcast_ref().expect("checked provider plan"))
    }

    fn into_shared<P: Provider>(self) -> Result<Rc<P::Plan>> {
        self.require_provider::<P>()?;
        Ok(self.plan.downcast().expect("checked provider plan"))
    }

    pub fn into_plan<P: Provider>(self) -> Result<P::Plan> {
        Rc::try_unwrap(self.into_shared::<P>()?).map_err(|_| error("selected plan is shared"))
    }
}

/// Requested coordinates are provider names, not grammar productions.
/// Each reached solver validates its own namespace, independently of pins.
#[derive(Default)]
pub struct Exploration(BTreeSet<String>);

impl Exploration {
    pub fn request(&mut self, name: String) -> Result<()> {
        if name.is_empty() || name.contains('=') || !self.0.insert(name.clone()) {
            return Err(error(format!("empty, invalid or duplicate physical site `{name}`")));
        }
        Ok(())
    }

    pub fn is_empty(&self) -> bool { self.0.is_empty() }

    pub fn site(&self, name: String) -> Option<String> {
        self.0.contains(&name).then_some(name)
    }

    pub fn validate(&self, mut accepts: impl FnMut(&str) -> bool) -> Result<()> {
        for name in &self.0 {
            if !accepts(name) {
                return Err(error(format!("unknown physical site `{name}`")));
            }
        }
        Ok(())
    }
}

type Select = fn(&PlanningContext<'_, '_>) -> Result<Resolved>;
type Families = for<'s> fn(&'s PlanningContext<'_, '_>, &'s Exploration)
    -> Result<Search<'s, (Resolved, usize), ExportError>>;
type Lower<O> = dyn Fn(&LoweringContext<'_>, Resolved) -> Result<O>;
// Erase a checked packet only after pairing it with its own consuming
// emitter. Neither a raw plan nor an unchecked packet can be substituted.
type Emit<O> = Box<dyn FnOnce(&LoweringContext<'_>) -> Result<O>>;
type Explore<O> = dyn Fn(Resolved) -> Result<Search<'static, Emit<O>, ExportError>>;

enum Implementation<O> {
    Fixed(Box<Lower<O>>),
    Search(BackendSearch<O>),
}

pub(crate) struct BackendSearch<O> {
    sites: Exploration,
    families: Families,
    explore: Box<Explore<O>>,
}

/// Erase private graph ports, but never the public result type.
pub struct Registration<O> {
    check_input: fn(&PlannerInput) -> Result<()>,
    check_incumbent: fn(Incumbent<'_>) -> Result<()>,
    graph: &'static str,
    entry: &'static str,
    select: Select,
    families: Families,
    compile: fn(&Library, &str) -> Result<Box<Lower<O>>>,
    search: fn(&Library, &str) -> Result<Box<Explore<O>>>,
}

// Registration contains only function pointers and names, even for linear O.
impl<O> Copy for Registration<O> {}
impl<O> Clone for Registration<O> {
    fn clone(&self) -> Self { *self }
}

impl<O> Registration<O> {
    fn check_record(&self, record: &Export<'_>) -> Result<()> {
        let program = record.validate()?;
        (self.check_input)(record.input())?;
        (self.check_incumbent)(Incumbent(record.input(), program))
    }
}

pub fn register<P: Provider>() -> Registration<P::Output> {
    Registration {
        check_input: P::check_input,
        check_incumbent: P::check_incumbent,
        graph: P::GRAPH,
        entry: P::ENTRY,
        select: |env| Resolved::resolve::<P>(env, P::select),
        families: |env, sites| {
            if sites.is_empty() {
                return Ok(Search::pure((Resolved::resolve::<P>(env, P::select)?, 0)));
            }
            P::check_input(env.input)?;
            Ok(P::alternatives(env, sites)?.then(|(plan, rank)| {
                Ok((Resolved::new::<P>(env, plan)?, rank))
            }))
        },
        search: |lib, source| {
            let explore = lib.search_backend::<P>(source)?;
            Ok(Box::new(move |plan| {
                Ok(explore(plan.into_shared::<P>()?).then(|packet| {
                    let emit: Emit<P::Output> = Box::new(move |cx| packet.emit(cx));
                    Ok(emit)
                }))
            }))
        },
        compile: |lib, source| {
            // Elaboration.v:elaborate checks nominal connectivity, not a
            // semantic law. Fix both ports before erasing the graph's type.
            let lower = lib.compile_backend::<P>(source)?;
            Ok(Box::new(move |env: &LoweringContext<'_>, selected: Resolved| {
                lower(env, selected.into_shared::<P>()?)
            }))
        },
    }
}

/// One macro backend's additions to the common Datalog vocabulary.
/// Keep constructors lazy: compiling a fixed graph needs neither rule
/// definitions nor renderers, and planning never needs the printer.
#[derive(Clone, Copy)]
pub struct Package {
    pub provider: Registration<CodegenPlan>,
    pub rules: fn() -> Result<Library>,
    pub operations: fn() -> Result<Library>,
    pub print: fn(&mut printer::Printer<'_>),
}

impl Package {
    pub fn link(self, source: &str, sites: Exploration)
        -> Result<(Library, Compiler<CodegenPlan>, Strategy)>
    {
        let mut rules = packages::core()?;
        rules.install("", (self.rules)()?)?;
        let (compiler, strategy) = parse_exploring(
            self.provider, source, &rules, &(self.operations)()?, sites,
        )?;
        Ok((rules, compiler, strategy))
    }

    pub fn schedule(self, input: &PlannerInput, plan: &PhysicalPlan) -> Result<String> {
        (self.provider.check_input)(input)?;
        let mut writer = printer::Printer::default();
        printer::core(&mut writer);
        (self.print)(&mut writer);
        writer.render(input, plan)
    }
}

pub fn graph<O>(provider: impl Into<Registration<O>>) -> &'static str {
    provider.into().graph
}

/// A compiled graph can be reused across compatible recordings.
pub struct Compiler<O> {
    provider: Registration<O>,
    implementation: Implementation<O>,
}

impl<O> Compiler<O> {
    pub fn new(provider: impl Into<Registration<O>>, lib: &Library, source: &str) -> Result<Self> {
        let provider = provider.into();
        Ok(Self {
            provider,
            implementation: Implementation::Fixed((provider.compile)(lib, source)?),
        })
    }

    pub fn check_incumbent(&self, input: &PlannerInput) -> Result<()> {
        self.check_record(&Export::new(input))
    }

    pub(crate) fn check_record(&self, record: &Export<'_>) -> Result<()> {
        self.provider.check_record(record)
    }

    pub fn select(&self, env: &PlanningContext<'_, '_>) -> Result<Resolved> {
        (self.provider.select)(env)
    }

    pub fn lower(&self, env: &LoweringContext<'_>, selected: Resolved) -> Result<O> {
        if !Rc::ptr_eq(env.solution, &selected.solution) {
            return Err(error("physical plan belongs to another solved program"));
        }
        match &self.implementation {
            Implementation::Fixed(lower) => lower(env, selected),
            Implementation::Search(_) => Err(error("backend choices require a search or replay")),
        }
    }

    pub(crate) fn alternatives(&self) -> Option<&BackendSearch<O>> {
        match &self.implementation {
            Implementation::Fixed(_) => None,
            Implementation::Search(search) => Some(search),
        }
    }

    pub fn compose(&self, env: &PlanningContext<'_, '_>) -> Result<O> {
        env.compose(self.provider.select, |cx, plan| self.lower(cx, plan))
    }
}

struct Frame<I, T> {
    input: I,
    solution: super::Solution,
    checks: T,
}

impl<I: Borrow<PlannerInput>, T> Frame<I, T> {
    fn lowering(&self) -> LoweringContext<'_> {
        let input = self.input.borrow();
        LoweringContext {
            source: &input.source,
            target: input.configuration.target,
            recorded: &self.solution.recorded,
            planned: &self.solution.compiled.planned,
            orders: &self.solution.compiled.orders,
            solution: &self.solution.identity,
        }
    }

    fn take(frame: Rc<Self>) -> Result<Self> {
        Rc::try_unwrap(frame).map_err(|_| error("backend alternatives are still live"))
    }
}

/// Unlike a typed provider, the macro adapter edits the emitted assembly.
/// Keep those edits and output checks with the solved input until selection.
pub(crate) struct MacroCandidate<I> {
    frame: Rc<Frame<I, Rc<Schedule>>>,
    emit: Emit<CodegenPlan>,
    preference: usize,
}

impl<I: Borrow<PlannerInput>> MacroCandidate<I> {
    pub(crate) fn score(&self) -> (&cq_cost_model::AdviceReport, usize) {
        (&self.frame.solution.report, self.preference)
    }

    pub(crate) fn finish(self) -> Result<super::MacroProgram> {
        let frame = Frame::take(self.frame)?;
        let assembly = (self.emit)(&frame.lowering())?;
        let variants = frame.solution.compiled.planned.storage.seminaive.variants.len();
        frame.checks.finish_macro(frame.input.borrow(), frame.solution.report, variants, assembly)
    }
}

impl BackendSearch<CodegenPlan> {
    pub(crate) fn plans<'a, I: Borrow<PlannerInput> + Clone + 'a>(
        &'a self,
        input: I,
        session: &'a super::Session<'_>,
        rules: &'a Library,
        manual: Strategy,
    ) -> Result<Search<'a, MacroCandidate<I>, ExportError>> {
        // Borrow a single recording or share an owned export by Rc. Bind
        // once per term, not once per graph leaf. The only way to construct
        // the frame and packet is from this same call to the solver.
        let terms = crate::selection::in_session(
            session, rules, manual, move |term| {
                term.check_input::<super::MacroAssembly>(session.input())?;
                let input = input.clone();
                Ok(Search::scoped(move |scope| {
                    let term = Rc::new(term);
                    let inputs = super::Inputs::Linked(&term);
                    let policy = term.request::<super::schedule::OrderSearch>().and_then(|s| s.policy());
                    let solver = match super::solver(session, &inputs) {
                        Ok(solver) => solver,
                        Err(e) => return scope.run(Search::lift(Err(e))),
                    };
                    solve_scoped(&solver, policy, scope, |solution, proposals, scope| {
                        let frame = Rc::new(Frame { input: input.clone(), solution, checks: Rc::clone(&term) });
                        let env = frame.solution.context(frame.input.borrow(),
                            super::Inputs::Linked(&frame.checks), proposals);
                        let plans = match (self.families)(&env, &self.sites) {
                            Ok(tree) => tree,
                            Err(e) => return scope.run(Search::invalid(e.0)),
                        };
                        scope.run(plans.bind(|(plan, preference)| {
                            let frame = Rc::clone(&frame);
                            match (self.explore)(plan) {
                                Ok(packets) => packets.then(move |emit| Ok(MacroCandidate {
                                    frame: Rc::clone(&frame), emit, preference,
                                })),
                                Err(e) => Search::lift(Err(e)),
                            }
                        }))
                    })
                }))
            },
        )?;
        Ok(terms.bind(|packets| packets))
    }
}

// The solver lends proposals only to its success continuation. Transfer
// the scope exactly once, either there or on setup error. Both the typed
// and macro front ends thus share one valuation across physical choices.
fn solve_scoped<'s, T>(
    solver: &super::Solver<'_>, policy: Option<&dyn OrderPolicy>,
    scope: Scope<'s, T, ExportError>,
    run: impl FnOnce(super::Solution, &super::Proposals<'_>, Scope<'s, T, ExportError>)
        -> Completed<'s, ExportError>,
) -> Completed<'s, ExportError> {
    let mut pending = Some(scope);
    match super::solve_using(solver, policy, |solution, proposals| {
        Ok(run(solution, proposals, pending.take().unwrap()))
    }) {
        Ok(done) => done,
        Err(e) => pending.unwrap().run(Search::lift(Err(e))),
    }
}

// Preserve the entire application recording while lending just the
// relational projection to the Datalog solver. No Clone bound on R.
struct Recording<R>(Rc<R>);

impl<R: Borrow<PlannerInput>> Borrow<PlannerInput> for Recording<R> {
    fn borrow(&self) -> &PlannerInput { self.0.as_ref().borrow() }
}

impl<R> Clone for Recording<R> {
    fn clone(&self) -> Self { Self(Rc::clone(&self.0)) }
}

type CheckedFrame<R> = Rc<Frame<Recording<R>, Rc<Schedule>>>;

/// A complete, priced-as-one candidate. Its recorded and planned programs
/// cannot be swapped for another solution when the winner is emitted.
pub struct Candidate<P: Provider, R = PlannerInput> {
    frame: CheckedFrame<R>,
    packet: CheckedProgram<P>,
}

impl<P: Provider, R: Borrow<PlannerInput>> Candidate<P, R> {
    pub fn recording(&self) -> &R { &self.frame.input.0 }

    pub fn report(&self) -> &cq_cost_model::AdviceReport {
        &self.frame.solution.report
    }

    pub fn plan(&self) -> &P::Plan {
        self.packet.plan()
    }

    pub fn program(&self) -> &P::Program {
        self.packet.program()
    }

    /// Return the original recording, solver evidence and checked output to
    /// the application's report encoder. Never serialize a stock projection
    /// in place of the identity of a richer input.
    pub fn emit_with<O>(
        self, encode: impl FnOnce(R, cq_cost_model::AdviceReport, P::Output) -> Result<O>,
    ) -> Result<O> {
        let frame = Frame::take(self.frame)?;
        let output = self.packet.emit(&frame.lowering())?;
        frame.checks.check_output(&output)?;
        let record = Rc::try_unwrap(frame.input.0)
            .map_err(|_| error("recording is still shared after selection"))?;
        encode(record, frame.solution.report, output)
    }
}

impl<P: Provider> Candidate<P> {
    pub fn emit(self) -> Result<(cq_cost_model::AdviceReport, P::Output)> {
        self.emit_with(|_, report, output| Ok((report, output)))
    }
}

impl<P: Provider<Output = CodegenPlan>> Candidate<P> {
    /// Encode the complete macro ABI, including variant routes which do
    /// not live in `MacroAssembly::program` until residualization. The typed
    /// search already applied its edits before validating the physical plan.
    pub fn emit_macro(self) -> Result<PhysicalPlan> {
        use cq_schedule::policy::Residualize;
        let variants = self.frame.solution.compiled.planned.storage.seminaive.variants.len();
        let checks = Rc::clone(&self.frame.checks);
        self.emit_with(|record, report, code| {
            checks.encode(report, variants, code, Some(&record.input_hash))?
                .residualize()
        })
    }
}

type Plans<'a, R, A> = dyn for<'s> Fn(&'s R, &'s PlanningContext<'_, '_>)
    -> Result<Search<'s, A, ExportError>> + 'a;

/// A linked backend with a replaceable physical plan generator. The generator
/// sees the solved order, not pins on later graph choices or the price.
pub struct PlanSearch<'a, P: Provider, R = PlannerInput> {
    plans: Box<Plans<'a, R, P::Plan>>,
    validate: Option<fn(&R, &P::Plan) -> Result<()>>,
    compile: Box<dyn Fn(Rc<P::Plan>) -> Search<'static, CheckedProgram<P>, ExportError>>,
}

impl<'a, P: Provider> PlanSearch<'a, P> {
    /// Without an explicit generator retain the provider's local selection.
    pub fn new(operations: &Library, graph: &str) -> Result<Self> {
        Ok(Self {
            plans: Box::new(|_, env| Ok(Search::lift(P::select(env)))),
            validate: None,
            compile: Box::new(operations.search_backend::<P>(graph)?),
        })
    }

    /// A family can borrow the model. Only the selected solution, checked
    /// physical decision and implementing packet escape the search.
    pub fn with_plans(
        mut self,
        generate: impl for<'s> Fn(&'s PlanningContext<'_, '_>)
            -> Result<Search<'s, P::Plan, ExportError>> + 'a,
    ) -> Self {
        self.plans = Box::new(move |_, env| generate(env));
        self
    }
}

impl<'a, P: Provider, R: Borrow<PlannerInput> + 'a> PlanSearch<'a, P, R> {
    /// The decoder must check the private wire format before yielding R.
    /// `Borrow` supplies a stable checked Datalog projection; this adapter
    /// retains R, including any private facts not present in that projection.
    /// Check private plan invariants *after* schedule edits, before lowering.
    pub fn from_records(
        operations: &Library,
        graph: &str,
        generate: impl for<'s> Fn(&'s R, &'s PlanningContext<'_, '_>)
            -> Result<Search<'s, P::Plan, ExportError>> + 'a,
        validate: fn(&R, &P::Plan) -> Result<()>,
    ) -> Result<Self> {
        Ok(Self {
            plans: Box::new(generate), validate: Some(validate),
            compile: Box::new(operations.search_backend::<P>(graph)?),
        })
    }

    pub fn search<'b>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        self.search_by(inputs, evidence, profile, space, rules, manual, |solver, input, term, scope| {
            let policy = term.request::<super::schedule::OrderSearch>().and_then(|s| s.policy());
            self.physical(solver, input, term, policy, scope)
        })
    }

    /// Generate policies before selecting any order. Policies share initial
    /// evidence but not exclusions or prices; revaluation reruns only the
    /// reached policy. Two owners of the same policy slot are a conflict.
    pub fn search_orders<'b, A: OrderPolicy>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
        generate: impl for<'s> Fn(&'s cq_cost_model::Model<'_>, &'s Schedule)
            -> Result<Search<'s, A, ExportError>> + 'b,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        self.search_by(inputs, evidence, profile, space, rules, manual, move |solver, input, term, scope| {
            if term.request::<super::schedule::OrderSearch>().is_some() {
                return scope.run(Search::lift(Err(error("conflicting order policies"))));
            }
            let policies = match generate(&solver.initial.model, term) {
                Ok(tree) => tree,
                Err(e) => return scope.run(Search::invalid(e.0)),
            };
            // PolicySearch.shared_exact: never feed a policy its sibling's
            // exclusions, charges or valuation.
            scope.run(policies.bind(|policy| match policy.validate(input.borrow()) {
                Err(e) => Search::lift(Err(e)),
                Ok(()) => Search::scoped(move |branch| {
                    self.physical(solver, input, term, Some(&policy), branch)
                }),
            }))
        })
    }

    fn search_by<'b>(
        &'b self,
        inputs: Search<'b, R, ExportError>,
        evidence: &'b cq_evidence::DatasetEvidence,
        profile: Option<&'b super::Profile>,
        space: super::Space,
        rules: &'b Library,
        manual: Strategy,
        resolve: impl for<'s> Fn(
            &super::Solver<'_>, &Recording<R>, &Rc<Schedule>, Scope<'s, Candidate<P, R>, ExportError>,
        ) -> Completed<'s, ExportError> + 'b,
    ) -> Search<'b, Candidate<P, R>, ExportError> {
        let manual = manual.reusable();
        let provider = register::<P>();
        let resolve = Rc::new(resolve);
        inputs.bind(move |input| {
            let resolve = Rc::clone(&resolve);
            let manual = manual();
            Search::scoped(move |scope| {
                let input = Recording(Rc::new(input));
                let record = Export::new(input.borrow());
                if let Err(e) = provider.check_record(&record) {
                    return scope.run(Search::invalid(e.0));
                }
                let analysis = super::Analysis::new(record, evidence, profile, space);
                let session = analysis.session();
                let terms = crate::selection::in_session(&session, rules, manual, |term| {
                    term.check_input::<P::Plan>(session.input())?;
                    let (session, input, resolve) = (&session, &input, &resolve);
                    Ok(Search::scoped(move |scope| {
                        let term = Rc::new(term);
                        let inputs = super::Inputs::Linked(&term);
                        match super::solver(session, &inputs) {
                            Err(e) => scope.run(Search::lift(Err(e))),
                            Ok(solver) => resolve(&solver, input, &term, scope),
                        }
                    }))
                });
                scope.run(match terms {
                    Ok(terms) => terms.bind(|plans| plans),
                    Err(e) => Search::invalid(e.0),
                })
            })
        })
    }

    fn physical<'s>(
        &self,
        solver: &super::Solver<'_>,
        input: &Recording<R>,
        term: &Rc<Schedule>,
        policy: Option<&dyn OrderPolicy>,
        scope: Scope<'s, Candidate<P, R>, ExportError>,
    ) -> Completed<'s, ExportError> {
        solve_scoped(solver, policy, scope, |solution, proposals, scope| {
            let frame = Rc::new(Frame {
                input: input.clone(), solution, checks: Rc::clone(term),
            });
            let env = frame.solution.context(input.borrow(), super::Inputs::Linked(term), proposals);
            let plans = match (self.plans)(&input.0, &env) {
                Ok(plans) => plans,
                Err(e) => Search::invalid(e.0),
            };
            // Backend.alternatives_exact: edits and validation apply to
            // every reached physical plan, before branching on the graph.
            let checked = plans.then(|mut plan| {
                term.apply(input.borrow(), &mut plan)?;
                P::validate(&env, &plan)?;
                if let Some(validate) = self.validate {
                    validate(&input.0, &plan)?;
                }
                Ok(Rc::new(plan))
            });
            let candidates = checked.bind(|plan| (self.compile)(plan)
                .then(|packet| Ok(Candidate { frame: Rc::clone(&frame), packet })));
            scope.run(candidates)
        })
    }
}

/// Link application-supplied vocabularies without extending the parser.
/// The rule and whole-program scopes have independent operation tables.
pub fn parse_with<O>(
    provider: impl Into<Registration<O>>,
    source: &str,
    rules: &Library,
    operations: &Library,
) -> Result<(Compiler<O>, Strategy)> {
    parse_exploring(provider, source, rules, operations, Exploration::default())
}

/// Physical decisions use the same continuation as a graph strategy, even
/// when the author supplied only one graph or omitted the default graph.
pub fn parse_exploring<O>(
    provider: impl Into<Registration<O>>,
    source: &str,
    rules: &Library,
    operations: &Library,
    sites: Exploration,
) -> Result<(Compiler<O>, Strategy)> {
    let provider = provider.into();
    let entry = syn::parse_str::<syn::Ident>(provider.entry)?;
    let (backend, strategy) = (|p: ParseStream| {
        let backend = if p.peek(syn::Ident)
            && p.peek2(syn::token::Brace)
            && p.fork().parse::<syn::Ident>()? == entry
        {
            p.parse::<syn::Ident>()?;
            let body;
            syn::braced!(body in p);
            let graph = body.parse::<proc_macro2::TokenStream>()?;
            Some((true, graph.to_string()))
        } else if p.peek(syn::Ident)
            && p.peek2(syn::token::Paren)
            && p.peek3(syn::token::Brace)
            && p.fork().parse::<syn::Ident>()? == entry
        {
            p.parse::<syn::Ident>()?;
            let input;
            syn::parenthesized!(input in p);
            let arg = input.parse::<syn::Ident>()?;
            if !input.is_empty() {
                return Err(input.error("expected one backend input"));
            }
            let body;
            syn::braced!(body in p);
            let nodes = body.parse::<proc_macro2::TokenStream>()?;
            Some((false, quote::quote!(fn(#arg) { #nodes }).to_string()))
        } else {
            None
        };
        Ok((backend, rules.block(p, 0, &[])?))
    })
    .parse_str(source)?;
    let (branching, graph) = backend.as_ref().map_or((false, provider.graph),
        |(branching, graph)| (*branching, graph.as_str()));
    let compiler = if branching || !sites.is_empty() {
        Compiler {
            provider,
            implementation: Implementation::Search(BackendSearch {
                families: provider.families, sites,
                explore: (provider.search)(operations, graph)?,
            }),
        }
    } else {
        Compiler::new(provider, operations, graph)?
    };
    Ok((compiler, strategy))
}

pub mod printer;
