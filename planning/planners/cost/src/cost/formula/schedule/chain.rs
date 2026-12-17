//! A graph is a topologically ordered sequence of typed bindings. Only
//! registration can pair a signature with its executor. Text cannot forge
//! slot indices, type identities, or an implementation of a check.
use super::{
    CodegenPlan, Decisions, Definition, ExportError, Library, Names, Parameters, Pass,
    PlannerInput, PlanningContext, Profile, Program, Result, RuleContext, Rules, Schedule, Scope,
    Space, Statement, Target, arguments, bind_with, cases, error, parameters, qualified, replay,
};
use cq_cost_model::AdviceReport;
use cq_evidence::DatasetEvidence;
use cq_pipeline::Configuration;
use cq_schedule::{
    contract::Observation,
    symbolic::{Expression, Search},
};
use cq_stage::Language;
use proc_macro2::TokenStream;
use std::{
    any::{Any, TypeId, type_name},
    collections::BTreeMap,
    marker::PhantomData,
    rc::Rc,
};
use syn::{
    Ident, Token,
    parse::{ParseStream, Parser},
};

type Value = Box<dyn Any>;
type Slots = [Option<Value>];
type Run = Box<dyn Fn(&mut Slots) -> Result<Value>>;
type Prepare = dyn Fn(&dyn Any, &mut Decisions, [usize; 2]) -> Result<Run>;
type Alternatives<T> = Search<'static, T, ExportError>;
type Optimize = dyn Fn(&dyn Any, Value) -> Alternatives<Value>;

enum Implementation {
    Pass(Box<Prepare>),
    Optimization(Rc<Optimize>),
}

#[derive(Clone, Copy)]
struct Port {
    id: TypeId,
    name: &'static str,
}
impl Port {
    fn of<T: 'static>() -> Self {
        Self {
            id: TypeId::of::<T>(),
            name: type_name::<T>(),
        }
    }
    fn check(self, actual: Self, span: proc_macro2::Span, label: &str) -> syn::Result<()> {
        if self.id != actual.id {
            return Err(syn::Error::new(
                span,
                format!("`{label}` expects {}, got {}", self.name, actual.name),
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Inputs {
    Move(Port),
    Borrow(Port),
    Join(Port, Port),
}
pub(super) struct Edge {
    goal: Port,
    inputs: Inputs,
    output: Port,
    implementation: Implementation,
}
struct Node {
    edge: Edge,
    inputs: [usize; 2],
}
struct Graph {
    nodes: Vec<Node>,
}
struct Executable {
    nodes: Vec<Run>,
}

fn take<A: 'static>(slots: &mut Slots, at: usize) -> A {
    *slots[at]
        .take()
        .expect("live graph operand")
        .downcast::<A>()
        .expect("checked graph port")
}
impl Graph {
    fn standalone(&self, goal: &dyn Any) -> Result<Executable> {
        let mut facts = Decisions::new();
        let graph = self.specialize(goal, &mut facts)?;
        facts.finish()?;
        Ok(graph)
    }

    fn specialize(&self, goal: &dyn Any, facts: &mut Decisions) -> Result<Executable> {
        self.segment(goal, facts, 0, self.nodes.len())
    }

    // Operands are numbered locally when linked. The first slot of every
    // segment is its input, even after adjacent dependent optimizations.
    fn segment(
        &self,
        goal: &dyn Any,
        facts: &mut Decisions,
        start: usize,
        end: usize,
    ) -> Result<Executable> {
        let nodes = self.nodes[start..end]
            .iter()
            .map(|node| {
                let Implementation::Pass(prepare) = &node.edge.implementation else {
                    return Err(error("dependent optimization requires Library::search"));
                };
                prepare(goal, facts, node.inputs)
            })
            .collect::<Result<_>>()?;
        Ok(Executable { nodes })
    }

    fn search<A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        input: &impl Fn() -> Result<A>,
    ) -> Result<Alternatives<B>> {
        let mut facts = Decisions::new();
        let mut start = 0;
        let mut term = Search::lift(input().map(|x| Box::new(x) as Value));
        for (i, node) in self.nodes.iter().enumerate() {
            let Implementation::Optimization(choose) = &node.edge.implementation else {
                continue;
            };
            if start < i {
                let block = self.segment(&goal, &mut facts, start, i)?;
                term = term.then(move |x| block.evaluate(x));
            }
            let choose = Rc::clone(choose);
            term = term.bind(move |x| choose(&goal, x));
            start = i + 1;
        }
        if start < self.nodes.len() {
            let block = self.segment(&goal, &mut facts, start, self.nodes.len())?;
            term = term.then(move |x| block.evaluate(x));
        }
        facts.finish()?;
        Ok(term.then(|x| Ok(*x.downcast::<B>().expect("checked result port"))))
    }
}
impl Executable {
    fn run<A: 'static, B: 'static>(&self, input: A) -> Result<B> {
        Ok(*self
            .evaluate(Box::new(input))?
            .downcast::<B>()
            .expect("checked result port"))
    }

    fn evaluate(&self, input: Value) -> Result<Value> {
        let mut slots: Vec<Option<Value>> = Vec::with_capacity(self.nodes.len() + 1);
        slots.push(Some(input));
        for node in &self.nodes {
            let output = node(&mut slots)?;
            slots.push(Some(output));
        }
        Ok(slots.pop().flatten().expect("one live graph result"))
    }
}

/// A package can link a child in the enclosing library without knowing any
/// child transformation names. Its generator supplies one owner per branch.
/// Bind, rather than replay or rank, so decisions belong to the whole graph.
impl Names<'_> {
    pub fn subgraph<A: 'static, B: 'static, S: Copy + 'static>(
        self,
        p: ParseStream,
    ) -> syn::Result<impl Fn(S, Box<dyn Fn() -> Result<A>>) -> Alternatives<B> + use<A, B, S>> {
        let create = self
            .library
            .alternatives::<A, B, S>(p, 0, true, self.parameters)?
            .reusable();
        Ok(move |goal, input| search_graphs(create(), goal, input))
    }
}

fn search_graphs<'a, A: 'static, B: 'static, S: Copy + 'static>(
    choices: Expression<'a, Rc<Graph>, ExportError>,
    goal: S,
    input: impl Fn() -> Result<A> + 'a,
) -> Search<'a, B, ExportError> {
    choices.bind(move |graph| match graph.search::<A, B, S>(goal, &input) {
        Ok(plan) => plan,
        Err(e) => Search::lift(Err(e)),
    })
}

/// Goals for whole-program graphs are distinct from variant goals.
#[derive(Clone, Copy)]
pub struct TargetContext {
    pub target: Target,
}

/// A checked planner policy and a specialized, independently typed backend.
pub struct Backend<A, B> {
    policy: Schedule,
    graph: Executable,
    ports: PhantomData<fn(A, B) -> (A, B)>,
}
impl<A: 'static, B: 'static> Backend<A, B> {
    /// `lower` owns the conversion from the checked solution to the first IR.
    /// A custom backend owns its output contract, not the stock macro ABI.
    pub fn plan_with(
        &self,
        input: &PlannerInput,
        evidence: &DatasetEvidence,
        profile: Option<&Profile>,
        space: Space,
        lower: impl FnOnce(&PlanningContext<'_, '_>) -> Result<A>,
    ) -> Result<(AdviceReport, B)> {
        super::super::with_solution(
            input,
            evidence,
            profile,
            space,
            &self.policy.tuning,
            |env| {
                let mut artifact = lower(env)?;
                if !self.policy.edits.is_empty() {
                    let assembly = (&mut artifact as &mut dyn Any)
                        .downcast_mut::<CodegenPlan>()
                        .expect("checked edit boundary");
                    self.policy.apply(env, assembly)?;
                }
                let output: B = self.graph.run(artifact)?;
                if let Some(plan) = (&output as &dyn Any).downcast_ref::<CodegenPlan>() {
                    plan.check_constraints(input.configuration.target, &self.policy.tuning)?;
                }
                Ok(output)
            },
        )
    }
}

impl Library {
    fn edge<S: Copy + 'static, B: 'static, F: 'static>(
        &mut self,
        name: &str,
        inputs: Inputs,
        parse: impl Fn(Names<'_>, TokenStream) -> Result<F> + 'static,
        build: impl Fn(&F, S, &mut Decisions, [usize; 2]) -> Result<Run> + 'static,
    ) -> Result<()> {
        let build = Rc::new(build);
        self.register(
            name,
            Definition::Transform(Box::new(move |names, args| {
                let make = parse(names, args)?;
                let build = build.clone();
                Ok(Edge {
                    goal: Port::of::<S>(),
                    inputs,
                    output: Port::of::<B>(),
                    implementation: Implementation::Pass(Box::new(move |goal, facts, indices| {
                        build(
                            &make,
                            *goal.downcast_ref::<S>().expect("checked graph goal"),
                            facts,
                            indices,
                        )
                    })),
                })
            })),
        )
    }

    /// An extension supplies a finite search over checked outputs. It owns
    /// eligibility and preservation just as a deterministic pass does. No
    /// other live value may be implicitly duplicated across alternatives.
    pub fn optimization<A: 'static, B: 'static, S: 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_>, TokenStream) -> Result<F> + 'static,
    ) -> Result<()>
    where
        F: Fn(&S, A) -> Alternatives<B> + 'static,
    {
        self.register(
            name,
            Definition::Transform(Box::new(move |names, args| {
                let choose = parse(names, args)?;
                Ok(Edge {
                    goal: Port::of::<S>(),
                    inputs: Inputs::Move(Port::of::<A>()),
                    output: Port::of::<B>(),
                    implementation: Implementation::Optimization(Rc::new(move |goal, input| {
                        let goal = goal.downcast_ref::<S>().expect("checked graph goal");
                        let input = *input.downcast::<A>().expect("checked graph port");
                        choose(goal, input).then(|x| Ok(Box::new(x) as Value))
                    })),
                })
            })),
        )
    }

    pub fn pass<A: 'static, B: 'static, S: Copy + 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_>, TokenStream) -> Result<F> + 'static,
    ) -> Result<()>
    where
        F: Fn(&S, &mut Decisions) -> Result<Pass<A, B, S, ExportError>> + 'static,
    {
        self.edge::<S, B, _>(
            name,
            Inputs::Move(Port::of::<A>()),
            parse,
            |make, goal, facts, [i, _]| {
                let pass = make(&goal, facts)?;
                Ok(Box::new(move |slots| {
                    Ok(Box::new(pass.run(&goal, take(slots, i))?))
                }))
            },
        )
    }

    /// The same contract as a checked compiler rewrite, without invoking a
    /// procedural macro. Each implementation owns its argument language.
    pub fn rewrite<A: Language + 'static>(
        &mut self,
        name: &str,
        run: fn(&A, TokenStream) -> syn::Result<A>,
    ) -> Result<()> {
        self.stage(name, run, Some(A::check_rewrite))
    }

    /// A translation supplies the simulation between two distinct IRs.
    /// Endpoint validity alone does not prove that simulation.
    pub fn translation<A: Language + 'static, B: Language + 'static>(
        &mut self,
        name: &str,
        run: fn(&A, TokenStream) -> syn::Result<B>,
    ) -> Result<()> {
        if TypeId::of::<A>() == TypeId::of::<B>() {
            return Err(error("same-language operations require a rewrite contract"));
        }
        self.stage(name, run, None)
    }

    fn stage<A: Language + 'static, B: Language + 'static>(
        &mut self,
        name: &str,
        run: fn(&A, TokenStream) -> syn::Result<B>,
        rewrite: Option<fn(&A, &B) -> syn::Result<()>>,
    ) -> Result<()> {
        if A::terminal() {
            return Err(error("cannot consume a terminal compiler language"));
        }
        self.pass::<A, B, (), _>(name, move |_, args| {
            Ok(move |_: &(), _: &mut Decisions| {
                let args = args.clone();
                Ok(Pass::checked(
                    |_, source: &A| {
                        source.check()?;
                        Ok(source.context())
                    },
                    move |source, _| {
                        let output = run(&source, args.clone())?;
                        output.check()?;
                        if output.output_consumer().is_some()
                            && output.output_consumer() != source.output_consumer()
                        {
                            return Err(error("ST-Consumer: compiler changed output demand"));
                        }
                        if let Some(check) = rewrite {
                            check(&source, &output)?;
                        }
                        Ok(output)
                    },
                    |_, context, result| {
                        if !result.context().is_subset(context) {
                            return Err(error("CTX-Entry: compiler invented a context fact"));
                        }
                        Ok(())
                    },
                ))
            })
        })
    }

    pub fn analysis<A: 'static, B: 'static, S: Copy + 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_>, TokenStream) -> Result<F> + 'static,
    ) -> Result<()>
    where
        F: Fn(&S, &mut Decisions) -> Result<Observation<A, B, S, ExportError>> + 'static,
    {
        self.edge::<S, B, _>(
            name,
            Inputs::Borrow(Port::of::<A>()),
            parse,
            |make, goal, facts, [i, _]| {
                let pass = make(&goal, facts)?;
                Ok(Box::new(move |slots| {
                    let input = slots[i]
                        .as_deref()
                        .expect("live observation")
                        .downcast_ref::<A>()
                        .expect("checked graph port");
                    Ok(Box::new(pass.run(&goal, input)?))
                }))
            },
        )
    }

    pub fn binary_pass<A: 'static, B: 'static, C: 'static, S: Copy + 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_>, TokenStream) -> Result<F> + 'static,
    ) -> Result<()>
    where
        F: Fn(&S, &mut Decisions) -> Result<Pass<(A, B), C, S, ExportError>> + 'static,
    {
        self.edge::<S, C, _>(
            name,
            Inputs::Join(Port::of::<A>(), Port::of::<B>()),
            parse,
            |make, goal, facts, [i, j]| {
                let pass = make(&goal, facts)?;
                Ok(Box::new(move |slots| {
                    Ok(Box::new(pass.run(&goal, (take(slots, i), take(slots, j)))?))
                }))
            },
        )
    }

    fn operation(
        &self,
        p: ParseStream,
        goal: Port,
        explicit_inputs: bool,
        scope: &Parameters,
    ) -> syn::Result<Edge> {
        let span = p.span();
        let name = qualified(p)?;
        let Some(Definition::Transform(parse)) = self.0.get(&name) else {
            return Err(syn::Error::new(
                span,
                format!("expected a registered transformation, got `{name}`"),
            ));
        };
        let options = if !explicit_inputs {
            arguments(p)?
        } else if p.peek(syn::token::Bracket) {
            let inner;
            syn::bracketed!(inner in p);
            inner.parse()?
        } else {
            TokenStream::new()
        };
        let edge = parse(self.names(&name, scope), options)
            .map_err(|e| syn::Error::new(span, format!("{name}: {e}")))?;
        goal.check(edge.goal, span, &name)?;
        Ok(edge)
    }

    // A route is the single-live-value fragment of the graph language.
    fn chain(&self, p: ParseStream) -> syn::Result<Graph> {
        let body;
        syn::braced!(body in p);
        if body.is_empty() {
            return Err(body.error("empty pass pipeline"));
        }
        let mut current = Port::of::<Configuration>();
        let mut nodes = Vec::new();
        while !body.is_empty() {
            let span = body.span();
            let edge = self.operation(&body, Port::of::<RuleContext>(), false, &[])?;
            body.parse::<Token![;]>()?;
            let Inputs::Move(input) = edge.inputs else {
                return Err(syn::Error::new(span, "branching requires a graph"));
            };
            input.check(current, span, "pass input")?;
            current = edge.output;
            nodes.push(Node {
                edge,
                inputs: [nodes.len(), 0],
            });
        }
        Port::of::<Configuration>().check(current, body.span(), "pipeline output")?;
        Ok(Graph { nodes })
    }

    fn graph<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
        scope: &Parameters,
    ) -> syn::Result<Graph> {
        let arg;
        syn::parenthesized!(arg in p);
        let input = arg.parse::<Ident>()?;
        if !arg.is_empty() {
            return Err(arg.error("expected one graph input"));
        }
        let body;
        syn::braced!(body in p);
        let mut locals = BTreeMap::from([(input.to_string(), Some((0, Port::of::<A>())))]);
        let mut nodes = Vec::new();
        let mut next_slot = 1;
        while !body.peek(Token![return]) {
            let out = body.parse::<Ident>()?;
            if locals.contains_key(&out.to_string()) {
                return Err(syn::Error::new(out.span(), "duplicate graph binding"));
            }
            body.parse::<Token![<]>()?;
            body.parse::<Token![-]>()?;
            let edge = self.operation(&body, Port::of::<S>(), true, scope)?;
            let args;
            syn::parenthesized!(args in body);
            let mut operand = |expected: Port, borrow: bool| -> syn::Result<usize> {
                if borrow {
                    args.parse::<Token![&]>()?;
                }
                let name = args.parse::<Ident>()?;
                let key = name.to_string();
                let slot = locals.get_mut(&key).ok_or_else(|| {
                    syn::Error::new(name.span(), format!("undefined graph value `{name}`"))
                })?;
                let (id, port) = (if borrow { *slot } else { slot.take() }).ok_or_else(|| {
                    syn::Error::new(name.span(), format!("already moved `{name}`"))
                })?;
                expected.check(port, name.span(), &key)?;
                Ok(id)
            };
            let inputs = match edge.inputs {
                Inputs::Move(a) => [operand(a, false)?, 0],
                Inputs::Borrow(a) => [operand(a, true)?, 0],
                Inputs::Join(a, b) => {
                    let left = operand(a, false)?;
                    args.parse::<Token![,]>()?;
                    [left, operand(b, false)?]
                }
            };
            if !args.is_empty() {
                return Err(args.error("unexpected graph operand"));
            }
            body.parse::<Token![;]>()?;
            if matches!(edge.implementation, Implementation::Optimization(_)) {
                if locals.values().any(Option::is_some) {
                    return Err(syn::Error::new(
                        out.span(),
                        "an optimization must consume the only live value; join outstanding observations first",
                    ));
                }
                // Linker.cleared and rebase: every preceding slot is spent.
                // Keep the names for diagnostics, not the dead slot prefix.
                next_slot = 0;
            }
            locals.insert(out.to_string(), Some((next_slot, edge.output)));
            next_slot += 1;
            nodes.push(Node { edge, inputs });
        }
        body.parse::<Token![return]>()?;
        let name = body.parse::<Ident>()?;
        body.parse::<Token![;]>()?;
        if !body.is_empty() {
            return Err(body.error("return must end the graph"));
        }
        let (_, port) = locals.remove(&name.to_string()).flatten().ok_or_else(|| {
            syn::Error::new(name.span(), "graph result is undefined or already moved")
        })?;
        Port::of::<B>().check(port, name.span(), "graph result")?;
        if let Some((unused, _)) = locals.into_iter().find(|(_, v)| v.is_some()) {
            return Err(syn::Error::new(
                name.span(),
                format!("unconsumed graph value `{unused}`"),
            ));
        }
        Ok(Graph { nodes })
    }

    pub(super) fn pass_pipeline(
        &self,
        p: ParseStream,
        named: bool,
        scope: &Parameters,
    ) -> syn::Result<Statement> {
        let graph = if named {
            self.graph::<Configuration, Configuration, RuleContext>(p, scope)?
        } else {
            self.chain(p)?
        };
        Ok(Statement::elaborate(move |input, ids, facts| {
            let mut routes = Vec::with_capacity(ids.len());
            for &variant in ids.iter() {
                let goal = RuleContext {
                    target: input.configuration.target,
                    variant,
                };
                routes.push((variant, graph.specialize(&goal, facts)?));
            }
            Ok(Rc::new(move |_, assembly| {
                for (variant, graph) in &routes {
                    let slot = assembly.rule_pipeline(*variant);
                    *slot = graph.run(std::mem::take(slot))?;
                }
                Ok(())
            }))
        }))
    }

    fn parse_graph<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
    ) -> syn::Result<Graph> {
        p.parse::<Token![fn]>()?;
        self.graph::<A, B, S>(p, &[])
    }

    /// Compile a single graph independently of any proposal or cost model.
    pub fn compile_graph<A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        source: &str,
    ) -> Result<impl Fn(A) -> Result<B> + use<A, B, S>> {
        let graph = (|p: ParseStream| self.parse_graph::<A, B, S>(p)).parse_str(source)?;
        let graph = graph.standalone(&goal)?;
        Ok(move |input| graph.run(input))
    }

    fn alternatives<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
        depth: usize,
        dependent: bool,
        outer: &Parameters,
    ) -> syn::Result<Expression<'static, Rc<Graph>, ExportError>> {
        if depth > 64 {
            return Err(p.error("schedule nesting exceeds 64"));
        }
        parameters(p, outer, |scope| {
            if p.peek(Token![match]) {
                return cases(p, scope, |body| {
                    self.alternatives::<A, B, S>(body, depth + 1, dependent, scope)
                });
            }
            p.parse::<Token![fn]>()?;
            let graph = Rc::new(self.graph::<A, B, S>(p, scope)?);
            if !dependent
                && graph
                    .nodes
                    .iter()
                    .any(|n| matches!(n.edge.implementation, Implementation::Optimization(_)))
            {
                return Err(p.error("dependent optimization requires Library::search"));
            }
            Ok(Expression::generate(move || Ok(Rc::clone(&graph))))
        })
    }

    /// Every arm is typed at link time. Only the selected arm obtains an
    /// input and runs its contracts. Search and manual replay share that path.
    pub fn implementations<'a, A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        source: &str,
        input: impl Fn() -> Result<A> + 'a,
    ) -> Result<Expression<'a, B, ExportError>> {
        let choices =
            (|p: ParseStream| self.alternatives::<A, B, S>(p, 0, false, &[])).parse_str(source)?;
        Ok(choices.then(move |graph| graph.standalone(&goal)?.run(input()?)))
    }

    /// Link all graph arms statically. A reached optimization discovers
    /// its named alternatives from its input, not from a global knob list.
    pub fn search<'a, A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        source: &str,
        input: impl Fn() -> Result<A> + 'a,
    ) -> Result<Search<'a, B, ExportError>> {
        let choices =
            (|p: ParseStream| self.alternatives::<A, B, S>(p, 0, true, &[])).parse_str(source)?;
        Ok(search_graphs(choices, goal, input))
    }

    /// Bind a complete program (manual or selected) before optimizing.
    pub fn backend<A: 'static, B: 'static>(
        &self,
        input: &PlannerInput,
        program: &Program,
        source: &str,
    ) -> Result<Backend<A, B>> {
        let graph =
            (|p: ParseStream| self.parse_graph::<A, B, TargetContext>(p)).parse_str(source)?;
        let clauses =
            replay(&Rules::new(input), &Scope(None), program).map_err(|e| error(e.to_string()))?;
        let goal = TargetContext {
            target: input.configuration.target,
        };
        let (mut policy, graph) =
            bind_with(input, clauses, |facts| graph.specialize(&goal, facts))?;
        if !policy.edits.is_empty() && TypeId::of::<A>() != TypeId::of::<CodegenPlan>() {
            return Err(error("assembly edits require an Assembly input port"));
        }
        policy
            .tuning
            .input_hash
            .get_or_insert_with(|| input.input_hash.clone());
        Ok(Backend {
            policy,
            graph,
            ports: PhantomData,
        })
    }
}
