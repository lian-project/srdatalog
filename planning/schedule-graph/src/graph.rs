//! A graph is a topologically ordered sequence of typed bindings. Only
//! registration can pair a signature with its executor. Text cannot forge
//! slot indices, type identities, or an implementation of a check.
use super::{
    Backend, CheckedProgram, Definition, Elaborator, Host, Library, Names, Parameters, cases, error,
    parameters, qualified, wrong_type,
};
use cq_schedule::{
    contract::{Observation, Optimization, Pass},
    symbolic::{Expression, Search},
};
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
type Run<E> = Box<dyn Fn(&mut Slots) -> Result<Value, E>>;
type Prepare<H> = dyn Fn(
    &dyn Any,
    &mut <H as Host>::Facts,
    [usize; 2],
) -> Result<Run<<H as Host>::Error>, <H as Host>::Error>;
type Alternatives<T, E> = Search<'static, T, E>;

/// A checked child graph with its enclosing parameters still in scope.
pub type ChildGraph<A, B, S, E> = Box<dyn Fn(S, Box<dyn Fn() -> Result<A, E>>) -> Search<'static, B, E>>;

type Optimize<E> = dyn Fn(&dyn Any, Value) -> Alternatives<Value, E>;
enum Implementation<H: Host> {
    Pass(Box<Prepare<H>>),
    Optimization(Rc<Optimize<H::Error>>),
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
pub(super) struct Edge<H: Host> {
    goal: Port,
    inputs: Inputs,
    output: Port,
    implementation: Implementation<H>,
}
struct Node<H: Host> {
    edge: Edge<H>,
    inputs: [usize; 2],
}
struct Graph<H: Host> {
    nodes: Vec<Node<H>>,
}

struct Block<E> {
    nodes: Vec<Run<E>>,
}

/// An elaborated graph retains both endpoints and its goal across type erasure.
pub struct Function<A, B, S, H: Host> {
    graph: Graph<H>,
    ports: PhantomData<fn(A, B, S) -> (A, B, S)>,
}
/// Only a successful specialization can produce an executable.
pub struct Executable<A, B, E> {
    block: Block<E>,
    ports: PhantomData<fn(A, B) -> (A, B)>,
}
impl<A: 'static, B: 'static, S: 'static, H: Host> Function<A, B, S, H> {
    pub fn specialize(
        &self,
        goal: &S,
        facts: &mut H::Facts,
    ) -> Result<Executable<A, B, H::Error>, H::Error> {
        let block = self.graph.segment(goal, facts, 0, self.graph.nodes.len())?;
        Ok(Executable {
            block,
            ports: PhantomData,
        })
    }
}
impl<A: 'static, B: 'static, E> Executable<A, B, E> {
    pub fn run(&self, input: A) -> Result<B, E> {
        self.block.run(input)
    }
}
fn take<A: 'static>(slots: &mut Slots, at: usize) -> A {
    *slots[at]
        .take()
        .expect("live graph operand")
        .downcast::<A>()
        .expect("checked graph port")
}
impl<H: Host> Graph<H> {
    fn standalone(&self, goal: &dyn Any) -> Result<Block<H::Error>, H::Error> {
        H::with_facts(|facts| self.segment(goal, facts, 0, self.nodes.len()))
    }
    // Operands are numbered locally when linked. The first slot of every
    // segment is its input, even after adjacent dependent optimizations.
    fn segment(
        &self,
        goal: &dyn Any,
        facts: &mut H::Facts,
        start: usize,
        end: usize,
    ) -> Result<Block<H::Error>, H::Error> {
        let nodes = self.nodes[start..end]
            .iter()
            .map(|node| {
                let Implementation::Pass(prepare) = &node.edge.implementation else {
                    return Err(error("dependent optimization requires Library::search"));
                };
                prepare(goal, facts, node.inputs)
            })
            .collect::<Result<_, H::Error>>()?;
        Ok(Block { nodes })
    }

    fn search<A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        input: &impl Fn() -> Result<A, H::Error>,
    ) -> Result<Alternatives<B, H::Error>, H::Error> {
        H::with_facts(|facts| {
            let mut start = 0;
            let mut term = Search::pure(Box::new(input()?) as Value);
            for (i, node) in self.nodes.iter().enumerate() {
                let Implementation::Optimization(choose) = &node.edge.implementation else {
                    continue;
                };
                if start < i {
                    let block = self.segment(&goal, facts, start, i)?;
                    term = term.then(move |x| block.evaluate(x));
                }
                let choose = Rc::clone(choose);
                term = term.bind(move |x| choose(&goal, x));
                start = i + 1;
            }
            if start < self.nodes.len() {
                let block = self.segment(&goal, facts, start, self.nodes.len())?;
                term = term.then(move |x| block.evaluate(x));
            }
            Ok(term.then(|x| Ok(*x.downcast::<B>().expect("checked result port"))))
        })
    }
}
impl<E> Block<E> {
    fn run<A: 'static, B: 'static>(&self, input: A) -> Result<B, E> {
        Ok(*self
            .evaluate(Box::new(input))?
            .downcast::<B>()
            .expect("checked result port"))
    }

    fn evaluate(&self, input: Value) -> Result<Value, E> {
        let mut slots: Vec<Option<Value>> = Vec::with_capacity(self.nodes.len() + 1);
        slots.push(Some(input));
        for node in &self.nodes {
            let output = node(&mut slots)?;
            slots.push(Some(output));
        }
        // Linker.pop_result: linking consumed all earlier owners. Even for
        // an identity graph, the sole live value is the last one appended.
        Ok(slots.pop().flatten().expect("one live graph result"))
    }
}
/// A package can link a child in the enclosing library without knowing any
/// child transformation names. Its generator supplies one owner per branch.
/// Bind, rather than replay or rank, so decisions belong to the whole graph.
impl<H: Host> Names<'_, H> {
    /// Elaborate `name[graph]` in a graph position, never as a first-order term.
    pub fn graph_value<T: 'static>(self, tokens: TokenStream) -> Result<T, H::Error> {
        let (span, name, graph) = (|p: ParseStream| {
            let span = p.span();
            let name = self.qualify(qualified(p)?);
            let inner;
            syn::bracketed!(inner in p);
            Ok((span, name, inner.parse::<TokenStream>()?))
        })
        .parse2(tokens)?;
        let Some(Definition::GraphValue(make, sort)) = self.library.0.get(&name) else {
            return Err(syn::Error::new(span, format!("expected a graph embedding, got `{name}`")).into());
        };
        let make = make
            .downcast_ref::<Elaborator<H, T>>()
            .ok_or_else(|| wrong_type::<T>(span, &name, sort))?;
        make(self.library.names(&name, self.parameters), graph)
    }

    pub fn subgraph<A: 'static, B: 'static, S: Copy + 'static>(
        self,
        p: ParseStream,
    ) -> syn::Result<
        impl Fn(S, Box<dyn Fn() -> Result<A, H::Error>>) -> Alternatives<B, H::Error> + use<A, B, S, H>,
    > {
        let create = self
            .library
            .alternatives::<A, B, S>(p, 0, true, self.parameters)?
            .reusable();
        Ok(move |goal, input| search_graphs(create(), goal, input))
    }
}

fn search_graphs<'a, H: Host, A: 'static, B: 'static, S: Copy + 'static>(
    choices: Expression<'a, Rc<Graph<H>>, H::Error>,
    goal: S,
    input: impl Fn() -> Result<A, H::Error> + 'a,
) -> Search<'a, B, H::Error> {
    choices.bind(move |graph| match graph.search::<A, B, S>(goal, &input) {
        Ok(plan) => plan,
        Err(e) => Search::invalid(e.to_string()),
    })
}

impl<H: Host> Library<H> {
    /// Register an embedding of a checked graph, separate from value constructors.
    pub fn graph_value<A: 'static, B: 'static, S: Copy + 'static, T: 'static>(
        &mut self,
        name: &str,
        make: impl Fn(ChildGraph<A, B, S, H::Error>) -> Result<T, H::Error> + 'static,
    ) -> Result<(), H::Error> {
        let embed: Elaborator<H, T> = Box::new(move |names, graph| {
            let child = (|p: ParseStream| names.subgraph::<A, B, S>(p)).parse2(graph)?;
            make(Box::new(child))
        });
        self.register(name, Definition::GraphValue(Box::new(embed), type_name::<T>()))
    }

    fn edge<S: Copy + 'static, B: 'static, F: 'static>(
        &mut self,
        name: &str,
        inputs: Inputs,
        parse: impl Fn(Names<'_, H>, TokenStream) -> Result<F, H::Error> + 'static,
        build: impl Fn(&F, S, &mut H::Facts, [usize; 2]) -> Result<Run<H::Error>, H::Error> + 'static,
    ) -> Result<(), H::Error> {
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

    /// Register a checked family, not a raw stream of output artifacts.
    /// Private representations and their properties stay with the provider.
    /// No other live value may be implicitly duplicated across alternatives.
    pub fn optimization<A: 'static, B: 'static, S: Copy + 'static>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_, H>, TokenStream) -> Result<Optimization<A, B, S, H::Error>, H::Error>
        + 'static,
    ) -> Result<(), H::Error> {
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
                        choose.run(goal, input).then(|x| Ok(Box::new(x) as Value))
                    })),
                })
            })),
        )
    }

    pub fn pass<A: 'static, B: 'static, S: Copy + 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_, H>, TokenStream) -> Result<F, H::Error> + 'static,
    ) -> Result<(), H::Error>
    where
        F: Fn(&S, &mut H::Facts) -> Result<Pass<A, B, S, H::Error>, H::Error> + 'static,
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

    pub fn analysis<A: 'static, B: 'static, S: Copy + 'static, F>(
        &mut self,
        name: &str,
        parse: impl Fn(Names<'_, H>, TokenStream) -> Result<F, H::Error> + 'static,
    ) -> Result<(), H::Error>
    where
        F: Fn(&S, &mut H::Facts) -> Result<Observation<A, B, S, H::Error>, H::Error> + 'static,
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
        parse: impl Fn(Names<'_, H>, TokenStream) -> Result<F, H::Error> + 'static,
    ) -> Result<(), H::Error>
    where
        F: Fn(&S, &mut H::Facts) -> Result<Pass<(A, B), C, S, H::Error>, H::Error> + 'static,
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

    fn operation(&self, p: ParseStream, goal: Port, scope: &Parameters) -> syn::Result<Edge<H>> {
        let span = p.span();
        let name = qualified(p)?;
        let Some(Definition::Transform(parse)) = self.0.get(&name) else {
            return Err(syn::Error::new(
                span,
                format!("expected a registered transformation, got `{name}`"),
            ));
        };
        let options = if p.peek(syn::token::Bracket) {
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

    fn graph<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
        scope: &Parameters,
    ) -> syn::Result<Graph<H>> {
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
            let edge = self.operation(&body, Port::of::<S>(), scope)?;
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
                // Linker.access: a move spends its slot immediately, before
                // resolving the next operand (in particular in a binary join).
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

    /// Parse the body following a function binder in a host expression.
    pub fn function<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
        scope: &Parameters,
    ) -> syn::Result<Function<A, B, S, H>> {
        Ok(Function {
            graph: self.graph::<A, B, S>(p, scope)?,
            ports: PhantomData,
        })
    }

    fn parse_graph<A: 'static, B: 'static, S: 'static>(
        &self,
        p: ParseStream,
    ) -> syn::Result<Graph<H>> {
        p.parse::<Token![fn]>()?;
        self.graph::<A, B, S>(p, &[])
    }

    /// Compile a single graph independently of any proposal or cost model.
    pub fn compile_graph<A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        source: &str,
    ) -> Result<impl Fn(A) -> Result<B, H::Error> + use<A, B, S, H>, H::Error> {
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
    ) -> syn::Result<Expression<'static, Rc<Graph<H>>, H::Error>> {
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
        input: impl Fn() -> Result<A, H::Error> + 'a,
    ) -> Result<Expression<'a, B, H::Error>, H::Error> {
        let choices =
            (|p: ParseStream| self.alternatives::<A, B, S>(p, 0, false, &[])).parse_str(source)?;
        Ok(choices.then(move |graph| graph.standalone(&goal)?.run(input()?)))
    }

    /// Link once, then extend each validated plan with its own packet
    /// alternatives. Bind this continuation into the upstream search before
    /// applying pins, a budget or a price. Validation is per reached packet;
    /// only the selected [`CheckedProgram`] should be emitted.
    pub fn search_backend<B: Backend<Error = H::Error>>(
        &self,
        source: &str,
    ) -> Result<impl Fn(Rc<B::Plan>) -> Search<'static, CheckedProgram<B>, H::Error> + use<B, H>, H::Error> {
        let choices = (|p: ParseStream| {
            self.alternatives::<Rc<B::Plan>, B::Program, B::Goal>(p, 0, true, &[])
        })
        .parse_str(source)?
        .reusable();
        Ok(move |plan: Rc<B::Plan>| {
            // Every top-level arm needs the same input. Graph-internal
            // optimizations may replace its representation without cloning it.
            let input = Rc::clone(&plan);
            search_graphs(choices(), B::GOAL, move || Ok(Rc::clone(&input)))
                .then(move |packet| CheckedProgram::<B>::new(Rc::clone(&plan), packet))
        })
    }

    /// Link all graph arms statically. A reached optimization discovers
    /// its named alternatives from its input, not from a global knob list.
    pub fn search<'a, A: 'static, B: 'static, S: Copy + 'static>(
        &self,
        goal: S,
        source: &str,
        input: impl Fn() -> Result<A, H::Error> + 'a,
    ) -> Result<Search<'a, B, H::Error>, H::Error> {
        let choices =
            (|p: ParseStream| self.alternatives::<A, B, S>(p, 0, true, &[])).parse_str(source)?;
        Ok(search_graphs(choices, goal, input))
    }
}
