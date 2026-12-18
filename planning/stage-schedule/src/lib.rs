//! Interpret a linked prefix of an invocation queue. Only the stage ABI
//! is fixed here. A package owns every path, pass, report and residual.
#![forbid(unsafe_code)]
mod graph;
pub use graph::Stages;
mod report;
use cq_stage::{Invocation, Language, OutputConsumer, Pipeline, planning::Planning};
use proc_macro2::TokenStream;
use report::Report;
use std::any::{Any, TypeId, type_name};
use syn::Result;

type Value = Box<dyn Any>;
fn error(message: impl std::fmt::Display) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), message)
}

/// The implementing package owns this codec, even for a foreign IR type.
/// `restore` must implement the same checked rewrite as the named macro.
pub trait Boundary: 'static {
    type Program: Language + 'static;
    fn path() -> syn::Path;
    fn fresh(input: &Self::Program) -> Self::Program;
    fn same(input: &Self::Program, other: &Self::Program) -> bool;
    fn packet(input: &Self::Program, output: &Self::Program) -> TokenStream;
    fn restore(input: &Self::Program, args: TokenStream) -> Result<Self::Program>;
}

fn check_replacement<A: Language>(before: &A, after: &A) -> Result<()> {
    after.check()?;
    A::check_rewrite(before, after)?;
    if before.context() != after.context() || before.output_consumer() != after.output_consumer() {
        return Err(error("boundary rewrite changed the calling context"));
    }
    Ok(())
}

/// Validate the selection and independently decode its serialized residual.
pub fn residual<B: Boundary>(
    before: &B::Program,
    after: &B::Program,
) -> Result<Option<Invocation>> {
    check_replacement(before, after)?;
    if B::same(before, after) {
        return Ok(None);
    }
    let arguments = B::packet(before, after);
    let restored = B::restore(before, arguments.clone())?;
    check_replacement(before, &restored)?;
    if !B::same(&restored, after) {
        return Err(error("selected child does not round-trip"));
    }
    Ok(Some(Invocation {
        path: B::path(),
        arguments,
    }))
}

pub struct Context {
    pub planning: Option<Planning>,
    consumer: Option<OutputConsumer>,
    input: TypeId,
    report: Option<Report>,
}
impl Context {
    pub fn bind_consumer(&mut self) -> Option<OutputConsumer> {
        self.consumer.take()
    }
}

#[derive(Clone)]
pub struct RegionInput<A> {
    pub program: A,
    pub consumer: Option<OutputConsumer>,
}

/// Borrow the source. Duplicate it only when the selected port is the
/// source itself; other operands are moved out after their last use.
pub struct Queue<'a> {
    source: &'a dyn Any,
    copy: fn(&dyn Any) -> Value,
    pipeline: Pipeline,
    facts: Option<(usize, &'a cq_stage::Context)>,
}
impl<'a> Queue<'a> {
    pub fn new<A: Language + Clone + 'static>(source: &'a A, pipeline: Pipeline) -> Self {
        Self {
            source,
            copy: |v| Box::new(v.downcast_ref::<A>().unwrap().clone()),
            pipeline,
            facts: None,
        }
    }
    /// The embedding, not the pass, authorizes facts from this slot onward.
    pub fn with_facts(mut self, first: usize, facts: &'a cq_stage::Context) -> Self {
        self.facts = Some((first, facts));
        self
    }
}

type Run = dyn Fn(&dyn Any, TokenStream, &mut Context, &cq_stage::Context) -> Result<Value>;
enum Kind {
    Pass,
    Residual(TypeId),
    Before(fn(TokenStream) -> Result<(Invocation, TokenStream)>),
}
struct Step {
    path: syn::Path,
    input: TypeId,
    output: TypeId,
    kind: Kind,
    run: Box<Run>,
}

#[derive(Default)]
pub struct Registry(Vec<Step>);

impl Registry {
    /// Macro identities in the linked prefix, wrappers and residuals included.
    pub fn paths(&self) -> impl Iterator<Item = &syn::Path> {
        self.0.iter().map(|step| &step.path)
    }

    fn find(&self, path: &syn::Path) -> Option<&Step> {
        self.0.iter().find(|step| step.path == *path)
    }

    pub fn step<A: Language + 'static, B: Language + 'static>(
        &mut self,
        path: syn::Path,
        pass: impl Fn(&A, TokenStream, &mut Context) -> Result<B> + 'static,
    ) -> Result<()> {
        self.register(path, Kind::Pass, pass)
    }

    pub fn boundary<B: Boundary>(&mut self) -> Result<()> {
        self.register(
            B::path(),
            Kind::Residual(TypeId::of::<B>()),
            |x, args, _| B::restore(x, args),
        )
    }

    /// A macro wrapping the next invocation performs one checked rewrite
    /// before it. The continuation keeps its original queue position.
    pub fn before<A: Language + 'static>(
        &mut self,
        path: syn::Path,
        split: fn(TokenStream) -> Result<(Invocation, TokenStream)>,
        rewrite: impl Fn(&A, TokenStream, Option<&Planning>) -> Result<A> + 'static,
    ) -> Result<()> {
        self.register(path, Kind::Before(split), move |source, args, ctx| {
            rewrite(source, args, ctx.planning.as_ref())
        })
    }

    pub fn is_wrapper(&self, path: &syn::Path) -> bool {
        self.find(path)
            .is_some_and(|s| matches!(s.kind, Kind::Before(_)))
    }

    pub fn has_boundary<B: Boundary>(&self) -> bool {
        self.find(&B::path())
            .is_some_and(|s| matches!(s.kind,Kind::Residual(id) if id == TypeId::of::<B>()))
    }

    pub fn is_residual(&self, op: &Invocation) -> bool {
        self.find(&op.path)
            .is_some_and(|s| matches!(s.kind, Kind::Residual(_)))
    }

    fn register<A: Language + 'static, B: Language + 'static>(
        &mut self,
        path: syn::Path,
        kind: Kind,
        pass: impl Fn(&A, TokenStream, &mut Context) -> Result<B> + 'static,
    ) -> Result<()> {
        if A::terminal() || B::terminal() || self.find(&path).is_some() {
            return Err(syn::Error::new_spanned(
                path,
                "duplicate or terminal prefix step",
            ));
        }
        self.0.push(Step {
            path,
            kind,
            input: TypeId::of::<A>(),
            output: TypeId::of::<B>(),
            run: Box::new(move |input, args, context, facts| {
                let source = input.downcast_ref::<A>().expect("linked input port");
                let pending = context.consumer.clone();
                let target = pass(source, args, context)?;
                target.check()?;
                if &target.context() != facts {
                    return Err(error("compiler step changed authorized facts"));
                }
                let expected = if pending.is_some() && context.consumer.is_none() {
                    if source.output_consumer().is_some() {
                        return Err(error("output consumer already bound"));
                    }
                    pending.as_ref()
                } else {
                    source.output_consumer()
                };
                if target.output_consumer() != expected {
                    return Err(error("compiler step changed output demand"));
                }
                if let Some(output) = (&target as &dyn Any).downcast_ref::<A>() {
                    A::check_rewrite(source, output)?;
                }
                Ok(Box::new(target))
            }),
        });
        Ok(())
    }

    pub fn project<B: Boundary>(&self, q: Queue<'_>) -> Result<(B::Program, usize)> {
        let out = self.run(q, Stop::at::<B>(self)?, None, None)?;
        Ok((
            *out.value.unwrap().downcast().expect("linked result port"),
            out.position,
        ))
    }

    pub fn region<A: Language + 'static, B: Boundary>(
        &self,
        q: Queue<'_>,
    ) -> Result<(RegionInput<A>, B::Program, usize)> {
        if TypeId::of::<A>() == TypeId::of::<B::Program>() {
            return Err(error("use a boundary for a same-stage rewrite"));
        }
        let out = self.run(q, Stop::at::<B>(self)?, Some(TypeId::of::<A>()), None)?;
        let (input, consumer) = out.capture.expect("linked region");
        let program = *input.downcast().expect("linked region input");
        Ok((
            RegionInput { program, consumer },
            *out.value.unwrap().downcast().expect("linked result port"),
            out.position,
        ))
    }

    pub fn observe<T: 'static>(
        &self,
        q: Queue<'_>,
        end: usize,
        owner: Option<usize>,
    ) -> Result<Option<T>> {
        self.observe_prefix(q, end, owner, None)
    }

    /// Additionally require a particular output port before running any pass.
    pub fn observe_as<T: 'static, B: Language + 'static>(
        &self,
        q: Queue<'_>,
        end: usize,
        owner: Option<usize>,
    ) -> Result<Option<T>> {
        self.observe_prefix(q, end, owner, Some((TypeId::of::<B>(), type_name::<B>())))
    }

    fn observe_prefix<T: 'static>(
        &self,
        q: Queue<'_>,
        end: usize,
        owner: Option<usize>,
        expected: Option<(TypeId, &'static str)>,
    ) -> Result<Option<T>> {
        let out = self.run(
            q,
            Stop::Before(end, expected),
            None,
            Some(Report::new::<T>(owner)),
        )?;
        Ok(out.report.unwrap().result())
    }

    fn run(
        &self,
        q: Queue<'_>,
        stop: Stop,
        capture: Option<TypeId>,
        report: Option<Report>,
    ) -> Result<Output> {
        let mut port = q.source.type_id();
        let mut prefix = Vec::new();
        let mut position = 0;
        // Link all ports before executing any pass. A wrapper is transparent
        // to the numbering of the stored queue and cannot own a report.
        for (i, mut op) in q.pipeline.passes.into_iter().enumerate() {
            if matches!(stop, Stop::Before(end, _) if i == end) {
                break;
            }
            if let Some(step) = self.find(&op.path)
                && let Kind::Before(split) = step.kind
            {
                let (next, args) = split(op.arguments)?;
                prefix.push(step.link(port, i, args)?);
                op = next;
            }
            if let Stop::Boundary(id, ty, _) = stop
                && port == ty
                && !self
                    .find(&op.path)
                    .is_some_and(|s| matches!(s.kind,Kind::Residual(b) if b == id))
            {
                break;
            }
            let step = self.find(&op.path).ok_or_else(|| {
                syn::Error::new_spanned(&op.path, "unregistered compiler step in rule prefix")
            })?;
            if matches!(step.kind, Kind::Before(_)) {
                return Err(error("nested invocation wrappers"));
            }
            prefix.push(step.link(port, i, op.arguments)?);
            port = step.output;
            position = i + 1;
        }
        match stop {
            Stop::Before(end, _) if end != position => {
                return Err(error("prefix exceeds invocation queue"));
            }
            Stop::Boundary(_, ty, name) | Stop::Before(_, Some((ty, name))) if ty != port => {
                return Err(error(format!("missing compiler boundary {name}")));
            }
            _ => {}
        }
        let capture = capture
            .map(|ty| {
                prefix
                    .iter()
                    .rposition(|(_, s, _)| s.input == ty)
                    .ok_or_else(|| error("missing region input before output boundary"))
            })
            .transpose()?;
        let mut context = Context {
            planning: q.pipeline.planning,
            consumer: q.pipeline.output_consumer,
            input: q.source.type_id(),
            report,
        };
        let empty = cq_stage::Context::default();
        let mut value: Option<Value> = None;
        let mut captured = None;
        for (index, (slot, step, args)) in prefix.into_iter().enumerate() {
            let source = value.as_deref().unwrap_or(q.source);
            let facts = q
                .facts
                .filter(|(start, _)| slot >= *start)
                .map_or(&empty, |(_, ctx)| ctx);
            let demand = if capture == Some(index) {
                context.consumer.clone()
            } else {
                None
            };
            context.input = step.input;
            let wrapped = matches!(step.kind, Kind::Before(_));
            if !wrapped && let Some(r) = &mut context.report {
                r.begin(slot);
            }
            let output = (step.run)(source, args, &mut context, facts)?;
            if capture == Some(index) {
                captured = Some((value.take().unwrap_or_else(|| (q.copy)(q.source)), demand));
            }
            if !wrapped && let Some(r) = &mut context.report {
                r.finish(step.output, &mut value);
            }
            value = Some(output);
        }
        if value.is_none() && matches!(stop, Stop::Boundary(..)) {
            value = Some((q.copy)(q.source));
        }
        Ok(Output {
            value,
            position,
            capture: captured,
            report: context.report,
        })
    }
}

impl Step {
    fn link(
        &self,
        port: TypeId,
        slot: usize,
        args: TokenStream,
    ) -> Result<(usize, &Self, TokenStream)> {
        if port != self.input {
            return Err(syn::Error::new_spanned(
                &self.path,
                "compiler step input type mismatch",
            ));
        }
        Ok((slot, self, args))
    }
}

enum Stop {
    Boundary(TypeId, TypeId, &'static str),
    Before(usize, Option<(TypeId, &'static str)>),
}
impl Stop {
    fn at<B: Boundary>(registry: &Registry) -> Result<Self> {
        if !registry.has_boundary::<B>() {
            return Err(error("unregistered output boundary"));
        }
        Ok(Self::Boundary(
            TypeId::of::<B>(),
            TypeId::of::<B::Program>(),
            type_name::<B::Program>(),
        ))
    }
}
struct Output {
    value: Option<Value>,
    position: usize,
    capture: Option<(Value, Option<OutputConsumer>)>,
    report: Option<Report>,
}
