//! Typed, partial interpretation of a host rule's actual invocation queue.
//! Paths identify registered compiler callbacks, not language names. Only
//! the prefix ending at the requested interface is interpreted.
use crate::{Library, focus, relational::Realization};
use cq_cost_model::record::{ExportError, Result};
use cq_datalog_configuration::passes;
use cq_lang_datalog_round::{Hole, HoleInterface, cq};
use cq_lang_ix::{Program as Index, ra::Program as Algebra};
use cq_lang_structures::physical::Program as Physical;
use cq_stage::{Invocation, Language, OutputConsumer, planning::Planning};
use proc_macro2::TokenStream;
use std::{
    any::{Any, TypeId, type_name},
    rc::Rc,
};
use syn::parse::{ParseStream, Parser};

/// A boundary supplies a lossless residual in the macro ABI. `restore`
/// must be the callback of the registered checked rewrite, not a planner.
pub trait Boundary: Language + 'static {
    fn path() -> syn::Path;
    fn fresh(&self) -> Self;
    fn same(&self, other: &Self) -> bool;
    fn packet(&self, output: &Self) -> TokenStream;
    fn restore(&self, args: TokenStream) -> syn::Result<Self>;
}

/// Only the current invocation sees its arguments. Planning tables travel
/// forward; a selection consumes the pending output requirement exactly once.
pub struct Context {
    pub planning: Option<Planning>,
    consumer: Option<OutputConsumer>,
}
impl Context {
    pub fn bind_consumer(&mut self) -> Option<OutputConsumer> {
        self.consumer.take()
    }
}

type Run = dyn Fn(&dyn Any, TokenStream, &mut Context, &cq_stage::Context) -> Result<Box<dyn Any>>;
struct Step {
    path: syn::Path,
    input: TypeId,
    output: TypeId,
    run: Box<Run>,
    residual: bool,
}
type Install = fn(&mut Library, &str, Rc<Compiler>) -> Result<()>;

#[derive(Default)]
pub struct Compiler {
    steps: Vec<Step>,
    interfaces: Vec<(String, Install)>,
}

impl Compiler {
    /// A translation owns its simulation proof. A same-language edge must
    /// use the language's rewrite law, even if registered by another crate.
    pub fn step<A: Language + 'static, B: Language + 'static>(
        &mut self,
        path: syn::Path,
        pass: impl Fn(&A, TokenStream, &mut Context) -> syn::Result<B> + 'static,
    ) -> Result<()> {
        if A::terminal() || B::terminal() || self.find(&path).is_some() {
            return Err(syn::Error::new_spanned(path, "duplicate or terminal prefix step").into());
        }
        self.steps.push(Step {
            path,
            input: TypeId::of::<A>(),
            output: TypeId::of::<B>(),
            residual: false,
            run: Box::new(move |input, args, context, facts| {
                let source = input.downcast_ref::<A>().expect("linked input port");
                let pending = context.consumer.clone();
                let target = pass(source, args, context)?;
                target.check()?;
                if &target.context() != facts {
                    return Err(ExportError(
                        "compiler step changed the rule's authorized facts".into(),
                    ));
                }
                let expected = if pending.is_some() && context.consumer.is_none() {
                    if source.output_consumer().is_some() {
                        return Err(ExportError("output consumer already bound".into()));
                    }
                    pending.as_ref()
                } else {
                    source.output_consumer()
                };
                if target.output_consumer() != expected {
                    return Err(ExportError("compiler step changed output demand".into()));
                }
                if let Some(output) = (&target as &dyn Any).downcast_ref::<A>() {
                    A::check_rewrite(source, output)?;
                }
                Ok(Box::new(target))
            }),
        });
        Ok(())
    }

    pub fn boundary<B: Boundary>(&mut self, name: &str) -> Result<()> {
        self.step(B::path(), |x: &B, args, _| x.restore(args))?;
        self.steps.last_mut().unwrap().residual = true;
        self.interfaces
            .push((name.to_owned(), focus::boundary::<B>));
        Ok(())
    }

    pub fn library(mut self) -> Result<Library> {
        let mut lib = Library::default();
        let interfaces = std::mem::take(&mut self.interfaces);
        let compiler = Rc::new(self);
        for (name, install) in interfaces {
            install(&mut lib, &name, Rc::clone(&compiler))?;
        }
        Ok(lib)
    }

    fn find(&self, path: &syn::Path) -> Option<&Step> {
        self.steps.iter().find(|step| &step.path == path)
    }

    pub(crate) fn residual(&self, op: &Invocation) -> bool {
        self.find(&op.path).is_some_and(|step| step.residual)
    }

    pub(crate) fn project<B: Boundary>(&self, hole: &Hole) -> Result<(B, usize)> {
        if hole.binding.is_some() || hole.interface == HoleInterface::Batch {
            return Err(ExportError(
                "expected a host rule without device bindings".into(),
            ));
        }
        let mut queue = hole.invocation_pipeline()?;
        let mut context = Context {
            planning: queue.planning,
            consumer: queue.output_consumer,
        };
        // The Datalog adapter wraps (rather than replaces) the next macro.
        // Its elaboration occupies no slot in the stored Round queue.
        let advice = if hole
            .planning
            .as_ref()
            .is_some_and(|p| p.authored && !p.smallest.is_empty())
        {
            let op = &mut queue.passes[hole.lower + 1];
            let (next, sites) = (|p: ParseStream| {
                let next = p.parse::<Invocation>()?;
                p.parse::<syn::Token![;]>()?;
                Ok((next, p.parse::<TokenStream>()?))
            })
            .parse2(op.arguments.clone())?;
            *op = next;
            Some(sites)
        } else {
            None
        };
        // Link the entire requested prefix before running a callback. Its
        // endpoint is the first occurrence of B followed by its residuals.
        let mut port = TypeId::of::<cq::Program>();
        let mut prefix = Vec::new();
        for op in &queue.passes {
            if port == TypeId::of::<B>() && op.path != B::path() {
                break;
            }
            let step = self.find(&op.path).ok_or_else(|| {
                syn::Error::new_spanned(
                    &op.path,
                    format!("unregistered compiler step before {}", type_name::<B>()),
                )
            })?;
            if port != step.input {
                return Err(
                    syn::Error::new_spanned(&op.path, "compiler step input type mismatch").into(),
                );
            }
            port = step.output;
            prefix.push(step);
        }
        if port != TypeId::of::<B>() {
            return Err(ExportError(format!(
                "missing compiler boundary {}",
                type_name::<B>()
            )));
        }
        let empty = cq_stage::Context::default();
        let mut value: Option<Box<dyn Any>> = None;
        for (i, (step, op)) in prefix.iter().zip(queue.passes).enumerate() {
            let source = value.as_deref().unwrap_or(&hole.cq);
            let facts = if i < hole.lower { &empty } else { &hole.facts };
            let mut output = (step.run)(source, op.arguments, &mut context, facts)?;
            if i == hole.lower
                && let Some(sites) = &advice
            {
                let physical = output
                    .downcast_ref::<Physical>()
                    .ok_or_else(|| ExportError("smallest advice requires Physical".into()))?;
                let args =
                    cq_stage::planning::resolve_smallest(sites.clone(), context.planning.as_ref())?;
                let edited = cq_rewrite_passes::smallest_intersections(physical, args)?;
                edited.check()?;
                Physical::check_rewrite(physical, &edited)?;
                output = Box::new(edited);
            }
            value = Some(output);
        }
        let Some(value) = value else {
            return Ok((
                (&hole.cq as &dyn Any)
                    .downcast_ref::<B>()
                    .expect("input port")
                    .fresh(),
                0,
            ));
        };
        Ok((
            *value.downcast::<B>().expect("linked result port"),
            prefix.len(),
        ))
    }
}

/// Stock macro interpretations. Additional steps and interfaces are added
/// at the composition root, not in the evaluator or the choice language.
pub fn host() -> Result<Compiler> {
    let mut c = Compiler::default();
    c.step(
        syn::parse_quote!(::mini_linq::passes::plan),
        |source, args, ctx| {
            let (algebra, cq, vo, steps) =
                cq_planning::compile_prefix_with_steps(source, &syn::parse2(args)?)?;
            ctx.planning = Some(Planning {
                reads: cq_planning::first_reads(&cq, &vo),
                steps: steps.0,
            });
            Ok(algebra)
        },
    )?;
    c.step(
        syn::parse_quote!(::mini_linq::passes::prefix_valuation),
        |source, args, _| {
            let (cq, vo) = cq_planning::prefix_valuation(source, &syn::parse2(args)?)?;
            Ok(passes::Ordering::new(cq, vo))
        },
    )?;
    c.step(
        syn::parse_quote!(::cq_datalog::passes::lower_valuation),
        |source, args, ctx| passes::lower_valuation(source, args, &mut ctx.planning),
    )?;
    c.step(
        syn::parse_quote!(::mini_linq::passes::index_demands),
        |source: &Algebra, args, _| {
            passes::no_arguments(args)?;
            let ix = cq_index_policy::compile(source)?;
            cq_index_policy::check(source, &ix)?;
            Ok(ix)
        },
    )?;
    c.step(
        syn::parse_quote!(::mini_linq::passes::lower),
        |source: &Index, args, _| cq_physical_lowering::compile_with(source, args),
    )?;
    c.step(
        syn::parse_quote!(::mini_linq::passes::select),
        |source: &Physical, args, ctx| {
            let (p, s) = cq_structure_selection::compile_with_consumer(
                source,
                args,
                ctx.bind_consumer().as_ref(),
            )?;
            Ok(Realization::new(p, s))
        },
    )?;
    c.boundary::<Physical>("physical")?;
    c.boundary::<Realization>("structures")?;
    Ok(c)
}
