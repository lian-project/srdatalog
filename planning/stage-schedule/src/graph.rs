//! Stage contracts for a graph of any host, independent of its planner.
use super::error;
use cq_schedule::contract::Pass;
use cq_schedule_graph::{Host, Library};
use cq_stage::Language;
use proc_macro2::TokenStream;
use std::any::TypeId;

pub trait Stages {
    type Error;

    /// The language must accept the output as a rewrite of the input.
    fn rewrite<A: Language + 'static>(
        &mut self,
        name: &str,
        run: impl Fn(&A, TokenStream) -> syn::Result<A> + Clone + 'static,
    ) -> Result<(), Self::Error>;

    /// The package owes the simulation between the two representations.
    fn translation<A: Language + 'static, B: Language + 'static>(
        &mut self,
        name: &str,
        run: impl Fn(&A, TokenStream) -> syn::Result<B> + Clone + 'static,
    ) -> Result<(), Self::Error>;
}

impl<H: Host> Stages for Library<H> {
    type Error = H::Error;

    fn rewrite<A: Language + 'static>(
        &mut self,
        name: &str,
        run: impl Fn(&A, TokenStream) -> syn::Result<A> + Clone + 'static,
    ) -> Result<(), H::Error> {
        stage(self, name, run, Some(A::check_rewrite))
    }

    fn translation<A: Language + 'static, B: Language + 'static>(
        &mut self,
        name: &str,
        run: impl Fn(&A, TokenStream) -> syn::Result<B> + Clone + 'static,
    ) -> Result<(), H::Error> {
        if TypeId::of::<A>() == TypeId::of::<B>() {
            return Err(error("same-language operations require a rewrite contract").into());
        }
        stage(self, name, run, None)
    }
}

fn stage<H: Host, A: Language + 'static, B: Language + 'static>(
    lib: &mut Library<H>,
    name: &str,
    run: impl Fn(&A, TokenStream) -> syn::Result<B> + Clone + 'static,
    rewrite: Option<fn(&A, &B) -> syn::Result<()>>,
) -> Result<(), H::Error> {
    if A::terminal() {
        return Err(error("cannot consume a terminal compiler language").into());
    }
    lib.pass::<A, B, (), _>(name, move |_, args| {
        let run = run.clone();
        Ok(move |_: &(), _: &mut H::Facts| {
            let args = args.clone();
            let run = run.clone();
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
                        return Err(error("ST-Consumer: compiler changed output demand").into());
                    }
                    if let Some(check) = rewrite {
                        check(&source, &output)?;
                    }
                    Ok(output)
                },
                |_, context, result| {
                    if !result.context().is_subset(context) {
                        return Err(error("CTX-Entry: compiler invented a context fact").into());
                    }
                    Ok(())
                },
            ))
        })
    })
}
