//! Embed registered stage packages at a Round hole. The Round binding
//! and slot numbering live here, not the choice of optimizer or backend.
use crate::{Library, focus};
use cq_cost_model::record::{ExportError, Result};
use cq_lang_datalog_round::{Hole, HoleInterface};
use cq_stage::Language;
use cq_stage_schedule::{Boundary, Queue, RegionInput, Registry};
use std::{any::TypeId, rc::Rc};

type Install = fn(&mut Library, &str, Rc<Compiler>) -> Result<()>;
#[derive(Default)]
pub struct Compiler {
    pub stages: Registry,
    interfaces: Vec<(String, Install)>,
}
impl Compiler {
    pub fn boundary<B: Boundary>(&mut self, name: &str) -> Result<()> {
        self.stages.boundary::<B>()?;
        self.interfaces
            .push((name.to_owned(), focus::boundary::<B>));
        Ok(())
    }

    /// A region may change representation; its result must be a rewrite
    /// of the reference program obtained at the output boundary.
    pub fn region<A: Language + Clone + 'static, B: Boundary>(&mut self, name: &str) -> Result<()> {
        if TypeId::of::<A>() == TypeId::of::<B::Program>() {
            return Err(ExportError(
                "use a boundary for a same-stage rewrite".into(),
            ));
        }
        if !self.stages.has_boundary::<B>() {
            return Err(ExportError("unregistered output boundary".into()));
        }
        self.interfaces
            .push((name.to_owned(), focus::region::<A, B>));
        Ok(())
    }

    pub fn library(self: &Rc<Self>) -> Result<Library> {
        let mut lib = Library::default();
        for (name, install) in &self.interfaces {
            install(&mut lib, name, Rc::clone(self))?;
        }
        Ok(lib)
    }

    pub fn queue(hole: &Hole) -> syn::Result<Queue<'_>> {
        Ok(Queue::new(&hole.cq, hole.invocation_pipeline()?).with_facts(hole.lower, &hole.facts))
    }

    fn host_queue<'a>(&self, hole: &'a Hole) -> Result<Queue<'a>> {
        if hole.binding.is_some() || hole.interface == HoleInterface::Batch {
            return Err(ExportError(
                "expected a host rule without device bindings".into(),
            ));
        }
        let queue = hole.invocation_pipeline()?;
        // A path introduced by elaboration wraps a stored slot. Its effect
        // cannot be ignored even if that slot is the end of the prefix.
        for (live, stored) in queue.passes.iter().zip(&hole.pipeline.passes) {
            if live.path != stored.path && !self.stages.is_wrapper(&live.path) {
                return Err(
                    syn::Error::new_spanned(&live.path, "unregistered compiler wrapper").into(),
                );
            }
        }
        Ok(Queue::new(&hole.cq, queue).with_facts(hole.lower, &hole.facts))
    }

    pub(crate) fn point<B: Boundary>(
        &self,
        hole: &Hole,
    ) -> Result<(Rc<B::Program>, Rc<B::Program>, usize)> {
        let (before, position) = self.stages.project::<B>(self.host_queue(hole)?)?;
        let before = Rc::new(before);
        Ok((Rc::clone(&before), before, position))
    }
    pub(crate) fn segment<A: Language + 'static, B: Boundary>(
        &self,
        hole: &Hole,
    ) -> Result<(RegionInput<A>, Rc<B::Program>, usize)> {
        let (input, before, position) = self.stages.region::<A, B>(self.host_queue(hole)?)?;
        Ok((input, Rc::new(before), position))
    }
}
