use super::{Context, Value, error};
use std::any::TypeId;

/// One typed request per interpretation. Without an owner, the last
/// successful publication describes the prefix. An owner requires provenance.
pub(super) struct Report {
    ty: TypeId,
    owner: Option<usize>,
    state: State,
    value: Option<Value>,
}

enum State {
    Waiting,
    Direct,
    Pending,
    Consume,
    Done,
}

impl Report {
    pub(super) fn new<T: 'static>(owner: Option<usize>) -> Self {
        Self {
            ty: TypeId::of::<T>(),
            owner,
            state: State::Waiting,
            value: None,
        }
    }

    pub(super) fn begin(&mut self, index: usize) {
        if self.owner.is_none_or(|owner| index == owner) {
            self.state = State::Direct;
        }
    }

    // Prefix.report: only a checked owner can open a chain. In Pending
    // the input port is T by induction on linked steps. An unrelated
    // translation permanently closes that chain, even if T reappears.
    pub(super) fn finish(&mut self, output: TypeId, input: &mut Option<Value>) {
        self.state = match self.state {
            State::Consume => {
                self.value = input.take();
                State::Done
            }
            State::Direct | State::Pending if self.owner.is_some() && output == self.ty => {
                State::Pending
            }
            State::Direct | State::Pending => State::Done,
            State::Waiting => State::Waiting,
            State::Done => State::Done,
        };
    }

    pub(super) fn result<T: 'static>(self) -> Option<T> {
        self.value
            .map(|v| *v.downcast().expect("requested report type"))
    }
}

impl Context {
    /// Compute only when this invocation is selected to publish T. The
    /// enclosing pass and all later checks must succeed before T escapes.
    pub fn report<T: 'static>(
        &mut self,
        compute: impl FnOnce() -> syn::Result<T>,
    ) -> syn::Result<()> {
        if let Some(request) = &mut self.report
            && request.ty == TypeId::of::<T>()
            && matches!(request.state, State::Direct)
        {
            request.value = Some(Box::new(compute()?));
            request.state = State::Done;
        }
        Ok(())
    }

    /// For a split producer: transfer the checked operand after the
    /// consuming stage succeeds. Never accept an arbitrary replacement T.
    pub fn report_input<T: 'static>(&mut self) -> syn::Result<()> {
        if let Some(request) = &mut self.report
            && request.ty == TypeId::of::<T>()
            && matches!(request.state, State::Pending)
        {
            if self.input != request.ty {
                return Err(error("observation does not match the consumed port"));
            }
            request.state = State::Consume;
        }
        Ok(())
    }
}
