//! Offline transformations. A pass owns its input, obtains a private
//! witness before consuming it, and cannot publish its result until the
//! postcondition succeeds. The extension supplies the semantic argument
//! that success implies preservation; Rust only enforces the protocol.

/// A partial arrow between two representations of the same goal. The
/// intermediate representation and local witness need not be `Clone`.
///
/// ```compile_fail
/// use cq_schedule::contract::Pass;
/// fn invalid(a: Pass<u8, u16, (), ()>, b: Pass<u32, u8, (), ()>) {
///     a.then(b); // u16 is not u32
/// }
/// ```
/// ```compile_fail
/// use cq_schedule::contract::Pass;
/// struct Set;
/// struct Bag;
/// fn invalid(a: Pass<u8, u16, Set, ()>, b: Pass<u16, u8, Bag, ()>) {
///     a.then(b); // matching representations do not imply matching goals
/// }
/// ```
pub struct Pass<A, B, S, E>(Box<dyn Fn(&S, A) -> Result<B, E>>);

/// A borrowing edge. Its result is independent of the input lifetime, so
/// downstream stages can consume the owner while retaining the observation.
/// As with `Pass`, semantic preservation (including interior mutability) is
/// an obligation of the implementation.
pub struct Observation<A, B, S, E>(Box<dyn Fn(&S, &A) -> Result<B, E>>);

impl<A, B, S, E> Observation<A, B, S, E> {
    pub fn checked(
        observe: impl Fn(&S, &A) -> Result<B, E> + 'static,
        validate: impl Fn(&S, &A, &B) -> Result<(), E> + 'static,
    ) -> Self {
        Self(Box::new(move |s, x| {
            let result = observe(s, x)?;
            validate(s, x, &result)?;
            Ok(result)
        }))
    }

    pub fn run(&self, goal: &S, input: &A) -> Result<B, E> {
        (self.0)(goal, input)
    }
}

impl<A: 'static, S: 'static, E: 'static> Pass<A, A, S, E> {
    /// Move through an artifact unchanged, but only if it satisfies a
    /// predicate. The predicate can restrict a result independently of
    /// which producer built it.
    pub fn require(check: impl Fn(&S, &A) -> Result<(), E> + 'static) -> Pass<A, A, S, E> {
        Pass(Box::new(move |spec, value| {
            check(spec, &value)?;
            Ok(value)
        }))
    }
}

impl<A: 'static, B: 'static, S: 'static, E: 'static> Pass<A, B, S, E> {
    /// `prepare` captures precisely the facts needed after ownership moves.
    /// No later component runs after a failed premise, rewrite or check.
    pub fn checked<W>(
        prepare: impl Fn(&S, &A) -> Result<W, E> + 'static,
        transform: impl Fn(A, &W) -> Result<B, E> + 'static,
        validate: impl Fn(&S, &W, &B) -> Result<(), E> + 'static,
    ) -> Self {
        Self(Box::new(move |goal, input| {
            let witness = prepare(goal, &input)?;
            let output = transform(input, &witness)?;
            validate(goal, &witness, &output)?;
            Ok(output)
        }))
    }

    pub fn then<C: 'static>(self, next: Pass<B, C, S, E>) -> Pass<A, C, S, E> {
        Pass(Box::new(move |goal, input| {
            next.run(goal, self.run(goal, input)?)
        }))
    }

    pub fn run(&self, goal: &S, input: A) -> Result<B, E> {
        (self.0)(goal, input)
    }
}
