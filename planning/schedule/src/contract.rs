//! Offline transformations. A pass owns its input, obtains a private
//! witness before consuming it, and cannot publish its result until the
//! postcondition succeeds. The extension supplies the semantic argument
//! that success implies preservation; Rust only enforces the protocol.

use crate::symbolic::Search;
use std::rc::Rc;

/// A dependent family of checked lowerings. Only `A`, `B`, the goal and
/// error type cross the package boundary. Neither the private IR nor the
/// property witness has to be serializable, comparable, or cloneable.
///
/// `Optimization.v`: the provider must justify that successful analysis
/// establishes the intermediate representation relation, and that the
/// final check implies the same specification and the promised properties.
/// These obligations are semantic; Rust enforces the order of checks.
pub struct Optimization<A, B, S, E>(Box<dyn Fn(&S, A) -> Search<'static, B, E>>);

impl<A: 'static, B: 'static, S: Copy + 'static, E: std::fmt::Display + 'static>
    Optimization<A, B, S, E>
{
    /// Capture facts before moving the input. Generate a finite computation
    /// over private IRs. For each reached alternative derive its properties,
    /// lower it once, and check the actual output against those properties.
    /// The callbacks must be deterministic for replay.
    pub fn checked<W: 'static, I: 'static, P: 'static>(
        prepare: impl Fn(&S, &A) -> Result<W, E> + 'static,
        generate: impl Fn(&S, A, &W) -> Search<'static, I, E> + 'static,
        analyze: impl Fn(&S, &W, &I) -> Result<P, E> + 'static,
        lower: impl Fn(I, &P) -> Result<B, E> + 'static,
        validate: impl Fn(&S, &W, &P, &B) -> Result<(), E> + 'static,
    ) -> Self {
        Self::staged(
            move |goal, input| {
                let witness = prepare(goal, &input)?;
                Ok((generate(goal, input, &witness), witness))
            },
            move |goal, witness, ir| {
                let properties = analyze(goal, witness, &ir)?;
                Ok((lower(ir, &properties)?, properties))
            },
            validate,
        )
    }

    /// Focus a child search with its own goal `T` and representations `C`
    /// and `D`. Project once, retaining the original input or the facts
    /// required to justify replacement in a private frame `F`.
    ///
    /// Each reached child result moves into `plug`. Its witness `W` must
    /// relate the selected result to the actual parent output checked by
    /// `validate`. Neither the frame nor any representation needs `Clone`.
    /// The child participates in the enclosing search and replay; none of
    /// these callbacks may depend on traversal order.
    pub fn nested<T, C, D: 'static, F: 'static, W>(
        project: impl Fn(&S, A) -> Result<(T, C, F), E> + 'static,
        child: impl Fn(T, C) -> Search<'static, D, E> + 'static,
        plug: impl Fn(&S, &F, D) -> Result<(B, W), E> + 'static,
        validate: impl Fn(&S, &F, &W, &B) -> Result<(), E> + 'static,
    ) -> Self {
        Self::staged(
            move |goal, input| {
                let (target, source, frame) = project(goal, input)?;
                Ok((child(target, source), frame))
            },
            plug,
            validate,
        )
    }

    fn staged<I: 'static, F: 'static, W>(
        start: impl Fn(&S, A) -> Result<(Search<'static, I, E>, F), E> + 'static,
        lower: impl Fn(&S, &F, I) -> Result<(B, W), E> + 'static,
        validate: impl Fn(&S, &F, &W, &B) -> Result<(), E> + 'static,
    ) -> Self {
        let finish = Rc::new(move |goal: &S, frame: &F, value: I| {
            let (output, witness) = lower(goal, frame, value)?;
            validate(goal, frame, &witness, &output)?;
            Ok(output)
        });
        Self(Box::new(move |&goal, input| {
            // Before the domain is known, a misplaced binding cannot hide
            // a failure to establish the input contract.
            let (choices, frame) = match start(&goal, input) {
                Ok(started) => started,
                Err(e) => return Search::invalid(e.to_string()),
            };
            let finish = Rc::clone(&finish);
            choices.then(move |value| finish(&goal, &frame, value))
        }))
    }

    pub fn run(&self, goal: &S, input: A) -> Search<'static, B, E> {
        (self.0)(goal, input)
    }
}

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

    /// Bind the context, not the artifact. A Boolean observation can be
    /// used as an eligibility predicate and an ordered one as a price in
    /// [`crate::policy::plan`]. Keep them separate: replay still checks
    /// eligibility, but never evaluates or validates the price.
    pub fn for_goal<'a>(&'a self, goal: &'a S) -> impl Fn(&A) -> Result<B, E> + 'a {
        move |input| self.run(goal, input)
    }
}

impl<A: 'static, B: 'static, S: 'static, E: 'static> Observation<A, B, S, E> {
    /// `ObservationDemand.obs_then`: the consumer sees only the checked
    /// intermediate value, never the original artifact.
    pub fn then<C: 'static>(self, next: Observation<B, C, S, E>) -> Observation<A, C, S, E> {
        Observation(Box::new(move |goal, input| {
            let value = self.run(goal, input)?;
            next.run(goal, &value)
        }))
    }

    /// `ObservationDemand.obs_pair`: share the input, not its ownership.
    /// A failed observation or validation stops the pair at the first error.
    pub fn pair<C: 'static>(self, right: Observation<A, C, S, E>) -> Observation<A, (B, C), S, E> {
        Observation(Box::new(move |goal, input| {
            let left = self.run(goal, input)?;
            Ok((left, right.run(goal, input)?))
        }))
    }
}

impl<A: 'static, B: 'static, S: Copy + 'static, E: std::fmt::Display + 'static>
    Observation<A, B, S, E>
{
    /// Generate dependent alternatives from a checked view. Only that view
    /// and the goal determine the domain; retain the owner once for lowering
    /// and checking each reached implementation. Neither the owner, the view
    /// nor a proposal has to be cloneable.
    ///
    /// As with [`Optimization::checked`], discovery must be deterministic
    /// and each successful check must establish preservation. Return the
    /// search unranked: pins, budgets and prices belong to the whole plan.
    pub fn alternatives<I: 'static, O: 'static, W>(
        self,
        offer: impl Fn(&S, &B) -> Search<'static, I, E> + 'static,
        lower: impl Fn(&S, &A, &B, I) -> Result<(O, W), E> + 'static,
        validate: impl Fn(&S, &A, &B, &W, &O) -> Result<(), E> + 'static,
    ) -> Optimization<A, O, S, E> {
        Optimization::staged(
            move |goal, input| {
                let view = self.run(goal, &input)?;
                Ok((offer(goal, &view), (input, view)))
            },
            move |goal, (input, view), choice| lower(goal, input, view, choice),
            move |goal, (input, view), witness, output| {
                validate(goal, input, view, witness, output)
            },
        )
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
