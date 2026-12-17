//! Open, offline scheduling calculus. The kernel knows neither languages nor
//! optimizations. A theory owns the local obligations of each inference rule.
//! See doc/formal/proofs/routes/Schedule.v for the conditional soundness theorem.
#![forbid(unsafe_code)]

use std::fmt;

pub mod contract;
pub mod policy;
pub mod symbolic;

/// Evidence supplied by a strategy. No claimed goals or intermediate results:
/// both are reconstructed by the checker. A rule may carry a typed witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation<R> {
    pub rule: R,
    pub children: Vec<Self>,
}

impl<R> Derivation<R> {
    pub fn leaf(rule: R) -> Self {
        Self {
            rule,
            children: Vec::new(),
        }
    }

    pub fn under(self, rule: R) -> Self {
        Self {
            rule,
            children: vec![self],
        }
    }

    /// Transport the entire tree along a vocabulary injection.
    pub fn map<S>(self, inject: impl Fn(R) -> S + Copy) -> Derivation<S> {
        Derivation {
            rule: inject(self.rule),
            children: self.children.into_iter().map(|d| d.map(inject)).collect(),
        }
    }
}

/// A local rule must establish the parent judgment whenever its ordered
/// premises hold. This is a semantic obligation on the extension, not a
/// property Rust can infer. Neither operation may depend on the search path.
pub trait Theory {
    type Goal;
    type Rule;
    type Artifact;
    type Error;

    fn premises(
        &self,
        goal: &Self::Goal,
        rule: &Self::Rule,
    ) -> Result<Vec<Self::Goal>, Self::Error>;
    fn conclude(
        &self,
        goal: &Self::Goal,
        rule: &Self::Rule,
        children: Vec<Self::Artifact>,
    ) -> Result<Self::Artifact, Self::Error>;
}

/// Disjoint extension: even identically spelled rules cannot shadow each
/// other. Both interpretations must implement the same goal/artifact contract.
pub struct Extend<L, R>(pub L, pub R);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Either<L, R> {
    Left(L),
    Right(R),
}

impl<L, R> Theory for Extend<L, R>
where
    L: Theory,
    R: Theory<Goal = L::Goal, Artifact = L::Artifact, Error = L::Error>,
{
    type Goal = L::Goal;
    type Rule = Either<L::Rule, R::Rule>;
    type Artifact = L::Artifact;
    type Error = L::Error;

    fn premises(
        &self,
        goal: &Self::Goal,
        rule: &Self::Rule,
    ) -> Result<Vec<Self::Goal>, Self::Error> {
        match rule {
            Either::Left(r) => self.0.premises(goal, r),
            Either::Right(r) => self.1.premises(goal, r),
        }
    }

    fn conclude(
        &self,
        goal: &Self::Goal,
        rule: &Self::Rule,
        children: Vec<Self::Artifact>,
    ) -> Result<Self::Artifact, Self::Error> {
        match rule {
            Either::Left(r) => self.0.conclude(goal, r, children),
            Either::Right(r) => self.1.conclude(goal, r, children),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Rejection<E> {
    Arity { expected: usize, actual: usize },
    Rule(E),
}

impl<E: fmt::Display> fmt::Display for Rejection<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Arity { expected, actual } => {
                write!(f, "expected {expected} premises, got {actual}")
            }
            Self::Rule(error) => error.fmt(f),
        }
    }
}

impl<E: std::error::Error> std::error::Error for Rejection<E> {}

/// Check a finite derivation without running the strategy that proposed it.
pub fn replay<T: Theory>(
    theory: &T,
    goal: &T::Goal,
    proof: &Derivation<T::Rule>,
) -> Result<T::Artifact, Rejection<T::Error>> {
    let premises = theory
        .premises(goal, &proof.rule)
        .map_err(Rejection::Rule)?;
    if premises.len() != proof.children.len() {
        return Err(Rejection::Arity {
            expected: premises.len(),
            actual: proof.children.len(),
        });
    }
    let children = premises
        .iter()
        .zip(&proof.children)
        .map(|(subgoal, child)| replay(theory, subgoal, child))
        .collect::<Result<_, _>>()?;
    theory
        .conclude(goal, &proof.rule, children)
        .map_err(Rejection::Rule)
}

/// Strategies are ordinary iterators of derivations. Price only whole checked
/// artifacts. Ties and incomparable costs keep the incumbent. Failure is not a
/// cheap candidate: surface the error, never silently discard a manual choice.
pub fn select<T: Theory, C: PartialOrd, A>(
    theory: &T,
    goal: &T::Goal,
    alternatives: impl IntoIterator<Item = Derivation<T::Rule>>,
    mut evaluate: impl FnMut(T::Artifact) -> Result<(C, A), T::Error>,
) -> Result<Option<(Derivation<T::Rule>, A)>, Rejection<T::Error>> {
    let mut winner = None;
    for proof in alternatives {
        let artifact = replay(theory, goal, &proof)?;
        let (cost, result) = evaluate(artifact).map_err(Rejection::Rule)?;
        if winner.as_ref().is_none_or(|(best, _)| cost < *best) {
            winner = Some((cost, (proof, result)));
        }
    }
    Ok(winner.map(|(_, selected)| selected))
}
