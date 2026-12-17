use super::{Bindings, Error, Expression, covers, rank};
use std::borrow::Cow;

#[derive(Clone, Copy)]
enum Request<'a> {
    Replay(&'a Bindings),
    Explore(&'a Bindings),
}

type Outcome<E> = Result<(), Error<E>>;
// A failed check is a terminal outcome at its own receipt. It cannot run
// a continuation or be priced. Binding errors are structural, not leaves.
type Yield<'b, T, E> = dyn FnMut(&mut Bindings, Result<T, E>) -> Outcome<E> + 'b;
type Run<'a, T, E> =
    dyn FnOnce(Request<'_>, &mut Bindings, &mut Yield<'_, T, E>) -> Outcome<E> + 'a;

/// Dependent, finite named choices. A computation is consumed once so even
/// `pure` can transfer a non-Clone IR. Rebuild it to replay a receipt.
/// Continuations must be deterministic and finite. They see values, never
/// pins, traversal order, prices or the receipt under construction.
#[must_use]
pub struct Search<'a, T, E>(Box<Run<'a, T, E>>);

impl<'a, T: 'a, E: 'a> Search<'a, T, E> {
    pub fn pure(value: T) -> Self {
        Self::lift(Ok(value))
    }

    /// Linking a reached fragment failed before its domain could be
    /// determined. No leaf exists to filter or score. Keep the diagnostic
    /// even if the request mentions names that fragment would introduce.
    pub fn invalid(message: impl Into<String>) -> Self {
        let message = message.into();
        Self(Box::new(move |_, _, _| Err(Error::Binding(message))))
    }

    /// A checked result at the current path, unlike a linking error.
    pub fn lift(value: Result<T, E>) -> Self {
        Self(Box::new(move |_, path, emit| emit(path, value)))
    }

    /// Run a prefix once per assignment, then explore its continuation
    /// before advancing the prefix. No intermediate collection or ranking.
    pub fn bind<U: 'a>(self, next: impl Fn(T) -> Search<'a, U, E> + 'a) -> Search<'a, U, E> {
        Search(Box::new(move |request, path, emit| {
            (self.0)(request, path, &mut |path, value| match value {
                Ok(x) => (next(x).0)(request, path, emit),
                Err(e) => emit(path, Err(e)),
            })
        }))
    }

    pub fn then<U: 'a>(self, f: impl Fn(T) -> Result<U, E> + 'a) -> Search<'a, U, E> {
        self.bind(move |x| Search::lift(f(x)))
    }

    /// A receipt must cover exactly the choices reached, including parents.
    pub fn replay(self, receipt: &Bindings) -> Result<T, Error<E>> {
        let mut output = None;
        (self.0)(
            Request::Replay(receipt),
            &mut Bindings::new(),
            &mut |path, value| {
                if path != receipt {
                    return Err(Error::Binding(
                        "unknown or inactive choice in replay".into(),
                    ));
                }
                output = Some(value.map_err(Error::Evaluation)?);
                Ok(())
            },
        )?;
        output.ok_or_else(|| Error::Binding("no matching plan".into()))
    }

    /// Pins restrict complete paths, including failed paths.
    pub fn select<C: Ord>(
        self,
        pins: &Bindings,
        price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<(Bindings, T), Error<E>> {
        self.select_where(pins, |_| Ok(true), price)?
            .ok_or_else(|| Error::Binding("no plan satisfies the bindings".into()))
    }

    /// Only successful matching leaves can be tested for eligibility.
    /// An ineligible plan is not a failed check and is never priced.
    pub fn select_where<C: Ord>(
        self,
        pins: &Bindings,
        eligible: impl Fn(&T) -> Result<bool, E>,
        mut price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<Option<(Bindings, T)>, Error<E>> {
        let mut best = None;
        (self.0)(
            Request::Explore(pins),
            &mut Bindings::new(),
            &mut |path, value| {
                if covers(path, pins) {
                    rank(&mut best, Cow::Borrowed(path), value, &eligible, &mut price)?;
                }
                Ok(())
            },
        )?;
        Ok(best.map(|(_, path, value)| (path, value)))
    }
}

impl<'a, T: 'a, E: 'a> From<Expression<'a, T, E>> for Search<'a, T, E> {
    fn from(expr: Expression<'a, T, E>) -> Self {
        Self(Box::new(move |request, path, emit| {
            if expr.sites.is_empty() {
                let outcome = (expr.realize)(path);
                return emit(path, outcome);
            }
            // Validate the newly discovered fragment independently of the
            // request. Malformed declarations must never count as pruning.
            let mut expr = expr;
            // A nested function closes over already bound parameters, not
            // the caller's pins. Specialize only its activation conditions.
            if !path.is_empty() {
                expr.sites.retain_mut(|site| {
                    if site
                        .guards
                        .iter()
                        .any(|(k, v)| path.get(k).is_some_and(|x| x != v))
                    {
                        return false;
                    }
                    site.guards.retain(|(k, _)| !path.contains_key(k));
                    true
                });
            }
            expr.check_sites().map_err(Error::Binding)?;
            let mut visit = |assignment: Bindings| {
                for (name, arm) in assignment {
                    if path.contains_key(&name) {
                        return Err(Error::Binding(format!("duplicate choice site `{name}`")));
                    }
                    path.insert(name, arm);
                }
                let outcome = (expr.realize)(path);
                emit(path, outcome)?;
                // Pop children before their guards, keeping the caller's
                // bindings intact even when a dormant arm has the same key.
                for site in expr.sites.iter().rev() {
                    if site.active(path) {
                        path.remove(&site.name);
                    }
                }
                Ok(())
            };
            match request {
                Request::Replay(receipt) => {
                    // Project only the consumed keys, not every key mentioned
                    // in a dormant branch. Replay checks surplus keys at exit.
                    let mut local = Bindings::new();
                    for binding in expr.consumed(receipt) {
                        let (key, arm) = binding?;
                        local.insert(key.clone(), arm.clone());
                    }
                    visit(local)
                }
                Request::Explore(pins) => {
                    for assignment in expr.assignments(pins) {
                        visit(assignment)?;
                    }
                    Ok(())
                }
            }
        }))
    }
}
