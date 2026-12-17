use super::{Bindings, Error, Expression, improves};

#[derive(Clone, Copy)]
enum Request<'a> {
    Replay(&'a Bindings),
    Explore(&'a Bindings),
}

type Outcome<E> = Result<(), Error<E>>;
type Yield<'b, T, E> = dyn FnMut(&mut Bindings, T) -> Outcome<E> + 'b;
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

    pub fn lift(value: Result<T, E>) -> Self {
        Self(Box::new(move |_, path, emit| {
            emit(path, value.map_err(Error::Evaluation)?)
        }))
    }

    /// Run a prefix once per assignment, then explore its continuation
    /// before advancing the prefix. No intermediate collection or ranking.
    pub fn bind<U: 'a>(self, next: impl Fn(T) -> Search<'a, U, E> + 'a) -> Search<'a, U, E> {
        Search(Box::new(move |request, path, emit| {
            (self.0)(request, path, &mut |path, value| {
                (next(value).0)(request, path, emit)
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
                if path.len() != receipt.len() {
                    return Err(Error::Binding(
                        "unknown or inactive choice in replay".into(),
                    ));
                }
                output = Some(value);
                Ok(())
            },
        )?;
        output.ok_or_else(|| Error::Binding("no matching plan".into()))
    }

    /// Pins restrict complete paths. A site may only exist under some
    /// prefixes. Incompatible prefixes are not errors; broken checks are.
    pub fn select<C: Ord>(
        self,
        pins: &Bindings,
        mut price: impl FnMut(&T) -> Result<C, E>,
    ) -> Result<(Bindings, T), Error<E>> {
        let mut best = None;
        (self.0)(
            Request::Explore(pins),
            &mut Bindings::new(),
            &mut |path, value| {
                if pins.iter().all(|(k, v)| path.get(k) == Some(v)) {
                    let cost = price(&value).map_err(Error::Evaluation)?;
                    if improves(&best, &cost, path) {
                        best = Some((cost, path.clone(), value));
                    }
                }
                Ok(())
            },
        )?;
        best.map(|(_, path, value)| (path, value))
            .ok_or_else(|| Error::Binding("no plan satisfies the bindings".into()))
    }
}

impl<'a, T: 'a, E: 'a> From<Expression<'a, T, E>> for Search<'a, T, E> {
    fn from(expr: Expression<'a, T, E>) -> Self {
        Self(Box::new(move |request, path, emit| {
            if expr.sites.is_empty() {
                return emit(path, (expr.realize)(path).map_err(Error::Evaluation)?);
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
            let mut space = expr.constrain(Bindings::new()).map_err(Error::Binding)?;
            let supplied = match request {
                Request::Replay(b) | Request::Explore(b) => b,
            };
            let mut local = Bindings::new();
            for site in &space.expr.sites {
                if path.contains_key(&site.name) {
                    return Err(Error::Binding(format!(
                        "duplicate choice site `{}`",
                        site.name
                    )));
                }
                if let Some(arm) = supplied.get(&site.name) {
                    local.insert(site.name.clone(), arm.clone());
                }
            }
            let mut visit = |assignment: Bindings| {
                path.extend(assignment);
                let value = (space.expr.realize)(path).map_err(Error::Evaluation)?;
                emit(path, value)?;
                for site in &space.expr.sites {
                    path.remove(&site.name);
                }
                Ok(())
            };
            match request {
                Request::Replay(_) => {
                    space.validate_receipt(&local)?;
                    visit(local)
                }
                Request::Explore(_) => {
                    if space.expr.close_pins(&mut local).is_err() {
                        return Ok(());
                    }
                    space.pins = local;
                    for assignment in space.candidates() {
                        visit(assignment)?;
                    }
                    Ok(())
                }
            }
        }))
    }
}
