//! Checked first-order compiler graphs. The parser and executor depend on
//! Rust tokens and the scheduling calculus, not on a particular compiler.
#![forbid(unsafe_code)]
use cq_schedule::symbolic::Expression;
use proc_macro2::TokenStream;
use std::{any::Any, collections::BTreeMap, rc::Rc};
use syn::{
    Ident, Token,
    ext::IdentExt,
    parse::{ParseStream, Parser},
};

mod graph;
use graph::Edge;
pub use graph::{Executable, Function};

/// A language embedding can add words in the same lexical namespace and
/// provide a scoped environment for specializing deterministic passes. Its
/// final accounting must succeed before any specialized graph can escape.
pub trait Host: 'static {
    type Error: From<syn::Error> + std::fmt::Display + 'static;
    type Facts: 'static;
    type Extension: 'static;
    fn with_facts<T>(
        f: impl FnOnce(&mut Self::Facts) -> Result<T, Self::Error>,
    ) -> Result<T, Self::Error>;
}

impl Host for () {
    type Error = syn::Error;
    type Facts = ();
    type Extension = std::convert::Infallible;
    fn with_facts<T>(f: impl FnOnce(&mut ()) -> syn::Result<T>) -> syn::Result<T> {
        f(&mut ())
    }
}

fn error<E: From<syn::Error>>(message: impl std::fmt::Display) -> E {
    syn::Error::new(proc_macro2::Span::call_site(), message).into()
}

enum Definition<H: Host> {
    Constant(Box<dyn Any>, &'static str),
    Transform(Box<dyn Fn(Names<'_, H>, TokenStream) -> Result<Edge<H>, H::Error>>),
    Extension(H::Extension),
}

pub struct Library<H: Host = ()>(BTreeMap<String, Definition<H>>);
impl<H: Host> Default for Library<H> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<H: Host> Library<H> {
    /// A host statement is resolved in the same namespace as graph words.
    pub fn extend(&mut self, name: &str, definition: H::Extension) -> Result<(), H::Error> {
        self.register(name, Definition::Extension(definition))
    }
    pub fn extension(&self, name: &str) -> syn::Result<Option<&H::Extension>> {
        match self.0.get(name) {
            Some(Definition::Extension(def)) => Ok(Some(def)),
            Some(Definition::Constant(..)) => {
                Err(error(format!("`{name}` is a value, not a statement")))
            }
            Some(Definition::Transform(_)) => {
                Err(error(format!("`{name}` requires a pipeline or function")))
            }
            None => Ok(None),
        }
    }
    /// Fully qualified public names, not the grammar or replay parameters.
    pub fn vocabulary(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    pub fn names<'a>(&'a self, operation: &'a str, parameters: &'a Parameters) -> Names<'a, H> {
        Names {
            library: self,
            parameters,
            namespace: operation.rsplit_once("::").map_or("", |(prefix, _)| prefix),
        }
    }

    /// The identifier is not forwarded to the compiler. Binding another
    /// name to the same value has the same meaning.
    pub fn constant<T: 'static>(&mut self, name: &str, value: T) -> Result<(), H::Error> {
        self.register(
            name,
            Definition::Constant(Box::new(value), std::any::type_name::<T>()),
        )
    }

    fn register(&mut self, name: &str, word: Definition<H>) -> Result<(), H::Error> {
        use std::collections::btree_map::Entry;
        identifier(name)?;
        if matches!(name, "match" | "fn") {
            return Err(error(format!("`{name}` is reserved")));
        }
        match self.0.entry(name.to_owned()) {
            Entry::Vacant(slot) => {
                slot.insert(word);
                Ok(())
            }
            Entry::Occupied(_) => Err(error(format!("duplicate schedule definition `{name}`"))),
        }
    }

    /// Link an entire vocabulary or none of it. Empty prefix imports the
    /// words directly. A nonempty prefix creates a qualified namespace.
    pub fn install(&mut self, prefix: &str, package: Self) -> Result<(), H::Error> {
        if !prefix.is_empty() {
            identifier(prefix)?;
            if matches!(prefix, "match" | "fn") {
                return Err(error(format!("`{prefix}` is a reserved namespace")));
            }
        }
        let incoming = if prefix.is_empty() {
            package.0
        } else {
            package
                .0
                .into_iter()
                .map(|(word, op)| (format!("{prefix}::{word}"), op))
                .collect()
        };
        if let Some(name) = incoming.keys().find(|k| self.0.contains_key(*k)) {
            return Err(error(format!("duplicate schedule definition `{name}`")));
        }
        self.0.extend(incoming);
        Ok(())
    }
}
pub fn identifier(name: &str) -> syn::Result<()> {
    let ident = Ident::parse_any.parse_str(name)?;
    if ident != name {
        return Err(error(format!("invalid schedule name `{name}`")));
    }
    Ok(())
}

pub fn qualified(p: ParseStream) -> syn::Result<String> {
    let mut name = p.call(Ident::parse_any)?.to_string();
    while p.peek(Token![::]) {
        p.parse::<Token![::]>()?;
        name.push_str("::");
        name.push_str(&p.call(Ident::parse_any)?.to_string());
    }
    Ok(name)
}

/// Lexical environment of an operation during elaboration. The parser
/// requests a nominal sort; the operation still checks its own premises.
pub struct Names<'a, H: Host = ()> {
    library: &'a Library<H>,
    namespace: &'a str,
    parameters: &'a Parameters,
}

pub struct Parameter {
    name: String,
    labels: Vec<String>,
    used: std::cell::Cell<bool>,
}
pub type Parameters = [Rc<Parameter>];

/// `k <- {a,b}; t` binds one finite response in t. A case can read it
/// many times, including in a nested compiler function. No arm is run
/// during elaboration and independent domains are never multiplied here.
pub fn parameters<T: 'static, E: From<syn::Error> + 'static>(
    p: ParseStream,
    outer: &Parameters,
    body: impl FnOnce(&Parameters) -> syn::Result<Expression<'static, T, E>>,
) -> syn::Result<Expression<'static, T, E>> {
    let mut scope = std::borrow::Cow::Borrowed(outer);
    let mut declarations = Vec::new();
    while !p.is_empty() {
        let ahead = p.fork();
        let name = qualified(&ahead)?;
        if !ahead.peek(Token![<]) {
            break;
        }
        if scope.iter().any(|v| v.name == name) {
            return Err(p.error(format!("duplicate parameter `{name}`")));
        }
        qualified(p)?;
        p.parse::<Token![<]>()?;
        p.parse::<Token![-]>()?;
        let domain;
        syn::braced!(domain in p);
        let labels: Vec<_> = domain
            .parse_terminated(Ident::parse_any, Token![,])?
            .into_iter()
            .map(|id| id.to_string())
            .collect();
        p.parse::<Token![;]>()?;
        declarations.push(
            Expression::<(), E>::parameter(name.clone(), labels.clone())
                .map_err(|e| domain.error(e))?,
        );
        scope.to_mut().push(Rc::new(Parameter {
            name,
            labels,
            used: false.into(),
        }));
    }
    let result = body(&scope)?;
    if declarations.is_empty() {
        return Ok(result);
    }
    if let Some(v) = scope[outer.len()..].iter().find(|v| !v.used.get()) {
        return Err(p.error(format!("unused parameter `{}`", v.name)));
    }
    Ok(Expression::sequence(declarations)
        .pair(result)
        .then(|(_, x)| Ok(x)))
}

pub fn cases<T: 'static, E: From<syn::Error> + 'static>(
    p: ParseStream,
    scope: &Parameters,
    arm: impl Fn(ParseStream) -> syn::Result<Expression<'static, T, E>>,
) -> syn::Result<Expression<'static, T, E>> {
    p.parse::<Token![match]>()?;
    let name = qualified(p)?;
    let parameter = scope
        .iter()
        .find(|v| v.name == name)
        .ok_or_else(|| p.error(format!("unbound parameter `{name}`")))?;
    let arms;
    syn::braced!(arms in p);
    let mut branches = BTreeMap::new();
    while !arms.is_empty() {
        let label = arms.call(Ident::parse_any)?.to_string();
        arms.parse::<Token![=>]>()?;
        let body;
        syn::braced!(body in arms);
        if branches.insert(label.clone(), arm(&body)?).is_some() {
            return Err(body.error(format!("repeated arm `{label}`")));
        }
        if !body.is_empty() {
            return Err(body.error("unexpected tokens after match arm"));
        }
        if arms.peek(Token![,]) {
            arms.parse::<Token![,]>()?;
        }
    }
    if branches.len() != parameter.labels.len()
        || !parameter.labels.iter().all(|v| branches.contains_key(v))
    {
        return Err(arms.error(format!(
            "match `{name}` requires exactly {:?}",
            parameter.labels
        )));
    }
    parameter.used.set(true);
    Ok(Expression::cases(name.clone(), branches, move || {
        error(format!("unbound parameter `{name}`"))
    }))
}

impl<H: Host> Copy for Names<'_, H> {}
impl<H: Host> Clone for Names<'_, H> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<'a, H: Host> Names<'a, H> {
    /// Resolve one identifier in a larger argument grammar. A bare name
    /// belongs to the operation's package; qualified paths are absolute.
    pub fn resolve<T: 'static>(self, input: ParseStream) -> syn::Result<&'a T> {
        let span = input.span();
        let name = self.qualify(qualified(input)?);
        match self.library.0.get(&name) {
            Some(Definition::Constant(value, sort)) => value.downcast_ref::<T>().ok_or_else(|| {
                syn::Error::new(
                    span,
                    format!(
                        "`{name}` has type {sort}, expected {}",
                        std::any::type_name::<T>()
                    ),
                )
            }),
            Some(_) => Err(syn::Error::new(span, format!("`{name}` is not a constant"))),
            None => Err(syn::Error::new(span, format!("unknown constant `{name}`"))),
        }
    }

    fn qualify(self, name: String) -> String {
        if self.namespace.is_empty() || name.contains("::") {
            name
        } else {
            format!("{}::{name}", self.namespace)
        }
    }

    /// Resolve an embedding's word using the same lexical qualification as a constant.
    pub fn extension(self, args: TokenStream) -> Result<&'a H::Extension, H::Error> {
        let name = self.qualify(qualified.parse2(args)?);
        self.library
            .extension(&name)?
            .ok_or_else(|| error(format!("unknown schedule definition `{name}`")))
    }
    pub fn value<T: 'static>(self, args: TokenStream) -> Result<&'a T, H::Error> {
        Ok((|p: ParseStream| self.resolve::<T>(p)).parse2(args)?)
    }
}
