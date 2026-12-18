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

/// Lower a validated decision, independently of the language that selected
/// it. The context is borrowed at emission, never forwarded to graph edges.
/// ProviderV1.Backend.packet_sound and emission_sound are semantic obligations:
/// a successful check must relate this packet to this exact decision.
pub trait Backend: 'static {
    type Error;
    type Context<'a>: ?Sized;
    type Goal: Copy + 'static;
    type Plan: 'static;
    type Program: 'static;
    type Output: 'static;
    const GOAL: Self::Goal;
    const GRAPH: &'static str;

    fn check(program: &Self::Program, plan: &Self::Plan) -> Result<(), Self::Error>;
    fn emit(
        context: &Self::Context<'_>,
        plan: Self::Plan,
        program: Self::Program,
    ) -> Result<Self::Output, Self::Error>;
}

/// One checked backend alternative. Keep each packet paired with the exact
/// plan it implements. No `Clone` is needed for either representation.
pub struct CheckedProgram<B: Backend> {
    plan: Rc<B::Plan>,
    program: B::Program,
}

impl<B: Backend> CheckedProgram<B> {
    fn new(plan: Rc<B::Plan>, program: B::Program) -> Result<Self, B::Error> {
        B::check(&program, &plan)?;
        Ok(Self { plan, program })
    }

    pub fn plan(&self) -> &B::Plan {
        &self.plan
    }

    pub fn program(&self) -> &B::Program {
        &self.program
    }

    /// Consume the winner *after* search releases the generator and losing
    /// alternatives. Graph.closed_graph accounts for slots, not hidden aliases.
    pub fn emit(self, context: &B::Context<'_>) -> Result<B::Output, B::Error>
    where
        B::Error: From<syn::Error>,
    {
        let plan = Rc::try_unwrap(self.plan)
            .map_err(|_| error::<B::Error>("compiler graph retained the selected plan"))?;
        B::emit(context, plan, self.program)
    }
}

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

type Elaborator<H, T> = Box<dyn Fn(Names<'_, H>, TokenStream) -> Result<T, <H as Host>::Error>>;

enum Definition<H: Host> {
    Constant(Box<dyn Any>, &'static str),
    Constructor(Box<dyn Any>, &'static str),
    Transform(Elaborator<H, Edge<H>>),
    Extension(H::Extension),
}

pub struct Library<H: Host = ()>(BTreeMap<String, Definition<H>>);
impl<H: Host> Default for Library<H> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<H: Host> Library<H> {
    /// Fast path for a deterministic graph. The caller establishes the
    /// selected plan's validity, just as for [`Self::search_backend`].
    pub fn compile_backend<B: Backend<Error = H::Error>>(
        &self,
        source: &str,
    ) -> Result<impl Fn(&B::Context<'_>, Rc<B::Plan>) -> Result<B::Output, H::Error> + use<B, H>, H::Error> {
        let graph = self.compile_graph::<Rc<B::Plan>, B::Program, _>(B::GOAL, source)?;
        Ok(move |context: &B::Context<'_>, plan: Rc<B::Plan>| {
            let program = graph(Rc::clone(&plan))?;
            CheckedProgram::<B>::new(plan, program)?.emit(context)
        })
    }

    /// A host statement is resolved in the same namespace as graph words.
    pub fn extend(&mut self, name: &str, definition: H::Extension) -> Result<(), H::Error> {
        self.register(name, Definition::Extension(definition))
    }
    pub fn extension(&self, name: &str) -> syn::Result<Option<&H::Extension>> {
        match self.0.get(name) {
            Some(Definition::Extension(def)) => Ok(Some(def)),
            Some(Definition::Constant(..) | Definition::Constructor(..)) => {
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

    /// Register a typed value constructor. Its argument grammar belongs to
    /// the package, and bare names in it resolve relative to the constructor.
    pub fn constructor<T: 'static>(
        &mut self,
        name: &str,
        f: impl Fn(Names<'_, H>, TokenStream) -> Result<T, H::Error> + 'static,
    ) -> Result<(), H::Error> {
        // Erase the elaborator, not its output: check T before running package code.
        let make: Elaborator<H, T> = Box::new(f);
        self.register(
            name,
            Definition::Constructor(Box::new(make), std::any::type_name::<T>()),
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

/// One unevaluated `path` or `path(tokens)` in a package argument grammar.
/// Parse the entire outer syntax before invoking any of the constructors.
pub struct ValueTerm {
    span: proc_macro2::Span,
    name: String,
    args: Option<TokenStream>,
}

impl syn::parse::Parse for ValueTerm {
    fn parse(p: ParseStream) -> syn::Result<Self> {
        let span = p.span();
        let name = qualified(p)?;
        let args = if p.peek(syn::token::Paren) {
            let inner;
            syn::parenthesized!(inner in p);
            Some(inner.parse()?)
        } else {
            None
        };
        Ok(Self { span, name, args })
    }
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

fn wrong_type<T>(span: proc_macro2::Span, name: &str, sort: &str) -> syn::Error {
    syn::Error::new(
        span,
        format!(
            "`{name}` has type {sort}, expected {}",
            std::any::type_name::<T>()
        ),
    )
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
        self.constant(&self.qualify(qualified(input)?), span)
    }

    fn constant<T: 'static>(self, name: &str, span: proc_macro2::Span) -> syn::Result<&'a T> {
        match self.library.0.get(name) {
            Some(Definition::Constant(value, sort)) => value
                .downcast_ref::<T>()
                .ok_or_else(|| wrong_type::<T>(span, name, sort)),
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

    /// Evaluate exactly one `path` or `path(tokens)` as an owned value.
    /// Constants are cloned. Constructors receive the unparsed inner tokens
    /// and inherit the enclosing parameters, but use their own namespace.
    pub fn evaluate<T: Clone + 'static>(self, args: TokenStream) -> Result<T, H::Error> {
        self.evaluate_term(syn::parse2(args)?)
    }

    /// Elaborate `key => value, ...` as a total map on the supplied finite
    /// domain. Equality is on evaluated keys, never spellings. Results are
    /// returned in domain order, independent of the order of the entries.
    pub fn table<K: Clone + Eq + 'static, V: Clone + 'static, const N: usize>(
        self,
        args: TokenStream,
        domain: [K; N],
    ) -> Result<[V; N], H::Error> {
        let entries = (|p: ParseStream| {
            p.parse_terminated(
                |p| {
                    let key = p.parse::<ValueTerm>()?;
                    p.parse::<Token![=>]>()?;
                    Ok((key, p.parse::<ValueTerm>()?))
                },
                Token![,],
            )
        })
        .parse2(args)?;
        if entries.len() != N {
            return Err(error(format!("expected exactly {N} table entries")));
        }
        let mut values: [Option<V>; N] = std::array::from_fn(|_| None);
        for (key, value) in entries {
            let span = key.span;
            let key = self.evaluate_term::<K>(key)?;
            let i = domain.iter().position(|k| k == &key)
                .ok_or_else(|| syn::Error::new(span, "key outside the table domain"))?;
            if values[i].is_some() {
                return Err(syn::Error::new(span, "duplicate table key").into());
            }
            values[i] = Some(self.evaluate_term(value)?);
        }
        // N distinct, in-domain entries cover all N slots.
        Ok(values.map(|v| v.expect("total table")))
    }

    /// Use the same typed lookup for a term embedded in a larger expression.
    pub fn evaluate_term<T: Clone + 'static>(self, term: ValueTerm) -> Result<T, H::Error> {
        let ValueTerm { span, name, args } = term;
        let name = self.qualify(name);
        let Some(args) = args else {
            return Ok(self.constant::<T>(&name, span)?.clone());
        };
        match self.library.0.get(&name) {
            Some(Definition::Constructor(make, sort)) => {
                let make = make
                    .downcast_ref::<Elaborator<H, T>>()
                    .ok_or_else(|| wrong_type::<T>(span, &name, sort))?;
                make(self.library.names(&name, self.parameters), args)
            }
            Some(_) => Err(syn::Error::new(span, format!("`{name}` is not a constructor")).into()),
            None => Err(syn::Error::new(span, format!("unknown constructor `{name}`")).into()),
        }
    }
}
