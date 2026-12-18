//! First-order value syntax. Parse the complete tree, link it against the
//! requested sort, and only then run the package's constructor bodies.
use super::{Definition, Host, Library, Names, qualified, wrong_type};
use proc_macro2::{Span, TokenStream};
use std::{
    any::{Any, TypeId, type_name},
    rc::Rc,
};
use syn::{LitBool, LitInt, Token, parse::ParseStream};

/// An unevaluated constant, literal, or constructor application.
pub struct ValueTerm {
    pub(super) span: Span,
    kind: Kind,
}

enum Kind {
    Constant(String),
    Boolean(bool),
    Integer(LitInt),
    Apply(String, Vec<ValueTerm>),
}

impl syn::parse::Parse for ValueTerm {
    fn parse(p: ParseStream) -> syn::Result<Self> {
        Self::nested(p, 0)
    }
}

impl ValueTerm {
    fn nested(p: ParseStream, depth: usize) -> syn::Result<Self> {
        if depth > 64 {
            return Err(p.error("value nesting exceeds 64"));
        }
        let span = p.span();
        let kind = if p.peek(LitBool) {
            Kind::Boolean(p.parse::<LitBool>()?.value)
        } else if p.peek(LitInt) {
            Kind::Integer(p.parse()?)
        } else {
            let name = qualified(p)?;
            if p.peek(syn::token::Paren) {
                let inner;
                syn::parenthesized!(inner in p);
                let mut args = Vec::new();
                if !inner.is_empty() {
                    loop {
                        args.push(Self::nested(&inner, depth + 1)?);
                        if inner.is_empty() {
                            break;
                        }
                        inner.parse::<Token![,]>()?;
                    }
                }
                Kind::Apply(name, args)
            } else {
                Kind::Constant(name)
            }
        };
        Ok(Self { span, kind })
    }
}

fn literal<T: Clone + 'static, L: 'static>(value: L, span: Span) -> syn::Result<T> {
    (&value as &dyn Any)
        .downcast_ref::<T>()
        .cloned()
        .ok_or_else(|| wrong_type::<T>(span, "literal", type_name::<L>()))
}

fn unsigned<T: Clone + 'static>(n: LitInt) -> syn::Result<T> {
    macro_rules! integers {
        ($($ty:ty),*) => {$(
            if TypeId::of::<T>() == TypeId::of::<$ty>() {
                if !n.suffix().is_empty() && n.suffix() != stringify!($ty) {
                    return Err(wrong_type::<T>(n.span(), "integer literal", n.suffix()));
                }
                return literal(n.base10_parse::<$ty>()?, n.span());
            }
        )*};
    }
    integers!(u8, u16, u32, u64, u128, usize);
    Err(wrong_type::<T>(n.span(), "integer literal", "unsigned integer"))
}

type Call<T, E> = Box<dyn FnOnce() -> Result<T, E>>;
enum Linked<T, E> {
    Value(T),
    Call(Call<T, E>),
}

impl<T, E> Linked<T, E> {
    fn run(self) -> Result<T, E> {
        match self {
            Self::Value(value) => Ok(value),
            Self::Call(call) => call(),
        }
    }
}

// Only this module implements argument decoding. The public registration API
// infers the signature from the tuple, never from a user-supplied parser.
pub trait Arguments: Sized + 'static {
    const ARITY: usize;
    fn link<H: Host, T: 'static>(
        names: Names<'_, H>,
        args: Vec<ValueTerm>,
        make: impl FnOnce(Self) -> Result<T, H::Error> + 'static,
    ) -> Result<Call<T, H::Error>, H::Error>;
}

macro_rules! tuples {
    ($($ty:ident: $arg:ident),*) => {
        impl<$($ty: Clone + 'static),*> Arguments for ($($ty,)*) {
            const ARITY: usize = <[&str]>::len(&[$(stringify!($ty)),*]);
            fn link<H: Host, T: 'static>(
                _names: Names<'_, H>,
                args: Vec<ValueTerm>,
                make: impl FnOnce(Self) -> Result<T, H::Error> + 'static,
            ) -> Result<Call<T, H::Error>, H::Error> {
                let mut args = args.into_iter();
                $(let $arg = _names.link::<$ty>(args.next().expect("checked arity"))?;)*
                debug_assert!(args.next().is_none());
                Ok(Box::new(move || make(($($arg.run()?,)*))))
            }
        }
        tuples!(@rest $($ty: $arg),*);
    };
    (@rest $first:ident: $arg:ident $(, $ty:ident: $var:ident)*) => {
        tuples!($($ty: $var),*);
    };
    (@rest) => {};
}

tuples!(A: a, B: b, C: c, D: d, E: e, F: f, G: g, I: i, J: j, K: k, L: l, M: m);

struct Constructor<H: Host, T> {
    arity: usize,
    link: Box<dyn Fn(Names<'_, H>, Vec<ValueTerm>) -> Result<Call<T, H::Error>, H::Error>>,
}

impl<H: Host> Library<H> {
    /// Register `name(arg, ...)` with a tuple signature of arity 0 through 12.
    /// Each argument resolves bare names relative to this constructor's package.
    pub fn constructor<A: Arguments, T: 'static>(
        &mut self,
        name: &str,
        make: impl Fn(A) -> Result<T, H::Error> + 'static,
    ) -> Result<(), H::Error> {
        let make = Rc::new(make);
        let constructor = Constructor::<H, T> {
            arity: A::ARITY,
            link: Box::new(move |names, args| {
                let make = Rc::clone(&make);
                A::link(names, args, move |values| make(values))
            }),
        };
        self.register(
            name,
            Definition::Constructor(Box::new(constructor), type_name::<T>()),
        )
    }
}

impl<H: Host> Names<'_, H> {
    /// Evaluate exactly one value expression, cloning named constants.
    pub fn evaluate<T: Clone + 'static>(self, args: TokenStream) -> Result<T, H::Error> {
        self.evaluate_term(syn::parse2(args)?)
    }

    /// Evaluate one parsed term, including all its typed subterms.
    pub fn evaluate_term<T: Clone + 'static>(self, term: ValueTerm) -> Result<T, H::Error> {
        self.link(term)?.run()
    }

    fn link<T: Clone + 'static>(self, term: ValueTerm) -> Result<Linked<T, H::Error>, H::Error> {
        let ValueTerm { span, kind } = term;
        let (name, args) = match kind {
            Kind::Boolean(b) => return Ok(Linked::Value(literal(b, span)?)),
            Kind::Integer(n) => return Ok(Linked::Value(unsigned(n)?)),
            Kind::Constant(name) => {
                return Ok(Linked::Value(self.constant::<T>(&self.qualify(name), span)?.clone()));
            }
            Kind::Apply(name, args) => (self.qualify(name), args),
        };
        match self.library.0.get(&name) {
            Some(Definition::Constructor(make, sort)) => {
                let make = make
                    .downcast_ref::<Constructor<H, T>>()
                    .ok_or_else(|| wrong_type::<T>(span, &name, sort))?;
                if args.len() != make.arity {
                    return Err(syn::Error::new(
                        span,
                        format!("`{name}` expects {} arguments, got {}", make.arity, args.len()),
                    ).into());
                }
                let names = self.library.names(&name, self.parameters);
                Ok(Linked::Call((make.link)(names, args)?))
            }
            Some(_) => Err(syn::Error::new(span, format!("`{name}` is not a constructor")).into()),
            None => Err(syn::Error::new(span, format!("unknown constructor `{name}`")).into()),
        }
    }
}
