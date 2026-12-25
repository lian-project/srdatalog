//! Placement of authored scalar expressions, before CQ normalization can hide a
//! closed Rust call behind a capture. This proves placement, not replay safety.
//! Rustc checks nominal carrier identities; operations with method syntax are
//! lowered to selected implementations, never dispatched by method lookup.
use crate::{print::HoleHooks, storage::Symbols};
use cq_datalog_support::Fresh;
use cq_lang_datalog_round::{Program, cq::{BodyItem, Query}};
use cq_syntax::{ColumnDecl, RelationDecl, constraint::{Constraint, Term}, rust};
use proc_macro2::TokenStream;
use quote::{ToTokens, quote, quote_spanned};
use std::collections::{BTreeMap, BTreeSet};
use syn::{Expr, Ident, Type, parse_quote, spanned::Spanned};

// Resident scalar whitelist. Adding a carrier or operation is a row here.
/// Identity primitive carriers with device arithmetic, comparison and casts.
const PRIMITIVES: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool"];
/// `DeviceWords` codec calls: method, argument carrier, result carrier. The
/// replay proof (`bindings::replay_safe`) classifies the same table.
pub(crate) const WORD_METHODS: &[(&str, &str, &str)] = &[
    ("dec_u", "u32", "u64"), ("dec_n", "i32", "i64"),
    ("rank_u", "u64", "u32"), ("rank_n", "i64", "i32"),
    ("lookup_u", "u64", "u32"), ("intern_u", "u64", "u32"),
    ("lookup_n", "i64", "i32"), ("intern_n", "i64", "i32"),
];
/// One-argument methods lowered to `::core::primitive::<carrier>::<method>`
/// (`min`/`max` through `Ord`) on a primitive carrier.
pub(crate) const PRIMITIVE_METHODS: &[&str] = &["wrapping_add", "wrapping_sub", "wrapping_mul",
    "saturating_add", "saturating_sub", "saturating_mul", "min", "max"];

#[derive(Clone, PartialEq, Eq)]
struct Carrier { ty: Type, codec: Option<Type> }
impl Carrier {
    fn identity(ty: Type) -> Self { Self { ty, codec: None } }
    fn column(col: &ColumnDecl, symbols: &Symbols) -> Self {
        Self { ty: col.ty.clone(), codec: symbols.codec(col.logical_type_id).cloned() }
    }
    fn primitive(&self) -> Option<Ident> {
        let Type::Path(p) = &self.ty else { return None };
        let id = p.path.get_ident()?;
        (p.qself.is_none() && self.codec.is_none() && PRIMITIVES.contains(&id.to_string().as_str()))
            .then(|| id.clone())
    }
}
#[derive(Clone)]
struct Value { carrier: Carrier, row: bool }
struct Slot {
    name: Ident,
    value: Expr,
    carrier: Carrier,
    diagnostic: String,
    live: bool,
}

pub(crate) struct Inputs {
    symbols: Symbols,
    fresh: Fresh,
    witness: Ident,
    slots: Vec<Slot>,
    // Even `u32` can denote an application-defined type. The check in the
    // caller's Rust scope below establishes identity without a conversion.
    primitives: BTreeSet<Ident>,
    /// Each view's constants by view name: GPU-FixedPrefix fixed values of a
    /// constant-only view.
    views: BTreeMap<String, ViewConstants>,
    /// Hole input declaration names that read a constant-only view.
    reads: BTreeMap<String, String>,
}
/// A view's constants in `View::constants()` order, placed like the atom
/// arguments they replaced, with the slots they read.
struct ViewConstants {
    values: Vec<Expr>,
    slots: BTreeSet<usize>,
    encoded: BTreeSet<usize>,
}
fn error(label: &str, e: impl ToTokens, why: &str) -> syn::Error {
    let text = e.to_token_stream();
    syn::Error::new_spanned(e, format!("GPU Datalog rule `{label}`: `{text}`: {why}"))
}

impl Inputs {
    pub(crate) fn check(program: &Program, hooks: &HoleHooks) -> syn::Result<Self> {
        let src = &program.storage.seminaive.strata.source;
        if let Some(observer) = src.observer.as_ref().or(program.context.observer.as_ref()) {
            return Err(error(&src.name.to_string(), observer, "host observer callback before step"));
        }
        if let Some((rule, path)) = hooks.observe.first_key_value() {
            return Err(error(rule, path, "host observer callback inside rule invocation"));
        }
        Self::stage(program)
    }

    /// Name every slot deterministically: authored rules first, then the
    /// constants of each view (DL-Specialize removed them from the rules;
    /// GPU-FixedPrefix reads them as staged values).
    pub(crate) fn stage(program: &Program) -> syn::Result<Self> {
        let src = &program.storage.seminaive.strata.source;
        let mut fresh = Fresh::new(src);
        let witness = fresh.id("rule_carrier");
        let mut inputs = Self { symbols: Symbols::from_program(&program.storage)?,
            fresh, witness, slots: Vec::new(), primitives: BTreeSet::new(),
            views: BTreeMap::new(), reads: BTreeMap::new() };
        for (i, rule) in src.rules.iter().enumerate().chain(src.invariants.iter().map(|h| (h.rule, &h.source))) {
            let label = src.labels[i].as_ref().unwrap_or(&rule.head.relation).to_string();
            inputs.query(&label, &src.declarations, &mut rule.clone())?;
        }
        for view in &src.views {
            let label = view.name.to_string();
            let base = src.declarations.iter().find(|d| cq_syntax::symbol_name(&d.name) == cq_syntax::symbol_name(&view.base))
                .ok_or_else(|| error(&label, &view.base, "missing view base schema"))?;
            let mut scope = Scope { inputs: &mut inputs, label: &label, vars: BTreeMap::new(),
                encoded: BTreeSet::new(), touched: BTreeSet::new() };
            let mut values = Vec::new();
            for (position, constant) in view.constants() {
                let carrier = Carrier::column(&base.columns[position], &scope.inputs.symbols);
                let mut value = constant.clone();
                scope.expr(&mut value, Some(&carrier))?;
                values.push(value);
            }
            let (slots, encoded) = (scope.touched, scope.encoded);
            inputs.views.insert(cq_syntax::symbol_name(&view.name), ViewConstants { values, slots, encoded });
        }
        let context = &program.context;
        let staged: BTreeSet<String> = src.views.iter().filter(|view| view.repeats().is_empty())
            .map(|view| cq_syntax::symbol_name(&view.name)).collect();
        let view = |relation: usize| context.view(relation)
            .map(|(view, _)| cq_syntax::symbol_name(&view.name))
            .filter(|name| staged.contains(name));
        for layout in context.layouts.iter().chain(&context.delta_layouts) {
            if let Some(name) = view(layout.relation) { inputs.reads.insert(layout.name.to_string(), name); }
        }
        for (index, relation) in context.relations.iter().enumerate() {
            if let (Some(delta), Some(name)) = (&relation.delta, view(index)) { inputs.reads.insert(delta.to_string(), name); }
        }
        for rule in context.strata.iter().flat_map(|stratum| stratum.seeds.iter().chain(&stratum.steps)) {
            let Some(scan) = &rule.scan else { continue };
            let relation = match scan.source {
                cq_lang_datalog_round::InputSource::Delta(relation) => relation,
                cq_lang_datalog_round::InputSource::Layout(layout) => context.layouts[layout].relation,
                cq_lang_datalog_round::InputSource::DeltaLayout(layout) => context.delta_layouts[layout].relation,
            };
            if let Some(name) = view(relation) { inputs.reads.insert(scan.binding.to_string(), name); }
        }
        // Keep the authored rule/expression for nominal diagnostics, including
        // constants that reappear only in a generated key-set hole. Physically
        // bind only the slots actually used by the selected holes.
        for slot in &mut inputs.slots { slot.live = false; }
        inputs.primitives.clear();
        Ok(inputs)
    }

    /// GPU-FixedPrefix: the fixed values of constant-only view `view`, in
    /// `View::fixed()` order: staged operands (`__rule_input_k.0`) or literals.
    pub(crate) fn fixed(&self, view: &str) -> Option<&[Expr]> {
        self.views.get(view).map(|constants| &constants.values[..])
    }

    /// Re-resolve staged slot names in tokens recorded by an earlier macro
    /// expansion (Round binding's fixed values) to this printer's own slot
    /// identifiers, which `setup` defines: identifiers carry their hygiene.
    pub(crate) fn respan(&self, tokens: TokenStream) -> TokenStream {
        use proc_macro2::{Group, TokenTree};
        tokens.into_iter().map(|token| match token {
            TokenTree::Ident(name) => match self.slots.iter().find(|slot| slot.name == name) {
                Some(slot) => TokenTree::Ident(slot.name.clone()),
                None => TokenTree::Ident(name),
            },
            TokenTree::Group(group) => {
                let mut respanned = Group::new(group.delimiter(), self.respan(group.stream()));
                respanned.set_span(group.span());
                TokenTree::Group(respanned)
            }
            token => token,
        }).collect()
    }

    /// Whether a hole reads a view whose fixed values name staged slots: its
    /// generated code then reads those locals, like a staged rule constant.
    pub(crate) fn reads_staged_view(&self, cq: &cq_lang_datalog_round::cq::Program) -> bool {
        cq.query.body.iter().any(|item| matches!(item, BodyItem::Positive { atom }
            if self.reads.get(&atom.relation.to_string()).is_some_and(|view| !self.views[view].slots.is_empty())))
    }

    pub(crate) fn lower(&mut self, cq: &mut cq_lang_datalog_round::cq::Program) -> syn::Result<TokenStream> {
        self.query(&cq.name.to_string(), &cq.declarations, &mut cq.query)
    }

    fn query(&mut self, label: &str, declarations: &[RelationDecl], q: &mut Query) -> syn::Result<TokenStream> {
        let schema = |r: &Ident| declarations.iter().find(|d| d.name == *r)
            .ok_or_else(|| error(label, r, "missing scalar schema"));
        let mut scope = Scope { inputs: self, label, vars: BTreeMap::new(), encoded: BTreeSet::new(), touched: BTreeSet::new() };
        if q.group.is_some() { return Err(error(label, &q.group, "no resident grouping expression")); }
        for capture in &mut q.captures.items {
            match capture {
                cq_syntax::Capture::Let(b) => scope.binding(b)?,
                _ => return Err(error(label, capture, "no resident lowering for host capture guard or domain operation")),
            }
        }
        for item in &mut q.body {
            match item {
                BodyItem::Positive { atom } | BodyItem::Negation(cq_lang_datalog_round::cq::Negation { atom, .. }) => {
                    // A view input reads its fixed values: their slots are
                    // live, and the codec operands among them are encoded.
                    if let Some(view) = scope.inputs.reads.get(&atom.relation.to_string()) {
                        let constants = &scope.inputs.views[view];
                        let (slots, encoded) = (constants.slots.clone(), constants.encoded.clone());
                        for slot in slots {
                            scope.inputs.slots[slot].live = true;
                            if let Some(id) = scope.inputs.slots[slot].carrier.primitive() { scope.inputs.primitives.insert(id); }
                        }
                        scope.encoded.extend(encoded);
                    }
                    for (e, col) in atom.args.iter_mut().zip(&schema(&atom.relation)?.columns) {
                        if matches!(e, Expr::Infer(_)) { continue }
                        let carrier = Carrier::column(col, &scope.inputs.symbols);
                        if let Some(id) = rust::variable(e) {
                            scope.vars.entry(id.to_string()).or_insert(Value { carrier, row: true });
                        } else { scope.expr(e, Some(&carrier))?; }
                    }
                }
                BodyItem::Constraint(c) => scope.constraint(c)?,
                BodyItem::Equality(eq) => if let cq_syntax::EqualityValue::Literal(e) = &mut eq.right {
                    let ty = scope.vars.get(&eq.left.to_string()).map(|v| v.carrier.clone());
                    scope.expr(e, ty.as_ref())?;
                },
                BodyItem::Filter(f) => {
                    if !scope.expr(&mut f.condition, Some(&Carrier::identity(parse_quote!(bool))))?.row {
                        return Err(error(label, &f.condition, "closed host guard controls rule execution"));
                    }
                }
                BodyItem::Let(b) => scope.binding(b)?,
                other => return Err(error(label, other, "no resident scalar lowering")),
            }
        }
        for (e, col) in q.head.args.iter_mut().zip(&schema(&q.head.relation)?.columns) {
            let carrier = Carrier::column(col, &scope.inputs.symbols);
            scope.expr(e, Some(&carrier))?;
        }
        let encoded = scope.encoded.iter().map(|i| {
            let Slot { name, carrier: Carrier { ty, codec }, .. } = &scope.inputs.slots[*i];
            quote!((#name.0, #ty, #codec, #name.1))
        });
        Ok(quote!([#(#encoded),*]))
    }

    /// Accelerated probes must use the ordinary hole's immutable snapshot,
    /// not re-evaluate a capture inside the recursive loop.
    pub(crate) fn dictionary(&self, place: &Ident) -> Option<&Ident> {
        self.slots.iter().find(|slot| slot.live
            && slot.carrier.ty == parse_quote!(::gpu_relational_runtime::word::DeviceWords)
            && rust::variable(&slot.value) == Some(place)).map(|slot| &slot.name)
    }

    pub(crate) fn setup(&self) -> TokenStream {
        let types = self.primitives.iter().map(|id| quote!(let _: fn(#id) -> #id = ::core::convert::identity::<::core::primitive::#id>;));
        let witness = &self.witness;
        let slots = self.slots.iter().filter(|s| s.live).map(|Slot { name, value, carrier, diagnostic, .. }| {
            let Carrier { ty, codec } = carrier;
            let expected = carrier.primitive().map_or_else(|| quote!(#ty), |id| quote!(::core::primitive::#id));
            // Point at the capture but resolve these two generated local names
            // in the same hygiene context as their declarations.
            let span = proc_macro2::Span::call_site().located_at(value.span());
            let check = quote_spanned!(span=> require_exact(v););
            let code = codec.as_ref().map(|c| quote!(<#c as ::gpu_relational_runtime::SymbolCodec<#ty>>::code(&v),));
            quote! { let #name = {
                // Infer the actual place type before checking it. In particular
                // don't coerce &Wrapper to &DeviceWords to satisfy the witness.
                let v = #value;
                let _ = || {
                    #[allow(non_camel_case_types)]
                    #[diagnostic::on_unimplemented(message = #diagnostic)]
                    trait #witness: ::core::marker::Copy {}
                    impl #witness for #expected {}
                    fn require_exact<T: #witness>(_: T) {}
                    #check
                };
                (v, #code)
            }; }
        });
        quote!(#(#types)* #(#slots)*)
    }
}

struct Scope<'a> {
    inputs: &'a mut Inputs,
    label: &'a str,
    vars: BTreeMap<String, Value>,
    encoded: BTreeSet<usize>,
    /// Every slot an expression placed, staged or reused.
    touched: BTreeSet<usize>,
}
impl Scope<'_> {
    fn binding(&mut self, b: &mut cq_syntax::Let) -> syn::Result<()> {
        let syn::Pat::Ident(pat) = &b.pattern else { return Err(error(self.label, &b.pattern, "expected a scalar binder")); };
        if pat.by_ref.is_some() || pat.subpat.is_some() { return Err(error(self.label, pat, "expected a scalar binder")); }
        let hint = b.annotation.as_ref().map(|a| Carrier::identity(a.ty.clone()));
        let value = self.expr(&mut b.expression, hint.as_ref())?;
        self.vars.insert(pat.ident.to_string(), value);
        Ok(())
    }

    fn constraint(&mut self, c: &mut Constraint) -> syn::Result<()> {
        fn terms(scope: &mut Scope<'_>, terms: &mut [&mut Term]) -> syn::Result<()> {
            let ty = terms.iter().find_map(|t| match &**t {
                Term::Variable(id) => scope.vars.get(&id.to_string()).map(|v| v.carrier.clone()), _ => None,
            }).ok_or_else(|| error(scope.label, &*terms[0], "relational filter has no row operand"))?;
            for t in terms { match &mut **t {
                Term::Closed(e) => { scope.expr(e, Some(&ty))?; }
                Term::Literal(e) => { scope.expr(e, Some(&ty))?; }
                Term::Variable(_) => {}
            }}
            Ok(())
        }
        match c {
            Constraint::Compare { left, right, .. } => terms(self, &mut [left, right]),
            Constraint::Between { term, low, high } => terms(self, &mut [term, low, high]),
            Constraint::In { term, literals } => {
                let Term::Variable(id) = term else { return Err(error(self.label, term, "membership requires a row operand")); };
                let ty = self.vars.get(&id.to_string()).ok_or_else(|| error(self.label, &*id, "missing row operand"))?.carrier.clone();
                for e in literals { self.expr(e, Some(&ty))?; }
                Ok(())
            }
            Constraint::Or(branches) => { for c in branches.iter_mut().flatten() { self.constraint(c)?; } Ok(()) }
        }
    }

    fn slot(&mut self, place: &Expr, carrier: &Carrier, origin: &impl ToTokens) -> usize {
        let index = self.inputs.slots.iter().position(|s| s.value == *place && s.carrier == *carrier).unwrap_or_else(|| {
            let name = self.inputs.fresh.id("rule_input");
            let diagnostic = format!("GPU Datalog rule `{}`: `{}` requires a captured `{}` (found `{{Self}}`)",
                self.label, origin.to_token_stream().to_string().replace('{', "{{").replace('}', "}}"),
                carrier.ty.to_token_stream());
            self.inputs.slots.push(Slot { value: place.clone(), name, carrier: carrier.clone(), diagnostic, live: true });
            self.inputs.slots.len() - 1
        });
        self.inputs.slots[index].live = true;
        self.touched.insert(index);
        index
    }

    fn snapshot(&mut self, e: &mut Expr, carrier: Carrier) -> Value {
        let index = self.slot(e, &carrier, e);
        let name = &self.inputs.slots[index].name;
        *e = parse_quote!(#name.0);
        if carrier.codec.is_some() { self.encoded.insert(index); }
        Value { carrier, row: false }
    }

    fn primitive(&mut self, c: &Carrier, at: &Expr) -> syn::Result<Ident> {
        let id = c.primitive().ok_or_else(|| error(self.label, at, "no identity primitive carrier for this operation"))?;
        self.inputs.primitives.insert(id.clone());
        Ok(id)
    }

    // A free place can be staged. No call, index, dereference, qualified
    // path, or other computation is justified by being query-closed.
    fn external(&self, e: &Expr) -> bool {
        match e {
            Expr::Field(f) if f.attrs.is_empty() => self.external(&f.base),
            Expr::Path(p) if p.attrs.is_empty() => rust::variable(e).is_some_and(|id| !self.vars.contains_key(&id.to_string())),
            _ => false,
        }
    }

    fn expr(&mut self, e: &mut Expr, want: Option<&Carrier>) -> syn::Result<Value> {
        // Attribute macros and cfg-expressions need not preserve this tree.
        // In particular they are not evidence that a scalar has been placed.
        let attrs = match &*e {
            Expr::Paren(x) => &x.attrs, Expr::Group(x) => &x.attrs,
            Expr::Path(x) => &x.attrs, Expr::Field(x) => &x.attrs,
            Expr::Lit(x) => &x.attrs, Expr::Tuple(x) => &x.attrs,
            Expr::Unary(x) => &x.attrs, Expr::Cast(x) => &x.attrs,
            Expr::Binary(x) => &x.attrs, Expr::MethodCall(x) => &x.attrs,
            _ => return Err(error(self.label, &*e, "opaque Rust has no resident scalar lowering")),
        };
        if let Some(attr) = attrs.first() { return Err(error(self.label, attr, "opaque expression attribute")); }
        let composite = matches!(e, Expr::Cast(_) | Expr::Binary(_) | Expr::MethodCall(_)
            | Expr::Unary(syn::ExprUnary { op: syn::UnOp::Neg(_) | syn::UnOp::Not(_), .. }));
        let result = self.scalar(e, want)?;
        if !result.row && composite && !cq_syntax::equality::literal(e) {
            // Don't re-evaluate even inert closed arithmetic at each launch.
            // A query-local capture binder is not in scope in the preamble.
            if rust::free_variables(e).names.iter().any(|name| self.vars.contains_key(name)) {
                return Err(error(self.label, &*e, "closed computation depends on a hole-local capture"));
            }
            return Ok(self.snapshot(e, result.carrier));
        }
        Ok(result)
    }

    fn scalar(&mut self, e: &mut Expr, want: Option<&Carrier>) -> syn::Result<Value> {
        if let Expr::Paren(p) = e { return self.expr(&mut p.expr, want); }
        if let Expr::Group(g) = e { return self.expr(&mut g.expr, want); }
        if let Some(v) = rust::variable(e).and_then(|id| self.vars.get(&id.to_string())) { return Ok(v.clone()); }
        let val = |ty: Type, row| Value { carrier: Carrier::identity(ty), row };
        if self.external(e) {
            let carrier = want.ok_or_else(|| error(self.label, &*e, "unresolved capture: no typed input for this place"))?;
            if carrier.codec.is_none() { self.primitive(carrier, e)?; }
            return Ok(self.snapshot(e, carrier.clone()));
        }
        match e {
            Expr::Lit(lit) => {
                if let Some(ty) = want.filter(|c| c.codec.is_some()) { return Ok(self.snapshot(e, ty.clone())); }
                let ty = match &lit.lit {
                    syn::Lit::Int(n) if !n.suffix().is_empty() => syn::parse_str(n.suffix())?,
                    syn::Lit::Int(_) => want.map_or_else(|| parse_quote!(i32), |v| v.ty.clone()),
                    syn::Lit::Bool(_) => parse_quote!(bool),
                    _ => return Err(error(self.label, &*e, "no resident literal carrier")),
                };
                Ok(val(ty, false))
            }
            Expr::Tuple(t) if t.elems.is_empty() => Ok(val(parse_quote!(()), false)),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => {
                // Row bindings are references; one dereference of that binding
                // is a projection, not arbitrary Rust Deref dispatch.
                let id = rust::variable(rust::unparen(&u.expr));
                id.and_then(|id| self.vars.get(&id.to_string())).cloned()
                    .ok_or_else(|| error(self.label, &*e, "dereference is not a row/capture projection"))
            }
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_) | syn::UnOp::Not(_)) => {
                let v = self.expr(&mut u.expr, want)?;
                self.primitive(&v.carrier, &u.expr)?;
                Ok(v)
            }
            Expr::Cast(c) => {
                let v = self.expr(&mut c.expr, None)?;
                self.primitive(&v.carrier, &c.expr)?;
                self.primitive(&Carrier::identity((*c.ty).clone()), &c.expr)?;
                Ok(val((*c.ty).clone(), v.row))
            }
            Expr::Binary(b) => {
                use syn::BinOp::*;
                let comparison = matches!(b.op, Eq(_) | Ne(_) | Lt(_) | Le(_) | Gt(_) | Ge(_));
                if !comparison && !matches!(b.op, Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) | And(_) | Or(_) |
                    BitXor(_) | BitAnd(_) | BitOr(_) | Shl(_) | Shr(_)) {
                    return Err(error(self.label, &*e, "no resident effectful operator"));
                }
                let hint = if comparison { None } else { want };
                let (left, right) = if self.external(rust::unparen(&b.left)) && hint.is_none() {
                    let right = self.expr(&mut b.right, None)?;
                    (self.expr(&mut b.left, Some(&right.carrier))?, right)
                } else {
                    let left = self.expr(&mut b.left, hint)?;
                    let right = self.expr(&mut b.right, Some(&left.carrier))?;
                    (left, right)
                };
                self.primitive(&left.carrier, &b.left)?;
                self.primitive(&right.carrier, &b.right)?;
                Ok(val(if comparison { parse_quote!(bool) } else { left.carrier.ty }, left.row || right.row))
            }
            Expr::MethodCall(m) if m.turbofish.is_none() && m.args.len() == 1 => {
                let method = &m.method;
                let name = method.to_string();
                let word = WORD_METHODS.iter().find(|(m, ..)| *m == name)
                    .map(|(_, input, out)| (syn::parse_str::<Type>(input), syn::parse_str::<Type>(out)));
                if let Some((input, out)) = word {
                    let (input, out) = (input?, out?);
                    if !self.external(&m.receiver) { return Err(error(self.label, &*e, "expected a closed DeviceWords handle")); }
                    let ty: Type = parse_quote!(::gpu_relational_runtime::word::DeviceWords);
                    let slot = self.slot(&m.receiver, &Carrier::identity(ty.clone()), &*m);
                    if !self.expr(&mut m.args[0], Some(&Carrier::identity(input)))?.row {
                        return Err(error(self.label, &*e, "DeviceWords operation has no device row dependency"));
                    }
                    let name = &self.inputs.slots[slot].name;
                    *m.receiver = parse_quote!(#name.0);
                    let (handle, arg) = (&m.receiver, &m.args[0]);
                    // Borrow the transported handle *in device code*. Borrowing
                    // a closed host place would put a host pointer in the kernel.
                    // Parenthesized: as the first operand of a comparison or cast
                    // in statement position, a bare block would end the expression.
                    let local = self.inputs.fresh.id("device_words");
                    *e = parse_quote!(({ let #local = #handle; <#ty>::#method(&#local, #arg) }));
                    return Ok(val(out, true));
                }
                if !PRIMITIVE_METHODS.contains(&name.as_str()) {
                    return Err(error(self.label, &*e, "method has no resident operation"));
                }
                let borrowed = rust::variable(rust::unparen(&m.receiver))
                    .is_some_and(|id| self.vars.contains_key(&id.to_string()));
                let v = self.expr(&mut m.receiver, want)?;
                let id = self.primitive(&v.carrier, &m.receiver)?;
                let arg = self.expr(&mut m.args[0], Some(&v.carrier))?;
                let (recv, arg_expr) = (&m.receiver, &m.args[0]);
                let recv = if borrowed { quote!(*#recv) } else { quote!(#recv) };
                *e = if method == "max" || method == "min" {
                    parse_quote!(<::core::primitive::#id as ::core::cmp::Ord>::#method(#recv, #arg_expr))
                } else { parse_quote!(::core::primitive::#id::#method(#recv, #arg_expr)) };
                Ok(val(v.carrier.ty, v.row || arg.row))
            }
            _ => Err(error(self.label, &*e, "opaque Rust has no resident scalar lowering")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inputs() -> Inputs {
        let plan = crate::print_tests::program_with_symbols(parse_quote!(u32), quote!());
        Inputs::check(&plan, &HoleHooks::default()).unwrap()
    }
    fn query(rule: Query) -> cq_lang_datalog_round::cq::Program {
        syn::parse_quote! {
            struct PathRule;
            relation Edge(x: u32, y: u32);
            relation Path(x: u32, y: u32);
            #rule
        }
    }

    #[test]
    fn codeql_heads_restrictions_and_filters_share_a_staged_scalar() {
        let mut inputs = inputs();
        let mut q = query(parse_quote!(Path(x, k.t) :- Edge(x, y), Path(y, k.t), where x != y, where x != k.t;));
        inputs.lower(&mut q).unwrap();
        assert_eq!(inputs.slots.len(), 1);
        assert_eq!(inputs.slots[0].value, parse_quote!(k.t));
        assert_eq!(inputs.slots[0].carrier.ty, parse_quote!(u32));
        assert!(!q.query.to_token_stream().to_string().contains("k . t"));
        let mut q = query(parse_quote!(Path(*x, *y) :- Edge(x,y), if threshold < *x && *y != threshold;));
        inputs.lower(&mut q).unwrap();
        assert_eq!(inputs.slots.len(), 2);
    }

    #[test]
    fn word_and_integer_methods_use_nominal_device_implementations() {
        let mut inputs = inputs();
        let mut q = query(parse_quote! {
            Path(*x, codec.intern_u(codec.dec_u(*y).max(1u64).wrapping_add(2))) :-
                Edge(x,y), if codec.dec_u(*x) < codec.dec_u(*y);
        });
        inputs.lower(&mut q).unwrap();
        assert_eq!(inputs.slots.len(), 1);
        assert_eq!(inputs.slots[0].carrier.ty, parse_quote!(::gpu_relational_runtime::word::DeviceWords));
        let body = q.query.to_token_stream().to_string();
        assert!(body.contains("DeviceWords > :: dec_u") && body.contains("DeviceWords > :: intern_u"), "{body}");
        assert!(body.contains("Ord > :: max") && body.contains("u64 :: wrapping_add"), "{body}");
        assert!(!body.contains("codec") && !body.contains(". dec_u"));
    }

    // ddisasm-full shapes: a lowered word call is the left operand of a
    // comparison or a cast. Generated code may print such an operand first in
    // a block, where an unparenthesized `{ … } < …` or `{ … } as i64` is a
    // block statement followed by a parse error.
    #[test]
    fn lowered_word_calls_reparse_as_comparison_and_cast_operands() {
        let mut inputs = inputs();
        let mut q = query(parse_quote! {
            Path(*x, codec.intern_u((codec.dec_u(*y) as i64).wrapping_add(1) as u64)) :-
                Edge(x,y), if codec.dec_u(*x) < codec.dec_u(*y), if codec.dec_u(*y) as i64 == 2;
        });
        inputs.lower(&mut q).unwrap();
        let filters = q.query.body.iter().filter_map(|item| match item {
            BodyItem::Filter(f) => Some(&f.condition), _ => None,
        });
        let exprs: Vec<&Expr> = filters.chain(&q.query.head.args).collect();
        assert_eq!(exprs.len(), 4);
        for e in exprs {
            let block: syn::Block = syn::parse2(quote!({ #e })).unwrap_or_else(|err| panic!("{err}: {}", quote!(#e)));
            assert!(matches!(&block.stmts[..], [syn::Stmt::Expr(reparsed, None)] if reparsed == e), "{}", quote!(#e));
        }
    }

    #[test]
    fn opaque_effects_do_not_become_captures_or_device_calls() {
        let mut inputs = inputs();
        for (rule, diagnostic) in [
            (parse_quote!(Path(*x, host(*y)) :- Edge(x,y);), "host"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), if *y != std::env::var_os("X").is_some() as u32;), "var_os"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), where x != settings.fetch();), "fetch"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), !Edge(x, read_clock());), "read_clock"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), if tap!(*x);), "tap"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), if y.host_method(*x);), "host_method"),
            (parse_quote!(Path(*x, codec.lookup_u(1)) :- Edge(x,y);), "device row dependency"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y), let t: u32 = hidden();), "hidden"),
            (parse_quote!(Path(*x,*y) :- Edge(x,y) capture { let t: u32 = hidden(); };), "hidden"),
            (parse_quote!(Path(*x,*z) :- Edge(x,y), for z in 0..*y;), "for z"),
            (parse_quote!(Path(*x,*z) :- Edge(x,y), for z: u32 in 0..*y;), "for z"),
            (parse_quote!(Path(*x,*z) :- Edge(x,y), for z in (match Some(*y) { Some(z) => Some(z), _ => None });), "match"),
        ] {
            let message = inputs.lower(&mut query(rule)).unwrap_err().to_string();
            assert!(message.contains("rule `PathRule`") && message.contains(diagnostic), "{message}");
        }
    }

    #[test]
    fn symbol_fields_are_encoded_once_before_entry_for_all_operand_kinds() {
        let plan = crate::print_tests::program_with_symbols(parse_quote!(Token),
            quote!(symbols(Token => TokenCodec)));
        let mut inputs = Inputs::check(&plan, &HoleHooks::default()).unwrap();
        let mut q = parse_quote! {
            struct Symbols;
            relation Label(t: Token, v: Token);
            relation Chosen(t: Token);
            Chosen(c.tag) :- Label(c.tag, x), where x != c.tag;
        };
        let encoded = inputs.lower(&mut q).unwrap();
        assert_eq!(inputs.slots.len(), 1);
        let name = &inputs.slots[0].name;
        assert_eq!(encoded.to_string(), quote!([(#name.0, Token, TokenCodec, #name.1)]).to_string());
        assert_eq!(inputs.setup().to_string().matches(":: code (").count(), 1);
        assert!(!q.query.to_token_stream().to_string().contains("c . tag"));
    }

    // Exercise rustc's actual message, not just the spelling of the witness.
    // These are the generated pre-entry statements; no CUDA or linking needed.
    #[test]
    fn nominal_errors_report_original_rule_and_expression() {
        use std::{io::Write, process::{Command, Stdio}};
        let mut inputs = inputs();
        let mut q = query(parse_quote!(Path(words.intern_u(*x as u64), meta.tag) :- Edge(x,y);));
        inputs.query("EncodeSeed", &q.declarations, &mut q.query.clone()).unwrap();
        inputs.lower(&mut q).unwrap(); // a generated hole, not the diagnostic's origin
        let setup = inputs.setup();
        let fixture = quote! {
            extern crate self as gpu_relational_runtime;
            pub mod word { #[derive(Clone, Copy)] pub struct DeviceWords; }
            #[derive(Clone, Copy)] struct Foo;
            impl Foo { fn intern_u(&self, _: u64) -> u32 { 0 } }
            impl ::core::ops::Deref for Foo {
                type Target = word::DeviceWords;
                fn deref(&self) -> &Self::Target { panic!("host deref") }
            }
            struct Meta { tag: u64 }
            fn caller(words: Foo, meta: Meta) { #setup }
        };
        let mut child = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .args(["--edition=2024", "--crate-name=carrier_fixture", "--crate-type=lib",
                "--emit=metadata", "--color=never", "-o", "/dev/null", "-"])
            .stdin(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(fixture.to_string().as_bytes()).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(!output.status.success());
        let stderr = String::from_utf8(output.stderr).unwrap();
        for origin in ["words . intern_u (* x as u64)", "meta . tag"] {
            let expected = format!("GPU Datalog rule `EncodeSeed`: `{origin}`");
            assert!(stderr.lines().any(|l| l.starts_with("error") && l.contains(&expected)), "{stderr}");
        }
    }

    #[test]
    fn observer_is_rejected_even_on_a_legacy_batch() {
        let plan = crate::print_tests::program_with_symbols(parse_quote!(u32), quote!());
        let mut hooks = HoleHooks::default();
        hooks.observe.insert("Reach@seed".into(), parse_quote!(effects::watch));
        let message = crate::print::compile_with(&plan, &hooks).unwrap_err().to_string();
        assert!(message.contains("Reach@seed") && message.contains("effects :: watch"), "{message}");
    }
}
