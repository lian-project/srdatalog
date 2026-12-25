//! Optional consequences of affine recursive steps in a checked Round. A
//! branch changes one coordinate and can replace ignored columns with fresh
//! witnesses. Every other named column survives unchanged. Branches sharing
//! that projection can therefore justify consecutive distances from one seed.
//! This never discharges an ordinary rule or any of its delta pivots.
use super::{BodyItem, Program, RelationDecl, cq, rust, symbol_name};
use cq_syntax::{Atom, constraint::{Constraint, Term}};
use std::collections::BTreeMap;
use syn::{BinOp, Expr, ExprMethodCall, Ident, Lit, Type, UnOp};

#[derive(Debug)]
pub struct Expansion {
    /// First selected self-pivot variant, in Round step order.
    pub variant: usize,
    pub branches: Vec<Branch>,
}

#[derive(Debug)]
pub struct Branch {
    /// Round hole ID and source rule index of this self-pivot variant.
    pub hole: usize,
    pub rule: usize,
    /// Recursive read and affine let, in source body order.
    pub read: usize,
    pub next: usize,
    /// Receiver columns in declaration order.
    pub point: usize,
    pub stride: usize,
    pub words: Option<Ident>,
}

// Only peel syntax with no attributes: e.g. a cfg expression may disappear.
fn peel(mut e: &Expr) -> &Expr {
    loop {
        e = match e {
            Expr::Paren(p) if p.attrs.is_empty() => &p.expr,
            Expr::Group(g) if g.attrs.is_empty() => &g.expr,
            _ => return e,
        };
    }
}

fn variable(e: &Expr) -> Option<&Ident> {
    match e {
        Expr::Path(p) if p.attrs.is_empty() => rust::variable(e),
        _ => None,
    }
}

fn copy(e: &Expr) -> Option<&Ident> {
    match peel(e) {
        Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, UnOp::Deref(_)) =>
            variable(peel(&u.expr)),
        _ => None,
    }
}

fn method(e: &Expr) -> Option<&ExprMethodCall> {
    match peel(e) {
        Expr::MethodCall(m) if m.attrs.is_empty() && m.turbofish.is_none() && m.args.len() == 1 => Some(m),
        _ => None,
    }
}

fn affine(e: &Expr) -> Option<(&Ident, &Ident, Option<&Ident>)> {
    let outer = method(e)?;
    let (add, words) = if outer.method == "lookup_u" {
        (method(&outer.args[0])?, Some(variable(peel(&outer.receiver))?))
    } else {
        (outer, None)
    };
    if add.method != "wrapping_add" { return None; }
    fn operand<'a>(e: &'a Expr, words: Option<&Ident>) -> Option<&'a Ident> {
        let Some(words) = words else { return copy(e) };
        let dec = method(e)?;
        if dec.method != "dec_u" || variable(peel(&dec.receiver))? != words { return None; }
        copy(&dec.args[0])
    }
    Some((operand(&add.receiver, words)?, operand(&add.args[0], words)?, words))
}

fn primitive(ty: &Type) -> Option<&Ident> {
    let Type::Path(p) = ty else { return None };
    if p.qself.is_some() { return None; }
    p.path.get_ident()
}

const INTEGERS: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"];

fn integer(ty: &Ident) -> bool {
    INTEGERS.iter().any(|&name| ty == name)
}

fn literal(e: &Expr) -> bool {
    let e = match peel(e) {
        Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, UnOp::Neg(_)) => peel(&u.expr),
        e => e,
    };
    matches!(e, Expr::Lit(l) if l.attrs.is_empty() && matches!(&l.lit,
        Lit::Int(n) if n.suffix().is_empty() || INTEGERS.contains(&n.suffix())))
}

fn plain(decl: &RelationDecl) -> bool {
    decl.columns.iter().all(|c| c.domain.is_none()
        && primitive(&c.ty).is_some_and(|id| id == "u32" || id == "i32"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Ready,
    // Only a successful positive join can establish a snapshot code. A
    // negative probe or a comparison, even for equality, cannot pin a lookup.
    Lookup(&'static str),
}

struct Scope<'a> {
    old: &'a str,
    words: Option<String>,
    bound: BTreeMap<String, Value>,
}

impl Scope<'_> {
    fn allowed(&self, name: &str) -> bool {
        !name.starts_with("__cq_") && self.words.as_deref() != Some(name)
    }

    fn ready(&self, id: &Ident, filter: bool) -> bool {
        let name = symbol_name(id);
        (filter || name != self.old) && self.bound.get(&name) == Some(&Value::Ready)
    }

    fn codec(&self, m: &ExprMethodCall) -> bool {
        variable(peel(&m.receiver)).is_some_and(|id| self.words.as_ref() == Some(&symbol_name(id)))
    }

    // No unbound Rust places. Only the codec chosen by the affine let can
    // occur as an external name, and lookup is not a scalar subexpression.
    fn scalar(&self, e: &Expr, filter: bool) -> bool {
        let e = peel(e);
        if let Some(id) = variable(e).or_else(|| copy(e)) {
            return self.ready(id, filter);
        }
        let pure = |e: &Expr| self.scalar(e, filter);
        match e {
            Expr::Unary(u) if u.attrs.is_empty() && matches!(u.op, UnOp::Not(_)) => pure(&u.expr),
            Expr::Binary(b) if b.attrs.is_empty() => matches!(b.op,
                BinOp::Eq(_) | BinOp::Ne(_) | BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_)
                | BinOp::Ge(_) | BinOp::And(_) | BinOp::Or(_)) && pure(&b.left) && pure(&b.right),
            Expr::Cast(c) if c.attrs.is_empty() => primitive(&c.ty).is_some_and(integer) && pure(&c.expr),
            Expr::MethodCall(_) => method(e).is_some_and(|m| {
                let name = &m.method;
                let receiver = if name == "dec_u" || name == "dec_n" {
                    self.codec(m)
                } else {
                    (name == "wrapping_add" || name == "wrapping_sub" || name == "wrapping_mul")
                        && pure(&m.receiver)
                };
                receiver && pure(&m.args[0])
            }),
            Expr::Lit(l) if l.attrs.is_empty() && matches!(l.lit, Lit::Bool(_)) => true,
            _ => literal(e),
        }
    }

    fn bind(&mut self, binding: &cq_syntax::Let, next: bool, columns: &[Option<String>]) -> Option<()> {
        let syn::Pat::Ident(pat) = &binding.pattern else { return None };
        let name = symbol_name(&pat.ident);
        if binding.capture.is_some() || !pat.attrs.is_empty() || pat.by_ref.is_some()
            || pat.mutability.is_some() || pat.subpat.is_some() || !self.allowed(&name)
            || self.bound.contains_key(&name) || columns.iter().flatten().any(|id| *id == name)
        {
            return None;
        }
        let ty = match &binding.annotation {
            Some(a) => Some(primitive(&a.ty).filter(|id| integer(id) || *id == "bool")?),
            None => None,
        };
        if next && ty? != "u32" { return None; }
        let value = match method(&binding.expression) {
            Some(m) if m.method == "lookup_u" || m.method == "lookup_n" => {
                let code = if m.method == "lookup_u" { "u32" } else { "i32" };
                if !self.codec(m) || ty.is_some_and(|id| id != code) || !self.scalar(&m.args[0], next) {
                    return None;
                }
                Value::Lookup(code)
            }
            _ if self.scalar(&binding.expression, next) => Value::Ready,
            _ => return None,
        };
        self.bound.insert(name, value);
        Some(())
    }

    fn atom(&mut self, atom: &Atom, decl: &RelationDecl, positive: bool, recursive: bool) -> Option<()> {
        if !plain(decl) || atom.args.len() != decl.arity() { return None; }
        for (arg, column) in atom.args.iter().zip(&decl.columns) {
            if matches!(arg, Expr::Infer(i) if i.attrs.is_empty()) || literal(arg) { continue; }
            let name = symbol_name(variable(arg)?);
            if !self.allowed(&name) || (!recursive && name == self.old) { return None; }
            if positive {
                let value = self.bound.entry(name).or_insert(Value::Ready);
                if let Value::Lookup(code) = *value {
                    if primitive(&column.ty)? != code { return None; }
                    *value = Value::Ready;
                }
            } else if !self.bound.contains_key(&name) {
                return None;
            }
        }
        Some(())
    }
}

fn branch<'a, 'q>(
    query: &'q cq::Query, hole: usize, rule: usize, read: usize, members: &[usize],
    resolve: impl Fn(&Ident) -> Option<(usize, &'a RelationDecl)>,
) -> Option<(Branch, &'q Atom)> {
    if query.group.is_some() || !query.captures.items.is_empty() { return None; }
    let BodyItem::Positive { atom: input } = query.body.iter().nth(read)? else { return None };
    if symbol_name(&input.relation) != symbol_name(&query.head.relation) { return None; }
    let (receiver, row) = resolve(&input.relation)?;
    if input.args.len() != row.arity() || query.head.args.len() != row.arity() { return None; }
    let mut columns: Vec<Option<String>> = Vec::with_capacity(row.arity());
    let mut changed = None;
    for (i, (arg, head)) in input.args.iter().zip(&query.head.args).enumerate() {
        let output = copy(head)?;
        if matches!(arg, Expr::Infer(_)) {
            columns.push(None);
            continue;
        }
        let name = symbol_name(variable(arg)?);
        if columns.iter().flatten().any(|n| *n == name) { return None; }
        if name != symbol_name(output) && changed.replace((i, output)).is_some() { return None; }
        columns.push(Some(name));
    }
    let (point, output) = changed?;
    let old = columns[point].as_deref()?;
    let output = symbol_name(output);
    let (next, binding) = query.body.iter().enumerate().find_map(|(i, item)| {
        let BodyItem::Let(b) = item else { return None };
        let syn::Pat::Ident(pat) = &b.pattern else { return None };
        (symbol_name(&pat.ident) == output).then_some((i, b))
    })?;
    let (x, s, words) = affine(&binding.expression)?;
    let codec = words.map(symbol_name);
    if symbol_name(x) != old || codec.as_ref().is_some_and(|id| id.starts_with("__cq_")) {
        return None;
    }
    let step = symbol_name(s);
    let stride = columns.iter().position(|id| id.as_ref() == Some(&step))?;
    if point == stride || primitive(&row.columns[point].ty)? != "u32"
        || primitive(&row.columns[stride].ty)? != "u32" { return None; }

    let mut scope = Scope { old, words: codec, bound: BTreeMap::new() };
    for (i, item) in query.body.iter().enumerate() {
        match item {
            BodyItem::Positive { atom } if i == read => scope.atom(atom, row, true, true)?,
            BodyItem::Positive { atom } => {
                let (relation, decl) = resolve(&atom.relation)?;
                if relation == receiver { return None; }
                scope.atom(atom, decl, true, false)?;
            }
            BodyItem::Negation(n) => {
                let (relation, decl) = resolve(&n.atom.relation)?;
                if relation == receiver || members.contains(&relation) { return None; }
                scope.atom(&n.atom, decl, false, false)?;
            }
            BodyItem::Let(b) => scope.bind(b, i == next, &columns)?,
            BodyItem::Filter(f) if f.capture.is_none() && scope.scalar(&f.condition, true) => {}
            BodyItem::Constraint(Constraint::Compare {
                left: Term::Variable(x), right: Term::Variable(y), ..
            }) if scope.ready(x, true) && scope.ready(y, true) => {}
            _ => return None,
        }
    }
    if scope.bound.values().any(|v| *v != Value::Ready) { return None; }
    for arg in &query.head.args {
        if !scope.ready(copy(arg)?, false) { return None; }
    }
    Some((Branch { hole, rule, read, point, stride, next, words: words.cloned() }, input))
}

fn select<'a>(mut candidates: impl Iterator<Item = (usize, Branch, &'a Atom)>) -> Option<Expansion> {
    let (variant, first, input) = candidates.next()?;
    let mut branches = vec![first];
    for (_, branch, other) in candidates {
        let first = &branches[0];
        // A field discarded by any branch cannot be a key in another one.
        if (branch.point, branch.stride, &branch.words) == (first.point, first.stride, &first.words)
            && input.args.iter().zip(&other.args).all(|(a, b)| {
                matches!(a, Expr::Infer(_)) == matches!(b, Expr::Infer(_))
            })
        {
            branches.push(branch);
        }
    }
    Some(Expansion { variant, branches })
}

/// Recognize the compatible self-pivot branches of one checked Round member.
/// Changing positive witnesses are sound: their later additions are still
/// covered by the ordinary variants. Negative witnesses must be frozen.
pub fn eligible(program: &Program, index: usize, relation: usize) -> Option<Expansion> {
    let ctx = &program.context;
    let stratum = ctx.strata.get(index)?;
    if ctx.observer.is_some() || program.policy.timing != "none" || !stratum.members.contains(&relation) {
        return None;
    }
    let inc = &program.storage.seminaive;
    let resolve = |name: &Ident| {
        let r = ctx.position(name)?;
        // DL-Specialize may have factored a literal out of the atom.
        // A constant-only subtree is the same positive membership with
        // its fixed prefix restored. Never drop a view predicate, turn a
        // second recursive occurrence into a guard, or replay a capture.
        if let Some((view, base)) = ctx.view(r) {
            if base == relation || !view.predicates.is_empty() || !view.repeats().is_empty()
                || !plain(&ctx.relations[base].declaration)
                || !view.constants().iter().all(|(_, e)| literal(e))
            { return None; }
        }
        Some((r, &ctx.relations[r].declaration))
    };
    select(stratum.steps.iter().filter_map(|step| {
        if step.head != relation || !step.guards.is_empty() { return None; }
        let v = &inc.variants[step.variant];
        let (branch, input) = branch(&inc.strata.source.rules[v.rule], step.hole, v.rule,
            v.delta?, &stratum.members, resolve)?;
        Some((step.variant, branch, input))
    }))
}

/// One positive self-pivot whose transition is itself a join. A witness may
/// choose just one successor: every pivot still runs in the ordinary program.
/// Unlike an affine branch the next step consumes the *whole* previous output.
pub fn chain(program: &Program, index: usize, relation: usize) -> Option<usize> {
    let ctx = &program.context;
    if ctx.observer.is_some() || program.policy.timing != "none" { return None; }
    let inc = &program.storage.seminaive;
    ctx.strata[index].steps.iter().find_map(|step| {
        if step.head != relation || !step.guards.is_empty() { return None; }
        let v = &inc.variants[step.variant];
        let q = &inc.strata.source.rules[v.rule];
        if q.group.is_some() || !q.captures.items.is_empty() || q.body.len() != 3 { return None; }
        let read = v.delta?;
        let BodyItem::Positive { atom: input } = &q.body[read] else { return None };
        if ctx.position(&input.relation)? != relation { return None; }
        let mut carried = false;
        let mut point = None;
        let mut columns = BTreeMap::new();
        for (x, y) in input.args.iter().zip(&q.head.args) {
            let out = symbol_name(copy(y)?);
            if matches!(x, Expr::Infer(_)) { continue; }
            let name = symbol_name(variable(x)?);
            if columns.insert(name.clone(), ()).is_some() { return None; }
            if name == out { carried = true; }
            else if point.replace((name, out)).is_some() { return None; }
        }
        let (old, new) = point?;
        if !carried || columns.contains_key(&new) { return None; }
        let mut scope = Scope { old: "", words: None, bound: BTreeMap::new() };
        for (i, item) in q.body.iter().enumerate() {
            let BodyItem::Positive { atom } = item else { return None };
            let r = ctx.position(&atom.relation)?;
            if i != read && (r == relation || ctx.view(r).is_some_and(|(_, base)| base == relation)) {
                return None;
            }
            // No captures, expressions or user predicates in the replay.
            if atom.args.iter().any(|a| !matches!(a, Expr::Infer(_)) && variable(a).is_none()) {
                return None;
            }
            scope.atom(atom, &ctx.relations[r].declaration, true, i == read)?;
        }
        if !q.head.args.iter().all(|a| copy(a).is_some_and(|id| scope.ready(id, true))) { return None; }
        // The old point must actually be a key in the transition.
        q.body.iter().enumerate().any(|(i, item)| i != read && matches!(item,
            BodyItem::Positive { atom } if atom.args.iter().filter_map(variable).any(|x| symbol_name(x) == old)
        )).then_some(step.variant)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use syn::parse_quote;

    fn recognize(rules: &[(usize, cq::Query)]) -> Option<Expansion> {
        let source: crate::seminaive::source::Program = parse_quote! {
            struct Routes;
            relation Trail(k:u32, p:u32, s:u32, mark:u32, scale:i32);
            relation Sample(p:u32, width:u32, value:u32, offset:i32);
            relation Open(p:u32);
            relation Span(lo:u32, hi:u32);
            relation Signed(n:i32);
            relation Wide(p:u64);
            relation Codes(p:u32 in (codes));
            output Trail;
            Trail(*k,*p,*s,*v,*t) :- Trail(k,p,s,v,t);
        };
        let resolve = |name: &Ident| {
            source.declarations.iter().enumerate().find(|(_, decl)| decl.name == *name)
        };
        select(rules.iter().enumerate().filter_map(|(i, (read, q))| {
            let (b, input) = branch(q, 20 + i, i, *read, &[0, 1], resolve)?;
            Some((10 + i, b, input))
        }))
    }

    #[test]
    fn preserves_the_projection_across_compatible_writers_only() {
        let step: cq::Query = parse_quote! {
            Trail(*key,*y,*s,*v,*t) :- Span(lo,hi), Trail(key,x,s,_,t),
                let y: u32 = ((*x).wrapping_add((*s))), Sample(y,s,v,_),
                where lo <= y, where y < hi, !Open(y), if (*x).wrapping_add(*s) < *hi;
        };
        let e = recognize(&[
            (3, step.clone()), // A changing positive guard's pivot is not the recursive pivot.
            (1, step),
            (0, parse_quote! {
                Trail(*k,*y,*s,*v,*t) :- Trail(k,x,s,v,t), let y:u32 = (*x).wrapping_add(*s);
            }),
            (0, parse_quote! {
                Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*k);
            }),
            (0, parse_quote! {
                Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_sub(*s);
            }),
            (0, parse_quote! {
                Trail(*k,*z,*d,*k,*t) :- Trail(k,p,d,_,t), let z:u32 = (*p).wrapping_add(*d);
            }),
        ]).unwrap();
        let [a, b] = &e.branches[..] else { panic!("unexpected branches: {e:?}") };
        assert_eq!(e.variant, 11);
        assert_eq!((a.hole, a.rule, a.read, a.next, a.point, a.stride), (21, 1, 1, 2, 1, 2));
        assert_eq!((b.hole, b.rule, b.read, b.next), (25, 5, 0, 1));
        assert!(a.words.is_none());
    }

    #[test]
    fn signed_and_unsigned_lookup_witnesses_share_a_codec() {
        let e = recognize(&[
            (0, parse_quote! {
                Trail(*k,*y,*s,*v,*t) :- Trail(k,x,s,_,t), Span(lo,hi), Open((0u32)),
                    let y:u32 = dict.lookup_u(dict.dec_u((*x)).wrapping_add(dict.dec_u((*s)))),
                    Sample(y,s,a,_),
                    let v:u32 = dict.lookup_u(dict.dec_u((*k)).wrapping_add(dict.dec_u((*a)))),
                    Open(v), !Open(y), where lo <= k, where k <= hi,
                    if dict.dec_u((*hi)) >= dict.dec_u((*x)).wrapping_add(dict.dec_u((*s))),
                    if dict.dec_u((*x)).wrapping_add(dict.dec_u((*s))).wrapping_add(dict.dec_u((*s))) <= dict.dec_u((*hi));
            }),
            (0, parse_quote! {
                Trail(*k,*y,*s,*v,*t) :- Trail(k,x,s,_,t), Open((1u32)),
                    let y:u32 = dict.lookup_u(dict.dec_u((*x)).wrapping_add(dict.dec_u((*s)))),
                    Sample(y,s,_,a),
                    let v:u32 = dict.lookup_u(((dict.dec_u((*k)) as i64)
                        .wrapping_add(dict.dec_n((*t)).wrapping_mul(dict.dec_n((*a)))) as u64)),
                    Open(v), let w:i32 = dict.lookup_n(dict.dec_n(*t).wrapping_sub(dict.dec_n(*a))),
                    Signed(w), if dict.dec_n(*w) > 0 && *v != *k;
            }),
            (0, parse_quote! {
                Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t),
                    let y:u32 = other.lookup_u(other.dec_u(*x).wrapping_add(other.dec_u(*s))), Open(y);
            }),
        ]).unwrap();
        let [a, b] = &e.branches[..] else { panic!("unexpected branches: {e:?}") };
        assert_eq!((a.next, b.next), (3, 2));
        assert!(a.words.as_ref().is_some_and(|id| id == "dict"));
    }

    #[test]
    fn rejects_unsafe_projection_or_replay() {
        for (case, q) in [
            parse_quote!(Trail(*k,*y,*s,*x,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,v,t), let y:u32 = (*x).wrapping_add(*s);),
            parse_quote!(Trail(*k,*y,*s,*s,*t) :- Trail(k,x,s,s,t), let y:u32 = (*x).wrapping_add(*s);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*x);),
            parse_quote!(Trail(*k,y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), Open(x);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), let z:u32 = *x, Open(z);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), !Sample(y,s,_,_);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), Trail(k,y,s,_,t);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), let y:u32 = *s;),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), if *y < limit;),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), if log(*y);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), if *y / *k > 0;),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), Wide(_);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), Codes(_);),
            parse_quote!(Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t), let y:u32 = (*x).wrapping_add(*s), Open(__cq_tmp);),
        ].into_iter().enumerate() {
            assert!(recognize(&[(0, q)]).is_none(), "accepted case {case}");
        }
    }

    #[test]
    fn lookups_must_be_pinned_before_use_and_cannot_shadow_the_handle() {
        for tail in [
            quote::quote!(!Open(y)),
            quote::quote!(if *y != *k, Open(y)),
            quote::quote!(where y <= k, Open(y)),
            quote::quote!(let z:u64 = dict.dec_u(*y), Open(y)),
            quote::quote!(Signed(y)),
            quote::quote!(Open(y), if other.dec_u(*y) > 0),
            quote::quote!(Open(y), Open(dict)),
            quote::quote!(Open(y), let r#dict:u32 = *s),
            quote::quote!(Open(y), let z:u32 = dict.intern_u(dict.dec_u(*y))),
            quote::quote!(Open(y), let z:u32 = dict.lookup_u(dict.dec_u(*y)).wrapping_add(*s)),
        ] {
            let q = parse_quote! {
                Trail(*k,*y,*s,*k,*t) :- Trail(k,x,s,_,t),
                    let y:u32 = dict.lookup_u(dict.dec_u(*x).wrapping_add(dict.dec_u(*s))), #tail;
            };
            assert!(recognize(&[(0, q)]).is_none(), "accepted {tail}");
        }
    }
}
