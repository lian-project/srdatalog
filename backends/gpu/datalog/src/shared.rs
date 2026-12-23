//! SharedJoinPrefix plans are made over checked, versioned Round holes, not generated
//! kernel text. Alpha variable numbers are introduced in physical attribute order.
use cq_lang_datalog_round::{self as round, InputSource, Program, RuleHole};
use crate::storage::Symbols;
use std::collections::{BTreeMap, BTreeSet};
use syn::{Ident, Type};

#[path = "shared_emit.rs"]
mod emit;
pub(crate) use emit::lower;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Access { Scan, Hash, Radix }
#[derive(Clone, Debug, Eq, PartialEq)]
struct Atom {
    host: Ident,
    // The checked physical storage word and column order, not a logical alias.
    word: Type,
    vars: Vec<usize>,
    keys: usize,
    access: Access,
    /// GPU-KeyFactorization distinct mode (DL-RejoinPayload root): the scan reads a proper
    /// prefix of its sorted columns, the rest are `_`, so it visits only the
    /// first row of each prefix group (the distinct projection; set heads).
    leaders: bool,
}
#[derive(Clone)]
struct Body {
    hole: usize,
    owner: usize,
    delta: Option<(usize, Ident)>,
    atoms: Vec<Atom>,
    serial_growing_range: bool,
    head: Vec<usize>,
}
#[derive(Debug)]
struct Sink { hole: usize, owner: usize, suffix: Vec<Atom>, head: Vec<usize> }
#[derive(Debug)]
pub(crate) struct SharedJoinPrefix {
    prefix: Vec<Atom>,
    live: Vec<usize>,
    sinks: Vec<Sink>,
}
impl SharedJoinPrefix {
    pub(crate) fn holes(&self) -> impl Iterator<Item=usize> + '_ { self.sinks.iter().map(|b| b.hole) }
}
pub(crate) type Phases = BTreeMap<(usize, &'static str, usize), Vec<SharedJoinPrefix>>;

fn body(program: &Program, component: usize, rule: &RuleHole, symbols: &Symbols) -> Option<Body> {
    use round::cq::BodyItem;
    let cq = &program.holes[rule.hole].cq;
    if !cq.query.captures.items.is_empty() || rule.known != round::Admission::Admit { return None; }
    let ctx = &program.context;
    let device = program.storage.device.as_ref()?;
    let changing = &ctx.strata[component].members;
    let column_ok = |col: &cq_syntax::ColumnDecl| symbols.codec(col.logical_type_id).is_some() || matches!(&col.ty, Type::Path(p) if p.path.is_ident("u32"));
    let output = &ctx.relations[rule.head].declaration.columns;
    if !(1..=2).contains(&output.len()) || !output.iter().all(column_ok) { return None; }
    let mut names = BTreeMap::new();
    let mut domains = Vec::new();
    let mut atoms = Vec::new();
    let mut delta = None;
    let mut serial_growing_range = false;
    for (i,item) in cq.query.body.iter().enumerate() {
        let BodyItem::Positive { atom } = item else { return None };
        let (host, relation, is_delta, word) = if i == 0 && rule.scan.as_ref().is_some_and(|s| s.binding == atom.relation) {
            match rule.scan.as_ref()?.source {
                InputSource::Delta(r) => (ctx.relations[r].delta_host.as_ref()?, r, true, &device.relations[r].word),
                InputSource::Layout(l) => (&ctx.layouts[l].host, ctx.layouts[l].relation, false, &device.layouts[l].word),
                InputSource::DeltaLayout(l) => (&ctx.delta_layouts[l].host, ctx.delta_layouts[l].relation, true, &device.delta_layouts[l].word),
            }
        } else if let Some(l) = ctx.delta_layouts.iter().position(|l| l.name == atom.relation) {
            (&ctx.delta_layouts[l].host,ctx.delta_layouts[l].relation,true,&device.delta_layouts[l].word)
        } else if let Some(l) = ctx.layouts.iter().position(|l| l.name == atom.relation) {
            (&ctx.layouts[l].host,ctx.layouts[l].relation,false,&device.layouts[l].word)
        } else {
            let r = ctx.relations.iter().position(|r| r.delta.as_ref() == Some(&atom.relation))?;
            (ctx.relations[r].delta_host.as_ref()?,r,true,&device.relations[r].word)
        };
        // A view input is a fixed-prefix subtree only Sequence reads correctly.
        if ctx.view(relation).is_some() { return None; }
        let decl = cq.declarations.iter().find(|d| d.name == atom.relation)?;
        if decl.columns.len() != atom.args.len() || !decl.columns.iter().all(column_ok) { return None; }
        if is_delta { delta = Some((program.storage.seminaive.variants[rule.variant].delta?, host.clone())); }
        let before = names.len();
        // A DL-RejoinPayload root's trailing wildcards are unread sorted columns.
        // Every other body keeps the all-variable requirement unchanged.
        let read = if i == 0 && program.storage.seminaive.variants[rule.variant].rejoin_payload {
            atom.args.len() - atom.args.iter().rev().take_while(|a| matches!(cq_syntax::rust::unparen(a), syn::Expr::Infer(_))).count()
        } else {
            atom.args.len()
        };
        let leaders = read < atom.args.len();
        let vars = atom.args.iter().take(read).zip(&decl.columns).map(|(a,col)| {
            let var = cq_syntax::symbol_name(cq_syntax::rust::variable(a)?);
            let next = names.len();
            let id = *names.entry(var).or_insert(next);
            if id == domains.len() { domains.push((&col.ty,col.logical_type_id)); }
            (domains[id] == (&col.ty,col.logical_type_id)).then_some(id)
        }).collect::<Option<Vec<_>>>()?;
        let keys = vars.iter().take_while(|&&v| v < before).count();
        // The native directory/radix operators probe a leading key range. They
        // enumerate every remaining column; no FD or uniqueness premise is used.
        if vars.is_empty() || vars.iter().collect::<BTreeSet<_>>().len() != vars.len()
            || vars[keys..].iter().any(|&v| v < before) || (i != 0 && keys == 0) { return None; }
        // A per-root serial loop cannot share a long full-IDB expansion with
        // idle CTAs. Keep the incumbent's load-balanced realization there;
        // never build a full-IDB hash table to disguise that cost.
        serial_growing_range |= i != 0 && !is_delta && changing.contains(&relation) && keys < vars.len();
        let access = if i == 0 { Access::Scan } else if keys > 3 || is_delta || (changing.contains(&relation) && keys < vars.len()) { Access::Radix } else { Access::Hash };
        atoms.push(Atom {host:host.clone(),word:word.clone(),vars,keys,access,leaders});
    }
    let head = cq.query.head.args.iter().zip(output).map(|(e,col)| {
        let id = *names.get(&cq_syntax::symbol_name(cq_syntax::rust::variable(e)?))?;
        (domains[id] == (&col.ty,col.logical_type_id)).then_some(id)
    }).collect::<Option<Vec<_>>>()?;
    Some(Body {hole:rule.hole,owner:rule.head,atoms,head,delta,serial_growing_range})
}

fn same_prefix(a: &Body, b: &Body, depth: usize) -> bool {
    a.delta == b.delta && a.atoms.get(..depth).is_some_and(|prefix| b.atoms.starts_with(prefix))
}

/// Formal rule DL-SharedJoinPrefix: all arms are in a single publication epoch;
/// exact structural equality of alpha-numbered reads proves shared witnesses.
/// Suffixes/projectors retain separate multiplicities and admission owners.
fn checked_group<'a>(representative: &Body, depth: usize, branches: impl IntoIterator<Item = &'a Body>) -> Option<SharedJoinPrefix> {
    let prefix = representative.atoms.get(..depth)?;
    if depth < 2 { return None; }
    // body() assigns consecutive IDs and checks that only leading keys
    // are already bound. Each payload therefore extends the prefix once.
    let width = prefix.iter().map(|a| a.vars.len() - a.keys).sum();
    let mut sinks = Vec::new();
    for b in branches {
        if !same_prefix(representative, b, depth) { return None; }
        let suffix = &b.atoms[depth..];
        sinks.push(Sink { hole:b.hole,owner:b.owner,suffix:suffix.to_vec(),head:b.head.clone() });
    }
    if sinks.len() < 2 { return None; }
    // LiveColumns.cut: only probe inputs and head fields read a binding.
    // Suffix-local keys never cross the cut. Keep one row per witness.
    let reads = sinks.iter().flat_map(|sink| {
        sink.head.iter().chain(sink.suffix.iter().flat_map(|a| &a.vars[..a.keys])).copied()
    });
    let live = cq_datalog_support::live_columns(width, reads);
    Some(SharedJoinPrefix {prefix:prefix.to_vec(),live,sinks})
}

// Selection needs only the group identities. Replay below reconstructs
// the live projection, sinks and owners from the checked physical reads.
type Groups = BTreeMap<usize, (usize, usize)>;

pub(crate) fn plan(program: &Program, excluded: &BTreeSet<usize>, symbols: &Symbols) -> Groups {
    let mut groups = Groups::new();
    for ((s, _, _), rules, indices) in crate::bindings::rule_epochs(program) {
        let bodies: Vec<_> = indices.into_iter().map(|i| &rules[i]).filter(|r| !excluded.contains(&r.hole))
            .filter_map(|r| body(program, s, r, symbols)).filter(|b| !b.serial_growing_range).collect();
        // Deepest common node first, then earliest unused member in schedule order.
        for depth in (2..=bodies.iter().map(|b| b.atoms.len()).max().unwrap_or(0)).rev() {
            for (i, first) in bodies.iter().enumerate() {
                if groups.contains_key(&first.hole) || first.atoms.len() < depth { continue; }
                let mut matched = false;
                for other in &bodies[i + 1..] {
                    if !groups.contains_key(&other.hole) && same_prefix(first, other, depth) {
                        groups.insert(other.hole, (first.hole, depth));
                        matched = true;
                    }
                }
                if matched { groups.insert(first.hole, (first.hole, depth)); }
            }
        }
    }
    groups
}

pub(crate) fn check(program: &Program, mut marked: Groups) -> syn::Result<Phases> {
    let mut phases = Phases::new();
    if marked.is_empty() { return Ok(phases); }
    let symbols = Symbols::from_program(&program.storage)?;
    for (epoch, rules, indices) in crate::bindings::rule_epochs(program) {
        let mut groups = BTreeMap::<_, Vec<Body>>::new();
        for i in indices {
            let rule = &rules[i];
            if let Some(tag) = marked.remove(&rule.hole) {
                let branch = body(program, epoch.0, rule, &symbols)
                    .ok_or_else(|| syn::Error::new_spanned(rule, "ineligible SharedJoinPrefix branch"))?;
                groups.entry(tag).or_default().push(branch);
            }
        }
        for ((leader, depth), branches) in groups {
            let first = &branches[0];
            let group = checked_group(first, depth, &branches)
                .filter(|_| first.hole == leader)
                .ok_or_else(|| syn::Error::new_spanned(&program.holes[first.hole], "SharedJoinPrefix: prefix, epoch, or leader mismatch"))?;
            phases.entry(epoch).or_default().push(group);
        }
    }
    if !marked.is_empty() { return Err(syn::Error::new_spanned(program,"SharedJoinPrefix member is not a scheduled rule")); }
    Ok(phases)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn atom(host: &str, keys: usize, vars: &[usize]) -> Atom {
        Atom { host:syn::parse_str(host).unwrap(), word:syn::parse_quote!(u64), vars:vars.to_vec(), keys,
            access:if keys == 0 { Access::Scan } else { Access::Hash }, leaders: false }
    }
    #[test]
    fn physical_roles_not_variable_spellings_identify_a_prefix() {
        let mut p = crate::print_tests::program_with_symbols(syn::parse_quote!(u32),quote::quote!());
        let (s,rule) = p.context.strata.iter().enumerate()
            .find_map(|(s,stratum)| stratum.steps.first().map(|r|(s,r.clone()))).unwrap();
        let symbols = Symbols::from_program(&p.storage).unwrap();
        let mut renamed = p.clone();
        let set_args = |program: &mut Program, names: [&str;3]| {
            let [x,y,z] = names.map(|s| syn::parse_str::<syn::Expr>(s).unwrap());
            let q = &mut program.holes[rule.hole].cq.query;
            for (item,args) in q.body.iter_mut().zip([[x.clone(),y.clone()],[y,z.clone()]]) {
                let round::cq::BodyItem::Positive {atom} = item else { panic!("expected a positive path") };
                for (out,arg) in atom.args.iter_mut().zip(args) { *out = arg; }
            }
            for (out,arg) in q.head.args.iter_mut().zip([x,z]) { *out = arg; }
        };
        set_args(&mut p,["x","y","z"]);
        set_args(&mut renamed,["left","separator","right"]);
        let a = body(&p,s,&rule,&symbols).unwrap();
        let b = body(&renamed,s,&rule,&symbols).unwrap();
        assert_eq!(a.atoms,b.atoms);
        assert_eq!(a.head,b.head);
        assert_eq!(a.delta,b.delta);
    }
    #[test]
    fn a_late_probe_can_need_a_prefix_column_absent_from_every_head() {
        let a = Body { hole:0,owner:2,delta:None,serial_growing_range:false,
            atoms:vec![atom("root",0,&[0,1,2]),atom("extend",1,&[0,3])],head:vec![3,3] };
        let mut b = a.clone();
        b.hole = 1;
        b.atoms.extend([atom("step",1,&[3,4]),atom("late",2,&[4,1,5])]);
        b.head = vec![5];
        let g = checked_group(&a,2,[&a,&b]).unwrap();
        assert_eq!(g.live,[1,3]);
        assert_eq!(g.sinks[0].head,[3,3]);
        assert_eq!(g.sinks[1].suffix[1].vars,[4,1,5]);
    }

    #[test]
    fn projection_matches_full_suffix_reads_at_every_cut() {
        use std::fmt::Write;
        let path = std::env::var_os("CQ_ROCQ_WITNESSES");
        let mut proof = String::new();
        if path.is_some() {
            proof.push_str("From Stdlib Require Import List.\nFrom Calculus Require LiveColumns.\nImport ListNotations.\n");
        }
        let mut a = Body { hole:0,owner:2,delta:None,serial_growing_range:false,
            atoms:vec![atom("r",0,&[0,1]),atom("s",1,&[1,2]),atom("t",2,&[0,2,3]),
                       atom("u",1,&[3]),atom("v",2,&[1,3,4])],head:vec![0] };
        let mut b = a.clone();
        b.hole = 1;
        b.owner = 3;
        let mut n = 0;
        for depth in 2..=a.atoms.len() {
            let bound: BTreeSet<_> = a.atoms[..depth].iter().flat_map(|p| p.vars.iter().copied()).collect();
            for x in 0..5 {
                for y in 0..5 {
                    a.head[0] = x;
                    b.head[0] = y;
                    let g = checked_group(&a, depth, [&a,&b]).unwrap();
                    let reads: Vec<_> = [x,y].into_iter()
                        .chain(a.atoms[depth..].iter().flat_map(|p| p.vars.iter().copied())).collect();
                    let expected: Vec<_> = bound.iter().filter(|v| reads.contains(v)).copied().collect();
                    assert_eq!(g.live, expected);
                    if path.is_some() {
                        let list = |xs: &[usize]| format!("{xs:?}").replace(',', ";");
                        writeln!(proof, "Example cut_{n} : LiveColumns.columns {} {} = {}. Proof. reflexivity. Qed.",
                            bound.len(), list(&reads), list(&g.live)).unwrap();
                        n += 1;
                    }
                }
            }
        }
        if let Some(path) = path { std::fs::write(path, proof).unwrap(); }
    }

    #[test]
    fn differing_suffixes_keep_independent_bags_and_owners() {
        let a = Body { hole:7,owner:4,delta:Some((2,syn::parse_quote!(d))), serial_growing_range:false,
            atoms:vec![atom("d",0,&[0,1]),atom("x",1,&[1,2])],head:vec![2] };
        let mut b = a.clone();
        b.hole = 10;
        b.owner = 9;
        b.atoms.push(atom("y",1,&[2,3]));
        b.head = vec![0,3];
        let g = checked_group(&a,2,[&a,&b]).unwrap();
        assert_eq!(g.live,[0,2]); // root join key is dead after the cut
        assert_eq!(g.sinks[0].suffix.len(),0);
        assert_eq!(g.sinks[1].suffix.len(),1);
        assert_eq!((g.sinks[0].owner,g.sinks[1].owner),(4,9));
        assert!(checked_group(&a,3,[&a,&b]).is_none());
        b.delta.as_mut().unwrap().0 = 1;
        assert!(checked_group(&a,2,[&a,&b]).is_none());
        b.delta = a.delta.clone();
        b.atoms[1].host = syn::parse_quote!(other_layout);
        assert!(checked_group(&a,2,[&a,&b]).is_none());
        b.atoms[1].host = a.atoms[1].host.clone();
        b.atoms[1].vars[0] = 0;
        assert!(checked_group(&a,2,[&a,&b]).is_none());
    }
}
