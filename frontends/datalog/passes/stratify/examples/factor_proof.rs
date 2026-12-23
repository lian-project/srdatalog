//! Reify a factor rewrite, optionally preceded by a projection forest.
//! No planner receipt, discovery policy or compiler numbering is an input.
use cq_datalog_stratify::factor;
use cq_datalog_support::ensure;
use cq_lang_datalog_source::{BodyItem, Program, Query, invariants::rule_variables, views::closed};
use cq_syntax::{Atom, Constraint, rust, symbol_name};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
};
use syn::{Expr, Ident};

// Each clause has its own valuation. Use a common namespace for the two
// versions of a consumer, but not for distinct consumers or definitions.
#[derive(Default)]
struct Names(BTreeMap<String, usize>);

impl Names {
    fn id(&mut self, x: &Expr) -> usize {
        let n = self.0.len();
        let name = direct(x).expect("checked factor variable");
        *self.0.entry(symbol_name(name)).or_insert(n)
    }

    fn head(&mut self, q: &Query) -> String {
        list(q.head.args.iter().map(|x| self.id(x).to_string()))
    }

    fn read(&mut self, relation: usize, a: &Atom) -> String {
        let args = list(a.args.iter().map(|x| {
            if matches!(rust::unparen(x), Expr::Infer(_)) {
                "None".into()
            } else {
                format!("Some {}", self.id(x))
            }
        }));
        format!("({relation},{args})")
    }

    fn clause(&mut self, q: &Query, relations: &BTreeMap<String, usize>) -> String {
        let reads = list(
            q.body
                .iter()
                .map(atom)
                .map(|a| self.read(relations[&symbol_name(&a.relation)], a)),
        );
        format!("rule {reads} {}", self.head(q))
    }
}

fn atom(item: &BodyItem) -> &Atom {
    let BodyItem::Positive { atom } = item else {
        unreachable!("checked positive factor body")
    };
    atom
}

fn list(xs: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", xs.into_iter().collect::<Vec<_>>().join(";"))
}

fn direct(x: &Expr) -> Option<&Ident> {
    match rust::unparen(x) {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => rust::variable(&u.expr),
        other => rust::variable(other),
    }
}

fn positive(q: &Query) -> bool {
    q.group.is_none()
        && q.captures.items.is_empty()
        && q.body.iter().all(|item| {
            matches!(item, BodyItem::Positive { atom }
                if atom.args.iter().all(|x| rust::variable(x).is_some()
                    || matches!(rust::unparen(x), Expr::Infer(_))))
        })
        && q.head.args.iter().all(|x| {
            direct(x).is_some_and(|v| {
                q.body.iter().any(|item| {
                    matches!(item, BodyItem::Positive { atom }
                if atom.variables().any(|y| symbol_name(y) == symbol_name(v)))
                })
            })
        })
}

// Share identities across all three programs by structural equality, not
// pretty-printed spelling. Only the proof exporter needs this environment.
#[derive(Default)]
struct Host<'a> {
    values: Vec<&'a Expr>,
    guards: Vec<&'a Constraint>,
}

fn intern<'a, T: PartialEq>(table: &mut Vec<&'a T>, x: &'a T) -> usize {
    if let Some(i) = table.iter().position(|&y| y == x) {
        return i;
    }
    let i = table.len();
    table.push(x);
    i
}

impl<'a> Host<'a> {
    // Reify one public clause without consulting the rewrite witness. Share
    // the source numbering for surviving variables, including reordered calls.
    fn rule(
        &mut self,
        q: &'a Query,
        original: &Query,
        relations: &BTreeMap<String, usize>,
        public: usize,
    ) -> Option<String> {
        if q.group.is_some() || !q.captures.items.is_empty() {
            return None;
        }
        let vars = rule_variables(q);
        let mut names = Names::default();
        for item in &original.body {
            if let BodyItem::Positive { atom } = item {
                for x in &atom.args {
                    if rust::variable(x).is_some() {
                        names.id(x);
                    }
                }
            }
        }
        for x in &vars {
            let next = names.0.len();
            names.0.entry(x.clone()).or_insert(next);
        }
        let local = |x: &Ident| names.0.get(&symbol_name(x)).copied();
        let mut parameters = Vec::new();
        let mut term = |x: &'a Expr, head: bool| {
            if let Some(v) = if head { direct(x) } else { rust::variable(x) } {
                return local(v);
            }
            if !closed(x, &vars) || matches!(rust::unparen(x), Expr::Infer(_)) {
                return None;
            }
            let slot = names.0.len() + parameters.len();
            parameters.push(format!("({slot},{})", intern(&mut self.values, x)));
            Some(slot)
        };
        let mut present = Vec::new();
        let mut absent = Vec::new();
        let mut guards = Vec::new();
        for item in &q.body {
            let (a, negative) = match item {
                BodyItem::Positive { atom } => (atom, false),
                BodyItem::Negation(n) => (&n.atom, true),
                BodyItem::Constraint(c) if c.parameters().all(|x| closed(x, &vars)) => {
                    let args = c
                        .variables()
                        .map(|x| Some(local(x)?.to_string()))
                        .collect::<Option<Vec<_>>>()?;
                    guards.push(format!("({},{})", intern(&mut self.guards, c), list(args)));
                    continue;
                }
                _ => return None,
            };
            let id = relations[&symbol_name(&a.relation)];
            if let Some(h) = id.checked_sub(public) {
                if negative {
                    return None;
                }
                let args = a
                    .args
                    .iter()
                    .map(|x| Some(local(rust::variable(x)?)?.to_string()))
                    .collect::<Option<Vec<_>>>()?;
                present.push(format!("private_read {h} {}", list(args)));
                continue;
            }
            let args = a
                .args
                .iter()
                .map(|x| {
                    if matches!(rust::unparen(x), Expr::Infer(_)) {
                        Some("None".into())
                    } else {
                        Some(format!("Some {}", term(x, false)?))
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let read = format!("({id},{})", list(args));
            if negative {
                absent.push(read);
            } else {
                present.push(format!("original_read {read}"));
            }
        }
        let head = q
            .head
            .args
            .iter()
            .map(|x| Some(term(x, true)?.to_string()))
            .collect::<Option<Vec<_>>>()?;
        Some(format!(
            "public (emit {} {} {}) {} {} {}",
            relations[&symbol_name(&q.head.relation)],
            list(present),
            list(head),
            list(absent),
            list(parameters),
            list(guards)
        ))
    }
}

// Rank zero is reserved for inputs. The two SCC orders need not agree.
// Rocq checks every dependency in the numbered clauses, not the SCC algorithm.
fn ranks(program: &Program, relations: &BTreeMap<String, usize>) -> syn::Result<Vec<usize>> {
    let mut result = vec![0; program.declarations.len()];
    for (i, component) in cq_datalog_stratify::compile(program)?
        .components
        .iter()
        .enumerate()
    {
        for name in component {
            result[relations[&symbol_name(name)]] = i + 1;
        }
    }
    Ok(result)
}

fn signed_program<'a>(
    before: Option<&'a Program>,
    source: &'a Program,
    target: &'a Program,
    relations: &BTreeMap<String, usize>,
) -> syn::Result<String> {
    let original = before.unwrap_or(source);
    // Traverse every public rule, not the complement of the selected sites.
    // The appended private definitions are interpreted separately as hs.
    let mut host = Host::default();
    let mut encode = |rules: &'a [Query], originals: &[Query]| {
        let clauses = rules
            .iter()
            .enumerate()
            .map(|(i, q)| host.rule(q, &originals[i], relations, source.declarations.len()))
            .collect::<Option<Vec<_>>>()?;
        Some(list(clauses))
    };
    let (Some(first), Some(last)) = (
        encode(&original.rules, &original.rules),
        encode(&target.rules[..source.rules.len()], &source.rules),
    ) else {
        eprintln!("opaque unchanged rules: conditional proof only, no certified_program");
        return Ok(String::new());
    };
    let middle = if before.is_some() {
        encode(&source.rules, &source.rules)
            .ok_or_else(|| syn::Error::new_spanned(&source.name, "opaque intermediate context"))?
    } else {
        "first_rules".to_owned()
    };
    let inputs = list(
        original
            .declarations
            .iter()
            .enumerate()
            .filter(|(_, d)| d.value.is_some())
            .map(|(i, _)| i.to_string()),
    );
    let old = ranks(original, relations)?;
    let new = ranks(target, relations)?;
    let (public, private) = new.split_at(source.declarations.len());
    let rank = |xs: &[usize]| {
        format!(
            "(fun i => nth i {} 0)",
            list(xs.iter().map(usize::to_string))
        )
    };
    let (edges, initial, proof) = if before.is_some() {
        ("edges", "initial", "exact certified_joint")
    } else {
        ("[]", "src", "apply no_reuse; exact certified_stratified")
    };
    Ok(format!(
        "
Definition first_rules : list public_rule := {first}.
Definition middle_rules : list public_rule := {middle}.
Definition last_rules : list public_rule := {last}.
Theorem certified_middle : middle_law first_rules middle_rules src.
Proof. apply checked_middle. reflexivity. Qed.
Print Assumptions certified_middle.
Theorem certified_program : whole_law {inputs} first_rules last_rules definitions
    {} {} {}.
Proof.
  apply (SignedRules.checked_program {inputs} {edges} first_rules last_rules {initial} definitions dst).
  - exact (proj2 certified_owners).
  - reflexivity.
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - {proof}.
Qed.
Print Assumptions certified_program.",
        rank(&old),
        rank(public),
        rank(private)
    ))
}

// Reify the flat input independently of matching. The proposed partition
// must account for every positive clause on both sides, with multiplicity.
fn forest(
    before: &Program,
    middle: &Program,
    relations: &BTreeMap<String, usize>,
) -> syn::Result<String> {
    cq_lang_datalog_source::check_rewrite(before, middle)?;
    ensure(
        !before.specialized() && before.invariants.is_empty(),
        &before.name,
        "expected ordinary Source rules before projection reuse",
    )?;
    let id = |x: &Ident| relations[&symbol_name(x)];
    let encode = |q: &Query| {
        format!(
            "({},{})",
            id(&q.head.relation),
            Names::default().clause(q, relations)
        )
    };
    let initial = list(before.rules.iter().filter(|q| positive(q)).map(encode));
    let mut retained = Vec::new();
    let mut producer_ids = BTreeSet::new();
    let mut kept = vec![false; before.rules.len()];
    let mut parent = BTreeMap::new();
    let mut projections = BTreeMap::new();
    for (j, q) in middle.rules.iter().enumerate() {
        if let Some(i) = before
            .rules
            .iter()
            .enumerate()
            .position(|(i, old)| !kept[i] && old == q && before.labels[i] == middle.labels[j])
        {
            kept[i] = true;
            if positive(q) {
                retained.push(encode(q));
            }
            continue;
        }
        ensure(positive(q), q, "expected a positive projection clause")?;
        ensure(q.body.len() == 1, q, "expected one projection read")?;
        let read = atom(&q.body[0]);
        let c = id(&q.head.relation);
        let p = id(&read.relation);
        ensure(
            before.declarations[p].value.is_none() && parent.insert(c, p).is_none(),
            q,
            "expected one redirection per consumer to a derived predicate",
        )?;
        let mut positions = BTreeMap::new();
        for (i, x) in read.args.iter().enumerate() {
            if let Some(v) = rust::variable(x) {
                ensure(
                    positions.insert(symbol_name(v), i).is_none(),
                    x,
                    "projection tests equality",
                )?;
            }
        }
        let slots = q
            .head
            .args
            .iter()
            .map(|x| {
                positions
                    .get(&symbol_name(direct(x).unwrap()))
                    .map(usize::to_string)
                    .ok_or_else(|| syn::Error::new_spanned(x, "unbound projection column"))
            })
            .collect::<syn::Result<Vec<_>>>()?;
        projections.insert(c, (list(slots), Names::default().clause(q, relations)));
        producer_ids.insert(p);
    }
    ensure(!parent.is_empty(), &middle.name, "no projection to certify")?;
    let mut producers = BTreeMap::<_, Vec<_>>::new();
    let mut removed = BTreeMap::<_, Vec<_>>::new();
    for (i, q) in before.rules.iter().enumerate() {
        let k = id(&q.head.relation);
        if kept[i] && !producer_ids.contains(&k) {
            continue;
        }
        ensure(
            positive(q),
            q,
            "expected a positive producer or removed clause",
        )?;
        let clause = Names::default().clause(q, relations);
        if kept[i] {
            producers.entry(k).or_default().push(clause);
        } else {
            ensure(
                parent.contains_key(&k),
                q,
                "removed rule without a projection",
            )?;
            if producer_ids.contains(&k) {
                producers.entry(k).or_default().push(clause.clone());
            }
            removed.entry(k).or_default().push(clause);
        }
    }
    let mut edges = Vec::new();
    let mut reads = Vec::new();
    let mut ranks = String::new();
    for (&c, &p) in &parent {
        let mut at = c;
        let mut depth = 0;
        while let Some(&next) = parent.get(&at) {
            depth += 1;
            ensure(
                depth <= parent.len(),
                &middle.name,
                "cyclic projection forest",
            )?;
            at = next;
        }
        ranks.push_str(&format!("| {c} => {depth} "));
        let ps = producers
            .get(&p)
            .ok_or_else(|| syn::Error::new_spanned(&before.declarations[p], "missing producer"))?;
        let ms = removed.remove(&c).ok_or_else(|| {
            syn::Error::new_spanned(&before.declarations[c], "missing removed arms")
        })?;
        let (slots, clause) = &projections[&c];
        reads.push(format!("({c},{clause})"));
        edges.push(format!(
            "edge {c} {p} {slots} [{}] {}",
            ps.join(";"),
            list(ms)
        ));
    }
    Ok(format!(
        "
Definition initial : list (nat * clause) := {initial}.
Definition kept : list (nat * clause) := {}.
Definition edges : list reuse_edge := {}.
Definition redirects : list (nat * clause) := {}.
Theorem certified_joint : joint_law edges initial hs dst.
Proof.
  apply (joint_certificate (fun k => match k with {ranks}| _ => 0 end)
    edges redirects kept initial src).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply Forall2_cons; [apply checked_image; vm_compute; reflexivity|]); constructor.
  - exact certified.
Qed.
Print Assumptions certified_joint.",
        list(retained),
        list(edges),
        list(reads)
    ))
}

fn certificate(
    before: Option<&Program>,
    source: &Program,
    target: &Program,
) -> syn::Result<String> {
    let sites = factor::witnesses(source, target)?;
    if sites.is_empty() {
        return Err(syn::Error::new_spanned(
            &source.name,
            "no factor calls to certify",
        ));
    }
    let relations: BTreeMap<_, _> = target
        .declarations
        .iter()
        .enumerate()
        .map(|(i, d)| (symbol_name(&d.name), i))
        .collect();
    let relation = |r: &Ident| relations[&symbol_name(r)];
    let reuse = before
        .map(|b| forest(b, source, &relations))
        .transpose()?
        .unwrap_or_default();
    let signed = signed_program(before, source, target, &relations)?;
    let helpers = &target.rules[source.rules.len()..];
    let private_count = target.declarations.len() - source.declarations.len();
    let mut formals = Vec::with_capacity(helpers.len());
    let definitions = list(helpers.iter().map(|q| {
        let mut names = Names::default();
        let clause = names.clause(q, &relations);
        formals.push(names);
        // Use the same declaration namespace as private_read. Rocq checks
        // that these heads, not just the bodies, justify indexing by slot.
        let owner = relation(&q.head.relation) - source.declarations.len();
        format!("({owner},{clause})")
    }));
    let mut src = Vec::new();
    let mut dst = Vec::new();
    let mut cs = Vec::new();
    for (r, (old, new)) in source.rules.iter().zip(&target.rules).enumerate() {
        let owner = relation(&old.head.relation);
        // Both pair and joint proofs must cover the entire positive fragment.
        if old == new && !positive(old) {
            continue;
        }
        let mut names = Names::default();
        src.push(format!("({owner},{})", names.clause(old, &relations)));
        let mut pieces = Vec::new();
        let mut emitted = Vec::new();
        for (i, a) in new.body.iter().map(atom).enumerate() {
            let id = relation(&a.relation);
            let Some(h) = id.checked_sub(source.declarations.len()) else {
                let read = names.read(id, a);
                pieces.push(format!("atom {read}"));
                emitted.push(format!("original_read {read}"));
                continue;
            };
            // The statement comes from the actual emitted arguments. Only
            // the proof witness gets hidden names from the matched reads.
            let args = list(a.args.iter().map(|x| names.id(x).to_string()));
            emitted.push(format!("private_read {h} {args}"));
            let mut actuals = vec![None; formals[h].0.len()];
            for (p, &j) in helpers[h].body.iter().map(atom).zip(&sites[&(r, i)]) {
                let q = atom(&old.body[j]);
                for (x, y) in p.args.iter().zip(&q.args) {
                    if !matches!(rust::unparen(x), Expr::Infer(_)) {
                        actuals[formals[h].id(x)] = Some(names.id(y));
                    }
                }
            }
            let args = list(
                actuals
                    .into_iter()
                    .map(|x| x.expect("bound formal").to_string()),
            );
            pieces.push(format!("call {h} {args}"));
        }
        dst.push(format!(
            "emit {} {} {}",
            relation(&new.head.relation),
            list(emitted),
            names.head(new)
        ));
        cs.push(format!("use {owner} {} {}", list(pieces), names.head(old)));
    }
    Ok(format!(
        "From Stdlib Require Import List PeanoNat.
From Calculus Require Import ProjectionFold ProjectionRules ViewExtension Stratified SignedRules.
From Calculus Require FactoredRound LiveColumns.
Import ListNotations ViewExtension.Certificate.
Definition definitions : list (nat * clause) := {definitions}.
Lemma certified_owners : length definitions = {private_count} /\\ indexed definitions.
Proof. split; reflexivity. Qed.
Print Assumptions certified_owners.
Definition hs := map snd definitions.
Definition cs := {}.
Definition src := {}.
Definition dst := {}.
Lemma certificate_ok : certify hs cs src dst = true.
Proof. vm_compute. reflexivity. Qed.
Theorem certified : law hs src dst.
Proof. exact (checked hs cs src dst certificate_ok). Qed.
Theorem certified_round : FactoredRound.Source.exact definitions src dst.
Proof. exact (FactoredRound.Source.checked definitions cs src dst
  (proj2 certified_owners) certificate_ok). Qed.
Print Assumptions certified_round.
Theorem certified_stratified : stratified_law hs src dst.
Proof. apply lift_certificate, certified. Qed.
Example exact_columns : map head hs = map (fun i =>
  LiveColumns.columns (length (nodup Nat.eq_dec (vars (template hs i)))) (required hs cs i))
  (seq 0 (length hs)).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions certified.
Print Assumptions certified_stratified.{reuse}{signed}",
        list(cs),
        list(src),
        list(dst)
    ))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let load = |path: &std::ffi::OsString| -> Result<Program, Box<dyn std::error::Error>> {
        Ok(syn::parse_str(&fs::read_to_string(path)?)?)
    };
    let (before, source, target) = match args.as_slice() {
        [s, t] => (None, s, t),
        [b, s, t] => (Some(load(b)?), s, t),
        _ => return Err("usage: factor_proof ORIGINAL.dl [REUSED.dl] FACTORED.dl".into()),
    };
    println!(
        "{}",
        certificate(before.as_ref(), &load(source)?, &load(target)?)?
    );
    Ok(())
}
