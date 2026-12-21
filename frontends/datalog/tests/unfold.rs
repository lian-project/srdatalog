//! Compare executable simultaneous and unfolded equations, including every
//! reconstructed relation. No assertion about the sequence of delta batches.
use cq_datalog_stratify::unfold;
use cq_lang_datalog_source::Program;
use std::collections::BTreeSet;
use std::fmt::Write;

#[test]
fn ssa_liveness_and_phi_placement() {
    // One variable, one rank. Fr may block a predecessor even when it does
    // not seed a read. Writes need not be live. Both graphs contain cycles.
    let pred = [(0u32, 1u32), (1, 2), (2, 1)];
    let df = [(2u32, 0u32), (0, 1), (1, 0)];
    let file = std::env::var_os("CQ_ROCQ_UNFOLDING");
    let mut proof = String::new();
    // Check each distinct component input/output pair once. In particular,
    // never re-evaluate the liveness fixed point inside every phi iteration.
    let mut cases = BTreeSet::new();
    if file.is_some() {
        proof.push_str(
            "From Stdlib Require Import List Bool PeanoNat.\n\
            From Calculus Require Import FiniteClosure Propagation Elimination Unfolding.\n\
            Import ListNotations.\n\
            Definition nodes := [0;1;2].\n",
        );
        // Compile the same edge lists to constant-time matches for the inner step.
        for (name, edges) in [("pred", pred), ("df", df)] {
            write!(proof, "Definition {name} (a b:nat) := match a,b with").unwrap();
            for (a, b) in edges {
                write!(proof, " | {a},{b}").unwrap();
            }
            proof.push_str(" => true | _,_ => false end.\n");
        }
        // Share predicate evaluations across recursive calls and output filters.
        // The fallback keeps cache f pointwise equal to f even outside nodes.
        proof.push_str("Definition cache (f : nat -> bool) :=\n\
              let a := f 0 in let b := f 1 in let c := f 2 in\n\
              fun n => match n with 0 => a | 1 => b | 2 => c | _ => f n end.\n\
            Definition liveness (fr reads : nat) :=\n\
              let first := fun b (_:nat) => Nat.testbit fr b in\n\
              let seed := read_seed [0] first (fun b _ => Nat.testbit reads b) in\n\
              let entry := cache (propagate nodes pred (cache (no_first [0] first)) (cache seed)) in\n\
              [filter entry nodes; filter (image nodes pred entry) nodes].\n\
            Definition placement (live : list nat) (writes : nat) :=\n\
              let entry := cache (fun b => existsb (Nat.eqb b) live) in\n\
              let w := cache (Nat.testbit writes) in\n\
              let phi := cache (propagate nodes df entry (cache (step nodes df entry w))) in\n\
              let blocks := union w phi in\n\
              map (fun s => filter s nodes) [phi; blocks; image nodes df blocks].\n");
    }
    for mask in 0..512u32 {
        let rows = |bits: u32| (0..3u32).filter(move |b| bits & (1 << b) != 0);
        let fr = rows(mask).map(|b| (b, 7u32, 0u32)).collect::<Vec<_>>();
        let reads = rows(mask >> 3).map(|b| (b, 7u32, 0u32)).collect::<Vec<_>>();
        let writes = rows(mask >> 6).map(|b| (7u32, b, 0u32)).collect::<Vec<_>>();
        macro_rules! run {
            ($($pass:path => ($($arg:ident),+)),*) => {{
                let (entry, exit, phi, blocks, frontier) = cq_datalog::datalog! {
                    pipeline { surface = [$($pass($($arg),+)),*]; }
                    struct Ssa;
                    relation Fr(bb:u32,v:u32,r:u32) = (&fr);
                    relation LvReadR(bb:u32,v:u32,r:u32) = (&reads);
                    relation Pred(s:u32,bb:u32) = (&pred);
                    relation WriteKey(v:u32,bb:u32,i:u32) = (&writes);
                    relation Df(a:u32,b:u32) = (&df);
                    relation FrAny(bb:u32,v:u32);
                    relation LiveEntry(bb:u32,v:u32); relation LiveExit(bb:u32,v:u32);
                    relation DefBlock(v:u32,bb:u32); relation InDefDF(bb:u32,v:u32); relation PhiKey(v:u32,bb:u32);
                    output LiveEntry, LiveExit, PhiKey, DefBlock, InDefDF;
                    FrAny(bb,v) :- Fr(bb,v,_);
                    LiveEntry(bb,v) :- Fr(bb,v,r), LvReadR(bb,v,r);
                    LiveEntry(bb,v) :- LiveExit(bb,v), !FrAny(bb,v);
                    LiveExit(bb,v) :- LiveEntry(s,v), Pred(s,bb);
                    DefBlock(v,bb) :- WriteKey(v,bb,_);
                    DefBlock(v,bb) :- PhiKey(v,bb);
                    InDefDF(bb,v) :- DefBlock(v,defbb), Df(defbb,bb);
                    PhiKey(v,bb) :- InDefDF(bb,v), LiveEntry(bb,v);
                };
                [entry.collect::<BTreeSet<_>>(), exit.collect(), phi.map(|(v,b)| (b,v)).collect(),
                 blocks.map(|(v,b)| (b,v)).collect(), frontier.collect()]
            }};
        }
        let actual = run!(::cq_datalog::passes::unfold => (LiveExit, InDefDF, DefBlock));
        assert_eq!(actual, run!(), "mask {mask}");
        if file.is_some() {
            let rows = actual.map(|r| {
                r.into_iter()
                    .map(|(b, v)| {
                        assert_eq!(v, 7);
                        b
                    })
                    .collect::<Vec<_>>()
            });
            cases.insert(format!(
                "liveness {} {} = {:?}",
                mask & 7,
                (mask >> 3) & 7,
                &rows[..2]
            ));
            cases.insert(format!(
                "placement {:?} {} = {:?}",
                rows[0],
                mask >> 6,
                &rows[2..]
            ));
        }
    }
    if let Some(path) = file {
        for (i, case) in cases.iter().enumerate() {
            writeln!(
                proof,
                "Example ssa_{i} : {}. Proof. vm_compute. reflexivity. Qed.",
                case.replace(',', ";")
            )
            .unwrap();
        }
        std::fs::write(path, proof).unwrap();
    }
}

#[test]
fn stage1_reverse_flow_keeps_unfiltered_output() {
    struct Codes {
        t: u32,
        f: u32,
    }
    let k = Codes { t: 7, f: 8 };
    let (r, r0) = cq_datalog::datalog! {
        pipeline { surface = [::cq_datalog::passes::unfold(R0)]; }
        struct Reverse;
        relation Sink(g:u32,n:u32,s:u32) = ([(4,0,1)]);
        relation EdgeL(n:u32,m:u32,g:u32) = ([(1,0,4),(3,2,4),(4,3,4)]);
        relation EdgeJ(n:u32,m:u32,g:u32) = ([(2,1,4)]);
        relation Fp(n:u32,g:u32) = ([(0,4),(1,4),(2,4),(4,4)]);
        relation R(n:u32,g:u32,b:u32); relation R0(g:u32,n:u32,b:u32);
        output R, R0;
        R(n,g,b) :- R0(g,n,b), Fp(n,g);
        R0(g,n,k.t) :- Sink(g,n,_);
        R0(g,n,b) :- R(m,g,b), EdgeL(n,m,g);
        R0(g,n,k.f) :- R(m,g,_), EdgeJ(n,m,g);
    };
    assert_eq!(
        r.collect::<BTreeSet<_>>(),
        BTreeSet::from([(0, 4, 7), (1, 4, 7), (2, 4, 8)])
    );
    assert_eq!(
        r0.collect::<BTreeSet<_>>(),
        BTreeSet::from([(4, 0, 7), (4, 1, 7), (4, 2, 8), (4, 3, 8)])
    );
}

#[test]
fn two_calls_choose_independent_arms_and_local_witnesses() {
    let rows = cq_datalog::datalog! {
        pipeline { surface = [::cq_datalog::passes::unfold(A)]; }
        struct Join;
        relation Seed(x:i32) = ([(1,)]);
        relation E(x:i32,y:i32) = ([(1,2),(1,3),(2,4)]);
        relation Stop(x:i32) = ([(3,)]);
        relation Pair(x:i32,y:i32); relation A(x:i32);
        output Pair;
        A(x) :- Seed(x);
        A(y) :- Pair(x,_), E(x,y), where x != y, !Stop(y);
        Pair(x,y) :- A(x), A(y);
    };
    assert_eq!(
        rows.collect::<BTreeSet<_>>(),
        [1, 2, 4]
            .into_iter()
            .flat_map(|x| [1, 2, 4].map(|y| (x, y)))
            .collect()
    );
}

#[test]
fn wildcard_and_equality_witnesses_do_not_capture_the_caller() {
    // A's x and the caller's x must differ for the second iteration.
    // A false equality would also admit 4; frozen negation excludes 3.
    let (r, a) = cq_datalog::datalog! {
        pipeline { surface = [::cq_datalog::passes::unfold(A)]; }
        struct Witness;
        relation Seed(x:i32) = ([(1,)]);
        relation E(x:i32,y:i32,z:i32) = ([(1,2,2),(1,3,3),(1,4,5),(2,6,6)]);
        relation Ban(x:i32) = ([(3,)]);
        relation R(x:i32); relation A(x:i32,y:i32);
        output R, A;
        R(x) :- Seed(x);
        R(v) :- Seed(x), A(v,_);
        A(y,x) :- R(x), E(x,y,r#z), where y == z, !Ban(y);
    };
    assert_eq!(
        r.collect::<BTreeSet<_>>(),
        BTreeSet::from([(1,), (2,), (6,)])
    );
    assert_eq!(a.collect::<BTreeSet<_>>(), BTreeSet::from([(2, 1), (6, 2)]));
}

// Reify the actual Rust result, not a hand-written replacement. The proof
// compares this rule with the scoped splice for *all* table interpretations.
#[test]
fn wildcard_splice_and_closed_output_match_the_valuation_law() {
    use cq_lang_datalog_source::BodyItem;
    use cq_syntax::{rust, symbol_name};
    let p: Program = syn::parse_quote! {
        struct P; relation E(a:i32,b:i32) = (edges); relation Ban(a:i32) = (ban);
        relation R(a:i32); relation A(a:i32,b:i32,c:i32);
        output R,A;
        R(t) :- R(y), A(z,_,t), E(y,z);
        A(x,y,7) :- R(x), E(x,y), !Ban(y);
    };
    let reduced = unfold::compile(&p, &syn::parse_quote!(A)).unwrap();
    assert_eq!(reduced.rules[1..], p.rules[1..]);
    let rule = &reduced.rules[0];
    let mut vars = vec!["x".to_owned(), "y".into(), "z".into(), "t".into()];
    let mut atoms = Vec::new();
    for item in &rule.body {
        let (kind, atom) = match item {
            BodyItem::Positive { atom } => ("positive", atom),
            BodyItem::Negation(n) => ("frozen_negative", &n.atom),
            _ => panic!("unexpected literal: {item:?}"),
        };
        let rel = ["R", "E", "Ban"]
            .iter()
            .position(|s| atom.relation == *s)
            .unwrap();
        let args = atom
            .args
            .iter()
            .map(|arg| {
                let name = symbol_name(rust::variable(arg).unwrap());
                let i = vars.iter().position(|s| *s == name).unwrap_or_else(|| {
                    vars.push(name);
                    vars.len() - 1
                });
                format!("Some (inl {i})")
            })
            .collect::<Vec<_>>()
            .join(";");
        atoms.push(format!("atom {kind} {rel} [{args}]"));
    }
    assert_eq!(
        vars.len(),
        5,
        "one fresh witness, not a join with the caller"
    );
    let syn::Expr::Lit(term) = &rule.head.args[0] else {
        panic!("lost closed output")
    };
    let syn::Lit::Int(n) = &term.lit else {
        panic!("not an integer")
    };
    let value = n.base10_parse::<u32>().unwrap();
    assert_eq!(value, 7);
    if let Some(path) = std::env::var_os("CQ_ROCQ_SUBSTITUTION") {
        let body = atoms.join(";\n");
        std::fs::write(
            path,
            format!(
                r#"
Set Universe Polymorphism.
From Stdlib Require Import List PeanoNat.
From Calculus Require Import Substitution.
Import ListNotations.
Definition ports0 : list (@Port nat nat) :=
  [(inl 0, Some 2); (inl 1, None); (inr 7, Some 3)].
Definition pre0 : list (@Atom nat nat nat) := [atom positive 0 [Some (inl 1)]].
Definition post0 : list (@Atom nat nat nat) := [atom positive 1 [Some (inl 1); Some (inl 2)]].
Definition code0 : list (@Atom nat nat nat) :=
  [atom positive 0 [Some (inl 0)]; atom positive 1 [Some (inl 0); Some (inl 1)];
   atom frozen_negative 2 [Some (inl 1)]].
Definition head0 : list (@Slot nat nat) := [direct (inl 3)].
Example rust_splice (l f c : nat -> list nat -> Prop) out :
  invoke (produces l f c ports0 code0) (map snd ports0)
    (around l f c pre0 post0 out) head0 <->
  returns l f c [{body}] [direct (inr {value})] out.
Proof.
  apply (splice_iff Nat.eq_dec l f c ports0 (fun _ => 4) code0 pre0 post0 head0 out).
  constructor.
  - repeat constructor; simpl; intuition congruence.
  - repeat constructor; simpl; intuition congruence.
  - split; intros; vm_compute in *; intuition congruence.
  - intros y H; vm_compute in H; repeat destruct H as [H|H]; subst; try reflexivity; contradiction.
  - intros y H; inversion H.
Qed.
"#
            ),
        )
        .unwrap();
    }
}

#[test]
fn each_equation_requires_the_current_component() {
    let p: Program = syn::parse_quote! {
        struct P; relation A(x:i32); relation B(x:i32); relation C(x:i32);
        output A, B, C;
        A(x) :- B(x); B(x) :- C(x); C(x) :- A(x);
    };
    let a = unfold::compile(&p, &syn::parse_quote!(A)).unwrap();
    let b = unfold::compile(&a, &syn::parse_quote!(B)).unwrap();
    assert_eq!(unfold::rewrite(&p, quote::quote!(A, B)).unwrap(), b);
    for args in [quote::quote!(A, B, C), quote::quote!(A, A), quote::quote!()] {
        assert!(unfold::rewrite(&p, args).is_err());
    }
}

#[test]
fn unsafe_or_ambiguous_unfoldings_fail_at_the_source_boundary() {
    let aux = syn::parse_quote!(A);
    let base = "struct P; relation E(x:i32,y:i32) = (edges); relation R(x:i32); relation A(x:i32); output A, R;
        R(x) :- A(x), E(x,k); A(y) :- R(x), E(x,y);";
    for (text, reason) in [
        (format!("observe = (observer); {base}"), "observed rounds"),
        (format!("{base} A(x) :- A(x);"), "self-dependent"),
        (base.replace("A(y)", "A(*x + 1)"), "projections"),
        (base.replace("A(y)", "A(k.t)"), "capture-free"),
        (base.replace("A(y)", "A(1i32)"), "another clause"),
        (base.replace("A(y)", "A(count())"), "nonaggregate"),
        (
            base.replace("R(x) :-", "R(hidden!()) :-"),
            "visible free variables",
        ),
        (
            base.replace("E(x,k)", "E(x,hidden!())"),
            "transparent relational",
        ),
        (
            base.replace("E(x,y);", "E(x,y), where y < k.limit;"),
            "predicate parameter",
        ),
        (
            base.replace("E(x,y);", "E(x,y), E(k.limit,y);"),
            "atom parameter",
        ),
        (
            base.replace("A(y)", "A(7)")
                .replace("A(x), E(x,k)", "A(x)")
                .replace("R(x) :-", "R(*x + 1) :-"),
            "direct projection",
        ),
        (
            base.replace("E(x,y);", "E(x,y), if ok(x);"),
            "relational clauses",
        ),
        (
            base.replace("R(x) :-", "Step: R(x) :-") + " A(x) :- E(x,_);",
            "labelled",
        ),
        (
            base.replace("A(x), E(x,k)", "A(1i32), E(x,k)"),
            "distinct variables",
        ),
        (
            base.replace("R(x), E(x,y)", "E(x,y)"),
            "recursive component",
        ),
    ] {
        let input: Program = syn::parse_str(&text).unwrap();
        let error = unfold::compile(&input, &aux).unwrap_err();
        assert!(error.to_string().contains(reason), "{text}: {error}");
    }
}
