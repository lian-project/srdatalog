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
fn each_equation_sees_the_result_of_the_previous_one() {
    let p: Program = syn::parse_quote! {
        struct P; relation A(x:i32); relation B(x:i32); relation C(x:i32);
        output A, B, C;
        A(x) :- B(x); B(x) :- C(x); C(x) :- A(x);
    };
    let a = unfold::compile(&p, &syn::parse_quote!(A)).unwrap();
    let b = unfold::compile(&a, &syn::parse_quote!(B)).unwrap();
    assert_eq!(unfold::rewrite(&p, quote::quote!(A, B)).unwrap(), b);
    // C calls only itself by now: naming it unrolls instead of eliminating.
    let c = unfold::compile(&b, &syn::parse_quote!(C)).unwrap();
    assert_eq!(unfold::rewrite(&p, quote::quote!(A, B, C)).unwrap(), c);
    // The first step already replaced every call to A.
    for args in [quote::quote!(A, A), quote::quote!()] {
        assert!(unfold::rewrite(&p, args).is_err());
    }
}

/// The rules with their generated variables named t0, t1, ... as they appear.
fn readable(p: &Program) -> Vec<String> {
    use quote::ToTokens;
    p.rules
        .iter()
        .map(|rule| {
            let text = rule.to_token_stream().to_string();
            let mut pieces = text.split("__cq_datalog_unfold_");
            let mut result = pieces.next().unwrap().to_owned();
            let mut names = Vec::new();
            for piece in pieces {
                let (name, rest) =
                    piece.split_at(piece.find(|c: char| !c.is_ascii_digit()).unwrap());
                let i = names
                    .iter()
                    .position(|known| *known == name)
                    .unwrap_or_else(|| {
                        names.push(name);
                        names.len() - 1
                    });
                write!(result, "t{i}{rest}").unwrap();
            }
            result
        })
        .collect()
}

#[test]
fn a_self_dependent_equation_unrolls_and_doubles_its_stride() {
    let p: Program = syn::parse_quote! {
        struct P; relation S(x:i32) = (seed); relation E(x:i32,y:i32) = (edges); relation Stop(x:i32) = (stop);
        relation R(x:i32); relation Q(x:i32);
        output Q;
        R(x) :- S(x);
        R(y) :- R(x), E(x,y), !Stop(y);
        Q(x) :- R(x), E(x,_);
    };
    let once = unfold::compile(&p, &syn::parse_quote!(R)).unwrap();
    let expected: Program = syn::parse_quote! {
        struct P; relation S(x:i32) = (seed); relation E(x:i32,y:i32) = (edges); relation Stop(x:i32) = (stop);
        relation R(x:i32); relation Q(x:i32);
        output Q;
        R(x) :- S(x);
        R(y) :- S(x), E(x,y), !Stop(y);
        R(y) :- R(t0), E(t0,x), !Stop(x), E(x,y), !Stop(y);
        Q(x) :- R(x), E(x,_);
    };
    assert_eq!(readable(&once), readable(&expected));
    // Four steps per round need the four shortest walks as seeds.
    let twice = unfold::rewrite(&p, quote::quote!(R, R)).unwrap();
    let steps = |rule: &cq_lang_datalog_source::Query| {
        let text = readable(&Program {
            rules: vec![rule.clone()],
            ..p.clone()
        })
        .remove(0);
        (
            text.matches("R (").count(),
            text.matches("E (").count(),
            text.matches("! Stop").count(),
        )
    };
    assert_eq!(
        twice.rules.iter().map(steps).collect::<Vec<_>>(),
        [
            (1, 0, 0),
            (1, 1, 1),
            (1, 2, 2),
            (1, 3, 3),
            (2, 4, 4),
            (1, 1, 0)
        ]
    );
}

#[test]
fn a_repeated_output_equates_the_arguments_of_the_call() {
    let p: Program = syn::parse_quote! {
        struct P; relation S(a:i32,b:i32) = (seed); relation E(x:i32,y:i32) = (edges); relation Ban(x:i32,b:i32) = (ban);
        relation W(a:i32,b:i32,x:i32);
        output W;
        W(a,b,a) :- S(a,b);
        W(a,b,*y) :- W(a,b,x), where x != b, E(x,y), !Ban(x,b);
    };
    let reduced = unfold::compile(&p, &syn::parse_quote!(W)).unwrap();
    let expected: Program = syn::parse_quote! {
        struct P; relation S(a:i32,b:i32) = (seed); relation E(x:i32,y:i32) = (edges); relation Ban(x:i32,b:i32) = (ban);
        relation W(a:i32,b:i32,x:i32);
        output W;
        W(a,b,a) :- S(a,b);
        W(a,b,*y) :- S(a,b), where a != b, E(a,y), !Ban(a,b);
        W(a,b,*y) :- W(a,b,t0), where t0 != b, E(t0,x), !Ban(t0,b), where x != b, E(x,y), !Ban(x,b);
    };
    assert_eq!(readable(&reduced), readable(&expected));

    // Later columns of a triple all read the first; `v == u` becomes trivial.
    let p: Program = syn::parse_quote! {
        struct P; relation S(a:i32) = (seed); relation T(a:i32,b:i32) = (table);
        relation D(a:i32,b:i32,c:i32); relation Q(a:i32,b:i32);
        output Q;
        D(a,a,a) :- S(a);
        Q(w,u) :- D(u,v,w), where v == u, T(v,w);
    };
    let inlined = unfold::compile(&p, &syn::parse_quote!(D)).unwrap();
    assert_eq!(readable(&inlined), ["Q (u , u) : - S (u) , T (u , u) ;"]);

    // A computed output cannot be renamed.
    let p: Program = syn::parse_quote! {
        struct P; relation S(a:i32) = (seed); relation D(a:i32,b:i32); relation Q(a:i32);
        output Q;
        D(a,a) :- S(a);
        Q(*v + 1) :- D(u,v), S(u);
    };
    let error = unfold::compile(&p, &syn::parse_quote!(D)).unwrap_err();
    assert!(error.to_string().contains("equated output"), "{error}");
}

/// Every graph on three nodes, every seed and every barrier. The walk has a
/// repeated output, a predicate and a negation on each node it passes, and
/// feeds a second recursion through `Mark`, which keeps its own calls.
#[test]
fn unrolled_walks_agree_on_all_small_graphs() {
    let rows = |bits: u32| {
        (0..3u32)
            .filter(move |b| bits & (1 << b) != 0)
            .map(|b| (b,))
    };
    for graph in 0..512u32 {
        let edges = (0..9u32)
            .filter(|b| graph & (1 << b) != 0)
            .map(|b| (b / 3, b % 3))
            .collect::<Vec<_>>();
        for mask in 0..64u32 {
            let seed = rows(mask).collect::<Vec<_>>();
            let stop = rows(mask >> 3).collect::<Vec<_>>();
            macro_rules! run {
                ($($pass:path => ($($arg:ident),+)),*) => {{
                    let (walk, mark) = cq_datalog::datalog! {
                        pipeline { surface = [$($pass($($arg),+)),*]; }
                        struct Walks;
                        relation Seed(x:u32) = (&seed);
                        relation Edge(x:u32,y:u32) = (&edges);
                        relation Stop(x:u32) = (&stop);
                        relation Walk(a:u32,x:u32); relation Mark(x:u32);
                        output Walk, Mark;
                        Walk(x,x) :- Seed(x);
                        Walk(x,x) :- Mark(x);
                        Walk(a,y) :- Walk(a,x), !Stop(x), Edge(x,y), where x != y;
                        Mark(y) :- Walk(x,y), Edge(y,x);
                    };
                    (walk.collect::<BTreeSet<_>>(), mark.collect::<BTreeSet<_>>())
                }};
            }
            let plain = run!();
            assert_eq!(
                run!(::cq_datalog::passes::unfold => (Walk)),
                plain,
                "{edges:?} {mask}"
            );
            assert_eq!(
                run!(::cq_datalog::passes::unfold => (Walk, Walk)),
                plain,
                "{edges:?} {mask}"
            );
            // Eliminate the second recursion first, then unroll what is left.
            assert_eq!(
                run!(::cq_datalog::passes::unfold => (Mark, Walk)),
                plain,
                "{edges:?} {mask}"
            );
        }
    }
}

#[test]
fn a_nonlinear_equation_unrolls_every_combination_of_its_calls() {
    let p: Program = syn::parse_quote! {
        struct P; relation E(x:i32,y:i32) = (edges); relation T(x:i32,y:i32);
        output T;
        T(x,y) :- E(x,y);
        T(x,z) :- T(x,y), T(y,z);
    };
    let reduced = unfold::compile(&p, &syn::parse_quote!(T)).unwrap();
    let calls = |rule: &cq_lang_datalog_source::Query| {
        let text = readable(&Program {
            rules: vec![rule.clone()],
            ..p.clone()
        })
        .remove(0);
        (text.matches("E (").count(), text.matches("T (").count() - 1)
    };
    assert_eq!(
        reduced.rules.iter().map(calls).collect::<Vec<_>>(),
        [(1, 0), (2, 0), (1, 2), (1, 2), (0, 4)]
    );
    let edges = [(0i32, 1i32), (1, 2), (2, 3), (3, 1), (4, 0)];
    macro_rules! run {
        ($($pass:path => ($($arg:ident),+)),*) => {
            cq_datalog::datalog! {
                pipeline { surface = [$($pass($($arg),+)),*]; }
                struct Closure;
                relation E(x:i32,y:i32) = (&edges); relation T(x:i32,y:i32);
                output T;
                T(x,y) :- E(x,y);
                T(x,z) :- T(x,y), T(y,z);
            }.collect::<BTreeSet<_>>()
        };
    }
    assert_eq!(run!(::cq_datalog::passes::unfold => (T)), run!());
}

#[test]
fn a_nonrecursive_relation_is_inlined_and_dropped_when_unobserved() {
    // One copy of the step graph per key, read by a recursion, by a plain
    // rule and, in the second program, through a negation.
    macro_rules! source {
        ([$($outputs:tt)*] $($more:tt)*) => {
            syn::parse_quote! {
                struct Keyed;
                relation Seed(k:u32,x:u32) = (seeds); relation Step(y:u32,x:u32) = (steps);
                relation Key(k:u32) = (keys); relation Block(k:u32,x:u32) = (blocks);
                relation KStep(k:u32,y:u32,x:u32); relation X(k:u32,x:u32); relation Y(k:u32,x:u32);
                output $($outputs)*;
                KStep(k,y,x) :- Step(y,x), Key(k), !Block(k,x);
                X(k,x) :- Seed(k,x);
                X(k,x) :- X(k,y), KStep(k,y,x);
                Y(k,y) :- KStep(k,y,_);
                $($more)*
            }
        };
    }
    let relation = syn::parse_quote!(KStep);
    let private: Program = source!([X, Y]);
    let reduced = unfold::compile(&private, &relation).unwrap();
    assert_eq!(
        readable(&reduced),
        [
            "X (k , x) : - Seed (k , x) ;",
            "X (k , x) : - X (k , y) , Step (y , x) , Key (k) , ! Block (k , x) ;",
            "Y (k , y) : - Step (y , t0) , Key (k) , ! Block (k , t0) ;",
        ]
    );
    assert_eq!(reduced.labels.len(), 3);
    assert_eq!(reduced.declarations, private.declarations);
    // An output, and a relation read through a negation, keep their rules.
    let output: Program = source!([X, Y, KStep]);
    let negated: Program = source!([X, Y] Y(k,x) :- X(k,x), !KStep(k,x,x););
    for p in [output, negated] {
        let reduced = unfold::compile(&p, &relation).unwrap();
        assert_eq!(reduced.rules[0], p.rules[0]);
        assert_eq!(reduced.rules.len(), p.rules.len());
    }
}

#[test]
fn inlined_programs_agree_on_all_small_graphs() {
    let seeds = [(0u32, 0u32), (1, 1)];
    let keys = [(0u32,), (1,)];
    for graph in 0..512u32 {
        let steps = (0..9u32)
            .filter(|b| graph & (1 << b) != 0)
            .map(|b| (b / 3, b % 3))
            .collect::<Vec<_>>();
        for mask in 0..16u32 {
            let blocks = (0..4u32)
                .filter(|b| mask & (1 << b) != 0)
                .map(|b| (b / 2, 1 + b % 2))
                .collect::<Vec<_>>();
            macro_rules! run {
                ($($pass:path => ($($arg:ident),+)),*) => {{
                    let (x, y) = cq_datalog::datalog! {
                        pipeline { surface = [$($pass($($arg),+)),*]; }
                        struct Keyed;
                        relation Seed(k:u32,x:u32) = (&seeds); relation Step(y:u32,x:u32) = (&steps);
                        relation Key(k:u32) = (&keys); relation Block(k:u32,x:u32) = (&blocks);
                        relation KStep(k:u32,y:u32,x:u32); relation X(k:u32,x:u32); relation Y(k:u32,x:u32);
                        output X, Y;
                        KStep(k,y,x) :- Step(y,x), Key(k), !Block(k,x);
                        X(k,x) :- Seed(k,x);
                        X(k,x) :- X(k,y), KStep(k,y,x);
                        Y(k,y) :- KStep(k,y,_);
                        Y(k,y) :- X(k,y), KStep(k,y,z), where z == y;
                    };
                    (x.collect::<BTreeSet<_>>(), y.collect::<BTreeSet<_>>())
                }};
            }
            let plain = run!();
            assert_eq!(
                run!(::cq_datalog::passes::unfold => (KStep)),
                plain,
                "{steps:?} {mask}"
            );
            assert_eq!(
                run!(::cq_datalog::passes::unfold => (KStep, X, X)),
                plain,
                "{steps:?} {mask}"
            );
        }
    }
}

#[test]
fn a_computed_value_moves_with_its_rule() {
    let p: Program = syn::parse_quote! {
        struct P; relation S(v:i32,r:i32) = (seed); relation T(v:i32,r:i32) = (reads);
        relation C(v:i32,r:i32);
        output C;
        C(v,r) :- S(v,r);
        C(v,r1) :- C(v,r), let r1: i32 = *r + 1, T(v,r1);
    };
    let reduced = unfold::compile(&p, &syn::parse_quote!(C)).unwrap();
    assert_eq!(
        readable(&reduced),
        [
            "C (v , r) : - S (v , r) ;",
            "C (v , r1) : - S (v , r) , let r1 : i32 = * r + 1 , T (v , r1) ;",
            "C (v , r1) : - C (v , t0) , let r : i32 = * t0 + 1 , T (v , r) , \
             let r1 : i32 = * r + 1 , T (v , r1) ;",
        ]
    );

    // Fields and methods are no variables, even under the same name, and a
    // shorthand field keeps its name. Host names stay.
    let p: Program = syn::parse_quote! {
        struct P; relation S(x:i32) = (seed); relation D(y:Pair); relation Q(y:Pair);
        output Q;
        D(y) :- S(x), let y: Pair = Pair { x, z: k.x.x(*x) + limit };
        Q(w) :- D(w), S(x);
    };
    let inlined = unfold::compile(&p, &syn::parse_quote!(D)).unwrap();
    assert_eq!(
        readable(&inlined),
        [
            "Q (w) : - S (t0) , let w : Pair = Pair { x : t0 , z : k . x . x (* t0) + limit } , S (x) ;"
        ]
    );
}

#[test]
fn a_computed_value_is_compared_with_a_variable_bound_before_the_call() {
    let p: Program = syn::parse_quote! {
        struct P; relation S(v:i32,x:i32) = (seed); relation T(v:i32,y:i32) = (table);
        relation D(v:i32,y:i32); relation Q(v:i32,y:i32);
        output Q;
        D(v,y) :- S(v,x), let y: i32 = *x + 1;
        Q(v,y) :- T(v,y), D(v,y);
        Q(v,y) :- D(v,y), T(v,y);
        Q(v,y) :- S(v,x), let y: i32 = *x - 1, D(v,y);
        Q(v,y) :- D(v,y), D(y,z), D(w,y);
    };
    let inlined = unfold::compile(&p, &syn::parse_quote!(D)).unwrap();
    assert_eq!(
        readable(&inlined),
        [
            "Q (v , y) : - T (v , y) , S (v , t0) , let t1 : i32 = * t0 + 1 , where t1 == y ;",
            "Q (v , y) : - S (v , t0) , let y : i32 = * t0 + 1 , T (v , y) ;",
            "Q (v , y) : - S (v , x) , let y : i32 = * x - 1 , \
             S (v , t0) , let t1 : i32 = * t0 + 1 , where t1 == y ;",
            // Two calls compute y: the first defines it, the last compares.
            "Q (v , y) : - S (v , t0) , let y : i32 = * t0 + 1 , \
             S (y , t1) , let z : i32 = * t1 + 1 , \
             S (w , t2) , let t3 : i32 = * t2 + 1 , where t3 == y ;",
        ]
    );

    // The second argument is bound early, and both are one variable.
    let p: Program = syn::parse_quote! {
        struct P; relation S(x:i32) = (seed); relation T(y:i32) = (table);
        relation D(a:i32,b:i32); relation Q(a:i32);
        output Q;
        D(y,y) :- S(x), let y: i32 = *x + 1;
        Q(a) :- T(b), D(a,b), T(a);
    };
    let inlined = unfold::compile(&p, &syn::parse_quote!(D)).unwrap();
    assert_eq!(
        readable(&inlined),
        ["Q (a) : - T (a) , S (t0) , let t1 : i32 = * t0 + 1 , where t1 == a , T (a) ;"]
    );
}

/// Rules in the notation of Substitution.v. Variables and relations are
/// numbered by position, generated names in order of appearance after them.
/// `let y = e` is the test "let" on y and the variables of e.
struct Reify<'a> {
    variables: Vec<String>,
    relations: &'a [&'a str],
}

impl Reify<'_> {
    fn variable(&mut self, id: &syn::Ident) -> usize {
        let name = cq_syntax::symbol_name(id);
        let known = self.variables.iter().position(|known| *known == name);
        known.unwrap_or_else(|| {
            assert!(name.starts_with("__cq_datalog_unfold_"), "unknown {name}");
            self.variables.push(name);
            self.variables.len() - 1
        })
    }

    fn atoms<'b>(
        &mut self,
        body: impl IntoIterator<Item = &'b cq_lang_datalog_source::BodyItem>,
    ) -> String {
        use cq_lang_datalog_source::BodyItem;
        use cq_syntax::{EqualityValue, rust};
        let mut atoms = Vec::new();
        for item in body {
            let (kind, symbol, args): (_, _, Vec<syn::Ident>) = match item {
                BodyItem::Positive { atom } => (
                    "positive",
                    atom.relation.to_string(),
                    atom.variables().cloned().collect(),
                ),
                BodyItem::Negation(n) => (
                    "frozen_negative",
                    n.atom.relation.to_string(),
                    n.atom.variables().cloned().collect(),
                ),
                BodyItem::Constraint(test) => (
                    "constraint",
                    "!=".into(),
                    test.variables().cloned().collect(),
                ),
                BodyItem::Equality(eq) => {
                    let EqualityValue::Variable(right) = &eq.right else {
                        panic!("unexpected literal")
                    };
                    (
                        "constraint",
                        "==".into(),
                        vec![eq.left.clone(), right.clone()],
                    )
                }
                BodyItem::Let(binding) => {
                    let mut args = rust::bindings(&binding.pattern);
                    for name in rust::free_variables(&binding.expression).names {
                        args.push(syn::parse_str(&name).unwrap());
                    }
                    ("constraint", "let".into(), args)
                }
                _ => panic!("unexpected clause {item:?}"),
            };
            let relation = self.relations.iter().position(|r| *r == symbol).unwrap();
            let args = args
                .iter()
                .map(|id| format!("Some (inl {})", self.variable(id)))
                .collect::<Vec<_>>();
            atoms.push(format!("atom {kind} {relation} [{}]", args.join("; ")));
        }
        format!("[{}]", atoms.join(";\n    "))
    }

    fn head(&mut self, rule: &cq_lang_datalog_source::Query) -> String {
        let slots = rule.head.args.iter().map(|arg| {
            let arg = match arg {
                syn::Expr::Unary(copy) => &*copy.expr,
                arg => arg,
            };
            let i = self.variable(cq_syntax::rust::variable(arg).unwrap());
            format!("direct (inl {i})")
        });
        format!("[{}]", slots.collect::<Vec<_>>().join("; "))
    }
}

/// The Rust result for one call, against the law named after each rule, for
/// all interpretations of the relations and of `!=` and `let`.
#[test]
fn reified_callers_match_the_valuation_laws() {
    use cq_lang_datalog_source::BodyItem;
    // Definition, caller, fresh variable, law, and its extra obligations.
    let cases = [
        (
            "W(a,b,a) :- S(a,b);",
            "W(a,b,*y) :- W(a,b,x), where x != b, E(x,y), !N(x,b);",
            4,
            "repeated_splice Nat.eq_dec l f c (removelast ports) [] 0 0 2",
            "simpl; tauto | simpl; intuition congruence |",
        ),
        (
            "W(v,r1) :- S(v,r), let r1: i32 = *r + 1, E(v,r1);",
            "W(v,r1) :- S(v,r), W(v,r), let r1: i32 = *r + 1, !N(v,r1);",
            3,
            "apart_splice Nat.eq_dec l f c (removelast ports) [] (inl 1) 0 4 5",
            "exact same | simpl; intuition congruence |",
        ),
        (
            "W(v,r1) :- S(v,r), let r1: i32 = *r + 1, E(v,r1);",
            "W(v,r1) :- W(v,r), let r1: i32 = *r + 1, E(v,r1), !N(v,r);",
            3,
            "splice_iff Nat.eq_dec l f c ports",
            "",
        ),
    ];
    let mut proof = String::from(
        "Set Universe Polymorphism.\nFrom Stdlib Require Import List PeanoNat.\n\
         From Calculus Require Import Substitution.\nImport ListNotations.\n",
    );
    for (i, (definition, caller, fresh, law, obligations)) in cases.into_iter().enumerate() {
        let arity = if i == 0 {
            "a:i32,b:i32,x:i32"
        } else {
            "v:i32,r:i32"
        };
        let p: Program = syn::parse_str(&format!(
            "struct P; relation S(a:i32,b:i32) = (s); relation E(a:i32,b:i32) = (e);
             relation N(a:i32,b:i32) = (n); relation W({arity}); output W; {definition} {caller}"
        ))
        .unwrap();
        // The definition is replaced by itself, the caller by its first arm.
        let result = &unfold::compile(&p, &syn::parse_quote!(W)).unwrap().rules[1];
        let [definition, caller] = &p.rules[..] else {
            panic!("two rules")
        };
        let names = |rule| {
            cq_lang_datalog_source::views::rule_variables(rule)
                .into_iter()
                .collect()
        };
        let relations = ["W", "S", "E", "N", "!=", "==", "let"];
        let mut inner = Reify {
            variables: names(definition),
            relations: &relations,
        };
        let mut outer = Reify {
            variables: names(caller),
            relations: &relations,
        };
        let body = caller.body.iter().collect::<Vec<_>>();
        let at = body
            .iter()
            .position(|item| matches!(item, BodyItem::Positive { atom } if atom.relation == "W"))
            .unwrap();
        let BodyItem::Positive { atom: call } = body[at] else {
            unreachable!()
        };
        let ports = definition
            .head
            .args
            .iter()
            .zip(&call.args)
            .map(|(term, arg)| {
                let variable = |arg| cq_syntax::rust::variable(arg).unwrap();
                let (x, y) = (
                    inner.variable(variable(term)),
                    outer.variable(variable(arg)),
                );
                format!("(inl {x}, Some {y})")
            });
        let ports = ports.collect::<Vec<_>>().join("; ");
        let code = inner.atoms(&definition.body);
        let (pre, post) = (
            outer.atoms(body[..at].iter().copied()),
            outer.atoms(body[at + 1..].iter().copied()),
        );
        let head = outer.head(caller);
        let (result, output) = (outer.atoms(&result.body), outer.head(result));
        write!(
            proof,
            r#"
Example rust_caller_{i} (l f c : nat -> list nat -> Prop) (same : forall a b, c 5 [a; b] <-> a = b) out :
  let ports : list (@Port nat nat) := [{ports}] in
  invoke (produces l f c ports {code})
    (map snd ports)
    (around l f c {pre} {post} out)
    {head} <->
  returns l f c {result}
    {output} out.
Proof.
  intro ports. apply ({law} (fun _ => {fresh}) {code}
    {pre} {post}
    {head} out); [{obligations} constructor].
  - repeat constructor; simpl; intuition congruence.
  - repeat constructor; simpl; intuition congruence.
  - split; intros; vm_compute in *; intuition congruence.
  - intros y H; vm_compute in H; repeat destruct H as [H|H]; subst; try reflexivity; contradiction.
  - intros y H; inversion H.
Qed.
"#
        )
        .unwrap();
    }
    if let Some(path) = std::env::var_os("CQ_ROCQ_CALLERS") {
        std::fs::write(path, proof).unwrap();
    }
}

/// Rank chains upwards and downwards with a barrier, and a relation with a
/// computed column whose value is new in one caller and known in another.
#[test]
fn computed_values_agree_on_all_small_inputs() {
    let rows = |bits: u32| {
        (0..5u32)
            .filter(move |b| bits & (1 << b) != 0)
            .map(|b| (b + 1,))
    };
    for mask in 0..1 << 13u32 {
        let seed = rows(mask & 15).collect::<Vec<_>>();
        let rank = rows((mask >> 4) & 31).collect::<Vec<_>>();
        let stop = rows(mask >> 9).collect::<Vec<_>>();
        macro_rules! run {
            ($($pass:path => ($($arg:ident),+)),*) => {{
                let (up, down, meet, skip) = cq_datalog::datalog! {
                    pipeline { surface = [$($pass($($arg),+)),*]; }
                    struct Ranks;
                    relation Seed(r:u32) = (&seed); relation Rank(r:u32) = (&rank);
                    relation Stop(r:u32) = (&stop);
                    relation Up(r:u32); relation Down(r:u32); relation Next(r:u32,n:u32);
                    relation Meet(r:u32); relation Skip(r:u32);
                    output Up, Down, Meet, Skip;
                    Up(r) :- Seed(r);
                    Up(n) :- Up(r), !Stop(r), let n: u32 = *r + 1, Rank(n);
                    Down(r) :- Seed(r), Rank(r);
                    Down(n) :- Down(r), let n: u32 = r.wrapping_sub(1), Rank(n), where r != n;
                    Next(r,n) :- Rank(r), let n: u32 = *r + 1, Rank(n);
                    Meet(r) :- Down(n), Next(r,n);
                    Skip(n) :- Next(r,n), !Stop(r);
                };
                (up.collect::<BTreeSet<_>>(), down.collect::<BTreeSet<_>>(),
                 meet.collect::<BTreeSet<_>>(), skip.collect::<BTreeSet<_>>())
            }};
        }
        let plain = run!();
        assert_eq!(
            run!(::cq_datalog::passes::unfold => (Up, Down)),
            plain,
            "{mask}"
        );
        assert_eq!(
            run!(::cq_datalog::passes::unfold => (Next, Up, Up, Down, Down)),
            plain,
            "{mask}"
        );
    }
}

#[test]
fn unsafe_or_ambiguous_unfoldings_fail_at_the_source_boundary() {
    let aux = syn::parse_quote!(A);
    let base = "struct P; relation E(x:i32,y:i32) = (edges); relation R(x:i32); relation A(x:i32); output A, R;
        R(x) :- A(x), E(x,k); A(y) :- R(x), E(x,y);";
    for (text, reason) in [
        (format!("observe = (observer); {base}"), "observed rounds"),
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
        // Names inside the expression, hidden names, and other patterns.
        (
            base.replace("E(x,y);", "E(x,z), let y: i32 = (|z: i32| z + 1)(*z);"),
            "transparent relational",
        ),
        (
            base.replace("E(x,y);", "E(x,z), let y: i32 = { let w = *z; w + 1 };"),
            "transparent relational",
        ),
        (
            base.replace("E(x,y);", "E(x,z), let y: i32 = hidden!(z);"),
            "transparent relational",
        ),
        (
            base.replace("E(x,y);", "E(x,z), let (y, _) = (*z, 0);"),
            "transparent relational",
        ),
        // `k` is a host value in A's rule and a variable in the caller.
        (
            base.replace("E(x,y);", "E(x,z), let y: i32 = *z + k;"),
            "computed value",
        ),
        (
            base.replace("R(x) :-", "Step: R(x) :-") + " A(x) :- E(x,_);",
            "labelled",
        ),
        (
            base.replace("A(x), E(x,k)", "A(1i32), E(x,k)"),
            "distinct variables",
        ),
        (format!("{base} Loop: A(y) :- A(x), E(x,y);"), "labelled"),
        (
            base.replace("R(x) :- A(x), E(x,k);", "R(x) :- E(x,_), !A(x);")
                .replace("R(x), E(x,y)", "E(x,y)"),
            "no rule calls",
        ),
    ] {
        let input: Program = syn::parse_str(&text).unwrap();
        let error = unfold::compile(&input, &aux).unwrap_err();
        assert!(error.to_string().contains(reason), "{text}: {error}");
    }
    // An input has no definition: replacing its calls by none would lose rows.
    let input: Program = syn::parse_str(base).unwrap();
    let error = unfold::compile(&input, &syn::parse_quote!(E)).unwrap_err();
    assert!(error.to_string().contains("derived relation"), "{error}");
}
