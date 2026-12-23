//! A client of the public scheduler: two common-neighbor joins over one snapshot.
use cq_schedule::{
    contract::{Observation, Pass}, policy::{Alternatives, Mode, PlanError, Receipt, Work, plan_with_receipt}, symbolic::{Bindings, Error},
};
use cq_schedule_graph::{Backend, CheckedProgram, Library};
use std::{cell::OnceCell, mem::size_of, rc::Rc};

type Pair = (u8, u8);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Query {
    vertices: u8,
    edges: Rc<[Pair]>, // lexicographically ordered set of directed edges
    probes: [Pair; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Layout {
    Sorted,
    Bitmap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Intersect {
    sources: Pair,
    layout: Layout,
}

type Code = [Intersect; 2];
type Saved = Receipt<Query, Code>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Report {
    probe_work: [u64; 2],
    bitmap_bytes: usize,
}

struct Packet {
    code: Code,
    report: Report,
}

fn reject(message: &str) -> syn::Error {
    syn::Error::new(proc_macro2::Span::call_site(), message)
}

impl Query {
    fn validate(&self) -> syn::Result<()> {
        if !self.edges.windows(2).all(|w| w[0] < w[1])
            || self
                .edges
                .iter()
                .chain(&self.probes)
                .any(|&(a, b)| a >= self.vertices || b >= self.vertices)
        {
            return Err(reject("invalid edge set or probe"));
        }
        Ok(())
    }

    fn analyze(&self, code: Code) -> syn::Result<Report> {
        let bitmap = code.iter().any(|op| op.layout == Layout::Bitmap);
        if bitmap && u32::from(self.vertices) > u64::BITS {
            return Err(reject("bitmap cannot cover the vertex domain"));
        }
        let degree = |v| {
            let start = self.edges.partition_point(|&(src, _)| src < v);
            self.edges[start..].partition_point(|&(src, _)| src == v) as u64
        };
        Ok(Report {
            probe_work: code.map(|op| match op.layout {
                Layout::Sorted => degree(op.sources.0) + degree(op.sources.1),
                Layout::Bitmap => 1, // one word intersection
            }),
            bitmap_bytes: if bitmap {
                usize::from(self.vertices) * size_of::<u64>()
            } else {
                0
            },
        })
    }
}

impl Packet {
    fn price(&self, query: &Query) -> syn::Result<u64> {
        // Each invocation has one immutable edge set. Each layout is built
        // once per invocation, even when both joins request it.
        let probe = |i: usize| Work::local(self.report.probe_work[i]).require(self.code[i].layout);
        probe(0)
            .combine(probe(1))
            .quote(|layout| {
                let inserts = query.edges.len() as u64;
                Some(match layout {
                    Layout::Sorted => inserts,
                    Layout::Bitmap => inserts + u64::from(query.vertices), // clear the words
                })
            })
            .ok_or_else(|| reject("unpriced join"))
    }
}

struct Executable {
    input: Query,
    packet: Packet,
}

impl Executable {
    fn run(&self) -> [Vec<u8>; 2] {
        let n = usize::from(self.input.vertices);
        let lists = OnceCell::new();
        let masks = OnceCell::new();
        self.packet.code.map(|op| {
            let (a, b) = op.sources;
            let (a, b) = (usize::from(a), usize::from(b));
            let mut out = Vec::new();
            // Neighbors.interchangeable: for strictly increasing inputs,
            // either representation returns exactly the common targets.
            match op.layout {
                Layout::Sorted => {
                    let rows = lists.get_or_init(|| {
                        let mut rows = vec![Vec::new(); n];
                        for &(src, dst) in self.input.edges.iter() {
                            rows[usize::from(src)].push(dst);
                        }
                        rows
                    });
                    let mut right = rows[b].iter().peekable();
                    for &x in &rows[a] {
                        while right.next_if(|&&y| y < x).is_some() {}
                        if right.next_if_eq(&&x).is_some() {
                            out.push(x);
                        }
                    }
                }
                Layout::Bitmap => {
                    let words = masks.get_or_init(|| {
                        let mut words = vec![0u64; n];
                        for &(src, dst) in self.input.edges.iter() {
                            words[usize::from(src)] |= 1u64 << dst;
                        }
                        words
                    });
                    let mut hits = words[a] & words[b];
                    while hits != 0 {
                        out.push(hits.trailing_zeros() as u8);
                        hits &= hits - 1;
                    }
                }
            }
            out
        })
    }
}

struct Neighbors;

impl Backend for Neighbors {
    type Error = syn::Error;
    type Context<'a> = ();
    type Goal = ();
    type Plan = Query;
    type Program = Packet;
    type Output = Executable;
    const GOAL: () = ();
    const GRAPH: &'static str = "fn(q) { p <- neighbors::intersect(q); return p; }";

    fn check(packet: &Packet, query: &Query) -> syn::Result<()> {
        query.validate()?;
        if packet.code.map(|op| op.sources) != query.probes {
            return Err(reject("wrong join operands"));
        }
        if query.analyze(packet.code)? != packet.report {
            return Err(reject("stale layout certificate"));
        }
        Ok(())
    }

    fn emit(_: &(), input: Query, packet: Packet) -> syn::Result<Executable> {
        Ok(Executable { input, packet })
    }
}

fn library() -> syn::Result<Library> {
    let mut package = Library::<()>::default();
    package.optimization::<Rc<Query>, Packet, ()>("intersect", |_, args| {
        syn::parse2::<syn::parse::Nothing>(args)?;
        let domain = Observation::checked(
            |_, q: &Rc<Query>| Ok(u32::from(q.vertices)),
            |_, q, _| q.validate(),
        );
        Ok(domain.alternatives(
            |_, &vertices| {
                let offer = |site: &str| {
                    Alternatives::new(Layout::Sorted)
                        .extend((vertices <= u64::BITS).then_some(Layout::Bitmap))
                        .named(site.into(), |layout| match layout {
                            Layout::Sorted => "sorted".into(),
                            Layout::Bitmap => "bitmap".into(),
                        })
                        .unwrap()
                };
                offer("first").pair(offer("second")).into()
            },
            |_, q, _, (left, right)| {
                let [a, b] = q.probes;
                let code = [
                    Intersect { sources: a, layout: left },
                    Intersect { sources: b, layout: right },
                ];
                let report = q.analyze(code)?;
                Ok((Packet { code, report }, [left, right]))
            },
            |_, q, _, layouts, packet| {
                if packet.code.map(|op| op.sources) != q.probes
                    || packet.code.map(|op| op.layout) != *layouts
                {
                    return Err(reject("changed probe order or layout"));
                }
                Ok(())
            },
        ))
    })?;
    let mut lib = Library::default();
    lib.install("neighbors", package)?;
    Ok(lib)
}

type Measure<T> = Observation<CheckedProgram<Neighbors>, T, usize, syn::Error>;

fn fits() -> Measure<bool> {
    Measure::checked(
        |&budget, p| Ok(p.program().report.bitmap_bytes <= budget),
        |&budget, p, &allowed| {
            let needs_masks = p.program().code.iter().any(|op| op.layout == Layout::Bitmap);
            let rows_fit = usize::from(p.plan().vertices) <= budget / size_of::<u64>();
            if allowed != (!needs_masks || rows_fit) {
                return Err(reject("incorrect bitmap admission"));
            }
            Ok(())
        },
    )
}

fn price(replay: bool) -> Measure<u64> {
    Measure::checked(
        move |&budget, p| {
            assert!(!replay, "repriced a replay");
            assert!(p.program().report.bitmap_bytes <= budget, "priced a rejected packet");
            p.program().price(p.plan())
        },
        |_, p, &quote| {
            let [left, right] = p.program().report.probe_work;
            let builds = quote.checked_sub(left + right);
            if builds.is_none_or(|work| work < p.plan().edges.len() as u64) {
                return Err(reject("quote omitted a required build"));
            }
            Ok(())
        },
    )
}

fn schedule(
    q: Query,
    pins: Bindings,
    bitmap_budget: usize,
    mode: Mode<Saved>,
) -> Result<(Saved, Executable), PlanError<syn::Error>> {
    let compile = library()
        .unwrap()
        .search_backend::<Neighbors>(Neighbors::GRAPH)
        .unwrap();
    let eligible = fits();
    let cost = price(matches!(mode, Mode::Replay(_)));
    plan_with_receipt(
        compile(Rc::new(q)).constrain(pins),
        mode,
        eligible.for_goal(&bitmap_budget),
        cost.for_goal(&bitmap_budget),
        |p| p.emit(&()),
        |exe| (&exe.input, &exe.packet.code),
    )
}

// Nested-loop equijoin, independent of either physical representation.
fn oracle(q: &Query) -> [Vec<u8>; 2] {
    q.probes.map(|(a, b)| {
        let mut out = Vec::new();
        for &(src, x) in q.edges.iter() {
            if src == a {
                for &(other, y) in q.edges.iter() {
                    if other == b && x == y {
                        out.push(x);
                    }
                }
            }
        }
        out
    })
}

fn dense() -> Query {
    Query {
        vertices: 8,
        edges: Rc::from([
            (0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5),
            (2, 0), (2, 1), (2, 7), (3, 0), (3, 4), (3, 6),
        ]),
        probes: [(0, 1), (2, 3)],
    }
}

#[test]
fn representation_correspondence() {
    use std::fmt::Write;
    let Some(file) = std::env::var_os("CQ_ROCQ_NEIGHBORS") else { return };
    let mut proof = String::from("From Stdlib Require Import List.\nFrom Calculus Require Import Neighbors.\nImport ListNotations.\n");
    let mut example = 0;
    for query in [dense(), Query {
        vertices: 64,
        edges: Rc::from([(0, 0), (0, 63), (1, 63)]),
        probes: [(0, 0), (1, 0)],
    }] {
        for layout in ["sorted", "bitmap"] {
            let pins = ["first", "second"].map(|k| (k.to_owned(), layout.to_owned())).into();
            let (_, exe) = schedule(query.clone(), pins, 512, Mode::Search { limit: 1 }).unwrap();
            let row = |src| {
                let targets: Vec<_> = query.edges.iter().filter(|(x, _)| *x == src).map(|(_, y)| *y).collect();
                format!("{targets:?}").replace(',', ";")
            };
            for ((x, y), result) in query.probes.into_iter().zip(exe.run()) {
                let args = format!("{} {}", row(x), row(y));
                let run = match layout {
                    "sorted" => format!("Neighbors.merge {args}"),
                    _ => format!("filter (Neighbors.hit {args}) (seq 0 {})", query.vertices),
                };
                let answer = format!("{result:?}").replace(',', ";");
                writeln!(proof, "Example join_{example} : {run} = {answer}. Proof. vm_compute. reflexivity. Qed.").unwrap();
                example += 1;
            }
        }
    }
    std::fs::write(file, proof).unwrap();
}

#[test]
fn shared_build_changes_the_winner_under_a_bitmap_budget() {
    let q = dense();
    let auto = || Mode::Search { limit: 4 };
    let (saved, best) = schedule(q.clone(), Bindings::new(), 64, auto()).unwrap();
    // Alone a list wins 12+6 vs 12+8+1. Together masks win 22 vs 24.
    assert_eq!(best.packet.price(&q).unwrap(), 22);
    assert_eq!(saved.residual.map(|op| op.layout), [Layout::Bitmap; 2]);
    let dense_result = oracle(&q);
    assert_eq!(best.run(), dense_result);
    let (_, capped) = schedule(q.clone(), Bindings::new(), 63, auto()).unwrap();
    assert_eq!(capped.packet.price(&q).unwrap(), 24);
    assert_eq!(capped.run(), dense_result);

    let sparse = Query {
        edges: Rc::from([(0, 1), (1, 2), (2, 7), (3, 7)]),
        ..q.clone()
    };
    let (other, lists) = schedule(sparse.clone(), Bindings::new(), 64, auto()).unwrap();
    assert_eq!(other.residual.map(|op| op.layout), [Layout::Sorted; 2]);
    let sparse_result = lists.run();
    assert_eq!(sparse_result, oracle(&sparse));
    assert_ne!(sparse_result, dense_result);
}

#[test]
fn partial_pin_restricts_joint_ranking_and_exact_replay() {
    let q = dense();
    let pin = |layout: &str| Bindings::from([("first".into(), layout.into())]);
    let (saved, best) = schedule(q.clone(), pin("sorted"), 64, Mode::Search { limit: 2 }).unwrap();
    // Reuse the required list instead of building a bitmap for the second probe.
    assert_eq!(saved.residual.map(|op| op.layout), [Layout::Sorted; 2]);
    assert_eq!(best.run(), oracle(&q));
    assert!(matches!(
        schedule(q.clone(), pin("bitmap"), 64, Mode::Replay(saved)),
        Err(PlanError::Search(Error::Binding(_)))
    ));
    assert!(matches!(
        schedule(q, pin("bitmap"), 63, Mode::Search { limit: 2 }),
        Err(PlanError::Empty)
    ));
}

#[test]
fn failed_provider_measurements_abort_before_selection_or_replay() -> syn::Result<()> {
    let compile = library()?.search_backend::<Neighbors>(Neighbors::GRAPH)?;
    let plans = || compile(Rc::new(dense()));
    let path = Bindings::from([
        ("first".into(), "bitmap".into()),
        ("second".into(), "bitmap".into()),
    ]);
    // A second provider must not narrow an observation by dropping high bits.
    let narrow = Observation::checked(
        |_, &quote: &u64| Ok((quote & 15) as u8),
        |_, &quote, &small| {
            if u64::from(small) != quote {
                return Err(reject("cost overflow"));
            }
            Ok(())
        },
    );
    let price = price(false).then(narrow);
    assert!(matches!(
        plans().select_where(&path, fits().for_goal(&64), price.for_goal(&64)),
        Err(Error::Evaluation(e)) if e.to_string() == "cost overflow"
    ));

    let admission = fits().then(Observation::checked(
        |_, &allowed: &bool| Ok(!allowed),
        |_, allowed, reported| {
            if allowed != reported {
                return Err(reject("inconsistent admission"));
            }
            Ok(())
        },
    ));
    assert!(matches!(
        plans().validate(&path, admission.for_goal(&64)),
        Err(Error::Evaluation(e)) if e.to_string() == "inconsistent admission"
    ));
    Ok(())
}

#[test]
fn both_join_sites_can_be_pinned_independently_and_replayed() {
    let boundary = Query {
        vertices: 64,
        edges: Rc::from([(0, 0), (0, 63), (1, 63)]),
        probes: [(0, 0), (1, 0)],
    };
    let layouts = [("sorted", Layout::Sorted), ("bitmap", Layout::Bitmap)];
    for input in [dense(), boundary] {
        let expected = oracle(&input);
        for (first, left) in layouts {
            for (second, right) in layouts {
                let pins = Bindings::from([
                    ("first".into(), first.into()),
                    ("second".into(), second.into()),
                ]);
                let (path, exe) =
                    schedule(input.clone(), pins.clone(), 512, Mode::Search { limit: 1 }).unwrap();
                assert_eq!(path.bindings, pins);
                assert_eq!(path.residual.map(|op| op.layout), [left, right]);
                assert_eq!(exe.run(), expected);
                let (_, replay) =
                    schedule(input.clone(), Bindings::new(), 512, Mode::Replay(path)).unwrap();
                assert_eq!(replay.run(), expected);
            }
        }
    }
}

#[test]
fn replay_requires_the_same_snapshot_code_and_current_constraints() {
    let q = dense();
    let (saved, _) = schedule(q.clone(), Bindings::new(), 64, Mode::Search { limit: 4 }).unwrap();
    let replay = |input, receipt| schedule(input, Bindings::new(), 64, Mode::Replay(receipt));
    let mut changed = q.clone();
    Rc::make_mut(&mut changed.edges)[0] = (0, 0); // same shape and price, different input
    assert!(matches!(
        replay(changed, saved.clone()),
        Err(PlanError::InputMismatch)
    ));
    let mut stale = saved.clone();
    stale.bindings.insert("first".into(), "sorted".into());
    assert!(matches!(
        replay(q.clone(), stale),
        Err(PlanError::ResidualMismatch)
    ));
    let mut incomplete = saved.clone();
    incomplete.bindings.remove("second");
    assert!(matches!(
        replay(q.clone(), incomplete),
        Err(PlanError::Search(Error::Binding(_)))
    ));
    assert!(matches!(
        schedule(q.clone(), Bindings::new(), 63, Mode::Replay(saved.clone())),
        Err(PlanError::Empty)
    ));
    let wide = Query { vertices: 65, ..q };
    let (forced, exe) =
        schedule(wide.clone(), Bindings::new(), 0, Mode::Search { limit: 1 }).unwrap();
    assert!(forced.bindings.is_empty());
    assert_eq!(exe.run(), oracle(&wide));
    assert!(matches!(
        replay(wide, saved),
        Err(PlanError::Search(Error::Binding(_)))
    ));
}

#[test]
fn invalid_sorted_input_is_not_a_plan_even_when_both_bitmaps_are_pinned() {
    let mut q = dense();
    Rc::make_mut(&mut q.edges).swap(0, 1);
    let pins = Bindings::from([
        ("first".into(), "bitmap".into()),
        ("second".into(), "bitmap".into()),
    ]);
    assert!(matches!(
        schedule(q, pins, 64, Mode::Search { limit: 1 }),
        Err(PlanError::Search(Error::Binding(message))) if message.contains("invalid edge set")
    ));
}

#[test]
fn a_later_pass_cannot_substitute_operands_or_understate_bitmap_space() -> syn::Result<()> {
    let mut lib = library()?;
    for (name, message) in [
        ("swap", "wrong join operands"),
        ("hide", "stale layout certificate"),
    ] {
        lib.pass::<Packet, Packet, (), _>(name, move |_, args| {
            syn::parse2::<syn::parse::Nothing>(args)?;
            Ok(move |_: &(), _: &mut ()| {
                // A weak local contract only preserves the physical layouts.
                Ok(Pass::checked(
                    |_, p: &Packet| Ok(p.code.map(|op| op.layout)),
                    move |mut p, _| {
                        if name == "swap" {
                            p.code.swap(0, 1);
                        } else {
                            p.report.bitmap_bytes = 0;
                        }
                        Ok(p)
                    },
                    |_, layouts, p| {
                        if p.code.map(|op| op.layout) != *layouts {
                            return Err(reject("changed layouts"));
                        }
                        Ok(())
                    },
                ))
            })
        })?;
        let graph = Neighbors::GRAPH.replace("return p;", &format!("bad <- {name}(p); return bad;"));
        let compile = lib.search_backend::<Neighbors>(&graph)?;
        let pins = Bindings::from([
            ("first".into(), "bitmap".into()),
            ("second".into(), "bitmap".into()),
        ]);
        let run = || compile(Rc::new(dense()));
        assert!(matches!(
            run().replay(&pins),
            Err(Error::Evaluation(e)) if e.to_string() == message
        ));
        assert!(matches!(
            run().select::<u64>(&pins, |_| panic!("priced an invalid packet")),
            Err(Error::Evaluation(e)) if e.to_string() == message
        ));
    }
    Ok(())
}
