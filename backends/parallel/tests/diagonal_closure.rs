//! Compare complete answers, including singleton self-loops and acyclic tails.
use std::collections::BTreeSet;

macro_rules! cycles {
    ($edges:expr; $($mode:tt)*) => {{
        let rows = cq_datalog::datalog! {
            pipeline { $($mode)* }
            struct PositiveCycles;
            relation Link(src:u32, dst:u32) = ($edges);
            relation Walk(src:u32, dst:u32);
            relation Cyclic(vertex:u32);
            output Cyclic;
            Walk(*x,*y) :- Link(x,y);
            Walk(*x,*z) :- Walk(x,y), Link(y,z);
            Cyclic(*v) :- Walk(v,v);
        };
        let mut answer: Vec<_> = rows.into_iter().map(|(v,)| v).collect();
        answer.sort_unstable();
        answer
    }};
}

fn serial(edges: &[(u32, u32)]) -> Vec<u32> {
    cycles!(edges;)
}

fn parallel(edges: &[(u32, u32)]) -> Vec<u32> {
    cycles!(edges;
        storage_rewrites = [cq_datalog_parallel::shard_storage];
        round = [cq_datalog_parallel::partition(threshold = 1, grain = 1)];
        print = cq_datalog_parallel::print_rounds;
    )
}

#[test]
fn positive_cycles_agree_with_independent_round_evaluation() {
    let graphs: &[&[(u32, u32)]] = &[
        &[],
        &[(9, 9)],
        &[(0, 1), (1, 2), (0, 2)],
        &[
            (0, 1),
            (1, 2),
            (2, 1),
            (2, 3),
            (3, 4),
            (4, 3),
            (4, 5),
            (6, 6),
            (0, 1),
        ],
        &[(u32::MAX, 0), (0, u32::MAX), (3, 4), (9, 9), (3, 9), (9, 9)],
        &[
            (1, 1),
            (1, 2),
            (1, 3),
            (2, 1),
            (2, 2),
            (2, 3),
            (3, 1),
            (3, 2),
            (3, 3),
        ],
    ];
    for &edges in graphs {
        let reference = cycles!(edges; print = cq_datalog_test_passes::eval_round;);
        assert_eq!(serial(edges), reference);
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap();
            assert_eq!(pool.install(|| parallel(edges)), reference);
        }
    }
}

#[test]
fn derived_edges_and_later_negative_consumers_keep_their_full_results() {
    let input = vec![(0u32, 1u32), (1, 2), (2, 1), (2, 3), (3, 4), (4, 4), (4, 5)];
    macro_rules! run {
        ($($mode:tt)*) => {{
            let (e, yes, no) = cq_datalog::datalog! {
                pipeline { $($mode)* }
                struct Derived;
                relation Input(a:u32,b:u32) = (&input);
                relation Edge(a:u32,b:u32);
                relation Path(a:u32,b:u32);
                relation Loop(a:u32);
                relation Outside(a:u32);
                output Edge, Loop, Outside;
                Edge(a,b) :- Input(a,b);
                Path(a,b) :- Edge(a,b);
                Path(a,c) :- Path(a,b), Edge(b,c);
                Loop(a) :- Path(a,a);
                Outside(a) :- Edge(a,_), !Loop(a);
            };
            (e.collect::<BTreeSet<_>>(), yes.collect::<BTreeSet<_>>(), no.collect::<BTreeSet<_>>())
        }};
    }
    let expected = (
        input.iter().copied().collect(),
        BTreeSet::from([(1,), (2,), (4,)]),
        BTreeSet::from([(0,), (3,)]),
    );
    assert_eq!(run!(), expected);
    assert_eq!(
        run!(storage_rewrites = [cq_datalog_parallel::shard_storage];
        round = [cq_datalog_parallel::partition]; print = cq_datalog_parallel::print_rounds;),
        expected
    );
}

#[test]
fn a_second_observation_still_sees_off_diagonal_paths() {
    let edges = vec![(1u32, 2u32), (2, 3), (3, 3)];
    let (paths, cycles) = cq_datalog::datalog! {
        struct PublicPaths;
        relation E(a:u32,b:u32) = (&edges);
        relation P(a:u32,b:u32);
        relation C(a:u32);
        output P, C;
        P(a,b) :- E(a,b);
        P(a,c) :- P(a,b), E(b,c);
        C(a) :- P(a,a);
    };
    assert_eq!(
        paths.collect::<BTreeSet<_>>(),
        BTreeSet::from([(1, 2), (1, 3), (2, 3), (3, 3)])
    );
    assert_eq!(cycles.collect::<Vec<_>>(), [(3,)]);
}

#[test]
#[ignore = "requires the CodeQL Blocks export in CODEQL_BLOCKS_DATA"]
fn codeql_blocks_export() {
    let dir = std::path::PathBuf::from(std::env::var_os("CODEQL_BLOCKS_DATA").unwrap());
    let edges = std::fs::read(dir.join("edges.u32")).unwrap();
    assert_eq!(edges.len() % 8, 0);
    let word = |b: &[u8]| u32::from_le_bytes(b.try_into().unwrap());
    let edges: Vec<_> = edges
        .chunks_exact(8)
        .map(|r| (word(&r[..4]), word(&r[4..])))
        .collect();
    let expected = std::fs::read(dir.join("loopBlocks.u32")).unwrap();
    assert_eq!(expected.len() % 4, 0);
    let expected: Vec<_> = expected.chunks_exact(4).map(word).collect();
    assert_eq!(serial(&edges), expected);
    assert_eq!(parallel(&edges), expected);
}
