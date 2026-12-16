//! Replay the checked alternative. The adaptive selector must match the
//! recursive variant, not silently execute ordinary rounds instead.
macro_rules! evaluator {
    ($name:ident, $($policy:tt)*) => {
fn $name(edges: &[(u32, u32)]) -> Vec<u32> {
    let result = cq_datalog::datalog! {
        pipeline {
            incremental = ::cq_datalog::passes::incremental(driver(delta_first););
            storage_rewrites = [::cq_gpu_datalog::device_storage];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs];
                sequence = ::mini_linq::passes::sequence;
                stage = ::cq_gpu_sequence::stage;
                decompose = [::cq_gpu_sequence::decompose];
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
            print = ::cq_gpu_datalog::print_rounds(recursion($($policy)*));
        }
        struct Diagonal;
        relation Arc(x:u32,y:u32) = (edges);
        relation Walk(x:u32,y:u32);
        relation Member(x:u32);
        output Member;
        Walk(*x,*y) :- Arc(x,y);
        Walk(*x,*z) :- Walk(x,y), Arc(y,z);
        Member(*x) :- Walk(x,x);
    };
    let mut rows: Vec<_> = result.map(|(x,)| x).collect();
    rows.sort_unstable();
    rows
}
    };
}

evaluator!(members, adaptive, 1);
evaluator!(rounds, rounds);

#[test]
fn positive_cycles_survive_color_partitioning() {
    assert!(members(&[]).is_empty());
    assert!(members(&[(0, 1), (1, u32::MAX), (0, u32::MAX)]).is_empty());
    // A one-way chain of SCCs. Neither the bridge nor a tail is cyclic.
    // Include a duplicate row, a singleton loop, and both extremes of u32.
    let mut edges = vec![
        (u32::MAX, 0),
        (0, u32::MAX),
        (0, u32::MAX),
        (0, 1),
        (1, 3),
        (3, 4),
        (4, 5),
        (5, 3),
        (4, 3),
        (4, 6),
        (6, 7),
        (7, 7),
        (7, 8),
    ];
    let mut expected = vec![0, 3, 4, 5, 7];
    // More than one scan tile, with disconnected cycles of different sizes.
    for k in 0..400 {
        let x = 100 + 8 * k;
        edges.extend([(x, x + 1), (x + 1, x + 2), (x + 2, x), (x, x + 3)]);
        expected.extend([x, x + 1, x + 2]);
    }
    expected.push(u32::MAX);
    assert_eq!(members(&edges), expected);
}

#[test]
fn convergence_across_tile_boundary_and_long_diameters() {
    for n in [1023u32, 1024, 1025] {
        let independent: Vec<_> = (0..n).map(|v| (2 * v, 2 * v + 1)).collect();
        assert!(members(&independent).is_empty());
        let ring: Vec<_> = (0..n).map(|v| (v, (v + 1) % n)).collect();
        assert_eq!(members(&ring), (0..n).collect::<Vec<_>>());
    }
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
    paired("blocks", &edges, &expected);
}

/// Run under GPU_DATALOG_PHASES=1 with --ignored --nocapture. Each pair
/// sees identical input and alternates order; pair zero warms both variants.
#[test]
#[ignore = "paired GPU timing on an idle device"]
fn paired_cycle_cost() {
    type Graph = Vec<(u32, u32)>;
    let cases: [(&str, Graph, Vec<u32>); 5] = [
        ("chain", (0..512).map(|x| (x, x + 1)).collect(), vec![]),
        (
            "ring",
            (0..512).map(|x| (x, (x + 1) % 512)).collect(),
            (0..512).collect(),
        ),
        ("star", (1..8192).map(|x| (0, x)).collect(), vec![]),
        (
            "islands",
            (0..4096).map(|x| (x, (x & !3) | ((x + 1) & 3))).collect(),
            (0..4096).collect(),
        ),
        ("singleton", vec![(u32::MAX, u32::MAX)], vec![u32::MAX]),
    ];
    for (case, graph, expected) in cases {
        paired(case, &graph, &expected);
    }
}

fn paired(case: &str, graph: &[(u32, u32)], expected: &[u32]) {
    for pair in 0..7 {
        for specialized in [pair % 2 == 0, pair % 2 != 0] {
            eprintln!("cycle_pair\t{case}\t{pair}\t{specialized}");
            let answer = if specialized {
                members(graph)
            } else {
                rounds(graph)
            };
            assert_eq!(answer, expected);
        }
    }
}
