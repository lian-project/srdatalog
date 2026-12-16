//! Exercise the replayed closure independently of any application workload.
use std::collections::BTreeSet;

#[test]
fn borrowed_bits_do_not_leak_through_reordered_guards_or_cycles() {
    // Two cycles with an unaligned cut. Keys 7 and 9 are local, 11 spans
    // both cycles, and 13 is isolated. Store the graph in reverse order.
    let mut edges = Vec::new();
    let mut allowed = Vec::new();
    for base in [0u32, 1103] {
        edges.extend((0..1103).map(|i| (base + (i + 1) % 1103, base + i)));
        for k in [7u32, 9, 11] {
            allowed.extend((1..=60).map(|i| (base + i, k)));
        }
    }
    // The first two stops refer to a key outside its seeded range. The
    // other local key must still be able to pass through each of them.
    let stops = vec![(7u32, 1115u32), (9, 12), (7, 31), (9, 1150)];
    for seeds in [vec![(7u32, 0u32), (9, 1103), (11, 0), (11, 1103), (13, 3000), (7, 0)], vec![]] {
        let reached = cq_datalog::datalog! {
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
                print = ::cq_gpu_datalog::print_rounds(recursion(adaptive, 1));
            }
            struct Permissions;
            relation Start(k:u32,p:u32) = (&seeds);
            relation Edge(q:u32,p:u32) = (&edges);
            relation Allowed(q:u32,k:u32) = (&allowed);
            relation Stop(k:u32,q:u32) = (&stops);
            relation Reach(p:u32,k:u32);
            output Reach;
            Reach(*p,*k) :- Start(k,p);
            Reach(*q,*k) :- Reach(p,k), Edge(q,p), Allowed(q,k), !Stop(k,q);
        };
        let mut expected = BTreeSet::new();
        if !seeds.is_empty() {
            expected.extend((0..31).map(|p| (p, 7)));
            expected.extend((1103..1150).map(|p| (p, 9)));
            expected.extend((0..=60).chain(1103..=1163).map(|p| (p, 11)));
            expected.insert((3000, 13));
        }
        let mut rows = reached.collect::<Vec<(u32, u32)>>();
        rows.sort_unstable();
        assert_eq!(rows, expected.into_iter().collect::<Vec<_>>());
    }
}

#[test]
fn resident_edges_follow_the_database_not_the_call_site() {
    // Same shape, different rows. Each pass changes the frontier, including
    // empty then nonempty. Both directions require distinct physical orders.
    for edges in [vec![(2u32, 3u32), (1, 2), (2, 3)], vec![(1, 3), (2, 1), (1, 3)]] {
        let graph = gpu_relational_runtime::ResidentInput::new(&edges);
        for seeds in [vec![(1u32,)], vec![], vec![(2,)], vec![(3,)]] {
            let mut actual = cq_datalog::datalog! {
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
                    print = ::cq_gpu_datalog::print_rounds(resident("Edge"));
                }
                struct Neighbors;
                relation Start(k:u32) = (&seeds);
                relation Edge(a:u32,b:u32) = (&graph);
                relation Adjacent(k:u32);
                output Adjacent;
                Adjacent(*b) :- Start(a), Edge(a,b);
                Adjacent(*a) :- Start(b), Edge(a,b);
            }.collect::<Vec<_>>();
            actual.sort_unstable();
            let mut expected = BTreeSet::new();
            for &(a, b) in &edges {
                if seeds.contains(&(a,)) { expected.insert((b,)); }
                if seeds.contains(&(b,)) { expected.insert((a,)); }
            }
            assert_eq!(actual, expected.into_iter().collect::<Vec<_>>());
        }
    }
}
