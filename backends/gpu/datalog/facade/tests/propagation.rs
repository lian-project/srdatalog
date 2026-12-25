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
                seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
fn distance_prefix_stops_at_a_gap_and_does_not_replace_witness_enumeration() {
    let seeds = vec![(0u32, 1u32, -1i32), (u32::MAX - 7, 2, -2)];
    let spans = vec![(1u32, 1u32), (2, 2), (3, 4)];
    let kinds = vec![(1u32, 1u32), (2, 1), (3, 0)];
    let mut cells: Vec<_> = (1u32..=128).map(|x| (x, x as i32)).collect();
    cells.extend([(60, -60), (u32::MAX - 5, -5), (u32::MAX - 3, -3), (u32::MAX - 1, -1), (0, 0)]);
    // Only Cell can supply w, then Tag supplies t, then Allowed is
    // probeable. The final membership is the sole reason 67 is a gap.
    let tags: Vec<_> = cells.iter().map(|&(_, w)| (w, w.wrapping_add(1))).collect();
    let allowed: Vec<_> = tags.iter().filter(|&&(w, _)| w != 67).map(|&(_, t)| (t,)).collect();
    let blocked = vec![(2u32, 74u32)];
    let reached = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
        struct Distances;
        relation Start(p:u32,s:u32,w:i32) = (&seeds);
        relation Span(lo:u32,hi:u32) = (&spans);
        relation Kind(s:u32,k:u32) = (&kinds);
        relation Cell(p:u32,w:i32) = (&cells);
        relation Tag(w:i32,t:i32) = (&tags);
        relation Allowed(t:i32) = (&allowed);
        relation Block(s:u32,p:u32) = (&blocked);
        relation Reach(p:u32,s:u32,w:i32);
        output Reach;
        Reach(*p,*s,*w) :- Start(p,s,w);
        Reach(*q,*s,*w) :- Reach(p,s,_), Span(lo,hi), Kind(s,(1u32)), Allowed(t), Tag(w,t),
            let q: u32 = (*p).wrapping_add(*s), Cell(q,w), !Block(s,q), where lo <= s, where s <= hi;
    };
    let mut expected = BTreeSet::from_iter(seeds);
    for (p, w) in cells {
        if (1..67).contains(&p) { expected.insert((p, 1, w)); }
        if p % 2 == 0 && (p < 74 || p > u32::MAX - 7) { expected.insert((p, 2, w)); }
    }
    let mut rows = reached.collect::<Vec<(u32, u32, i32)>>();
    rows.sort_unstable();
    assert_eq!(rows, expected.into_iter().collect::<Vec<_>>());
}

#[test]
fn joined_walk_keeps_branches_checks_repeats_and_replaces_payload() {
    let seeds = vec![(3u32, 0u32, -1i32)];
    let next: Vec<_> = (0..160u32).map(|p| (p, 1000 + p, 3u32)).collect();
    let mut edges: Vec<_> = (0..160u32).map(|p| (1000 + p, 3u32, 3u32, p + 1, p as i32)).collect();
    edges.extend([(1010, 3, 3, 300, -7), (1030, 3, 4, 400, -9), (1090, 3, 3, 10, 9)]);
    let reached = gpu_datalog_runtime::expansion::with_joined_walks(|| cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct Joined;
        relation Seed(k:u32,p:u32,t:i32) = (&seeds);
        relation Next(p:u32,m:u32,k:u32) = (&next);
        relation Edge(m:u32,k:u32,j:u32,q:u32,t:i32) = (&edges);
        relation Reach(k:u32,p:u32,t:i32);
        output Reach;
        Reach(*k,*p,*t) :- Seed(k,p,t);
        Reach(*k,*q,*t) :- Next(p,m,k), Reach(k,p,_), Edge(m,k,k,q,t);
    });
    let mut expected = vec![(3, 0, -1)];
    expected.extend((0..160).map(|p| (3, p + 1, p as i32)));
    expected.push((3, 300, -7));
    let mut actual = reached.collect::<Vec<(u32, u32, i32)>>();
    actual.sort_unstable();
    assert_eq!(actual, expected);
}

#[test]
fn guarded_walks_publish_intermediates_and_revisit_old_rows_on_new_edges() {
    // Reaching 800 adds an edge out of 5, long after 5 left the frontier.
    // A second seed first appears at 700. The branch and cycle share a suffix.
    let seeds = vec![(0u32, 11u32, 1u32, -5i32), (0, 12, 2, 3)];
    let mut edges: Vec<_> = (0u32..1200).map(|i| (i, 13u32, i + 1)).collect();
    edges.extend([
        (500, 17, 2000),
        (2000, 18, 510),
        (710, 19, 709),
        (501, 20, 510),
    ]);
    let delayed = vec![(800u32, 5u32, 3000u32)];
    let starts = vec![(700u32, 8u32, 14u32, 1u32, -5i32)];
    let stops = vec![(-5i32, 1u32, 901u32)];
    let killed = vec![(2u32, 710u32)];
    let (reached, seen) = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct Walks;
        relation Seed(p:u32,u:u32,r:u32,s:i32) = (&seeds);
        relation Base(p:u32,e:u32,q:u32) = (&edges);
        relation Delay(trigger:u32,p:u32,q:u32) = (&delayed);
        relation Start(trigger:u32,p:u32,u:u32,r:u32,s:i32) = (&starts);
        relation Stop(s:i32,r:u32,p:u32) = (&stops);
        relation Kill(r:u32,p:u32) = (&killed);
        relation Edge(p:u32,e:u32,q:u32);
        relation Live(p:u32,u:u32,r:u32,s:i32);
        relation Used(u:u32,p:u32);
        output Live, Used;
        Edge(*p,*e,*q) :- Base(p,e,q);
        Edge(*p,*a,*q) :- Live(a,_,_,_), Delay(a,p,q);
        Live(*p,*u,*r,*s) :- Seed(p,u,r,s);
        Live(*p,*u,*r,*s) :- Live(a,_,_,_), Start(a,p,u,r,s);
        Live(*q,*u,*r,*s) :- Live(p,u,r,s), Edge(p,_,q), !Stop(s,r,p), !Kill(r,p);
        Used(*u,*p) :- Live(p,u,_,_);
    };
    let mut expected = Vec::new();
    for (first, u, r, s, end) in [(0, 11, 1, -5, 901), (0, 12, 2, 3, 710), (8, 14, 1, -5, 901)] {
        expected.extend((first..=end).map(|p| (p, u, r, s)));
        expected.push((2000, u, r, s));
        if first <= 5 {
            expected.push((3000, u, r, s));
        }
    }
    expected.sort_unstable();
    let mut actual = reached.collect::<Vec<_>>();
    actual.sort_unstable();
    assert_eq!(actual, expected);
    let mut uses = seen.collect::<Vec<_>>();
    uses.sort_unstable();
    let mut projected = expected
        .iter()
        .map(|&(p, u, _, _)| (u, p))
        .collect::<Vec<_>>();
    projected.sort_unstable();
    assert_eq!(uses, projected);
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
                    seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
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
