use std::collections::BTreeSet;

#[test]
fn overlapping_half_open_witnesses_obey_the_residual() {
    let points: Vec<_> = (-5..90).map(|p| (p,)).collect();
    let intervals: Vec<_> = [(-5, 70, -1), (-2, 23, 1), (3, 27, 2), (3, 27, 3)]
        .into_iter().chain((0..80).map(|s| (s, s + s % 4, s + 4))).collect();
    let (hits, witnessed) = cq_datalog::datalog! {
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
            round = [::cq_gpu_datalog::bind_round(binding = 5)];
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct Intervals;
        relation Point(p:i32) = (&points);
        relation Span(s:i32,e:i32,id:i32) = (&intervals);
        relation Hit(p:i32,id:i32);
        relation Witnessed(p:i32);
        output Hit, Witnessed;
        Hit(*p,*id) :- Point(p), Span(s,e,id), where p >= s, where p < e, if *id > 0;
        Witnessed(*p) :- Point(p), Span(s,e,id), where p >= s, where p < e, if *id > 0;
    };
    let expected: BTreeSet<_> = points.iter().flat_map(|&(p,)| intervals.iter().filter_map(move |&(s,e,id)|
        (id > 0 && s <= p && p < e).then_some((p,id)))).collect();
    assert_eq!(witnessed.collect::<BTreeSet<_>>(), expected.iter().map(|&(p,_)| (p,)).collect());
    assert_eq!(hits.collect::<BTreeSet<_>>(), expected);
}
