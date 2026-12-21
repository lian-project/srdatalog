//! GPU-ReplayProof end to end: recursive PatchedWindow32 rules that decode, intern and
//! look up dictionary words with staged captures and relational constraints
//! are private cut writers. Their candidates grow fourfold per round, beyond
//! the per-hole capacity hint, so the cut sees shortfalls and replays the
//! whole hole on the unchanged snapshot. Outputs are compared against a CPU
//! evaluation of the same words; dictionary occupancy and inserts must equal
//! a single evaluation's.
use gpu_relational_runtime::word::DeviceDictionary;
use std::collections::BTreeSet;

const BASE: u64 = 1 << 40;

struct Answer {
    reach: BTreeSet<u64>,
    inner: BTreeSet<u64>,
    leaves: BTreeSet<u64>,
    dynamic: [usize; 2],
    inserts: u64,
    exhausted: u64,
}

/// `starts` out-of-window seeds, each expanded by children `4x+1..4x+4` while
/// below `limit`; one recursive rule takes one hop, a second takes two.
fn evaluate(starts: u64, limit: u64) -> Answer {
    let seeds: Vec<u64> = (0..starts).map(|i| BASE + i).collect();
    let words = cq_word::Dictionary::new(|set| seeds.iter().for_each(|&w| set.add(w))).expect("static words fit");
    let code = |word: u64| words.code(word).expect("static or window word");
    let start: Vec<(u32,)> = seeds.iter().map(|&w| (code(w),)).collect();
    let child: Vec<(u32,)> = (1..=4u64).map(|w| (code(w),)).collect();
    // Never a child: the closed constraint operand is checked on every candidate.
    struct Consts { skip: u32 }
    let consts = Consts { skip: code(5) };
    let pool = gpu_relational_runtime::thread_pool().expect("GPU pool");
    let resident = DeviceDictionary::upload(pool, &words).expect("dictionary upload");
    let device_words = resident.handle();
    let (reach, inner, leaves) = cq_datalog::datalog! {
        pipeline {
            seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
            storage_rewrites = [::cq_gpu_datalog::device_storage];
            cq = pipeline {
                physical = [::cq_gpu_sequence::capture_constants];
                structures = [::cq_gpu_datalog::bind_inputs, ::cq_gpu_sequence::bind_runs];
                sequence = ::mini_linq::passes::sequence;
                stage = ::cq_gpu_sequence::stage;
                decompose = [::cq_gpu_sequence::decompose, ::cq_gpu_sequence::output(reserve_previous)];
                grade = ::cq_gpu_sequence::machine_grade;
                print = ::cq_gpu_sequence::translate_arena;
            };
            terminals = [::cq_gpu_sequence::translate_arena => batch];
            round = [::cq_gpu_datalog::bind_round(binding = 5, head_cursor)];
            print = ::cq_gpu_datalog::print_rounds;
        }
        struct ReplayWords;
        relation Start(x: u32) = (&start);
        relation Child(c: u32) = (&child);
        relation Reach(x: u32);
        relation Inner(x: u32);
        relation Leaf(x: u32);
        output Reach, Inner, Leaf;
        Reach(*x) :- Start(x);
        Reach(device_words.intern_u(device_words.dec_u(*x).wrapping_mul(4u64).wrapping_add(device_words.dec_u(*c)))) :-
            Reach(x), Child(c), where c != consts.skip,
            if device_words.dec_u(*x).wrapping_mul(4u64).wrapping_add(device_words.dec_u(*c)) < limit;
        Reach(*y) :- Reach(x), Child(c), Child(d),
            let v: u64 = device_words.dec_u(*x).wrapping_mul(16u64)
                .wrapping_add(device_words.dec_u(*c).wrapping_mul(4u64)).wrapping_add(device_words.dec_u(*d)),
            if (*v) < limit, let y: u32 = device_words.intern_u((*v));
        // A lookup only as a relational key, positive and negated.
        Inner(*x) :- Reach(x),
            let k: u32 = device_words.lookup_u(device_words.dec_u(*x).wrapping_mul(4u64).wrapping_add(1u64)), Reach(k);
        Leaf(*x) :- Reach(x),
            let k: u32 = device_words.lookup_u(device_words.dec_u(*x).wrapping_mul(4u64).wrapping_add(1u64)), !Reach(k);
    };
    let reach: Vec<(u32,)> = reach.collect();
    let inner: Vec<(u32,)> = inner.collect();
    let leaves: Vec<(u32,)> = leaves.collect();
    resident.download(&words).expect("dictionary download");
    let decode = |rows: Vec<(u32,)>| -> BTreeSet<u64> {
        let n = rows.len();
        let set: BTreeSet<u64> = rows.into_iter().map(|(c,)| cq_word::decode(&words, c)).collect();
        assert_eq!(set.len(), n, "duplicate output row");
        set
    };
    let events = words.events();
    Answer {
        reach: decode(reach),
        inner: decode(inner),
        leaves: decode(leaves),
        dynamic: words.dynamic_words(),
        inserts: events[cq_word::Event::Insert as usize],
        exhausted: events[cq_word::Event::Exhausted as usize],
    }
}

fn expected(starts: u64, limit: u64) -> (BTreeSet<u64>, BTreeSet<u64>, BTreeSet<u64>) {
    let mut reach = BTreeSet::new();
    let mut frontier: Vec<u64> = (0..starts).map(|i| BASE + i).collect();
    while let Some(x) = frontier.pop() {
        if !reach.insert(x) { continue; }
        frontier.extend((1..=4u64).map(|c| x * 4 + c).filter(|&y| y < limit));
    }
    let inner: BTreeSet<u64> = reach.iter().copied().filter(|x| reach.contains(&(x * 4 + 1))).collect();
    let leaves = reach.difference(&inner).copied().collect();
    (reach, inner, leaves)
}

fn check(starts: u64, depth: u32) {
    let limit = BASE << (2 * depth + 1);
    let answer = evaluate(starts, limit);
    let (reach, inner, leaves) = expected(starts, limit);
    assert_eq!(answer.exhausted, 0);
    assert_eq!(answer.reach, reach, "starts={starts} depth={depth}");
    assert_eq!(answer.inner, inner, "starts={starts} depth={depth}");
    assert_eq!(answer.leaves, leaves, "starts={starts} depth={depth}");
    // Every derived word is new and positive; a replay adds none.
    let derived = reach.len() - starts as usize;
    assert_eq!(answer.dynamic, [derived, 0]);
    assert_eq!(answer.inserts, derived as u64);
}

#[test]
fn replayed_codec_writers_match_cpu_empty_light_and_heavy() {
    check(0, 6); // empty seed: no lease, no word
    check(1, 1); // one seed, one level
    check(16, 6); // 87,376 words, fourfold growth per round
}
