use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct TestSymbol(u16);

struct TestCodec;
impl gpu_relational_runtime::SymbolCodec<TestSymbol> for TestCodec {
    fn code(value: &TestSymbol) -> u32 {
        0x1_0000 + u32::from(value.0)
    }
    // DECODE P: diagnostic final datalog answers reconstruct TestSymbol handles for host assertions.
    fn decode(code: u32) -> TestSymbol {
        TestSymbol(u16::try_from(code - 0x1_0000).expect("valid symbol code"))
    }
}

fn sym(value: &str) -> TestSymbol {
    match value {
        "x" => TestSymbol(7),
        "y" => TestSymbol(19),
        _ => panic!("unknown test symbol"),
    }
}

type Answers = (
    BTreeSet<(TestSymbol,)>,
    BTreeSet<(TestSymbol,)>,
    BTreeSet<(TestSymbol, TestSymbol, TestSymbol, TestSymbol, TestSymbol)>,
    BTreeSet<(TestSymbol, TestSymbol)>,
);

macro_rules! engine {
    ($name:ident, {$($pipeline:tt)*}) => {
        fn $name(labels: Vec<(TestSymbol, TestSymbol)>, wide: Vec<(TestSymbol, TestSymbol, TestSymbol, TestSymbol, TestSymbol)>) -> Answers {
            let chosen = (sym("x"),);
            let (guarded, selected, copied, constant) = cq_datalog::datalog! {
                pipeline { $($pipeline)* }
                struct Symbols;
                relation Label(t: TestSymbol, value: TestSymbol) = (labels);
                relation Wide(a: TestSymbol, b: TestSymbol, c: TestSymbol, d: TestSymbol, e: TestSymbol) = (wide);
                relation Guarded(value: TestSymbol);
                relation Selected(value: TestSymbol);
                relation Copied(a: TestSymbol, b: TestSymbol, c: TestSymbol, d: TestSymbol, e: TestSymbol);
                relation Constant(t: TestSymbol, value: TestSymbol);
                output Guarded, Selected, Copied, Constant;
                Guarded(*value) :- Label(t, value), where t == chosen.0;
                Selected(*value) :- Label(chosen.0, value);
                Copied(*a, *b, *c, *d, *last) :- Wide(a, b, c, d, e), let last: TestSymbol = *e;
                Constant(*t, chosen.0) :- Label(t, value);
            };
            (guarded.collect(), selected.collect(), copied.collect(), constant.collect())
        }
    };
}

use cq_gpu_datalog::bind_inputs as resident_inputs;

engine!(cpu, {});
engine!(gpu, {
    storage_rewrites = [::cq_gpu_datalog::device_storage(symbols(TestSymbol => [0] TestCodec), ratio(8))];
    cq = pipeline {
        physical = [::cq_gpu_sequence::capture_constants];
        structures = [resident_inputs, ::cq_gpu_sequence::bind_runs];
        sequence = ::mini_linq::passes::sequence;
        stage = ::cq_gpu_sequence::stage;
        decompose = [::cq_gpu_sequence::decompose(codecs [
            CodecToken {
                codec_id: Some(0),
                codec: Some(TestCodec),
                ordered: true,
                levels: [[host], [host, device], [host, device, block], [host, device, block, lane]],
            }
        ])];
        grade = ::cq_gpu_sequence::machine_grade;
        print = ::cq_gpu_sequence::translate_arena;
    };
    terminals = [::cq_gpu_sequence::translate_arena => batch];
    round = [::cq_gpu_datalog::bind_round(binding = 5)];
    print = ::cq_gpu_datalog::print_rounds;
});

#[test]
fn symbols_guards_atom_constants_and_wide_rows_match_cpu() {
    let x = sym("x");
    let y = sym("y");
    let labels = vec![(x, y), (y, x), (x, x), (x, y)];
    let wide = vec![(x, y, x, y, x), (y, x, y, x, y), (x, y, x, y, x)];
    assert_eq!(gpu(labels.clone(), wide.clone()), cpu(labels, wide));
    assert_eq!(gpu(Vec::new(), Vec::new()), cpu(Vec::new(), Vec::new()));
}
