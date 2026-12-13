// Compiled for metadata only by host_bindings.rs. Separate expansions prevent
// the inferred seed's diagnostic from hiding the typed seed's diagnostic.
macro_rules! generator_seed {
    ($head:ident, $lookup:ident, $($rule:tt)*) => {{
        let limits = [(0u32,), (1,), (4,)];
        let lookup = [(1u32,), (3,), (4,)];
        cq_datalog::datalog! {
            pipeline {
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
            struct HostBindings;
            relation Limit(n:u32) = (&limits);
            relation $lookup(k:u32) = (&lookup);
            relation $head(n:u32, k:u32);
            output $head;
            $($rule)*
        }
    }};
}

fn inferred() {
    let _ = generator_seed!(Inferred, Key,
        InferredSeed: Inferred(*n, *key) :- Limit(n), for x in 0..*n, Key(x), let key = *x + 1, Key(key);
    );
}

fn typed() {
    let _ = generator_seed!(Typed, Blocked,
        TypedSeed: Typed(*n, *key) :- Limit(n), for x: u32 in 0..*n, let key: u32 = *x + 1, !Blocked(key);
    );
}
