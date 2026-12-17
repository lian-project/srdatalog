//! Execution choices on checked Storage and Round programs. Passes own their
//! option syntax, including the backend-specific certificates they produce.
use super::Library;
use cq_cost_model::record::Result;
use cq_datalog_optimizations as optimizations;
use cq_datalog_partition as partition;
use cq_gpu_datalog_core as gpu;

pub fn library() -> Result<Library> {
    let mut lib = Library::default();
    lib.rewrite("canonical", optimizations::canonical)?;
    lib.rewrite("hasher", optimizations::hasher)?;
    lib.rewrite("schedule", optimizations::schedule)?;
    lib.translation("emit_cpu", |program, args| {
        cq_datalog_configuration::passes::no_arguments(args)?;
        cq_datalog_print_rounds::compile(program)
    })?;
    lib.rewrite("shard_storage", partition::compile_storage_with)?;
    lib.rewrite("scan_policy", partition::compile_scan_policy_with)?;
    lib.translation("partition", partition::compile_sharded_with)?;
    lib.rewrite("device_storage", gpu::storage::compile_with)?;
    lib.rewrite("bind_round", gpu::bindings::compile_with)?;
    Ok(lib)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cq_lang_datalog_round::{Program as Round, storage};
    use partition::ShardedProgram;
    use quote::quote;

    fn compiler() -> Library {
        let mut lib = library().unwrap();
        lib.install("", super::super::datalog::library().unwrap())
            .unwrap();
        lib
    }

    fn paths() -> storage::Program {
        cq_datalog_storage::compile(&syn::parse_quote! {
            struct Paths;
            relation Edge(x:i32,y:i32) = (edges);
            relation Reach(x:i32,y:i32);
            output Reach;
            Reach(*x,*y) :- Edge(x,y);
            Reach(*x,*z) :- Reach(x,y), Edge(y,z);
            strata { component [Reach]; }
            incremental { scheme seminaive_covering;
                driver DeltaFirst;
                delta Reach = ReachChanges;
                variant 0 seed { Reach(*x,*y) :- Edge(x,y); }
                variant 1 delta 0 { Reach(*x,*z) :- ReachChanges(x,y), Edge(y,z); }
            }
        })
        .unwrap()
    }

    #[test]
    fn parallel_replay_preserves_scan_advice_and_keyed_admission() {
        let graph = "
            graph(x) {
                let keyed = hasher[keyed](x);
                let shards = shard_storage[layouts(sharded)](keyed);
                let rounds = fork(shards);
                let waves = schedule[by_head, grain(32)](rounds);
                let scans = scan_policy[[{ variant { 1 } grain { 7 } inline_below { 9 } }]](waves);
                let tasks = partition[threshold = 17, grain = 5](scans);
                return tasks;
            }
        ";
        let run = compiler()
            .compile_graph::<storage::Program, ShardedProgram, _>((), graph)
            .unwrap();
        let result = run(paths()).unwrap();
        assert_eq!(result.certificate.threshold, 17);
        assert_eq!(result.certificate.grain, 5);
        let storage = &result.round.storage;
        let canonical = storage.providers[1].canonical_layout();
        assert_eq!(storage.layouts[canonical].hasher, storage::Hasher::Keyed);
        let policy = &result.round.schedule.strata[0].policy;
        assert!(
            policy
                .iter()
                .any(|p| p.phase == "seed" && p.grain == Some(32))
        );
        assert!(
            policy
                .iter()
                .any(|p| { p.phase == "step" && p.grain == Some(7) && p.inline_below == Some(9) })
        );
    }

    #[test]
    fn device_replay_binds_the_recorded_queue_without_launching_it() {
        let mut pipeline = cq_datalog_fork::default_pipeline();
        let binding = pipeline.passes.len() - 1;
        pipeline.passes[binding].path = syn::parse_quote!(::cq_gpu_sequence::translate_arena);
        pipeline
            .passes
            .insert(binding, syn::parse_quote!(::cq_gpu_datalog::bind_inputs));
        let graph = quote! {
            graph(x) {
                let ordered = canonical[ordered](x);
                let device = device_storage[ratio(8)](ordered);
                let rounds = fork[
                    cq = #pipeline;
                    lower = 2;
                    terminals = [::cq_gpu_sequence::translate_arena => batch];
                ](device);
                let bound = bind_round[binding = #binding](rounds);
                return bound;
            }
        };
        let run = compiler()
            .compile_graph::<storage::Program, Round, _>((), &graph.to_string())
            .unwrap();
        let result = run(paths()).unwrap();
        gpu::bindings::check(&result).unwrap();
        assert_eq!(result.storage.device.as_ref().unwrap().ratio, 8);
    }

    #[test]
    fn partition_needs_round_even_before_execution() {
        let graph = "graph(x) { let tasks = partition(x); return tasks; }";
        assert!(
            library()
                .unwrap()
                .compile_graph::<storage::Program, ShardedProgram, _>((), graph)
                .is_err()
        );
    }

    #[test]
    fn unsupported_device_ratio_fails_in_the_pass() {
        let graph = "graph(x) { let device = device_storage[ratio(1)](x); return device; }";
        let run = library()
            .unwrap()
            .compile_graph::<storage::Program, storage::Program, _>((), graph)
            .unwrap();
        assert!(run(paths()).is_err());
    }
}
