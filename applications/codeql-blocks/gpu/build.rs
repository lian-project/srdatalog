#[path = "../../plan_slots.rs"]
mod plan_slots;

fn main() {
    plan_slots::main();
    let pipeline = include_str!("../../../planning/planners/portfolios/datalog/dominance.pipeline");

    // The whole-graph and windowed controls use the same closure rules but
    // different seed predicates and entry signatures. Capture and replay must
    // measure the same benchmark, including its driver and reporting boundary.
    println!("cargo:rustc-check-cfg=cfg(cq_whole_graph)");
    println!("cargo:rerun-if-env-changed=CQ_DOMINANCE_WHOLE");
    let whole = std::env::var("CQ_DOMINANCE_WHOLE").as_deref() == Ok("1");
    if whole {
        println!("cargo:rustc-cfg=cq_whole_graph");
    }
    let window = |tokens| if whole { "" } else { tokens };
    plan_slots::bind("closure.rs", include_str!("src/closure.rs.in"), &[
        ("@pipeline@", pipeline),
        ("@window_pattern@", window(" $lo:ident, $hi:ident,")),
        ("@window_parameters@", window(", $lo: u32, $hi: u32")),
    ]);
    for (name, rules) in [
        ("linear.rs", include_str!("src/linear.rs.in")),
        ("seeded.rs", include_str!("src/seeded.rs.in")),
    ] {
        plan_slots::bind(name, rules, &[
            ("@window_arguments@", window(" lo, hi,")),
            ("@seed_filter@", window(", if *n >= lo && *n < hi")),
        ]);
    }
}
