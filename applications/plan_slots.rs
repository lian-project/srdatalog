// Leave unbound declarative macros in rustc's lexer. Passing a definition
// through a proc macro loses JointHidden spacing on its metavariables.
pub fn main() {
    println!("cargo:rustc-check-cfg=cfg(cq_plan_slots)");
    println!("cargo:rerun-if-env-changed=CQ_DATALOG_FORMULAS");
    if std::env::var_os("CQ_DATALOG_FORMULAS").is_some() {
        println!("cargo:rustc-cfg=cq_plan_slots");
    }
}

// Compose the lexical input *before* rustc sees the declarative macro. The
// application supplies its query/host template, the planner supplies the
// missing pipeline(s). include_str! in each build script tracks both inputs.
pub fn bind(name: &str, template: &str, bindings: &[(&str, &str)]) {
    let mut source = template.to_owned();
    for &(slot, value) in bindings {
        assert!(source.contains(slot), "{name}: missing binding site {slot}");
        source = source.replace(slot, value);
    }
    let dir = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    std::fs::write(dir.join(name), source).unwrap();
}
