// The build is the only file boundary. Entries are trusted compiler programs,
// not statistics. A Cargo rebuild refreshes additions, deletions and edits.
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=CQ_DATALOG_FORMULAS");
    println!("cargo:rerun-if-env-changed=CQ_EXACT_REPLAY");
    match env::var("CQ_EXACT_REPLAY").as_deref() {
        Ok("1") => assert!(env::var_os("CQ_DATALOG_FORMULAS").is_none(),
            "exact replay and external formula selection are mutually exclusive"),
        Ok("0") | Err(env::VarError::NotPresent) => (),
        _ => panic!("CQ_EXACT_REPLAY must be 0 or 1"),
    }
    println!("cargo:rerun-if-env-changed=CQ_DATALOG_CAPTURE");
    println!("cargo:rerun-if-env-changed=CQ_DATALOG_REPLAY");
    let mut routes = String::new();
    if let Some(path) = env::var_os("CQ_DATALOG_REPLAY") {
        assert!(env::var("CQ_EXACT_REPLAY").as_deref() == Ok("1")
            && env::var_os("CQ_DATALOG_CAPTURE").is_none(), "expected exact replay, not capture");
        let path = PathBuf::from(path).canonicalize().expect("CQ_DATALOG_REPLAY bank");
        println!("cargo:rerun-if-changed={}", path.display());
        let bank: std::collections::BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(path).unwrap()).expect("malformed Datalog route bank");
        for (key, program) in bank {
            routes.push_str(&format!("{key:?} => Some({program:?}),\n"));
        }
    }
    let mut arms = String::new();
    if let Some(dir) = env::var_os("CQ_DATALOG_FORMULAS") {
        let dir = PathBuf::from(dir).canonicalize().expect("CQ_DATALOG_FORMULAS directory");
        println!("cargo:rerun-if-changed={}", dir.display());
        let mut paths = fs::read_dir(dir).unwrap().map(|f| f.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "json")).collect::<Vec<_>>();
        paths.sort();
        for path in paths {
            let name = path.file_stem().unwrap().to_str().expect("UTF-8 formula name");
            let bytes = fs::read(&path).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&bytes)
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let target = json["report"]["target"].as_str().expect("missing formula report.target");
            let pipeline = json["pipeline"].as_str().expect("missing formula pipeline");
            assert!(matches!(target, "cpu" | "cpu-par" | "gpu"), "invalid formula target: {target}");
            arms.push_str(&format!("{name:?} => Some(({target:?}, {pipeline:?})),\n"));
        }
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("replay.rs"), format!("fn frozen(key: &str) -> Option<&'static str> {{ match key {{ {routes} _ => None }} }}")).unwrap();
    fs::write(out.join("formulas.rs"), format!("fn formula(name: &str) -> Option<(&'static str, &'static str)> {{ match name {{ {arms} _ => None }} }}")).unwrap();
}
