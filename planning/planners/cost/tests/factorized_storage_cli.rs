use std::{fs, process::Command};

#[test]
fn factorized_storage_validates_the_entire_batch_before_publishing_once() {
    let dir = std::env::temp_dir().join(format!("cq-cost-factorized_storage-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let input = dir.join("input.jsonl");
    let output = dir.join("output.jsonl");
    let request = r#"{"profile":{"scope":"test","keys":{"7":{"left":100,"right":30}}},"layout":{"pair_bytes":8,"left_bytes":4,"right_bytes":4,"key_bytes":8,"setup_bytes":0,"max_keys":1}}"#;
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_cq-cost"))
            .arg("factorized_storage")
            .arg("--requests")
            .arg(&input)
            .arg("--out")
            .arg(&output)
            .output()
            .unwrap()
    };
    fs::write(&input, format!("{request}\n{{}}\n")).unwrap();
    let failed = run();
    assert!(!failed.status.success());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("request 2"));
    assert!(!output.exists());
    fs::write(&input, format!("{request}\n{request}\n")).unwrap();
    assert!(run().status.success());
    let text = fs::read_to_string(&output).unwrap();
    assert_eq!(text.lines().count(), 2);
    for line in text.lines() {
        let value: serde_json::Value = serde_json::from_str(line).unwrap();
        assert_eq!(value["saved_bytes"], 23_472);
        assert!(value["residual_pairs"].is_null());
        assert_eq!(value["wall"], "unknown");
    }
    assert!(!run().status.success());
    assert_eq!(fs::read_to_string(&output).unwrap(), text);
    fs::remove_dir_all(dir).unwrap();
}
