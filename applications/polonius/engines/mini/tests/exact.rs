//! Every IDB relation of every program variant and driver of the mini engine
//! equals the reference digests (`design-notes/polonius/reference/<dataset>.digests.tsv`,
//! copied here). Datasets are the per-body integer facts; `POLONIUS_DATASETS`
//! overrides their default location.
use polonius_shared::{Bodies, Facts, check_digests, read_digests};
use std::path::{Path, PathBuf};

fn datasets() -> PathBuf {
    std::env::var_os("POLONIUS_DATASETS")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/home/stargazermiao/ljx/OOC/polonius/datasets"))
}

fn exact(dataset: &str) {
    let directory = datasets().join(dataset);
    let facts = Facts::load(&directory).expect("dataset (set POLONIUS_DATASETS)");
    let bodies = Bodies::load(&directory, &facts).unwrap();
    let reference = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/reference/{dataset}.digests.tsv"));
    let reference = read_digests(&reference).unwrap();
    for &(variant, driver) in polonius_mini::RUNS {
        let mut results = polonius_mini::select(variant, driver).unwrap()(facts.clone(), bodies.clone());
        assert_eq!(results.normalize(), vec![], "{variant}/{driver}: outputs are sets");
        let compared = check_digests(&results.digests(), &reference)
            .unwrap_or_else(|error| panic!("{variant}/{driver}: {error}"));
        assert_eq!(compared, 22);
    }
}

#[test]
fn syn_parse_rest_of_item() {
    exact("syn-parse_rest_of_item");
}

#[test]
fn regex_automata_dense_fmt() {
    exact("regex-automata-dense-fmt");
}
