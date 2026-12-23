use ddisasm_order::ddisasm;

#[allow(non_snake_case)]
#[derive(Default)]
struct Facts {
    JumpTableStart: Vec<(i64, i64, i64, i64, i64)>,
    RelJumpTableEntryCandidate: Vec<(i64, i64, i64, i64, i64, i64, i64)>,
    RegDefUseUsed: Vec<(i64, i64, i64)>,
    RegDefUseBlockLastDef: Vec<(i64, i64, i64)>,
}

type Answers = (Vec<(i64, i64)>, Vec<(i64, i64, i64, i64)>);

fn check(input: Facts, expected: Answers) {
    let (original, automatic, pinned) = ddisasm!(input);
    for (targets, uses) in [original, automatic, pinned] {
        let mut targets: Vec<_> = targets.collect();
        let mut uses: Vec<_> = uses.collect();
        targets.sort_unstable();
        uses.sort_unstable();
        assert_eq!((targets, uses), expected);
    }
}

#[test]
fn matches_both_keys_and_collapses_projected_duplicates() {
    let input = Facts {
        JumpTableStart: vec![(10, 4, 100, 0, 0), (11, 8, 100, 0, 0)],
        RelJumpTableEntryCandidate: vec![
            (1, 100, 4, 0, 30, 0, 0),
            (2, 100, 4, 0, 30, 0, 0),
            (3, 100, 4, 0, 31, 0, 0),
            (4, 100, 8, 0, 42, 0, 0),
            (5, 101, 8, 0, 50, 0, 0),
        ],
        RegDefUseUsed: vec![(20, 1, 0), (20, 1, 1), (20, 2, 0), (21, 1, 0)],
        RegDefUseBlockLastDef: vec![(20, 12, 1), (21, 13, 2)],
    };
    check(input, (vec![(10, 30), (10, 31), (11, 42)], vec![(12, 1, 20, 0), (12, 1, 20, 1)]));
}

#[test]
fn empty_inner_or_outer_produces_no_rows() {
    let input = Facts {
        JumpTableStart: vec![(10, 4, 100, 0, 0)],
        RegDefUseBlockLastDef: vec![(20, 12, 1)],
        ..Facts::default()
    };
    check(input, (vec![], vec![]));
}
