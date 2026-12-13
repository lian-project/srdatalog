#!/usr/bin/env python3
"""Compare the 37 outputs of `ddisasm-full --out OURS` with Souffle's `-D SOUFFLE`.

Exact sorted full-tuple set equality for every output except `value_reg`
(subsumption dropped by decision): there, compare the set of six-field keys
and require that our minimum Steps per key equals Souffle's single Steps.
Prints a TSV table plus up to three sample differences per side.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def lines(path: Path) -> list[str]:
    with path.open() as f:
        return [line.rstrip("\n") for line in f]


def sample(rows, n=3):
    return sorted(rows)[:n]


def main():
    ours, theirs = Path(sys.argv[1]), Path(sys.argv[2])
    outputs = json.loads((HERE / "src/generated.schema.json").read_text())["outputs"]
    print("relation\tstatus\tours\tsouffle\tmissing\textra")
    details, exact = [], 0
    for name in outputs:
        mine, ref = lines(ours / f"{name}.csv"), lines(theirs / f"{name}.csv")
        if name == "value_reg":
            best = {}
            for line in mine:
                *key, steps = line.split("\t")
                key = "\t".join(key)
                best[key] = min(best.get(key, 1 << 64), int(steps))
            want = {}
            for line in ref:
                *key, steps = line.split("\t")
                key = "\t".join(key)
                if key in want:
                    raise SystemExit(f"souffle value_reg repeats key {key}")
                want[key] = int(steps)
            missing = want.keys() - best.keys()
            extra = best.keys() - want.keys()
            worse = [k for k in want.keys() & best.keys() if best[k] != want[k]]
            ok = not missing and not extra and not worse
            status = "keys+minSteps exact" if ok else f"differs ({len(worse)} keys with other min Steps)"
            print(f"{name}\t{status}\t{len(mine)} rows/{len(best)} keys\t{len(ref)}\t{len(missing)}\t{len(extra)}")
            if not ok:
                details.append((name, sample(missing), sample(extra),
                                [f"{k}\tours={best[k]}\tsouffle={want[k]}" for k in sample(worse)]))
            exact += ok
            continue
        mine_set, ref_set = set(mine), set(ref)
        dup = len(mine) - len(mine_set)
        missing, extra = ref_set - mine_set, mine_set - ref_set
        ok = not missing and not extra and dup == 0
        status = "exact" if ok else ("differs" if missing or extra else f"duplicates {dup}")
        print(f"{name}\t{status}\t{len(mine)}\t{len(ref)}\t{len(missing)}\t{len(extra)}")
        if not ok:
            details.append((name, sample(missing), sample(extra), []))
        exact += ok
        del mine, ref, mine_set, ref_set
    print(f"# {exact}/{len(outputs)} outputs match")
    for name, missing, extra, other in details:
        print(f"## {name}")
        for row in missing:
            print(f"missing\t{row}")
        for row in extra:
            print(f"extra\t{row}")
        for row in other:
            print(f"min\t{row}")
    sys.exit(0 if exact == len(outputs) else 1)


if __name__ == "__main__":
    main()
