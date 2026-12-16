#!/usr/bin/env bash
# Compile every proof in dependency order. Each `Print Assumptions` in a file
# must report a closed result: no axiom, no admitted lemma.
set -euo pipefail
cd "$(dirname "$0")"
COQC=${COQC:-coqc}

prove() {
    local dir=$1 prefix=$2 file out expected closed
    shift 2
    for file in "$@"; do
        out=$(cd "$dir" && "$COQC" -Q . "$prefix" "$file")
        expected=$(grep -c '^Print Assumptions' "$dir/$file" || true)
        closed=$(grep -c 'Closed under the global context' <<<"$out" || true)
        if [ "$closed" -ne "$expected" ]; then
            printf '%s/%s: %s of %s results closed\n%s\n' "$dir" "$file" "$closed" "$expected" "$out" >&2
            return 1
        fi
        if [ "$expected" -ne 0 ]; then
            echo "$dir/$file: $closed results closed"
        fi
    done
}

prove routes Routes Diagonal.v
