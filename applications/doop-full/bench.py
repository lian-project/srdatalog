#!/usr/bin/env python3
"""Compare every published relation first; then time fresh processes with CSV publication.

bench.py FACTS SOUFFLE_CSV_DIR ENGINE [ENGINE ...] --runs 5
"""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

from oracle import compare


def measure(engine, facts, reference, runs):
    samples = []
    metadata = []
    with tempfile.TemporaryDirectory(prefix='doop-bench-') as tmp:
        for i in range(runs + 1):
            output = Path(tmp) / 'csv'
            start = time.perf_counter()
            proc = subprocess.run(['/usr/bin/time', '-f', 'peak_kib\t%M', engine.resolve(), facts, output],
                                  capture_output=True, text=True)
            elapsed = time.perf_counter() - start
            if proc.returncode:
                raise ValueError(f'{engine}: {proc.stderr}')
            if not i and not compare(reference, output):
                raise ValueError(f'{engine}: output mismatch')
            sample = {'wall_seconds': elapsed}
            for line in proc.stderr.splitlines():
                tag, *fields = line.split('\t')
                if tag.endswith('_seconds') or tag == 'peak_kib':
                    sample[tag] = float(fields[0])
                elif not i and tag in ('dictionary', 'string_initial_answers', 'string_request_answers'):
                    metadata.append(line)
            if i:
                samples.append(sample)
    return {'engine': str(engine), 'facts': str(facts), 'runs': runs,
            'matched_files': len(list(reference.glob('*.csv'))), 'metadata': metadata,
            'median': {k: statistics.median(x[k] for x in samples) for k in samples[0]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('facts', type=Path)
    parser.add_argument('reference', type=Path)
    parser.add_argument('engines', type=Path, nargs='+')
    parser.add_argument('--runs', type=int, default=5)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('expected a positive run count')
    for engine in args.engines:
        print(json.dumps(measure(engine, args.facts, args.reference, args.runs)), flush=True)


if __name__ == '__main__':
    main()
