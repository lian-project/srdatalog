#!/usr/bin/env python3
"""Compare every published relation first; then time fresh processes with CSV publication.

bench.py FACTS SOUFFLE_CSV_DIR ENGINE [ENGINE ...] --runs 5 [--souffle EXE]

Use benchmarks/evaluation/souffle_clock.py to build the native reference.
Its load and publication times sum reader and writer calls across strata.

Set GPU_DATALOG_PHASES=1 for GPU timing. gpu_ready_seconds spans load start
through the first synchronized setup, including host strata and CUDA startup.
Host strata run concurrently with CUDA initialization. evaluation_seconds
counts those strata and the device stage, excluding any gap waiting for CUDA.
gpu_*_seconds phase totals sum all device invocations, including string closure;
they overlap the application clocks and must not be added to total_seconds.
"""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

from oracle import compare


def measure(engine, facts, reference, runs, *, souffle_threads=None):
    samples = []
    metadata = []
    with tempfile.TemporaryDirectory(prefix='doop-bench-') as tmp:
        for i in range(runs + 1):
            output = Path(tmp) / str(i)
            output.mkdir()
            argv = ([facts, output] if souffle_threads is None else
                    ['-j', str(souffle_threads), '-F', facts, '-D', output])
            start = time.perf_counter()
            proc = subprocess.run(['/usr/bin/time', '-f', 'peak_kib\t%M', engine.resolve(), *argv],
                                  capture_output=True, text=True)
            elapsed = time.perf_counter() - start
            if proc.returncode:
                raise ValueError(f'{engine}: {proc.stderr}')
            if not i and not compare(reference, output):
                raise ValueError(f'{engine}: output mismatch')
            sample = {'wall_seconds': elapsed}
            phases = {}
            for line in proc.stderr.splitlines():
                tag, *fields = line.split('\t')
                if tag.endswith('_seconds') or tag == 'peak_kib':
                    sample[tag] = float(fields[0])
                elif tag == 'phase' and len(fields) == 2 and fields[0] in ('setup', 'fixpoint', 'output'):
                    phases[fields[0]] = phases.get(fields[0], 0.0) + float(fields[1])
                elif not i and tag in ('dictionary', 'string_initial_answers', 'string_request_answers'):
                    metadata.append(line)
            if 'setup' in phases:
                sample.update({f'gpu_{k}_seconds': v for k, v in phases.items()})
            elif 'fixpoint' in phases:
                sample['fixpoint_seconds'] = phases['fixpoint']
            if i:
                samples.append(sample)
            for path in output.glob('*.csv'):
                path.unlink()
    return {'engine': str(engine), 'facts': str(facts), 'runs': runs,
            'matched_files': len(list(reference.glob('*.csv'))), 'metadata': metadata,
            'median': {k: statistics.median(x[k] for x in samples) for k in samples[0]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('facts', type=Path)
    parser.add_argument('reference', type=Path)
    parser.add_argument('engines', type=Path, nargs='+')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('--souffle', type=Path, help='also time this native CSV-producing Soufflé executable')
    parser.add_argument('--souffle-threads', type=int, default=1)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('expected a positive run count')
    if args.souffle_threads < 1:
        parser.error('expected a positive Soufflé thread count')
    if args.souffle:
        print(json.dumps(measure(args.souffle, args.facts, args.reference, args.runs,
                                 souffle_threads=args.souffle_threads)), flush=True)
    for engine in args.engines:
        print(json.dumps(measure(engine, args.facts, args.reference, args.runs)), flush=True)


if __name__ == '__main__':
    main()
