#!/usr/bin/env python3
"""Encode DominanceEdges.ql CSV using a shared offline closure plan."""
import argparse
from pathlib import Path
import sys
import time

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from planning.planners.closure import plan


def encode(src, dest, name, target, workers):
    raw = np.loadtxt(src / f'{name}.csv', dtype=np.int64, skiprows=1, delimiter=',', ndmin=2)
    ids, index = np.unique(raw.ravel(), return_inverse=True)
    if len(ids) >= 2**32:
        raise ValueError('node codes exceed u32')
    rows = index.reshape(-1, 2).astype('<u4')
    del raw, index
    _, first = np.unique(rows.view('<u8').ravel(), return_index=True)
    rows = rows[np.sort(first)]
    del _, first
    planning = 0.0
    start = time.perf_counter()
    for batch in plan(rows, len(ids), target, workers):
        planning += time.perf_counter() - start
        folder = dest if workers == 1 else dest / f'rank-{batch.rank:03}'
        folder.mkdir(exist_ok=True)
        prefix = folder / f'{name}-{batch.index:03}'
        batch.edges.tofile(prefix.with_suffix('.u32'))
        ids[batch.nodes].astype('<i8', copy=False).tofile(prefix.with_suffix('.ids'))
        if len(batch.ends) > 1:
            prefix.with_suffix('.cuts').write_text(''.join(f'{end}\n' for end in batch.ends))
        print(prefix.relative_to(dest), 'nodes', len(batch.nodes), 'edges', len(batch.edges),
              'answer_bound', batch.bound, 'windows', len(batch.ends))
        start = time.perf_counter()
    planning += time.perf_counter() - start
    print(name, 'planning_seconds', f'{planning:.6f}', 'workers', workers, 'target', target)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('src', type=Path)
    parser.add_argument('dest', type=Path)
    parser.add_argument('target', nargs='?', type=int, default=400_000_000)
    parser.add_argument('--workers', type=int, default=1,
                        help='one rank directory per GPU; run dominance on each rank independently')
    args = parser.parse_args()
    args.dest.mkdir(exist_ok=True, parents=True)
    if any(args.dest.glob('rank-*')) or any(args.dest.glob('*.u32')) or any(args.dest.glob('*.cuts')):
        parser.error('use a fresh destination to avoid mixing batch plans')
    for relation in ['parent', 'postParent']:
        encode(args.src, args.dest, relation, args.target, args.workers)
