#!/usr/bin/env python3
"""Encode DominanceEdges.ql CSV without splitting any weakly connected component."""
import argparse
import heapq
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def batches(weights, target, workers):
    # Each process owns complete components. Balance estimated answer rows,
    # not input edges: one long chain can outweigh thousands of shallow trees.
    order = range(len(weights)) if workers == 1 else np.argsort(-weights, kind='stable')
    queue = [(0, rank) for rank in range(workers)]
    sizes = [0] * workers
    indices = [0] * workers
    partition = np.empty(len(weights), dtype=np.int64)
    names = {}
    for i in order:
        total, rank = queue[0]
        size = int(weights[i])
        if sizes[rank] and sizes[rank] + size > target:
            indices[rank] += 1
            sizes[rank] = 0
        sizes[rank] += size
        partition[i] = names.setdefault((rank, indices[rank]), len(names))
        heapq.heapreplace(queue, (total + size, rank))
    return partition, names


def source_windows(prefix, costs, target):
    # A single connected component can have more answers than addressable
    # offsets. Restrict only output sources, never the ancestor lookup domain.
    cuts = prefix.with_suffix('.cuts')
    total = int(costs.sum())
    if total <= target:
        cuts.unlink(missing_ok=True)
        return total
    ends = np.cumsum(costs, dtype=np.int64)
    start = 0
    with cuts.open('w') as f:
        while start < len(ends):
            base = int(ends[start - 1]) if start else 0
            stop = max(start + 1, int(ends.searchsorted(base + target, side='right')))
            print(stop, file=f)
            start = stop
    return total


def encode(src, dest, name, target, workers):
    raw = np.loadtxt(src / f'{name}.csv', dtype=np.int64, skiprows=1, delimiter=',', ndmin=2)
    ids, index = np.unique(raw.ravel(), return_inverse=True)
    if len(ids) >= 2**32:
        raise ValueError('node codes exceed u32')
    rows = index.reshape(-1, 2).astype('<u4')
    _, first = np.unique(rows.view('<u8').ravel(), return_index=True)
    rows = rows[np.sort(first)]
    graph = csr_matrix((np.ones(len(rows), dtype=bool), rows.T), shape=(len(ids), len(ids)))
    count, cc = connected_components(graph, connection='weak')
    degree = np.diff(graph.indptr)
    # Only a sizing estimate: follow one parent per node. Evaluation and
    # validation retain ALL edges, including nodes with multiple parents.
    up = np.arange(len(ids), dtype=np.uint32)
    up[rows[:, 0]] = rows[:, 1]
    cost = (degree > 0).astype(np.int64)
    # Inspect the final jump too: an n-node chain can take all ceil(log2 n)
    # doublings before the furthest leaf reaches a root.
    span = 1
    while np.any(cost[up]):
        if span >= len(ids):
            raise ValueError('cyclic parent pointers')
        cost += cost[up]
        up = up[up]
        span *= 2
    weights = np.bincount(cc, weights=cost).astype(np.int64)
    partitions, names = batches(weights, target, workers)
    part = partitions[cc]
    if not np.array_equal(part[rows[:, 0]], part[rows[:, 1]]):
        raise ValueError('a component was cut')
    print(name, 'edges', len(rows), 'multi-parent', (degree > 1).sum(), 'max depth estimate', cost.max())
    edge_batch = part[rows[:, 0]]
    for (rank, index), b in names.items():
        subset = rows[edge_batch == b]
        nodes, local = np.unique(subset.ravel(), return_inverse=True)
        folder = dest if workers == 1 else dest / f'rank-{rank:03}'
        folder.mkdir(exist_ok=True)
        prefix = folder / f'{name}-{index:03}'
        local.astype('<u4').tofile(prefix.with_suffix('.u32'))
        ids[nodes].astype('<i8').tofile(prefix.with_suffix('.ids'))
        total = source_windows(prefix, cost[nodes], target)
        print(prefix.relative_to(dest), len(nodes), len(subset), total)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('src', type=Path)
    parser.add_argument('dest', type=Path)
    parser.add_argument('target', nargs='?', type=int, default=400_000_000)
    parser.add_argument('--workers', type=int, default=1,
                        help='one rank directory per GPU; run dominance on each rank independently')
    args = parser.parse_args()
    if min(args.workers, args.target) < 1:
        parser.error('workers and target must be positive')
    args.dest.mkdir(exist_ok=True, parents=True)
    if args.workers > 1 and any(args.dest.glob('rank-*')):
        parser.error('use a fresh destination to avoid mixing old rank files')
    for relation in ['parent', 'postParent']:
        encode(args.src, args.dest, relation, args.target, args.workers)
