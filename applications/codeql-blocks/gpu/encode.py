#!/usr/bin/env python3
"""Encode Blocks.ql BQRS CSV (--entities=id) as little-endian u32 sets.

Input order is retained at first occurrence. Only oracle sets are sorted.
"""
import csv
from pathlib import Path
import sys

import numpy as np


def encode(src, dest):
    dest.mkdir(exist_ok=True, parents=True)
    inputs = ['nodes', 'extended', 'adapted', 'roots', 'bodies', 'handlers']
    outputs = ['primitiveMembers', 'primitiveEdges', 'members', 'edges', 'lengths',
               'reachableBlocks', 'loopBlocks', 'reachableNodes', 'unreachableNodes']
    # One translation across all relations, derived only from input ids. Positions
    # and lengths are raw integers, not entities. Never use oracle ids to fill gaps.
    offset = None
    for name in inputs + outputs:
        path = src / (name + '.csv')
        with path.open() as f:
            header = next(csv.reader(f))
            rows = np.loadtxt(f, delimiter=',', dtype=np.int64, ndmin=2)
        if not rows.size:
            rows = rows.reshape(0, len(header))
        if rows.shape[1] != len(header):
            raise ValueError(f'{path}: unexpected column count')
        if offset is None:
            offset = -int(rows.min())
        for i, column in enumerate(header):
            if column.startswith('ID of '):
                rows[:, i] += offset
            elif column not in ('len', 'pos'):
                raise ValueError(f'{path}: unknown column {column}')
        if rows.size and (rows.min() < 0 or rows.max() > 0xffffffff):
            raise ValueError(f'{path}: outside u32 domain')
        rows = rows.astype('<u4')
        # BQRS can repeat an entity id (including multiple source locations).
        # This program compares relations of ids, not BQRS presentation rows.
        order = np.lexsort(rows.T[::-1])
        ordered = rows[order]
        keep = np.ones(len(rows), dtype=bool)
        keep[1:] = (ordered[1:] != ordered[:-1]).any(axis=1)
        if name in inputs:
            result = rows if keep.all() else rows[np.sort(order[keep])]
        else:
            result = ordered[keep]
        result.tofile(dest / (name + '.u32'))
        print(name, len(rows), len(result), len(header), sep='\t', flush=True)
    (dest / 'offset.txt').write_text(str(offset) + '\n')


if __name__ == '__main__':
    encode(Path(sys.argv[1]), Path(sys.argv[2]))
