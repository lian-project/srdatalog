import itertools
from pathlib import Path
import tempfile
import unittest

import numpy as np

from forests import encode, plan


def ancestors(edges, node):
    reached = set()
    pending = [node]
    while pending:
        current = pending.pop()
        for a, b in edges:
            if a == current and b not in reached:
                reached.add(b)
                pending.append(b)
    return reached


class ClosurePlanning(unittest.TestCase):
    def test_windows_bound_exact_closure_and_keep_all_edges(self):
        # Include cycles, self loops, shared ancestors and disconnected components.
        possible = list(itertools.product(range(3), repeat=2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            rows = np.asarray(edges, dtype=np.uint32).reshape(-1, 2)
            restored = []
            answers = []
            for batch in plan(rows, 3, 3, 2):
                local = batch.edges.tolist()
                nodes = batch.nodes.tolist()
                restored.extend((nodes[a], nodes[b]) for a, b in local)
                start = 0
                for end in batch.ends:
                    pairs = [(nodes[n], nodes[d]) for n in range(start, end)
                             for d in ancestors(local, n)]
                    self.assertLessEqual(len(pairs), 3)
                    answers.extend(pairs)
                    start = end
            self.assertCountEqual(restored, edges)
            self.assertCountEqual(answers, [(n, d) for n in range(3) for d in ancestors(edges, n)])

    def test_sparse_ids_duplicate_edges_and_oversized_component(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / 'parent.csv').write_text('node,parent\n10,20\n20,30\n20,30\n30,9999999999\n')
            encode(root, root, 'parent', 3, 1)
            self.assertEqual((root / 'parent-000.cuts').read_text(), '1\n4\n')
            ids = np.fromfile(root / 'parent-000.ids', dtype='<i8')
            edges = np.fromfile(root / 'parent-000.u32', dtype='<u4').reshape(-1, 2)
            self.assertEqual(ids[edges].tolist(), [[10, 20], [20, 30], [30, 9999999999]])

    def test_multi_parent_leaf_charges_both_paths(self):
        edges = np.array([[0, 1], [1, 2], [0, 3], [3, 4]], dtype=np.uint32)
        with self.assertRaisesRegex(ValueError, 'one source'):
            list(plan(edges, 5, 3, 1))
        batch, = plan(edges, 5, 4, 1)
        self.assertEqual((batch.ends, batch.bound), ((1, 5), 6))

    def test_offset_limit(self):
        with self.assertRaisesRegex(ValueError, 'u32'):
            list(plan(np.array([[0, 1]]), 2, 2**32, 1))
