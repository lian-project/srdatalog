#!/usr/bin/env python3
"""Measure a Soufflé VarPointsTo.csv; estimate physical payload, not runtime RSS."""

import argparse
import base64
from collections import Counter
from functools import lru_cache
import heapq
import json
from pathlib import Path
import sqlite3
import tempfile


COLUMNS = ('heap_context', 'value', 'context', 'variable')  # Soufflé output order
FORWARD = ('indirect', 'materialized')


class Symbols:
    """Disk-backed byte string dictionary. The hot cache is bounded per column."""

    def __init__(self, db, name, width):
        self.db = db
        self.name = name
        self.width = width
        self.count = 0
        db.execute(f'CREATE TABLE {name}(key BLOB PRIMARY KEY, id INTEGER NOT NULL) WITHOUT ROWID')
        self.encode = lru_cache(maxsize=4096)(self._encode)

    def _encode(self, key):
        row = self.db.execute(f'SELECT id FROM {self.name} WHERE key=?', (key,)).fetchone()
        if row is not None:
            return row[0]
        if self.width == 0 and self.count:
            raise ValueError(f'{self.name} width 0 contradicts multiple distinct fields')
        ident = self.count
        self.db.execute(f'INSERT INTO {self.name} VALUES (?,?)', (key, ident))
        self.count += 1
        return ident

    def labels(self, ids):
        if not ids:
            return {}
        params = ','.join('?' for _ in ids)
        return {i: base64.b64encode(key).decode('ascii') for i, key in self.db.execute(
            f'SELECT id,key FROM {self.name} WHERE id IN ({params})', tuple(ids))}


def fanout(db, first, second):
    keys = rows = 0
    histogram = Counter()  # distinct positive degrees are bounded by sqrt(2*rows)
    top = []
    for i, j, degree in db.execute(f'SELECT {first.name},{second.name},COUNT(*) FROM points '
                                    f'GROUP BY {first.name},{second.name}'):
        keys += 1
        rows += degree
        histogram[degree] += 1
        item = degree, -i, -j
        if len(top) < 8:
            heapq.heappush(top, item)
        elif item > top[0]:
            heapq.heapreplace(top, item)
    heavy = [(d, -i, -j) for d, i, j in sorted(top, reverse=True)]
    a = first.labels({i for _, i, _ in heavy})
    b = second.labels({j for _, _, j in heavy})
    # Nearest-rank percentiles over distinct keys, not over edges.
    quantiles = {f'p{p}': None for p in (50, 95, 99)}
    seen = 0
    for degree, n in sorted(histogram.items()):
        seen += n
        for p in (50, 95, 99):
            if quantiles[f'p{p}'] is None and seen * 100 >= p * keys:
                quantiles[f'p{p}'] = degree
    return {'distinct_keys': keys, 'edges': rows, 'mean': rows / keys if keys else None,
            **quantiles, 'max': heavy[0][0] if heavy else None, 'singleton_keys': histogram[1],
            'heaviest': [{'degree': d, first.name + '_b64': a[i], second.name + '_b64': b[j]}
                         for d, i, j in heavy]}


def row_bytes(words):
    return 8 * ((words + 1) // 2)


def first_win(extra, saving):
    """Smallest nonnegative multiplier at which saving * multiplier > extra."""
    assert saving >= 0
    if not saving:
        return 0 if extra < 0 else None
    return max(0, extra // saving + 1)


def price(report, ctx, heap, orders):
    n = report['logical_rows']
    domains = report['domains']
    keys = report['fanout']
    # Each of these is a possible interner (only charged to layouts that use it).
    specs = {'context': (domains['context'], ctx), 'heap_context': (domains['heap_context'], heap),
             'object': (keys['object']['distinct_keys'], heap + 1),
             'contextual_variable': (keys['contextual_variable']['distinct_keys'], ctx + 1)}
    tables = {}
    for name, (entries, words) in specs.items():
        if words <= 1:
            continue  # no compound key: pass through its one component or erase the constant
        if entries > 2**32:
            raise ValueError(f'{name} exceeds the modeled u32 ID capacity')
        tables[name] = {'entries': entries, 'key_words': words,
                        'reverse_bytes': entries * row_bytes(words),
                        'forward_bytes': {'indirect': entries * row_bytes(1),
                                          'materialized': entries * row_bytes(words + 1)}}
    if any(domains[col] > 2**32 for col in COLUMNS if col not in ('heap_context', 'context')):
        raise ValueError('atomic domain exceeds the modeled u32 ID capacity')
    for col, width in [('heap_context', heap), ('context', ctx)]:
        if width == 1 and domains[col] > 2**32:
            raise ValueError(f'{col} exceeds the modeled u32 ID capacity')

    layouts = {}
    def layout(name, words, uses):
        size = row_bytes(words)
        active = [k for k in uses if k in tables]
        per_order = n * size
        payload = per_order * orders
        costs = {}
        for mode in FORWARD:
            dictionaries = sum(tables[k]['reverse_bytes'] + tables[k]['forward_bytes'][mode]
                               for k in active)
            resident = payload + dictionaries
            costs[mode] = {'dictionary_bytes': dictionaries, 'resident_bytes': resident,
                           'one_order_merge_peak_bytes': resident + per_order,
                           'all_orders_merge_peak_bytes': resident + payload}
        layouts[name] = {'bytes_per_row_per_order': size, 'key_tables': active,
                         'bytes_per_order': per_order, 'all_orders_bytes': payload,
                         'one_order_merge_headroom_bytes': per_order,
                         'all_orders_merge_headroom_bytes': payload, 'costs': costs}

    layout('inline', heap + ctx + 2, [])
    layout('split_ids', bool(heap) + bool(ctx) + 2, ['heap_context', 'context'])
    layout('object_context_ids', 2 + bool(ctx), ['object', 'context'])
    layout('compound_endpoints', 2, ['object', 'contextual_variable'])
    comparisons = {}
    names = list(layouts)
    for i, name in enumerate(names):
        alt = layouts[name]
        for base_name in names[:i]:
            base = layouts[base_name]
            saving = base['bytes_per_row_per_order'] - alt['bytes_per_row_per_order']
            result = comparisons[f'{base_name}_to_{name}'] = {}
            for mode in FORWARD:
                a, b = alt['costs'][mode], base['costs'][mode]
                extra = a['dictionary_bytes'] - b['dictionary_bytes']
                result[mode] = {
                    'resident_bytes_saved': b['resident_bytes'] - a['resident_bytes'],
                    'extra_dictionary_bytes': extra,
                    'first_winning_rows_fixed_keys_and_orders': first_win(extra, orders * saving),
                    'first_winning_orders_fixed_data': max(1, threshold) if (threshold :=
                        first_win(extra, n * saving)) is not None else None}
    report.update(key_tables=tables, layouts=layouts, break_even=comparisons)


def measure(directory, context_width, heap_width, orders):
    if min(context_width, heap_width) < 0 or orders < 1:
        raise ValueError('widths must be nonnegative and --orders must be positive')
    source = Path(directory) / 'VarPointsTo.csv'
    with source.open('rb') as stream, tempfile.TemporaryDirectory(prefix='doop-size-') as tmp:
        db = sqlite3.connect(Path(tmp) / 'scratch.sqlite')
        try:
            # Disposable private scratch, not a persistent database. SQLite can spill to disk.
            db.execute('PRAGMA journal_mode=OFF')
            db.execute('PRAGMA synchronous=OFF')
            db.execute('PRAGMA temp_store=FILE')
            db.execute('PRAGMA cache_size=-32768')
            symbols = [Symbols(db, col, w) for col, w in zip(COLUMNS, (heap_width, 1, context_width, 1))]
            h, v, c, x = symbols
            db.execute('CREATE TABLE points(heap_context INTEGER, value INTEGER, context INTEGER, '
                       'variable INTEGER, PRIMARY KEY(context,variable,heap_context,value)) WITHOUT ROWID')
            input_rows = 0
            def records():
                nonlocal input_rows
                for input_rows, line in enumerate(stream, 1):
                    fields = line.split(b'\t', 4)
                    if len(fields) != 4:
                        raise ValueError(f'{source}:{input_rows}: expected four TSV fields')
                    yield (h.encode(fields[0]), v.encode(fields[1]), c.encode(fields[2]),
                           x.encode(fields[3].removesuffix(b'\n')))
            db.executemany('INSERT OR IGNORE INTO points VALUES (?,?,?,?)', records())
            for s in symbols:
                s.encode.cache_clear()
            variable_fanout = fanout(db, c, x)
            db.execute('CREATE INDEX objects ON points(heap_context,value)')
            object_fanout = fanout(db, h, v)
        finally:
            db.close()
    n = variable_fanout['edges']
    domains = {s.name: s.count for s in symbols}
    report = {'input': str(source), 'input_rows': input_rows, 'logical_rows': n,
              'duplicate_rows': input_rows - n, 'domains': domains,
              'observed_dense_bits': {**{k: max(0, d - 1).bit_length() for k, d in domains.items()},
                  **{k: max(0, f['distinct_keys'] - 1).bit_length() for k, f in
                     [('object', object_fanout), ('contextual_variable', variable_fanout)]}},
              'fanout': {'contextual_variable': variable_fanout, 'object': object_fanout},
              'assumptions': {
                  'context_width': context_width, 'heap_width': heap_width, 'orders': orders,
                  'input_format': 'Opaque byte fields delimited by TAB and LF; no quoting, trimming or record parsing.',
                  'components': 'Widths count u32 components. Width 0 is a caller-proven constant, checked against observations. Width 1 reuses its component code. Atomic symbols already have u32 codes.',
                  'packing': 'Every relation or key/index row independently rounded up to 64 bits. Dense-bit counts are descriptive only; no subword packing assumed.',
                  'layouts': 'inline flattens all fields; split_ids interns each wide context; object_context_ids stores object ID, context ID and variable; compound_endpoints interns each flattened endpoint directly. No cross-domain sharing assumed.',
                  'dictionaries': 'One reverse array per compound key, stable ID implicit in slot. Forward lookup either sorts IDs by dereferenced key (indirect), or sorts materialized (key,ID) rows. No implied hash table.',
                  'break_even': 'Strict resident-payload savings. Null means no strict win. Row thresholds hold distinct key counts fixed and are algebraic thresholds, not a forecast.',
                  'merge': 'Scenario only: all resident dictionaries unchanged; old and new full-size order(s) coexist. Excludes sort scratch, deltas, allocator slack, atomic symbol tables, other relations and dictionary growth.',
                  'fanout': 'Degrees of distinct endpoints after set deduplication. Percentiles are nearest rank; heavy keys use base64 per original field and ties favor earliest assigned component IDs.'}}
    price(report, context_width, heap_width, orders)
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, metavar='DIR')
    cli.add_argument('--context-width', type=int, required=True, metavar='N')
    cli.add_argument('--heap-width', type=int, required=True, metavar='N')
    cli.add_argument('--orders', type=int, required=True, metavar='N')
    args = cli.parse_args()
    try:
        report = measure(args.directory, args.context_width, args.heap_width, args.orders)
    except (OSError, ValueError, sqlite3.Error) as exc:
        cli.exit(1, f'{cli.prog}: {exc}\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
