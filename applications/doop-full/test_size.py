import base64
import tempfile
import unittest
from pathlib import Path

from size import measure


class SizingTests(unittest.TestCase):
    def report(self, data, ctx=2, heap=1, orders=2):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / 'VarPointsTo.csv').write_bytes(data)
            return measure(tmp, ctx, heap, orders)

    def test_opaque_endpoint_keys_and_unsorted_duplicate_edges(self):
        # Empty, non-UTF8, CR, and record-looking fields must not be normalized.
        a = b'\xff(h, h)\t\t[a,(b,c)]\tx'
        b = b'\xff(h, h)\t\t[a,(b,c)]\tx\r'
        c = b'\xff(h, h)\t y \t[a,(b,c)]\tx'
        r = self.report(b'\n'.join((a, b, c, a)))  # no terminal LF
        self.assertEqual((r['input_rows'], r['logical_rows'], r['duplicate_rows']), (4, 3, 1))
        self.assertEqual(r['domains'], {'heap_context': 1, 'value': 2, 'context': 1, 'variable': 2})
        for side in ('object', 'contextual_variable'):
            f = r['fanout'][side]
            self.assertEqual((f['distinct_keys'], f['p50'], f['p99'], f['singleton_keys']), (2, 1, 2, 1))
        o = r['fanout']['object']['heaviest'][0]
        self.assertEqual((base64.b64decode(o['heap_context_b64']), o['value_b64']), (b'\xff(h, h)', ''))
        self.assertEqual({base64.b64decode(k['variable_b64']) for k in
                          r['fanout']['contextual_variable']['heaviest']}, {b'x', b'x\r'})

    def test_payload_and_strict_break_even_at_word_boundaries(self):
        data = b''.join(b'h\t%d\t(a,b)\t%d\n' % (o, v) for o in range(4) for v in range(4))
        r = self.report(data)
        layouts = r['layouts']
        self.assertEqual(layouts['inline']['all_orders_bytes'], 768)  # 5 u32 words -> 24 bytes
        self.assertEqual(layouts['split_ids']['costs']['materialized']['resident_bytes'], 512 + 24)
        endpoint = layouts['compound_endpoints']
        self.assertEqual(endpoint['costs']['materialized'], {
            'dictionary_bytes': 224, 'resident_bytes': 480,
            'one_order_merge_peak_bytes': 608, 'all_orders_merge_peak_bytes': 736})
        self.assertEqual(endpoint['costs']['indirect']['dictionary_bytes'], 4 * (8 + 8) + 4 * (16 + 8))
        cmp = r['break_even']['inline_to_compound_endpoints']['materialized']
        self.assertEqual(cmp['resident_bytes_saved'], 288)
        self.assertEqual(cmp['first_winning_rows_fixed_keys_and_orders'], 8)  # seven is a tie
        self.assertEqual(cmp['first_winning_orders_fixed_data'], 1)
        self.assertIsNone(r['break_even']['split_ids_to_object_context_ids']['indirect']
                          ['first_winning_orders_fixed_data'])

    def test_only_proven_constants_are_elided(self):
        ci = self.report(b'HEAP\tv\tCTX\tx\n', ctx=0, heap=0)
        self.assertEqual(ci['key_tables'], {})
        for layout in ci['layouts'].values():
            self.assertEqual(layout['costs']['indirect']['resident_bytes'], 16)
        with self.assertRaisesRegex(ValueError, 'heap_context width 0'):
            self.report(b'h\tv\tc\tx\nh2\tv\tc\tx\n', heap=0)
        with self.assertRaisesRegex(ValueError, 'context width 0'):
            self.report(b'h\tv\tc\tx\nh\tv\tc \tx\n', ctx=0)

    def test_empty_and_malformed_inputs(self):
        r = self.report(b'')
        self.assertEqual(r['logical_rows'], 0)
        self.assertIsNone(r['fanout']['object']['p50'])
        self.assertIsNone(r['break_even']['inline_to_compound_endpoints']['indirect']
                          ['first_winning_orders_fixed_data'])
        for malformed in (b'1\t2\t3\n', b'1\t2\t3\t4\t5\n', b'\n'):
            with self.subTest(malformed=malformed), self.assertRaisesRegex(ValueError, ':2: expected four'):
                self.report(b'1\t2\t3\t4\n' + malformed)


if __name__ == '__main__':
    unittest.main()
