import importlib.util
import hashlib
import json
import math
from pathlib import Path
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('capacity', HERE / 'estimate_training_capacity.py')
CAPACITY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CAPACITY)


class CapacityTests(unittest.TestCase):
    def test_paper_example(self):
        self.assertAlmostEqual(CAPACITY.token_channel_ceiling(1e9, 1e6), 12_171_612_389.00369, places=4)

    def test_invalid_rates(self):
        for value in (0, -1, math.inf, -math.inf, math.nan):
            with self.subTest(value=value), self.assertRaises(ValueError):
                CAPACITY.positive(value)

    def test_ratio_scales_with_reference_rate(self):
        a = CAPACITY.proxy_residual_training_factor(250e6, 5, 1e4)
        b = CAPACITY.proxy_residual_training_factor(250e6, 5, 1e5)
        self.assertAlmostEqual(b, 10 * a)

    def test_ratio_scales_inversely_with_inference(self):
        a = CAPACITY.proxy_residual_training_factor(250e6, 5, 1e5)
        b = CAPACITY.proxy_residual_training_factor(250e6, 10, 1e5)
        self.assertAlmostEqual(b, a / 2)

    def test_pinned_geometry_and_changed_geometry_rejection(self):
        source = (HERE.parent / CAPACITY.GEOMETRY_FILE).read_text()
        geometry = CAPACITY.model_geometry(source)
        self.assertEqual(geometry['num_key_value_heads'], 2)
        self.assertEqual(geometry['num_attention_heads'], 4)
        with self.assertRaises(ValueError):
            CAPACITY.model_geometry(source.replace('intermediate_size: int = 682', 'intermediate_size: int = 688'))
        with self.assertRaises(ValueError):
            CAPACITY.model_geometry('class MissingConfig: pass')

    def test_work_counts_and_grouped_query_cache(self):
        result = CAPACITY.estimate(HERE.parent)
        counts = result['model_work_counts']
        self.assertEqual(counts['projection_and_head_macs'], 5_351_168)
        self.assertEqual(counts['attention_macs'], 393_216)
        self.assertEqual(counts['gate_products'], 4_092)
        self.assertEqual(counts['normalization_squares'], 3_328)
        self.assertEqual(counts['dominant_matrix_operations_per_decode'], 11_488_768)
        self.assertEqual(counts['scheduled_dynamic_mac_equivalent_operations_per_decode'], 801_272)
        # FP16 K and V have two heads, not the four query heads.
        self.assertEqual(counts['minimum_fp16_kv_bytes_per_decode'], 393_216)
        geometry = result['inputs']['model_geometry']
        short = CAPACITY.model_work_counts(geometry, 1)
        long = CAPACITY.model_work_counts(geometry, 2048)
        self.assertEqual(short['attention_macs'], 3_072)
        self.assertEqual(long['attention_macs'], 3_072 * 2048)
        self.assertEqual(long['minimum_fp16_kv_bytes_per_decode'], 393_216 * 16)
        for context in (0, -1, 2049, 1.5, True):
            with self.subTest(context=context), self.assertRaises(ValueError):
                CAPACITY.model_work_counts(geometry, context)

    def test_parent_reference_selection(self):
        ref = CAPACITY.estimate(HERE.parent)['measured_reference']
        self.assertEqual(ref['batch'], 32768)
        self.assertEqual(ref['greedy_disagreements'], 61)
        self.assertAlmostEqual(ref['aggregate_tokens_per_second'], 2951332.874617403)

    def test_calculation_rejects_substituted_reference(self):
        original = Path.read_bytes
        def wrong(path):
            raw = original(path)
            return raw + b' ' if path.name == 'references.json' else raw
        with mock.patch.object(Path, 'read_bytes', wrong), self.assertRaisesRegex(ValueError, 'Changed H100'):
            CAPACITY.estimate(HERE.parent)


if __name__ == '__main__':
    unittest.main()
