"""Offline accounting checks; no model imports, hardware or network."""
import importlib.util
import math
import os
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "qwen_counts", Path(__file__).with_name("estimate_qwen_training_capacity.py"))
counts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(counts)
ROOT = Path(os.environ.get("QWEN_CAPACITY_PACKAGE_ROOT", Path(__file__).resolve().parents[1]))


class AccountingChecks(unittest.TestCase):
    def test_context_uses_query_heads_for_attention(self):
        c = counts.work_counts(128)
        self.assertEqual(c["attention_operations"], 4 * 28 * 16 * 128 * 128)
        self.assertEqual(c["kv_bytes_per_sequence"], 2 * 28 * 8 * 128 * 128 * 2)
        self.assertEqual(c["matrix_operations"], 3470262272)
        self.assertEqual(c["named_dynamic_mac_equivalent_operations"], 32080640)

    def test_bad_contexts_and_rates_rejected(self):
        for n in (0, 32769, True, 128.0):
            with self.assertRaises(ValueError):
                counts.work_counts(n)
        for r in (0, -1, math.inf, math.nan):
            with self.assertRaises(ValueError):
                counts.positive(r)

    def test_rms_parameter_reconciliation(self):
        # All unique parameters are projection/head weights or RMS weights.
        rms = (2 * 28 + 1) * 2048 + 28 * (16 + 8) * 128
        # Q/K normalization weights are shared across their heads.
        unique_rms = (2 * 28 + 1) * 2048 + 28 * 2 * 128
        self.assertEqual(rms, 202752)
        self.assertEqual(counts.work_counts(1)["fixed_projection_and_head_macs"] + unique_rms,
                         1720574976)

    def test_context_dependent_work(self):
        short, long = [counts.work_counts(n) for n in (1, 128)]
        self.assertEqual(short['fixed_projection_and_head_macs'], long['fixed_projection_and_head_macs'])
        self.assertEqual(long['attention_operations'], short['attention_operations'] * 128)
        self.assertEqual(long['attention_gate_square_operations'], 30_109_696)


if __name__ == '__main__':
    unittest.main()
