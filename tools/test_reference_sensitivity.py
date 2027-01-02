"""Check the two pairs and reject incomplete or substituted results."""
import importlib.util
import json
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location('paired', Path(__file__).with_name('check_reference_sensitivity.py'))
paired = importlib.util.module_from_spec(spec)
spec.loader.exec_module(paired)
EVIDENCE = paired.ROOT / paired.h100.EVIDENCE


class ReferenceTests(unittest.TestCase):
    def test_paired_replay(self):
        table = paired.check()
        for value in ('16.36%', '0.98%; Qwen repeat, SimpleStories initial run', '21.5%', '7.1%'):
            self.assertIn(value, table)
        self.assertIn('| 4.03 × 10⁻⁷ | 2.24 × 10⁻⁸ |', table)
        self.assertIn('| 3.09 × 10⁻⁷ | 2.03 × 10⁻⁸ |', table)

    def test_missing_duplicate_failed_or_mislabeled(self):
        for role, entry in paired.STRICT.items():
            for fault in ('missing', 'duplicate', 'status', 'model', 'rate', 'workload'):
                result = json.loads((paired.ROOT / 'benchmarks/h100/references.json').read_bytes())
                rows = result['all_cases']
                row, = [r for r in rows if r['member'] == entry['member']]
                if fault == 'missing':
                    rows.remove(row)
                elif fault == 'duplicate':
                    rows.append(row)
                else:
                    row[fault] = 'failed'
                with self.subTest(role=role, fault=fault), self.assertRaises(ValueError):
                    paired.strict_rates(result, EVIDENCE)


if __name__ == '__main__':
    unittest.main()
