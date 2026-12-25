"""Protected image identity and measured-reply checks. No FPGA access."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('captured', ROOT / 'tools/check_qwen_measurements.py')
capture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(capture)


class QwenMeasurementTests(unittest.TestCase):
    def test_protected_measured(self):
        result = capture.check()
        self.assertIs(result['public_image'], False)
        self.assertEqual(result['compared_tokens'], 256)
        self.assertAlmostEqual(result['cached_tokens_per_second'], 7.190341, places=6)
        self.assertFalse(result['fresh_numerical_replay'])

    def test_unbound_paths_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / 'benchmarks/fpga-speed/selection.json'
            path.parent.mkdir(parents=True)
            for name in ('source', 'evidence_review'):
                record = json.loads((ROOT / 'benchmarks/fpga-speed/selection.json').read_text())
                row, = [r for r in record['rows'] if r['id'] == 'qwen3-1.7b-protected']
                row[name] = '../other'
                path.write_text(json.dumps(record))
                with self.assertRaisesRegex(ValueError, 'capture paths'):
                    capture.check(root)


if __name__ == '__main__':
    unittest.main()
