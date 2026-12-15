"""Discriminate protected and plain images and reject changed inputs or text."""
import importlib.util
import json
from pathlib import Path
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location('protected', Path(__file__).with_name('check_protected_capacity.py'))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
ROOT = check.DEMO.parents[1]


class ProtectedTests(unittest.TestCase):
    def test_published_numbers(self):
        table = check.check()
        self.assertIn('5.88376 | 1,971,663.81', table)
        self.assertIn('5.89483 | 1,975,374.57', table)

    def test_evidence_substitutions(self):
        original = Path.read_bytes
        for name in ('benchmarks/fpga-speed/selection.json', check.SOURCE,
                     'evidence/simplestories-tang-reset-guard/wire/around1.json'):
            def substitute(path):
                data = original(path)
                if path != ROOT / name:
                    return data
                obj = json.loads(data)
                if 'events' in obj:
                    obj['events'][-2]['validated_ns'] += 1
                else:
                    row = (next(r for r in obj['rows'] if r['id'] == 'simplestories-kv-protected')
                           if 'rows' in obj else obj)
                    row['identity']['fpga_image_sha256'] = check.ORIGINAL
                return json.dumps(obj).encode()
            with self.subTest(name=name), mock.patch.object(Path, 'read_bytes', substitute):
                with self.assertRaises(ValueError):
                    check.guarded_trials(check.DEMO)

    def test_swapped_model_and_plain_identity(self):
        original = Path.read_bytes
        def replace_model(path):
            return b'changed' if path.name == 'board1-real-semantic-image2048.bin' else original(path)
        with mock.patch.object(Path, 'read_bytes', replace_model), self.assertRaisesRegex(ValueError, 'Evidence changed'):
            check.guarded_trials(check.DEMO)
        read = Path.read_text
        def replace_image(path, *args, **kwargs):
            text = read(path, *args, **kwargs)
            if path == check.DEMO / 'TRAINING-CAPACITY.md':
                return text.replace(check.capacity.SELECTED_IMAGE, check.GUARDED)
            return text
        with mock.patch.object(Path, 'read_text', replace_image), self.assertRaisesRegex(ValueError, 'Wrong plain-cache'):
            check.check()

    def test_final_step_and_response(self):
        case = json.loads((ROOT / check.SOURCE).read_bytes())['cases'][0]
        for key, value in [('tx', 'a502000067'), ('rx', '5a8154004e'), ('start_ns', 1)]:
            raw = json.loads(((ROOT / check.SOURCE).parent / case['raw_capture']).read_bytes())
            raw['events'][-2][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.final_seconds(case, raw)

    def test_reference_and_document_drift(self):
        result = check.capacity.estimate(check.DEMO)
        table = check.protected_table(check.DEMO, result)
        result['measured_reference']['member_sha256'] = '0' * 64
        with self.assertRaises(ValueError):
            check.protected_table(check.DEMO, result)
        doc = (check.DEMO / 'TRAINING-CAPACITY.md').read_text()
        with self.assertRaises(ValueError):
            check.capacity.check_block(doc.replace('1,971,663.81', '1,975,374.57'),
                                       check.START, check.END, table)


if __name__ == '__main__':
    unittest.main()
