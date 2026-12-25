"""Standard-library tests; no FPGA, AWS, vendor tool or model download."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


hardware = load('prepare_hardware', HERE/'prepare_hardware.py')


class PackageChecks(unittest.TestCase):
    def test_selected_hardware_inputs(self):
        inputs, metadata = hardware.verify()
        self.assertEqual(sum(f.startswith('hardware/design/') for f in inputs), 89)
        self.assertEqual(sum(f.startswith('hardware/build/') for f in inputs), 8)
        self.assertEqual(metadata['source_bundle_manifest_sha256'],
                         'c55ab9b5f29beecd2fc7f27324cd3b5ff2afc881603ec6f52ac78723d1280488')
        self.assertEqual(metadata['clock_recipes']['a'], 'A0')
        self.assertEqual(metadata['clock_recipes']['c'], 'C2')

    def test_staging_and_overwrite_rejection(self):
        with tempfile.TemporaryDirectory(prefix='qwen-release-') as work:
            output = Path(work)/'build'
            result = hardware.prepare(output)
            self.assertTrue(result['passed'])
            self.assertTrue((output/'cl_qwen/design/cl_qwen.sv').is_file())
            with self.assertRaises(ValueError):
                hardware.prepare(output)
            with self.assertRaises(ValueError):
                hardware.prepare(Path(work)/'with spaces')

    def test_changed_source_rejected(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            inputs, _ = hardware.verify()
            for name in [*inputs, 'SOURCE-INPUTS.json', 'hardware/IMPLEMENTATION-INPUTS.json']:
                target = root/name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT/name, target)
            chosen = root/next(iter(inputs))
            chosen.write_bytes(chosen.read_bytes()+b'\n')
            with self.assertRaisesRegex(ValueError, 'Changed frozen input'):
                hardware.verify(root)

    def test_escaping_input_rejected(self):
        for name in ('../README.md', '/README.md', 'a\\b'):
            with self.assertRaises(ValueError):
                hardware.checked_path(ROOT, name)

    def test_reference_file_validation(self):
        reference = load('qwen_reference_image_loader', ROOT/'reference/model_image.py')
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)/'input.bin'
            data = b'fixed test input'
            path.write_bytes(data)
            sha = hashlib.sha256(data).hexdigest()
            self.assertEqual(reference.checked_file(path, len(data), sha), path)
            with self.assertRaises(ValueError):
                reference.checked_file(path, len(data)+1, sha)
            path.write_bytes(b'changed input!!!')
            with self.assertRaises(ValueError):
                reference.checked_file(path, len(data), sha)

    def test_reference_source_hashes(self):
        record = json.loads((ROOT/'reference/SOURCE-BINDING.json').read_text())
        self.assertEqual(len(record['files']), 6)
        for name, row in record['files'].items():
            self.assertEqual(hashlib.sha256((ROOT/'reference'/name).read_bytes()).hexdigest(),
                             row['public_sha256'])


if __name__ == '__main__':
    unittest.main()
