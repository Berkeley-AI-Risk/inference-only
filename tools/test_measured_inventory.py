"""Exercise guide consistency checks in memory, without modifying the release."""

import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location('inventory', Path(__file__).with_name('check_measured_inventory.py'))
inventory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory)


class MeasuredInventoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables = inventory.tables(inventory.records())

    def test_released_guides(self):
        for path, expected in self.tables.items():
            with self.subTest(path=path):
                inventory.check(path, (inventory.ROOT / path).read_text(encoding='utf-8'), expected)

    def test_missing_or_duplicate_row(self):
        for path, expected in self.tables.items():
            for row in expected.splitlines():
                if not row.startswith('| ') or row.startswith('| ---'):
                    continue
                with self.subTest(path=path, row=row):
                    for replacement in ('', row + '\n' + row):
                        with self.assertRaises(ValueError):
                            inventory.check(path, expected.replace(row, replacement), expected)

    def test_swapped_images_and_scope(self):
        changes = [
            ('docs/ARCHITECTURE.md', 'private AWS FPGA image', 'public AWS FPGA image'),
            ('docs/ARCHITECTURE.md', 'Authenticated in external DDR (all five layers)', 'On-chip scratch RAM'),
            (f'{inventory.DEMO}/REPRODUCE.md', '490a5852', 'd271626a'),
            (f'{inventory.DEMO}/GREEDY-QUALIFICATION.md', '0e9a1772', '90ac6815'),
            (f'{inventory.DEMO}/GREEDY-QUALIFICATION.md', '7.05', '7.03'),
        ]
        for path, before, after in changes:
            with self.subTest(path=path, before=before):
                expected = self.tables[path]
                with self.assertRaises(ValueError):
                    inventory.check(path, expected.replace(before, after), expected)

    def test_missing_or_duplicate_markers(self):
        for path, expected in self.tables.items():
            for text in (expected.replace(inventory.END, ''), expected * 2):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    inventory.check(path, text, expected)

    def test_duplicate_benchmark_id(self):
        with self.assertRaises(ValueError):
            inventory.index([{'id': 'same'}, {'id': 'same'}])


if __name__ == '__main__':
    unittest.main()
