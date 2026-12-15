"""Offline controls for the assessment binding and operation counts."""

from copy import deepcopy
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


audit = runpy.run_path(str(Path(__file__).with_name('check.py')))


class AssessmentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = audit['replay']()

    def test_targets_are_distinct(self):
        old, short, long, _ = self.records
        verify = audit['verify_target']
        for inputs in ((old, short, old), (long, short, long), (old, long, short)):
            with self.assertRaises(ValueError):
                verify(*inputs)
        for field in ('binary_sha256', 'rtl_manifest_sha256', 'checkpoint'):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(old, short, {**long, field: False})

    def test_changed_inputs(self):
        read = Path.read_bytes
        for name in ('INPUTS.sha256', 'sources.sha256', 'q533_hbm.hpp', 'controls.json',
                     'install.json', 'grants.cpp', 'pins.json', 'reject.txt', 'history-reject.txt',
                     'long.json', 'short.json'):
            def altered(path):
                return read(path) + (b' ' if path.name == name else b'')
            with self.subTest(name=name), patch.object(Path, 'read_bytes', altered):
                with self.assertRaises(ValueError):
                    audit['check_inputs'](audit['ROOT'])

    def test_changed_issue_or_traffic_counts(self):
        for field in ('profile', 'counters'):
            long = deepcopy(self.records[2])
            if field == 'profile':
                long['profile'][0]['clocks'][0] += 1
            else:
                long['counters'][0][4] += 1
            with self.subTest(field=field), self.assertRaises(ValueError):
                audit['accounting'](long)

    def test_clocks_affect_slots_but_not_scheduled_work(self):
        long = deepcopy(self.records[2])
        original = audit['accounting'](long)
        long['tokens'][0]['clocks'] *= 2
        doubled = audit['accounting'](long)
        self.assertEqual(original['C · scheduled QK and AV operations'], '2,415,919,104')
        for key, value in original.items():
            if key.startswith(('C ', 'G ')):
                self.assertEqual(doubled[key], value)
            if key.startswith(('D ', 'Combined ')):
                self.assertEqual(int(doubled[key].replace(',', '')), 2 * int(value.replace(',', '')))

    def test_missing_measure_or_changed_table(self):
        doc = Path(__file__).with_name('README.md').read_text(encoding='utf-8')
        expected = audit['table'](*self.records)
        audit['verify_document'](doc, expected)
        for text in (doc.replace('| M19 ', '| M20 '), doc.replace('722,240', '886,524')):
            with self.assertRaises(ValueError):
                audit['verify_document'](text, expected)


if __name__ == '__main__':
    unittest.main()
