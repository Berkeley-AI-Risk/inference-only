"""Failure cases for the public capacity accounting example."""
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('fleet', Path(__file__).with_name('check.py'))
fleet = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fleet)


class TestLedger(unittest.TestCase):
    def setUp(self):
        self.example = json.loads((fleet.HERE / 'example.json').read_bytes())

    def test_partitions(self):
        totals = fleet.aggregate(self.example)
        self.assertEqual(totals['fleet', 'All', 'covert'], Fraction('0.006'))
        self.assertEqual(totals['fleet', 'All', 'overt'], Fraction('0.090'))
        for scenario in fleet.SCENARIOS:
            for level in ('operator', 'state'):
                subtotal = sum(v for (k, name, s), v in totals.items() if k == level and s == scenario)
                self.assertEqual(subtotal, totals['fleet', 'All', scenario])

    def test_unknown_propagates_only_where_relevant(self):
        self.example['assumed_ratings']['A']['overt'] = None
        result = fleet.aggregate(self.example)
        for level, name in [('fleet', 'All'), ('operator', 'Elm'), ('state', 'North')]:
            self.assertIsNone(result[level, name, 'overt'])
            self.assertIsNotNone(result[level, name, 'covert'])
        self.assertEqual(result['state', 'South', 'overt'], Fraction('0.025'))
        self.assertEqual(result['operator', 'Fir', 'overt'], Fraction('0.025'))

    def test_no_double_count_or_mismatched_factor(self):
        self.example['devices'].append(dict(self.example['devices'][0], operator='Another'))
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            fleet.aggregate(self.example)
        self.example['devices'].pop()
        rating = self.example['assumed_ratings']['B']['covert']
        rating['other_route'] = '0.001'
        with self.assertRaisesRegex(ValueError, 'joint bound'):
            fleet.aggregate(self.example)
        del rating['other_route']
        rating['factor'] = '0.001'
        with self.assertRaisesRegex(ValueError, 'Inconsistent'):
            fleet.aggregate(self.example)

    def test_no_rating_and_no_build_swap(self):
        result = fleet.board()
        self.assertEqual(result['status'], 'unrated')
        self.assertIsNone(result['licensed_inference'])
        self.assertEqual(result['physical_training'], {'covert': None, 'overt': None})
        for which in ('encrypted-memory/BUILD.json', 'protected-seeded-sampling/RELEASE.json'):
            other = fleet.DEMO / 'prebuilt' / which
            with patch.object(fleet, 'RELEASE', other), self.assertRaisesRegex(ValueError, 'Different evidence'):
                fleet.board()


if __name__ == '__main__':
    unittest.main()
