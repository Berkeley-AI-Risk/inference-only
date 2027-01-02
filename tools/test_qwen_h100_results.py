"""Evidence-boundary checks using the actual retained reference, without a GPU."""
import copy
import hashlib
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location('h100_results', Path(__file__).with_name('qwen_h100_results.py'))
results = importlib.util.module_from_spec(spec)
spec.loader.exec_module(results)
ROOT = Path(os.environ.get('QWEN_CAPACITY_PACKAGE_ROOT', Path(__file__).resolve().parents[1]))
EVIDENCE = Path(os.environ.get('QWEN_H100_EVIDENCE_ROOT', ROOT / results.EVIDENCE))


class CaseSource:
    def __init__(self, raw):
        self.raw = raw

    def extractfile(self, name):
        return io.BytesIO(self.raw)


class EvidenceChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        selection = json.loads((EVIDENCE / 'SELECTED-REFERENCES.json').read_text())
        cls.entry = selection['cases']['qwen_fixed']
        receipt = json.loads((EVIDENCE / 'REMOTE-ARCHIVE.json').read_text())
        with tarfile.open(EVIDENCE / 'raw-evidence.tar.gz') as source:
            cls.raw = source.extractfile(cls.entry['member']).read()
            cls.case = json.loads(cls.raw)
            cls.inventory = json.load(source.extractfile(receipt['inventory']))

    def checked(self, case=None, role='qwen_fixed', entry=None, inventory=None):
        raw = self.raw if case is None else json.dumps(case).encode()
        selected = copy.deepcopy(self.entry if entry is None else entry)
        if case is not None:
            selected['sha256'] = hashlib.sha256(raw).hexdigest()
        return results.checked_case(CaseSource(raw), self.inventory if inventory is None else inventory,
                                    selected, role)

    def test_recorded_rate_reproduces_and_disagreements_remain_visible(self):
        case, rate = self.checked()
        self.assertAlmostEqual(rate, 61655.70936002969)
        self.assertEqual(case['checks']['optimized']['greedy_mismatch_count'], 1)
        self.assertFalse(case['checks']['optimized']['strict_greedy'])

    def test_complete_archive_and_comparison_reproduce(self):
        actual = results.analyze(ROOT, EVIDENCE)
        results.check_recorded(ROOT, EVIDENCE, actual)
        stale = copy.deepcopy(actual)
        stale['references']['small_fixed']['rate'] += 1
        with self.assertRaises(ValueError):
            results.check_recorded(ROOT, EVIDENCE, stale)
        self.assertEqual(actual['verified_payload_files'], 897)
        self.assertEqual(actual['case_counts'], {'total': 37, 'pass': 32, 'failed': 5})

    def test_shared_reference_reader_is_independent_of_comparison(self):
        with mock.patch.object(results, 'analyze', side_effect=AssertionError('circular calculator dependency')):
            measured = results.reference_measurements(ROOT, EVIDENCE)
        self.assertAlmostEqual(measured['rates']['small_fixed'], 2951332.874617403)
        self.assertEqual(measured['cases']['small_fixed']['environment']['packages']['transformers'], '5.17.0')
        saved = results.load_tool(ROOT / results.SMALL / 'tools/estimate_training_capacity.py').estimate(ROOT / results.SMALL)
        self.assertEqual(saved['measured_reference']['aggregate_tokens_per_second'], measured['rates']['small_fixed'])
        self.assertEqual(saved['measured_reference']['member_sha256'], measured['selection']['cases']['small_fixed']['sha256'])
        self.assertEqual(saved['measured_reference']['archive_sha256'], measured['receipt']['sha256'])

    def protected(self):
        recorded = results.analyze(ROOT, EVIDENCE)
        return results.protected_comparison(ROOT, recorded['references'])

    def test_protected_arithmetic(self):
        actual = self.protected()
        self.assertEqual(actual['small_seconds'], [0.169938792, 0.169980041])
        self.assertEqual(actual['qwen_seconds'], [0.141284626, 0.141336305])
        self.assertAlmostEqual(actual['tokens']['small'], 4.02786391994235e-7, places=16)
        self.assertAlmostEqual(actual['signals']['small'], 0.68470090789765)
        self.assertAlmostEqual(actual['all']['small'], 2.58664787428)
        tokens = actual['tokens']
        limits = tokens['qwen_limits']
        self.assertEqual(limits['tape_slots'], 32768)
        self.assertEqual(limits['clock_hz'], 100_000_000)
        self.assertEqual(limits['clocks_per_position'], 5_505_024)
        self.assertEqual(tokens['small_clocks_per_position'], 1_097_472)
        self.assertAlmostEqual(tokens['ops_per_second'], 794.15935179905)
        self.assertAlmostEqual(tokens['small_wire_ops_per_second'], 80289.61195313043)
        self.assertAlmostEqual(tokens['qwen_ops_per_second'], 2531.37865571171)
        self.assertAlmostEqual(tokens['qwen'], 2.23001840822172e-8, places=17)
        self.assertNotIn('qwen', actual['signals'])
        self.assertEqual(actual['all']['qwen_instances'], 1000)
        self.assertAlmostEqual(actual['all']['qwen'], 1.761900301395, places=10)
        self.assertEqual(actual['dynamic']['qwen_ops'], 32_080_640)
        self.assertEqual(actual['dynamic']['small_ops'], 801_272)
        self.assertEqual(actual['matched']['qwen_ops'], 30_109_696)
        self.assertEqual(actual['matched']['small'], actual['dynamic']['small'])
        self.assertAlmostEqual(actual['matrix']['qwen'], 0.21634123563752)
        self.assertAlmostEqual(actual['matrix']['small'], 0.03428430605384)

    def test_protected_qwen_inventory_and_timing_inputs(self):
        read = Path.read_bytes
        for obj in ({}, {'routed_dsp_blocks': 999}, {'routed_dsp_blocks': 1000.0},
                    {'routed_dsp_blocks': 1000, 'signals': 1000}):
            def change(path):
                return json.dumps(obj, indent=2).encode() + b'\n' if path == ROOT / results.QWEN_COUNTS else read(path)
            with self.subTest(obj=obj), mock.patch.object(Path, 'read_bytes', change):
                with self.assertRaisesRegex(ValueError, 'DSP inventory'):
                    results.protected_qwen_limits(ROOT)
        for clock in ('shell', 'core'):
            def retime(path):
                if path != ROOT / results.QWEN_CAPTURE:
                    return read(path)
                capture = json.loads(read(path))
                capture['identity']['clocks_mhz'][clock] += 1
                return json.dumps(capture).encode()
            with self.subTest(clock=clock), mock.patch.object(Path, 'read_bytes', retime):
                with self.assertRaisesRegex(ValueError, 'clocks changed'):
                    results.protected_qwen_limits(ROOT)
        for name in ('fixed_qwen_sequencer', 'qwen_fixed_core', 'qwen_projection_engine'):
            def alter_source(path):
                return read(path) + (b' ' if path.name == name + '.sv' else b'')
            with self.subTest(name=name), mock.patch.object(Path, 'read_bytes', alter_source):
                with self.assertRaisesRegex(ValueError, 'Changed Qwen source'):
                    results.protected_qwen_limits(ROOT)

    def test_weight_feed_ceiling_and_final_output(self):
        # One scalar and its square. Only the scalar needs to be processed.
        self.assertEqual(results.weight_feed_ceiling(2, 100, 5), 40)
        previous = results.weight_feed_ceiling(2, 1, 1)
        for size in range(3, 32769):
            limit = results.weight_feed_ceiling(size, 1, 1)
            self.assertGreaterEqual(limit, previous)
            self.assertAlmostEqual(limit * (size - 1), 4 * (size / 3) ** 1.5)
            previous = limit
        for values in ((1, 100, 5), (3.0, 100, 5), (4, 0, 5), (4, 100, 0), (4, 100, True)):
            with self.assertRaises(ValueError):
                results.weight_feed_ceiling(*values)

    def test_shared_inputs(self):
        # One 8x12 left matrix, two right matrices of widths 3 and 5.
        slots = 8*12 + 12*(3+5) + 8*(3+5)
        self.assertLessEqual(2*8*12*(3+5) / (slots-1), results.weight_feed_ceiling(slots, 1, 1))
        # Two 3x6 left matrices and three 6x2 right matrices give six products.
        self.assertLessEqual(6*2*3*6*2 / (3*36-1), results.weight_feed_ceiling(3*36, 1, 1))

    def test_reuse_on_both_tapes(self):
        for capacity, hz, clocks in ((2049, 25_000_000, 1_097_472), (32768, 100_000_000, 5_505_024)):
            ceiling = results.weight_feed_ceiling(capacity, hz, clocks)
            # Fill as many entries as possible for each shape. In AAᵀ, A is n by 2n.
            for name, inputs, outputs, macs in (
                    ('AA', 1, 1, 1), ('AAᵀ', 2, 1, 2),
                    ('AB and BA', 2, 2, 2), ('AB, BC and CA', 3, 3, 3)):
                with self.subTest(capacity=capacity, products=name):
                    n = math.isqrt(capacity // (inputs + outputs))
                    slots = (inputs + outputs) * n**2
                    work = 2 * macs * n**3
                    self.assertLessEqual(slots, capacity)
                    self.assertLessEqual(work, results.token_work_ceiling(slots))
                    self.assertLessEqual(work * hz / ((slots - 1) * clocks), ceiling)
                    single = 2 * (slots / 3) ** 1.5
                    if name == 'AA':
                        self.assertAlmostEqual(work / single, 1.837117307)
                    if name == 'AAᵀ':
                        self.assertAlmostEqual(work / single, 2)
                        self.assertEqual(work, results.token_work_ceiling(slots))

    def test_summed_products_require_separate_outputs(self):
        # Two 60 by 180 matrices A and B. Reading only AAᵀ + BBᵀ and ABᵀ + BAᵀ
        # credits four products but uses just two output matrices.
        rows, inner = 60, 180
        sent = 2 * rows * inner
        slots = sent + 2 * rows**2
        work = 4 * 2 * rows**2 * inner
        self.assertLessEqual(slots, 32768)
        self.assertGreater(sent + 4 * rows**2, 32768)
        rate = work * 100_000_000 / ((slots - 1) * 5_505_024)
        self.assertEqual(round(rate), 3270)
        self.assertGreater(rate, results.weight_feed_ceiling(32768, 100_000_000, 5_505_024))

    def test_published_token_limits(self):
        result = self.protected()
        tokens = result['tokens']
        self.assertEqual(results.ceiling_text(tokens['small']), '4.03 × 10⁻⁷')
        self.assertEqual(results.ceiling_text(tokens['qwen']), '2.24 × 10⁻⁸')
        self.assertEqual(results.ceiling_text(9.999e-8), '1.00 × 10⁻⁷')
        for key, path, rate in [('small', results.SMALL, 'ops_per_second'),
                                ('qwen', 'demos/qwen3-1.7b', 'qwen_ops_per_second')]:
            text = (ROOT / path / 'TRAINING-CAPACITY.md').read_text()
            self.assertIn('**' + results.ceiling_text(tokens[key]) + '**', text)
            self.assertIn(f"**{math.ceil(tokens[rate]):,} useful operations/s**", text)
        self.assertIn(f"**{result['all']['qwen_instances']:,} DSP blocks**", text)
        self.assertIn(f"**{result['all']['qwen']:.3g}**", text)

    def test_protected_weight_schedule(self):
        read = Path.read_text
        for name, value in [('cluster-engine.sv', "weight_pause_q <= 4'd15;"),
                            ('cluster-tile.sv', 'product_group_q == 15'),
                            ('board1_context2048_semantic_sequence.sv', "layer_q == 3'd5")]:
            def mutate(path, *args, **kwargs):
                text = read(path, *args, **kwargs)
                return text.replace(value, '0') if path.name == name else text
            with self.subTest(name=name), mock.patch.object(Path, 'read_text', mutate):
                with self.assertRaisesRegex(ValueError, 'SimpleStories weight schedule'):
                    self.protected()

    def test_protected_wire_and_tape(self):
        read = Path.read_text
        for filename, token in [('fixed_uart_tx.sv', "4'd9"), ('board1_context2048_token_shell.sv', "12'd2049")]:
            def change(path, *args, **kwargs):
                text = read(path, *args, **kwargs)
                return text.replace(token, '0') if path.name == filename else text
            with self.subTest(filename=filename), mock.patch.object(Path, 'read_text', change):
                with self.assertRaisesRegex(ValueError, 'Protected (UART framing|tape geometry)'):
                    self.protected()

    def test_protected_image_or_capture_substitution(self):
        read = Path.read_bytes
        for name in ('benchmarks/fpga-speed/selection.json', results.QWEN_CAPTURE,
                     str(Path(results.QWEN_CAPTURE).parent / 'raw/trial-1.log')):
            def substitute(path):
                data = read(path)
                if path != ROOT / name:
                    return data
                if name.endswith('selection.json'):
                    selected = json.loads(data)
                    rows = {r['id']: r for r in selected['rows']}
                    rows['qwen3-1.7b-protected']['identity'] = rows['simplestories-kv-protected']['identity']
                    return json.dumps(selected).encode()
                return data + b' '
            with self.subTest(name=name), mock.patch.object(Path, 'read_bytes', substitute):
                with self.assertRaises(ValueError):
                    results.qwen_trials(ROOT)

    def test_comparison_documents_and_negative_prose_drift(self):
        actual = self.protected()
        results.check_documents(ROOT, actual)
        names = ('TRAINING-CAPACITY.md', 'docs/benchmarks/H100-BENCHMARK.md')
        originals = {name: (ROOT / name).read_text(encoding='utf-8') for name in names}
        for target in names:
            text = originals[target]
            mutations = (text.replace('0.141284626', '0.112895146'),
                         text.replace('Squares and', 'No squares or'),
                         text.replace('are not covered', 'are covered'),
                         text.replace('4.03 × 10⁻⁷ |', '0.10 |'),
                         text.replace('2.24 × 10⁻⁸ |', '2.23 × 10⁻⁸ |'),
                         text.replace('2.59 | 1.76', '2.59 | —'),
                         text.replace('0.685 | —', '0.685 | 0.24'),
                         text.replace('a slower board', 'a faster board'),
                         text.replace('| Access |', '| Access assumption |'),
                         text.replace('Hypothetical rates with no known method', 'Rates with no known method'),
                         text.replace('We are not assuming that these cases are true. ', ''),
                         text.replace('| Hypothetical case |', '| Assumption |'),
                         text.replace('no method', 'a method'),
                         text.replace('What sending explicit matrices as tokens allows', 'What ordinary tokens allow'),
                         text.replace('normal 128-position decode', 'normal decode'),
                         text.replace('not a maximum across contexts', 'a maximum across contexts'),
                         text.replace('query and key normalization', 'layer normalization'),
                         text.replace('5 millionths (SimpleStories) and 2 ten-thousandths (Qwen)',
                                      '5 ten-thousandths (SimpleStories) and 2 millionths (Qwen)'),
                         text.replace(results.SUMMARY_START, ''), text + results.TABLE_END)
            for altered in mutations:
                self.assertNotEqual(altered, text)
                with self.subTest(target=target), tempfile.TemporaryDirectory() as temporary:
                    package = Path(temporary)
                    for name, content in originals.items():
                        path = package / name
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_text(altered if name == target else content, encoding='utf-8')
                    with self.assertRaises(ValueError):
                        results.check_documents(package, actual)

    def test_changed_selected_identity_rejected(self):
        entry = dict(self.entry, sha256='0' * 64)
        with self.assertRaisesRegex(ValueError, 'identity'):
            self.checked(entry=entry)

    def test_shared_selection_roles_and_hashes_are_checked(self):
        path = EVIDENCE / 'SELECTED-REFERENCES.json'
        real_read = Path.read_bytes
        selection = json.loads(real_read(path))
        wrong_role = copy.deepcopy(selection)
        wrong_role['cases']['unexpected'] = wrong_role['cases'].pop('small_fixed')
        wrong_hash = copy.deepcopy(selection)
        wrong_hash['cases']['small_fixed']['sha256'] = '0' * 64
        for altered in (wrong_role, wrong_hash):
            def read(selected):
                return json.dumps(altered).encode() if selected == path else real_read(selected)
            with self.subTest(selection=altered), mock.patch.object(Path, 'read_bytes', read):
                with self.assertRaises(ValueError):
                    results.reference_measurements(ROOT, EVIDENCE)

    def test_wrong_model_and_workload_roles_rejected(self):
        for role in ('small_fixed', 'qwen_primary'):
            with self.subTest(role=role), self.assertRaises(ValueError):
                self.checked(role=role)

    def test_inflated_token_count_and_invalid_time_rejected(self):
        case = copy.deepcopy(self.case)
        case['workload']['batch'] *= 2
        with self.assertRaisesRegex(ValueError, 'accounting'):
            self.checked(case)
        for time in (0, -1, float('nan'), float('inf')):
            case = copy.deepcopy(self.case)
            case['timing']['samples'][0]['wall_seconds'] = time
            with self.subTest(time=time), self.assertRaises(ValueError):
                self.checked(case)

    def test_mismatched_source_snapshot_rejected(self):
        inventory = copy.deepcopy(self.inventory)
        member = str(Path(self.entry['member']).parent / 'sources/benchmark.py')
        inventory['files'][member]['sha256'] = '0' * 64
        with self.assertRaisesRegex(ValueError, 'source binding'):
            self.checked(inventory=inventory)

    def test_failed_case_and_other_gpu_configuration_rejected(self):
        case = copy.deepcopy(self.case)
        case['status'] = 'failed'
        with self.assertRaisesRegex(ValueError, 'must pass'):
            self.checked(case)
        case = copy.deepcopy(self.case)
        case['environment']['gpu']['cuda_visible_devices'] = '0,1'
        with self.assertRaisesRegex(ValueError, 'single-H100'):
            self.checked(case)


if __name__ == '__main__':
    unittest.main()
