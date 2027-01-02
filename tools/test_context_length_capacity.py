"""Unit tests for longer-context capacity ratios and 127-step extrapolations."""
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location(
    'context_length_capacity', Path(__file__).with_name('context_length_capacity.py'))
ctx_tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ctx_tool)
ROOT = Path(__file__).resolve().parents[1]
H100 = ctx_tool.load_tool(ROOT / 'tools/qwen_h100_results.py')
EVIDENCE = ROOT / H100.EVIDENCE


class ArchiveStub:
    def __init__(self, raw):
        self.raw = raw

    def extractfile(self, _name):
        return io.BytesIO(self.raw)


class ContextLengthCapacityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = ctx_tool.calculate(ROOT, EVIDENCE)
        receipt = json.loads((EVIDENCE / 'REMOTE-ARCHIVE.json').read_text(encoding='utf-8'))
        cls.entry_512 = ctx_tool.QWEN_STRICT_GRAPH[512]
        with tarfile.open(EVIDENCE / 'raw-evidence.tar.gz') as source:
            cls.raw_512 = source.extractfile(cls.entry_512['member']).read()
            cls.case_512 = json.loads(cls.raw_512)
            cls.inventory = json.load(source.extractfile(receipt['inventory']))

    def test_same_context_strict_graph_values(self):
        rows = {row['context']: row for row in self.data['rows']}
        self.assertAlmostEqual(rows[128]['qwen_same_context_strict_graph_proxy'], 0.00181170, places=7)
        self.assertAlmostEqual(rows[512]['qwen_same_context_strict_graph_proxy'], 0.00300679, places=7)
        self.assertAlmostEqual(rows[2048]['qwen_same_context_strict_graph_proxy'], 0.00350091, places=7)
        self.assertAlmostEqual(rows[8192]['qwen_same_context_strict_graph_proxy'], 0.00361637, places=7)
        self.assertIsNone(rows[32768]['qwen_same_context_strict_graph_proxy'])

    def test_extrapolated_values_against_128_rating(self):
        rows = {row['context']: row for row in self.data['rows']}
        self.assertTrue(rows[128]['measured_board_rate'])
        self.assertAlmostEqual(rows[128]['qwen_vs_128_rating_proxy'], 0.00199995, places=7)
        self.assertAlmostEqual(rows[128]['simplestories_vs_128_rating_proxy'], 0.00239112, places=7)
        for length in (512, 2048, 8192, 32768):
            self.assertFalse(rows[length]['measured_board_rate'])
        self.assertAlmostEqual(rows[2048]['qwen_vs_128_rating_proxy'], 0.019604, places=5)
        self.assertAlmostEqual(rows[32768]['qwen_vs_128_rating_proxy'], 0.048891, places=5)
        self.assertAlmostEqual(rows[2048]['simplestories_vs_128_rating_proxy'], 0.005440, places=5)
        self.assertIsNone(rows[8192]['simplestories_vs_128_rating_proxy'])
        self.assertIsNone(rows[32768]['simplestories_vs_128_rating_proxy'])

    def test_rendered_section_and_document_drift_refusal(self):
        rendered = ctx_tool.context_section(self.data)
        for expected in (
            'Like the row it extends, this table is hypothetical.',
            'We know of no method that achieves this.',
            '| 128 (measured) | 0.0018 | 0.00200 | 0.00239 |',
            '| 512 | 0.0030 | 0.007 (extrapolated) | 0.004 (extrapolated) |',
            '| 2,048 | 0.0035 | 0.020 (extrapolated) | 0.005 (extrapolated) |',
            '| 8,192 | 0.0036 | 0.038 (extrapolated) | — |',
            '| 32,768 | — | 0.049 (extrapolated) | — |',
            'straight-line extrapolation of 127 measured steps',
            'or SimpleStories beyond 128.',
        ):
            self.assertIn(expected, rendered)
        ctx_tool.check_document(ROOT, self.data)
        original = (ROOT / 'TRAINING-CAPACITY.md').read_text(encoding='utf-8')
        mutations = (
            original.replace('We know of no method that achieves this.', 'We know of a method that achieves this.'),
            original.replace('0.020 (extrapolated)', '0.021 (extrapolated)'),
            original.replace('0.049 (extrapolated)', '0.049'),
            original.replace('0.0035', '0.0034'),
            original.replace('or SimpleStories beyond 128.', ''),
            original.replace(ctx_tool.START, ''),
        )
        for altered in mutations:
            self.assertNotEqual(altered, original)
            with tempfile.TemporaryDirectory() as tmp:
                pkg = Path(tmp)
                (pkg / 'TRAINING-CAPACITY.md').write_text(altered, encoding='utf-8')
                with self.assertRaises(ValueError):
                    ctx_tool.check_document(pkg, self.data)

    def test_strict_graph_case_rejects_compiled_or_disagreeing_case(self):
        for field, bad in [('mode', 'compile-graph'), ('context', 256), ('batch', 256)]:
            case = copy.deepcopy(self.case_512)
            case['workload'][field] = bad
            raw = json.dumps(case).encode()
            entry = dict(self.entry_512, sha256=hashlib.sha256(raw).hexdigest())
            with self.subTest(field=field), self.assertRaises(ValueError):
                ctx_tool.checked_qwen_graph_case(ArchiveStub(raw), self.inventory, 512, entry)
        case = copy.deepcopy(self.case_512)
        case['checks']['optimized']['greedy_mismatch_count'] = 1
        raw = json.dumps(case).encode()
        entry = dict(self.entry_512, sha256=hashlib.sha256(raw).hexdigest())
        with self.assertRaisesRegex(ValueError, 'exact greedy'):
            ctx_tool.checked_qwen_graph_case(ArchiveStub(raw), self.inventory, 512, entry)

    def test_linear_fit_recovers_exact_line_and_rejects_nonpositive_slope(self):
        trial_a = [0.10 + 0.001 * n for n in range(2, 129)]
        trial_b = [0.12 + 0.001 * n for n in range(2, 129)]
        fit = ctx_tool.fit_linear_steps([trial_a, trial_b])
        self.assertAlmostEqual(fit['intercept_seconds'], 0.11, places=12)
        self.assertAlmostEqual(fit['slope_seconds_per_position'], 0.001, places=12)
        decreasing = [0.50 - 0.001 * n for n in range(2, 129)]
        with self.assertRaisesRegex(ValueError, 'positive'):
            ctx_tool.fit_linear_steps([decreasing, decreasing])
        with self.assertRaisesRegex(ValueError, '127'):
            ctx_tool.fit_linear_steps([trial_a[:-1], trial_b])

    def test_tampered_wire_step_interval_rejected(self):
        guard = ctx_tool.load_tool(ROOT / 'demos/simplestories-v2-5m/tools/check_protected_capacity.py')
        real_read = Path.read_bytes
        target = ROOT / guard.SOURCE

        def tamper(path):
            data = real_read(path)
            if path != target:
                return data
            obj = json.loads(data)
            obj['cases'][0]['cached_command_seconds'][10] += 1e-6
            return json.dumps(obj).encode()

        with mock.patch.object(Path, 'read_bytes', tamper), self.assertRaises(ValueError):
            ctx_tool.small_cached_step_trials(ROOT, guard)


if __name__ == '__main__':
    unittest.main()
