"""Public replay input and rejection tests. No ACL2, solver or hardware access."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
from subprocess import CompletedProcess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

REPLAY = runpy.run_path(str(Path(__file__).with_name('replay.py')))
SOURCES = REPLAY['sources']


class ReplayTests(unittest.TestCase):
    def test_staged_decks_and_dependencies(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        stage = SOURCES.prepare(root)
        graph, plans, reads = REPLAY['plans'](stage)
        self.assertEqual(len(graph), 809)
        self.assertEqual(set(graph), set(plans))
        hashes = {n: sha256(REPLAY['deck'](*d)).hexdigest() for n, d in plans.items()}
        data = json.dumps(hashes, sort_keys=True, separators=(',', ':')).encode()
        self.assertEqual(sha256(data).hexdigest(),
                         '389869bc8ccb67d74d5c0bffd42118387c45cf34c8ccd8e7f180659f7942a282')
        self.assertEqual([len(d[2]) for d in reads.values()], [17, 13, 21, 110])
        self.assertEqual(len({e for d in reads.values() for e in d[2]}), 161)
        self.assertEqual(sum(bool(d[3]) for d in reads.values()), 2)
        record = json.loads(Path(__file__).with_name('CERTIFICATION.json').read_bytes())
        self.assertEqual(record['source_map_sha256'], SOURCES.PLAN_SHA)
        certified = record['certifications']
        self.assertEqual({n: row['input_sha256'] for n, row in certified.items()}, hashes)
        self.assertEqual({n for n, row in certified.items() if row.get('solver_preset') == '--plain'},
                         {'rms-shift', 'projection-normalizer-shift'})
        self.assertEqual({n: row['theorem_prints'] for n, row in record['readbacks'].items()},
                         {n: len(deck[2]) for n, deck in reads.items()})
        with self.assertRaisesRegex(ValueError, 'empty scratch'):
            SOURCES.prepare(root)
        with (stage / 'service-uart-final.lisp').open('ab') as out:
            out.write(b'\n')
        with self.assertRaisesRegex(ValueError, 'book set changed'):
            SOURCES.verify(stage)

    def test_fail_closed_on_incomplete_proof(self):
        check = REPLAY['check_log']
        text = '(DEFTHM SAMPLE ...)\nSV !> :CONTROLS\nSV !> :COMPLETE\n'
        check(text, ':COMPLETE', ['sample'], ':CONTROLS')
        for bad in ('ACL2 Error\n' + text, 'Skipping proofs\n' + text,
                    text.replace('SV !> :COMPLETE', ':COMPLETE'),
                    text.replace('SAMPLE', 'SAMPLE-2'), text.replace(':CONTROLS', ':OTHER')):
            with self.subTest(log=bad), self.assertRaises(ValueError):
                check(bad, ':COMPLETE', ['sample'], ':CONTROLS')

    def test_presets_and_missing_certificate(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        args = SimpleNamespace(work=root, books=root, cadical='cadical', acl2='acl2')
        for name, preset in [('rms-shift', '--plain'), ('projection-normalizer-shift', '--plain'),
                             ('rms-shift-model', '--unsat')]:
            # An exit code and marker alone cannot substitute for a certificate.
            def no_certificate(*cmd, **kwargs):
                self.assertEqual(kwargs['env']['G50_PRESET'], preset)
                kwargs['stdout'].write(b'ACL2 !> :FINISHED\n')
                return CompletedProcess(cmd, 0)

            with patch('subprocess.run', side_effect=no_certificate):
                with self.assertRaisesRegex(ValueError, 'Missing fresh certificate'):
                    REPLAY['run'](args, root, 'certify-' + name, 0, '', ':FINISHED')


if __name__ == '__main__':
    unittest.main()
