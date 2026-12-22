"""Exercise both public build entry points without Verilating the die or card."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

SIM = Path(__file__).resolve().parent
CARD = SIM.parents[1] / 'ergo-card'
QWEN = '611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df'


class BuildTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.lut = self.base / 'sigmoid_q32.hex'
        self.lut.write_text('00000000\n')
        for rank in range(8):
            (self.base / f'die{rank}.img').write_bytes(bytes([rank]) * (128 * 68 * 64))
            (self.base / f'die{rank}.img.idx').write_text('14 emb -1 -1 95676 68 0\n')

    def build(self, target, name, expect=None, refuse=False, extra=()):
        out = self.base / name
        cmd = ([SIM / 'build_top3.sh'] if target == 'die'
               else [CARD / 'sim/build_card_s8.sh', SIM.parent])
        env = dict(PATH=os.environ['PATH'], PY=sys.executable, ERGO_IMAGES=str(self.base),
                   LUT=str(self.lut), STEP='identity', OSSL='/usr')
        if expect is not None:
            env['ERGO_EXPECT'] = expect
        result = subprocess.run(['sh', *cmd, out, '2', *extra], env=env, text=True,
                                capture_output=True, cwd=self.base)
        if refuse:
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((out / 'src/test-root-digests.hex').exists())
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        header = 'link_emulation_identity.svh'
        self.assertEqual((out / 'src' / header).read_bytes(),
                         (SIM.parent / 'copied/hardened' / header).read_bytes())
        obj = json.loads((out / 'identity.json').read_bytes())
        model = obj['model_sha256']
        self.assertEqual(int(obj['model']['parameters']['ap']), 8 if '-GAP=8' in extra else 2)
        self.assertNotEqual(model, QWEN)
        self.assertTrue(obj['model']['fixture_only'])
        self.assertIn(f"MODEL={model} LAYOUT={obj['layout_sha256']}", result.stdout)
        # Check the admission digest independently from the eight synthetic test roots.
        roots = bytes.fromhex((out / 'src/test-roots.hex').read_text())
        digests = (out / 'src/test-root-digests.hex').read_text().splitlines()
        self.assertEqual(len(roots), 8 * 32)
        for b in range(2):
            header = (b'AWIC-ROOTS-v1'.ljust(16, b'\0') + bytes.fromhex(model) + bytes(4)
                      + b.to_bytes(4, 'big') + (4).to_bytes(4, 'big') * 2)
            self.assertEqual(hashlib.sha256(header + roots[b*128:(b+1)*128]).hexdigest(), digests[b])
        return model

    def test_both_targets_and_foreign_identity(self):
        die = self.build('die', 'die')
        card = self.build('card', 'card')
        self.assertNotEqual(card, die)
        self.assertEqual(self.build('die', 'repeat', die), die)
        self.assertNotEqual(die, self.build('die', 'other-ap', extra=('-GAP=8',)))
        self.build('card', 'wrong', die, refuse=True)
        self.build('die', 'foreign', QWEN, refuse=True)
        self.build('card', 'override', refuse=True, extra=('-GMODEL=0',))
        with (self.base / 'die7.img').open('r+b') as stream:
            stream.write(b'x')
        self.build('card', 'changed', card, refuse=True)


if __name__ == '__main__':
    unittest.main()
