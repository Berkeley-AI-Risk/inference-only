"""Negative controls on saved four-die simulation evidence. No model files needed."""
import json
import unittest

from receipt import HERE, validate


class TestReceipt(unittest.TestCase):
    def setUp(self):
        self.r=json.loads((HERE/'evidence/f-short.json').read_text())
        validate(self.r)

    def rejects(self,reason):
        with self.assertRaisesRegex(ValueError, reason):
            validate(self.r)

    def test_trailing(self):
        self.r['rank0_residuals'].append('0'*64)
        self.rejects('residual shape')

    def test_format(self):
        self.r['rank0_residuals'][0]='g'*64
        self.rejects('residual shape')

    def test_layer(self):
        self.r['rank0_residuals'][71]='0'*64
        self.rejects('end-of-layer digest')

    def test_vocabulary(self):
        self.r['head_sha256'][1]='0'*64
        self.rejects('BF16 vocabulary')

    def test_profile_names(self):
        del self.r['profile_fields']
        self.rejects('profile fields')

    def test_counter_names(self):
        self.r['counter_fields'].reverse()
        self.rejects('counter fields')

    def test_wrong_categories_same_total(self):
        clocks=self.r['profile'][4]['clocks']
        clocks[4]-=1
        clocks[5]+=1
        self.rejects('rank 0 attention span')

    def test_history_count(self):
        self.r['counters'][5][4]-=320
        self.rejects('traffic coverage')

    def test_changed_program(self):
        self.r['trace'][6][4]=11
        self.rejects('die 0 program')


if __name__=='__main__':
    unittest.main()
