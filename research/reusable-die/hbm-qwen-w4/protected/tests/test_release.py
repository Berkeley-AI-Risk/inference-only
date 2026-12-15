"""Exercise the release checker on damaged copies in memory."""
import copy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import check_release as release


class ReleaseTests(unittest.TestCase):
    def test_records(self):
        for mode in ('short','long'):
            good=json.loads((release.EV/(mode+'.json')).read_text())
            release.verify(good,mode)
            for path in [('head_sha256',0),('rank0_residuals',0),('depth',),('checkpoint',),
                         ('install_sha256',),('hbm_sha256',),('tokens',0,'prediction'),
                         ('tokens',0,'clocks'),('overlap',0,5),('pairs',0,2),
                         ('buffers',0,6),('counters',0,2),('arms',3,0),('agreements',0,0),
                         ('profile',0,'clocks',3),('trace',-1,0)]:
                with self.subTest(mode=mode,field=path):
                    bad=copy.deepcopy(good)
                    node=bad
                    for key in path[:-1]:
                        node=node[key]
                    value=node[path[-1]]
                    node[path[-1]]=value[:-1] if isinstance(value,str) else value+1
                    with self.assertRaises(ValueError):
                        release.verify(bad,mode)

    def test_control(self):
        good=json.loads((release.EV/'controls.json').read_text())
        release.verify_controls(good)
        for mode,field in (('por','quiet'),('clear','rejected_old_grant'),('+repeat','locked')):
            bad=copy.deepcopy(good)
            row=bad['cases'][mode]
            row['verdict']=' '.join(field+'=0' if a.startswith(field+'=') else a
                                    for a in row['verdict'].split())
            with self.assertRaises(ValueError):
                release.verify_controls(bad)


if __name__=='__main__':
    unittest.main()
