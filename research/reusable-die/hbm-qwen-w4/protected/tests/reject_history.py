"""Reject a bit flip in a second-head commitment despite unchanged valid ciphertext."""
from pathlib import Path
import subprocess
import sys
import re
from hashlib import sha256

b=Path(sys.argv[1]).resolve()
bad=b/'mismatch'
bad.mkdir(mode=0o700)
for src in sorted((b/'ref').glob('*.bin')):
    target=bad/src.name
    if src.name=='commit0.bin':
        data=bytearray(src.read_bytes())
        # Slot 1 is layer 0, position class 0, K1 (upper half of the pair).
        data[32]^=1
        target.write_bytes(data)
    else:
        target.symlink_to(src)
binary=b/'sim/obj/Vq533_card'
with (bad/'out').open('xb') as out, (bad/'err').open('xb') as err:
    status=subprocess.run([binary,'long',b/'long.bin',bad,'+long'], cwd=b/'image',
                          stdout=out,stderr=err)
text=(bad/'out').read_text()
log=(bad/'err').read_text()
hit=re.search(r'FAIL no prediction at clock (\d+)\s*$',log)
if (status.returncode!=1 or not hit or 'seeded 4095' not in log or
        'TRIP rank=0 state=16 layer= 0 stage=0 fault=000100000' not in text or
        'TOKEN' in text or 'SCORES' in text or 'RES ' in text or text.count('AGREED ')!=2):
    raise ValueError('expected history rejection during first attention')
print('PASS upper sibling commitment mismatch rejected before release at clock',hit[1])
for label,path in [('binary',binary),('stdout',bad/'out'),('stderr',bad/'err')]:
    print(label,sha256(path.read_bytes()).hexdigest())
