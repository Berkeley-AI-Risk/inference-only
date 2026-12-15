"""Exercise an upper-half page commitment in the exact full-card binary.

The simulator reads ROM initialization from the current working directory.
Use a private fixture with one mismatched expected SHA3 digest, leaving all
the authenticated weight bytes and the original initialization untouched.
"""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

PAGE=63
b=Path(sys.argv[1]).resolve()
bad=b/'wrong-root'
bad.mkdir(mode=0o700)
for src in sorted((b/'image').iterdir()):
    dst=bad/src.name
    if src.name!='w0_0.hex':
        dst.symlink_to(src)
        continue
    lines=src.read_text().splitlines()
    if len(lines)!=3609 or not re.fullmatch('[0-9a-f]{64}',lines[PAGE]):
        raise ValueError('root bank')
    lines[PAGE]=f'{int(lines[PAGE],16)^1:064x}'
    dst.write_text('\n'.join(lines)+'\n')
binary=b/'sim/obj/Vq533_card'
with (bad/'out').open('xb') as out, (bad/'err').open('xb') as err:
    status=subprocess.run([binary,'short',b/'short.bin',b/'ref'],cwd=bad,stdout=out,stderr=err)
log=(bad/'err').read_text()
trace=(bad/'out').read_text()
stop=re.search(r'FAIL no prediction at clock (\d+)\s*$',log)
if (status.returncode!=1 or not stop or 'admitted 4124 ' not in log or
        not re.search(r'^TRIP rank=0 .*fault=000010000$',trace,re.M) or
        re.search(r'^(TOKEN|SCORES|PROFILE|BUFFER) ',trace,re.M) or
        'TRACE ' not in trace):
    raise ValueError('expected a projection fault without release')
print('PASS incorrect weight root, rank 0 lane 0 page',PAGE,'blocked output at clock',stop[1])
for label,path in [('binary',binary),('stdout',bad/'out'),('stderr',bad/'err')]:
    print(label,sha256(path.read_bytes()).hexdigest())
