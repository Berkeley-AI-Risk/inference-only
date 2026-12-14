"""Exercise the residual checker using a copy with one deliberately changed BF16 bit."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check import check

log=Path(sys.argv[1])
trial=sys.argv[2]
with TemporaryDirectory() as tmp:
    out=Path(tmp)/'mutated.log'
    vectors=0
    with log.open() as src,out.open('w') as dst:
        for line in src:
            fields=line.split()
            if fields[:2]==['RES','0'] and fields[2]=='0':
                vectors+=1
                if vectors==2:
                    fields[3]=f'{int(fields[3],16)^1:0256x}'
                    line=' '.join(fields)+'\n'
            dst.write(line)
            if vectors==2 and fields[:3]==['RES','0','63']:
                break
    try:
        check(out,trial,partial=True)
    except ValueError as failure:
        reason=str(failure).split(', ',1)[-1]
        if not reason.startswith('rank 0 step 0 layer 0 residual '):
            raise
        print('PASS detected bit 0 of word 0 at',reason)
    else:
        raise ValueError('mutation missed')
