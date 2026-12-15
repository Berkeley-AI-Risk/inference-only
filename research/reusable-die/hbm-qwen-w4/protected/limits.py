"""Two independent necessary conditions from the pinned per-channel HBM model.

Every channel sees the same ordered projection stream. Count compulsory work
only. Do not add either total to the compute schedule or to the other total.
"""
from itertools import groupby
from check_release import HBM, sha
import sys
from pathlib import Path


def weights():
    for i in range(230976):
        if i%256==0:
            yield False,i//256*257  # one external tag beat
        yield i//5888<36 and i%5888<1308, i//256*257+1+i%256


def credits(n):
    # At most one beat per channel per clock. Allow a full initial credit.
    return max(n,((n-1)*128+74)//75)


def bounds():
    stream=list(weights())
    rows={p//32 for local,p in stream if not local}
    runs=[(local,len(list(g))) for local,g in groupby(stream,lambda x:x[0])]
    external=sum(n for local,n in runs if not local)
    # Each local run occupies the weight FIFO head, with two reply slots
    # per three clocks. External service cannot cross those windows.
    resident=sum(n+(n-1)//2 for local,n in runs if local)
    weight=sum(credits(n) for local,n in runs if not local)
    misses=(len(rows)-16)*18
    # Full context only. Ignore the local port and count all K/V reads.
    # Each channel gets 32 positions per layer and stream, five beats each,
    # at least six banks per (layer, stream), separate from weight rows.
    records=36*4*32
    shared=credits(external+5*records)
    shared_miss=misses+36*4*6*18
    return dict(local_clocks=resident,external_clocks=weight,miss_clocks=misses,
                external_beats=external,rows=len(rows),ordered=resident+weight+misses,
                shared_clocks=shared,shared_miss_clocks=shared_miss,full=shared+shared_miss)


if __name__=='__main__':
    if len(sys.argv)>1 and sha(Path(sys.argv[1]))!=HBM:
        raise ValueError('memory controller mismatch')
    b=bounds()
    print('per channel',b)
    for label in ('ordered','full'):
        print(label,'maximum tok/s at 1 GHz',1e9/b[label],
              'excess clocks at 2228',b[label]-10**9//2228)
