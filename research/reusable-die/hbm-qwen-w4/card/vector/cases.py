"""Convert only the small vector inputs of the pinned four-layer run into a bench stream."""
from pathlib import Path
import argparse
import hashlib
import json
import struct
import sys

import numpy as np


def cases(public, fixture, stream):
    source = public / "research/reusable-die/hbm-qwen-w4"
    pins = json.loads((source / "evidence/fixture-hashes.json").read_text())
    sys.path.insert(0, str(source))
    from reference import round_bf16, expand, norm, quantize

    def data(name):
        b = (fixture / name).read_bytes()
        if hashlib.sha256(b).hexdigest() != pins[name]:
            raise ValueError(f"mismatched {name}")
        return b

    def w(name, dtype="<u2"):
        return np.frombuffer(data(name), dtype=dtype)

    def cmd(rank, op, writes, rows, expected, residual=None, winner=(0,0)):
        if rows is None:
            bursts = 0
        else:
            sums, scales = rows
            if len(sums) != len(scales) or len(sums) % 128:
                raise ValueError("invalid burst")
            bursts = len(sums) // 128
        stream.write(struct.pack("<7I",rank,op,len(writes),bursts,len(expected)//64,*winner))
        for bank, vector in writes:
            stream.write(struct.pack("<2I",bank,len(vector)//64))
            stream.write(vector.tobytes())
        if rows is not None:
            packed = sums.astype("<i8").view(np.uint8).reshape(-1,128,8)
            for n, group in enumerate(packed):
                stream.write(group[:,:5].tobytes())
                stream.write(scales[n*128:(n+1)*128].astype("<f4").tobytes())
        stream.write(expected.tobytes())
        if residual is not None:
            stream.write(residual.tobytes())

    reports = json.loads(data("fixture.json"))["layers"]
    rope = round_bf16(w("rot", "<f4"))
    prev_down = None
    for rank in range(4):
        state = None
        for layer in range(4):
            p = f"l{layer}"
            weights = [w(f"{p}norm{i}") for i in range(4)]
            gathers = [w(f"{p}s{i}.gather") for i in range(4)]
            def dots(stage, r=rank):
                tag = f"{p}s{stage}r{r}"
                return w(tag+".dots", "<i8"), w(tag+".scales", "<f4")
            def act(stage):
                return w(f"{p}s{stage}.act")
            def shard(stage):
                return np.split(gathers[stage],4)[rank]
            if layer:
                if not np.array_equal(gathers[0],prev_down):
                    raise ValueError("wrong gather")
            else:
                state = gathers[0]
            cmd(rank,int(layer!=0),[(0,gathers[0]), (1,weights[0])],None,act(0),state)
            att = w(f"{p}r{rank}.att")
            current = att[1024:].reshape(4,4096,128)[:,-1,:].flatten()
            qkv = np.concatenate((att[:1024],current))
            cmd(rank,4,[(2,weights[2]),(3,weights[3]),(4,rope)],dots(0),qkv)
            cmd(rank,2,[(0,gathers[1])],None,act(1))
            cmd(rank,5,[],dots(1),shard(2))
            state = round_bf16(expand(state)+expand(gathers[2]))
            cmd(rank,1,[(0,gathers[2]),(1,weights[1])],None,act(2),state)
            cmd(rank,6,[],dots(2),shard(3))
            cmd(rank,3,[(0,gathers[3])],None,act(3))
            factor, _ = quantize(gathers[3])
            down = [round_bf16((s.astype("<f4")*a)*factor) for s,a in (dots(3,r) for r in range(4))]
            cmd(rank,7,[],dots(3),down[rank])
            prev_down = np.concatenate(down)
            state = round_bf16(expand(state)+expand(prev_down))
            if hashlib.sha256(state.tobytes()).hexdigest()!=reports[layer]["residual_sha256"]:
                raise ValueError("wrong layer residual")
        # Additional synthetic head. Reuse the last norm weight and reserve
        # the exact vocabulary shape, including the final 32 padding lanes.
        factor, codes = quantize(norm(state,weights[1]))
        cmd(rank,1,[(0,prev_down),(1,weights[1])],None,codes,state)
        s = np.full(38016,-9000,dtype="<i8")
        a = np.full(38016,0.125,dtype="<f4")
        # All-negative logits, signed-zero tie, positive tie, last valid winner.
        if rank==0:
            s[[77,500]] = [-511,-510]
        if rank==1:
            a[300]=np.float32(2**-120); s[300]=-1
            s[400]=0
        if rank==2:
            s[[15,33,37983]]=20000
        if rank==3:
            s[37983]=100
        s[37984:]=0
        a[37984:]=0
        scores = round_bf16(s[:37984].astype("<f4")*a[:37984]*factor)
        best = int(np.argmax(expand(scores)))
        cmd(rank,8,[],(s,a),np.array([],dtype="<u2"),winner=(rank*37984+best,int(scores[best])))


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("public", type=Path)
    p.add_argument("fixture", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    with args.out.open("xb") as stream:
        cases(args.public,args.fixture,stream)
