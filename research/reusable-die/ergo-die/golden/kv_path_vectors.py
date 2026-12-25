#!/usr/bin/env python3
"""Scenario and expected attention outputs for sim/tb_kv_path.cpp.

  python -B kv_path_vectors.py OUT.bin --ap 4 --win 16 --steps 64 [--users 2 --join 5] [--ctx 64] [--seed 1] [--from N]

A decode of `steps` positions on two layers, layer 0 sliding (a ring of `win` records) and layer 1 global, for one
or two users (user 1 joins at step `join`, so its positions lag; with --ctx N a user has no run at a position
>= N, so with steps = N + join user 0 ends at its context limit and user 1 goes on alone). Each run (step, layer, user) has a random query
(8 heads), and a random newest K row and V row. The expected output is golden/attn_fx.py at P = ap on the keys
IN RING ORDER with the newest key in its ring place: on the sliding layer record j holds position
pos - ((pos - j) mod win) for j < min(pos + 1, win); on the global layer record j holds position j.

So that the ORDER of the keys shows in the outputs (with plain random rows the order of the AV sum moves almost
no BF16 output), about half the positions come in cancelling pairs: position p has values 4,096 times larger, and
position p + 1 has the same key (the same score, the same probability) and the negated values. Their two terms
cancel exactly only if they are added to each other first, which depends on where each sits in the groups of P.
The script prints how many expected outputs change if the keys are taken in position order, with the newest key
last, or with the newest key left out (controls: a path that presented any of these would fail the test).

--from N (for a prefilled context, sim/tb_kv_path.cpp --prefill N): the runs of steps below N carry only their
newest K and V rows (query and expected output zero, records 0); no model run is made for them and the controls
are skipped.

File: int32 magic 0x4b565033, ap, win, users, runs; then per run int32 {step, layer, user, glob, pos, n, error},
uint16 q[1024], k_new[128], v_new[128], out[1024]. Runs are in the order the die does them: step, layer, user.
"""
import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import attn_fx as A  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--ap", type=int, default=4)
ap.add_argument("--win", type=int, default=16)
ap.add_argument("--steps", type=int, default=64)
ap.add_argument("--users", type=int, default=2)
ap.add_argument("--join", type=int, default=5)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--ctx", type=int, default=0)
ap.add_argument("--from", dest="frm", type=int, default=0)
a = ap.parse_args()
rng = np.random.default_rng(a.seed)
hist = {}
pair = {}
runs = []
n_err = 0
ctl = {"position order": [0, 0], "newest key last": [0, 0], "without the newest key": [0, 0]}
for step in range(a.steps):
    for layer in (0, 1):
        glob = layer % 2 == 1
        for user in range(a.users):
            pos = step - (a.join if user else 0)
            if pos < 0 or (a.ctx and pos >= a.ctx):
                continue
            sq, sk, sv = [float(x) for x in rng.choice([0.3, 1, 3], 3)]
            q = A.bf16r((rng.standard_normal((8, 128)) * sq).astype(np.float32))
            k = A.bf16r((rng.standard_normal(128) * sk).astype(np.float32))
            v = A.bf16r((rng.standard_normal(128) * sv).astype(np.float32))
            h = hist.setdefault((layer, user), [])
            if pair.get((layer, user)):
                k = h[-1][0]; v = -h[-1][1]; pair[(layer, user)] = False
            elif rng.random() < 0.5:
                v = v * np.float32(4096.0); pair[(layer, user)] = True
            h.append((k, v))
            if step < a.frm:
                z = np.zeros((8, 128), np.float32)
                runs.append((step, layer, user, int(glob), pos, 0, 0, z, k, v, z))
                continue
            if glob:
                order = list(range(pos + 1))
            else:
                n = min(pos + 1, a.win)
                order = [pos - ((pos - j) % a.win) for j in range(n)]
            K = np.stack([h[p][0] for p in order]); V = np.stack([h[p][1] for p in order])
            g = A.attention(q, K, V, P=a.ap)
            n_err += int(g["error"])
            alts = {"position order": sorted(order), "newest key last": [p for p in order if p != pos] + [pos],
                    "without the newest key": [p for p in order if p != pos]}
            for name, o2 in alts.items():
                if o2 and o2 != order and not a.frm:
                    g2 = A.attention(q, np.stack([h[p][0] for p in o2]), np.stack([h[p][1] for p in o2]), P=a.ap)
                    ctl[name][0] += 1
                    ctl[name][1] += int(not np.array_equal(A.to_bits16(g2["out"]), A.to_bits16(g["out"])))
            runs.append((step, layer, user, int(glob), pos, len(order), int(g["error"]), q, k, v,
                         np.zeros((8, 128), np.float32) if g["error"] else g["out"]))
tmp = a.out + ".tmp"
with open(tmp, "wb") as f:
    f.write(np.array([0x4B565033, a.ap, a.win, a.users, len(runs)], np.int32).tobytes())
    for r in runs:
        f.write(np.array(r[:7], np.int32).tobytes())
        for x in r[7:]:
            f.write(A.to_bits16(x).tobytes())
os.replace(tmp, a.out)
print(f"{len(runs)} runs, {a.steps} steps, win {a.win}, P {a.ap}, users {a.users}; {n_err} with the model's error flag")
for name, (n, d) in ctl.items():
    print(f"  control, keys in {name}: {d} of the {n} runs where that is another order or set have a different expected output")
