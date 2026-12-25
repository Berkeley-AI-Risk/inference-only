#!/usr/bin/env python3
"""Route sets for sim/tb_hide.cpp: python3 -B hide_routes.py SET > routes.txt

One line per token and MoE layer: "token layer e0 .. e7", eight experts in ascending order (the order ergo_vec sends
them in). Layers 1 and 2 (the two MoE layers of token_shapes.py --layers 3), tokens 0 to 3. The three sets put
different routes at every (token, layer): random 8-subsets of 0..255 (a fixed seed per entry), eight adjacent experts,
experts 0..7 and experts 248..255.
"""
import random, sys

def rnd(seed):
    return sorted(random.Random(57700 + seed).sample(range(256), 8))

lo, hi = list(range(8)), list(range(248, 256))
adj = lambda a: list(range(a, a + 8))
SETS = {
    "A": [rnd(1), rnd(2), lo, hi, rnd(6), adj(60), hi, lo],
    "B": [adj(100), lo, hi, rnd(3), lo, rnd(7), rnd(8), adj(200)],
    "C": [hi, adj(17), rnd(4), rnd(5), adj(3), hi, lo, rnd(9)],
}
s = SETS[sys.argv[1]]
print("# route set %s (sim/hide_routes.py)" % sys.argv[1])
for i, r in enumerate(s):
    print(i // 2, 1 + i % 2, *r)
