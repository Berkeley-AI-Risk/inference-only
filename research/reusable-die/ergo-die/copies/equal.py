"""Registers of one module that always hold equal or opposite values, whatever they are called and however they are written.

All registers with a known reset value start in one group. Only the bits of a code start alone, since otherwise the circuit would never leave its
first state. Each step gives the registers of a group one random value, or its opposite where the reset value is the opposite. Inputs and the
outputs of boxes get random values of their own. Then it works out the next values and splits each group whose members now differ.

Registers that stay equal or opposite because of each other are never split. What random values don't reach isn't split either, so a group
can be a false alarm and has to be read.
"""
import collections
import json
import random
import re

# RTLIL commands that make the netlist for it. Unlike `opt_merge`, they leave equal registers apart.
PREPARE = """setattr -unset keep -unset dont_touch -unset fsm_encoding -unset keep_hierarchy */w:* */c:* */m:*
proc
opt_expr
opt_merge t:$*ff* %n
opt_clean
memory_collect
delete t:$mem* t:$assert t:$print t:$check t:$scopeinfo
techmap -map SHIFTX
opt_expr
opt_merge t:$*ff* %n
opt_clean
techmap
simplemap
dffunmap
opt_expr
opt_merge t:$_*DFF* %n
clean
"""
KIND = {"$_AND_": 0, "$_OR_": 1, "$_XOR_": 2, "$_NOT_": 3, "$_MUX_": 4, "$_NAND_": 5, "$_NOR_": 6, "$_XNOR_": 7, "$_ANDNOT_": 8, "$_ORNOT_": 9, "$_BUF_": 10}
N = 4096                        # patterns at once: one Python integer for each signal
ONE = (1 << N) - 1


def equal_registers(path, codes=(), rounds=1500, quiet=60, seed=1):
    mods = json.load(open(path))["modules"]
    m = next(x for x in mods.values() if int(x.get("attributes", {}).get("top", 0)))
    ids = {}
    num = lambda b: 0 if b in ("0", "x", "z") else 1 if b == "1" else ids.setdefault(b, len(ids) + 2)
    gates, flops, boxes = {}, [], 0
    for c in m["cells"].values():
        t, p = c["type"], c["connections"]
        if t in KIND:
            gates[num(p["Y"][0])] = (KIND[t], num(p["A"][0]), num(p["B"][0]) if "B" in p else 0, num(p["S"][0]) if "S" in p else 0)
        elif t in ("$_DFF_P_", "$_DFF_N_"):
            flops.append((num(p["Q"][0]), num(p["D"][0]), None))
        elif re.fullmatch(r"\$_DFF_[PN]{2}[01]_", t):
            flops.append((num(p["Q"][0]), num(p["D"][0]), (num(p["R"][0]), t[7] == "P", t[8] == "1")))
        else:
            boxes += 1          # its outputs take random values
    order, mark = [], {}
    for g in gates:                # inputs before outputs
        stack = [(g, 0)]
        while stack:
            x, done = stack.pop()
            if done:
                order.append((x, *gates[x])); mark[x] = 2
            elif x in gates and x not in mark:
                mark[x] = 1
                stack.append((x, 1))
                k, a, b, sel = gates[x]
                stack += [(y, 0) for y in (a, b, sel) if y in gates and y not in mark]
    made = set(gates) | {f[0] for f in flops}
    ports = {n: [num(b) for b in p["bits"]] for n, p in m["ports"].items() if p["direction"] == "input"}
    free = [x for x in range(2, len(ids) + 2) if x not in made]
    rng = random.Random(seed)
    rand = lambda: rng.getrandbits(N)
    names = collections.defaultdict(list)
    for n, v in m["netnames"].items():
        if not v["hide_name"]:
            for i, b in enumerate(v["bits"]):
                if b in ids:
                    names[ids[b]].append(f"{n}[{i}]" if len(v["bits"]) > 1 else n)
    low = [x for x in ports if re.fullmatch(r"\\?(\w*rst_n|session_n|lrst)", x)]
    high = [x for x in ports if re.fullmatch(r"(\w*clear\w*|wipe\w*|flush\w*|zeroize|abort\w*)", x)]
    V = [0] * (len(ids) + 2)
    V[1] = ONE

    def step(state, reset):
        for x in free:
            V[x] = rand()
        for n in low:
            V[ports[n][0]] = 0 if reset else rand() | rand() | rand() | rand()
        for n in high:
            for x in ports[n]:
                V[x] = ONE if reset else rand() & rand() & rand() & rand()
        for (q, d, r), x in zip(flops, state):
            V[q] = x
        for y, k, a, b, sel in order:
            if k == 0: V[y] = V[a] & V[b]
            elif k == 1: V[y] = V[a] | V[b]
            elif k == 2: V[y] = V[a] ^ V[b]
            elif k == 3: V[y] = V[a] ^ ONE
            elif k == 4: V[y] = (V[a] & ~V[sel]) | (V[b] & V[sel])
            elif k == 5: V[y] = ONE ^ (V[a] & V[b])
            elif k == 6: V[y] = ONE ^ (V[a] | V[b])
            elif k == 7: V[y] = ONE ^ V[a] ^ V[b]
            elif k == 8: V[y] = V[a] & (ONE ^ V[b])
            elif k == 9: V[y] = V[a] | (ONE ^ V[b])
            else: V[y] = V[a]
        out = []
        for q, d, r in flops:
            x = V[d]
            if r:
                on = V[r[0]] if r[1] else V[r[0]] ^ ONE
                x = (x | on) if r[2] else x & ~on
            out.append(x)
        return out
    state = [rand() for _ in flops]
    for _ in range(40):
        state = step(state, True)
    flip = [ONE if x == ONE else 0 for x in state]
    group = [0 if x in (0, ONE) else 1 for x in state]
    for i, (q, _, _) in enumerate(flops):          # a code must be able to take its values, so its bits start alone
        if any(re.sub(r"(\[\d+\])+$", "", n) in codes for n in names[q]):
            group[i] = 2 + i
    table = {}
    group = [table.setdefault(g, len(table)) for g in group]
    calm = 0
    for r in range(rounds):
        one = [(rand(), rand() & rand() & rand(), rand() | rand())[r % 3] for _ in range(max(group, default=0) + 1)]
        new = step([one[g] ^ f for g, f in zip(group, flip)], False)
        table = {}
        now = [table.setdefault((g, x ^ f), len(table)) for g, x, f in zip(group, new, flip)]
        if len(table) == len(one):
            calm += 1
        else:
            calm = 0
        group = now
        if calm >= quiet:
            break
    groups = collections.defaultdict(list)
    for i, g in enumerate(group):
        groups[g].append(("~" if flip[i] else "") + min(names.get(flops[i][0], ["?"]), key=lambda x: (x.count("."), len(x), x)))
    return [sorted(g) for g in groups.values() if len(g) > 1], len(flops), boxes, calm >= quiet or len(groups) == len(flops)
