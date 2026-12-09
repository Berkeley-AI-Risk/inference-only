#!/usr/bin/env python3
"""The die top's build-time schedule ROM from a revision 3 token_shapes.py configuration (revision 3, the design team).

  python3 -B sched_rom.py run.cfg > sched.hex      # prints on stderr: -GSCHED_WORDS=<n> -GKV_LO=<a> -GKV_HI=<b>

One 44-bit word per line, {2'b0, field[4:0], role[4:0], data[31:0]}: per role fields 0-7 (offset, beats, rows, row
beats, passes, scale beats, kind, common-mode weight), then the layout constants 8-30 in the order of
ergo_token_seq's cfg_field case. Constant 23 (pos0, the position of the first step) is 0 unless the configuration
says otherwise: the die starts a session at position 0. The K/V write fence is a parameter of the die top, not a
ROM word, so a wrong ROM cannot move it.
"""
import sys

roles, top, par = {}, {}, {}
for line in open(sys.argv[1]):
    f = line.split()
    if not f or f[0].startswith("#"):
        continue
    if f[0] == "param":
        par[f[1]] = f[2] if len(f) > 2 else ""
    elif f[0] == "role":
        roles[int(f[1])] = [int(x) for x in f[3:11]]           # off beats rows rb rep sb kind cmw
    elif len(f) == 2:
        try:
            top[f[0]] = int(f[1])
        except ValueError:
            pass
for rid, v in roles.items():
    # an empty region would hang the die: the consumer cannot finish a region of no beats (review of the design review, D4)
    assert v[1] > 0 and v[2] > 0 and v[3] > 0 and v[1] >= v[2] * v[3], f"role {rid}: empty or inconsistent region {v}"
words = []
for rid in sorted(roles):
    for field, v in enumerate(roles[rid]):
        words.append((field, rid, v & 0xFF if field == 7 else v))
g = lambda k, d=0: top.get(k, d)
consts = [g("layer_stride"), g("ebase"), g("estride"), g("eregion"), int(par["layers"]), int(par["G"]),
          g("l0_base"), g("moe_base"), g("head_base"), g("emb_base"), int(par["tokens"]), int(par["B"]),
          g("dense_layers", 1), g("l0_stride"), g("glob_all"), int(par.get("pos0", 0)),
          g("lconst_base"), g("econst_base"), g("econst_stride"), g("kv_base"), g("kv_s"), g("kv_d"), g("ctx_max")]
for i, v in enumerate(consts):
    words.append((8 + i, 0, v))
for field, rid, v in words:
    assert 0 <= v < 1 << 32 and field < 32 and rid < 32, (field, rid, v)
    print(f"{(field << 37) | (rid << 32) | v:011x}")
print(f"-GSCHED_WORDS={len(words)} -GKV_LO={g('kv_base')} -GKV_HI={g('kv_hi')}", file=sys.stderr)
