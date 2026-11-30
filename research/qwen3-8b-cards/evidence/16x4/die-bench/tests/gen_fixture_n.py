"""Neighbour fixtures for the die-level bench (internal review), from ref/lka_ref.py only.

The die under test is card_rank's single die: physical position 0, rank 0 of an eight-die card,
LINK_EMULATION=1, so its identity is the published emulation identity of position 0 and its DRBG
is seeded with the bind-time peer_key word at every handshake (reset only at the start of a run).
The absent neighbours are position 1 (UP, role R of link 0-1, heard on rx lane 1) and position 7
(DOWN, role F of link 7-0, heard on rx lane 0). Their nonces and ephemerals come from a bench
generator labelled "LKA1 die bench neighbour". Each neighbour's keys are computed from its own
side (derive as role R / role F with its own static key) and must agree with the die's side.

Per session s the fixture holds 20 words, in this order:
  0..3   die tx lane 0: HELLO hdr, n, E, CONFIRM (port 0, UP)
  4..7   die tx lane 1: HELLO hdr, n, E, CONFIRM (port 1, DOWN)
  8..11  bench rx lane 0 (from DOWN neighbour): HELLO hdr, n, E, CONFIRM
  12..15 bench rx lane 1 (from UP neighbour):   HELLO hdr, n, E, CONFIRM
  16..19 masters: tx lane 0, tx lane 1, rx lane 0, rx lane 1
usage: gen_fixture.py SESSIONS OUT.hex [MATERIAL_HEX]
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent / "ref"))   # 16x4 copy: lka_ref.py of rtl-r3, copied to ref/
import lka_ref as R

import os
N = int(os.environ.get("LKA_N", "8"))   # 16x4 copy: the card's die count (CARD_RANKS); the r3 original has N = 8


def main():
    sessions, out = int(sys.argv[1]), Path(sys.argv[2])
    material = int(sys.argv[3], 16) if len(sys.argv) > 3 else 0x1020304050607080
    me = R.emulation_identity(N, 0)
    die = R.Die(me["die_id"], me["static_sk"], me["peer_ids"], me["peer_pks"], me["psks"], N)
    nb = {p: R.emulation_identity(N, p) for p in (1, N - 1)}
    words, seen = [], set()
    for s in range(sessions):
        hello = die.begin(0, [material, me["entropy_label"]])   # r3: emulation SEED mixes the seed label
        nbf = {}
        for pos, role, rank in ((1, R.ROLE_R, 1), (N - 1, R.ROLE_F, N - 1)):
            g = R.Drbg(); g.seed([R.label("LKA1 die bench neighbour"), pos, s])
            n, e = g.gen(), g.gen()
            nbf[pos] = dict(hdr=R.header(role, rank, N, nb[pos]["die_id"]), n=n, e=e, E=R.public(e))
        up, dn = nbf[1], nbf[N - 1]
        links = die.finish([[up["hdr"], up["n"], up["E"]], [dn["hdr"], dn["n"], dn["E"]]])
        # Independent check from each neighbour's own side.
        u = R.derive(R.ROLE_R, up, dict(hdr=hello[0][0], n=hello[0][1], E=hello[0][2]),
                     nb[1]["static_sk"], nb[1]["static_pk"], nb[1]["peer_pks"][1], nb[1]["psks"][1])
        d = R.derive(R.ROLE_F, dn, dict(hdr=hello[1][0], n=hello[1][1], E=hello[1][2]),
                     nb[N - 1]["static_sk"], nb[N - 1]["static_pk"], nb[N - 1]["peer_pks"][0], nb[N - 1]["psks"][0])
        for mine, theirs in ((links[0], u), (links[1], d)):
            assert all(mine[k] == theirs[k] for k in ("f2r", "r2f", "conf_f", "conf_r")), "neighbour disagrees"
        m = die.masters()
        sess = (hello[0] + [links[0]["confirm_out"]] + hello[1] + [links[1]["confirm_out"]] +
                [dn["hdr"], dn["n"], dn["E"], links[1]["confirm_in"]] +
                [up["hdr"], up["n"], up["E"], links[0]["confirm_in"]] +
                [m[0][0], m[1][0], m[0][1], m[1][1]])
        for v in sess[16:]:
            assert v not in seen, "a master repeats across sessions"
            seen.add(v)
        words += sess
        print("session %d: die nonce UP %064x... masters tx0 %016x.. tx1 %016x.." % (s, hello[0][1], m[0][0] >> 192, m[1][0] >> 192))
    out.write_text("".join("%064x\n" % w for w in words))
    print("wrote %d sessions (%d words) to %s" % (sessions, len(words), out))


if __name__ == "__main__":
    main()
