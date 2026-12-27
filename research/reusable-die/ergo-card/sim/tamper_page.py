#!/usr/bin/env python3
"""One page with other contents under a valid seal (test key only).
  tamper_page.py RANKDIR/dieR.sealed RANK LANE INDEX  -> writes dieR.sealed.tampered beside it"""
import shutil, sys
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
p, R, LANE, INDEX = sys.argv[1], *map(int, sys.argv[2:5]); PAGE = 68
man = {l.split()[0]: l.split()[1] for l in open(p.replace(".sealed", ".manifest")) if len(l.split()) == 2}
assert "master = the demo key a0..bf" in open(p.replace(".sealed", ".manifest")).read()
regs = [l.split() for l in open(p + ".idx") if not l.startswith("#")]
base, npages, first, name = next(r for r in regs if int(r[0]) <= INDEX < int(r[0]) + int(r[1]))
rec, size = int(first) + LANE * int(npages) + INDEX - int(base), PAGE * 64 + 16
page = (R << 29 | LANE << 22 | INDEX).to_bytes(4, "big")
aad = b"NDIE-IMMUTABLE-PAGE-v1\0" + bytes.fromhex(man["MODEL"]) + bytes.fromhex(man["LAYOUT"]) + b"\0" * 8 + page
g, iv, out = AESGCM(bytes.fromhex(man["lane_key"])), b"\0" * 8 + page, p + ".tampered"
shutil.copyfile(p, out)
with open(out, "r+b") as f:
    f.seek(rec * size); plain = g.decrypt(iv, f.read(size), aad)
    bad = bytes([plain[0] ^ 1]) + plain[1:]
    f.seek(rec * size); f.write(g.encrypt(iv, bad, aad))
    f.flush(); f.seek(rec * size); assert g.decrypt(iv, f.read(size), aad) == bad
print("TAMPER OK region %s rank %d lane %d page %d record %d: one plaintext bit inverted, seal valid" % (name, R, LANE, INDEX, rec))
