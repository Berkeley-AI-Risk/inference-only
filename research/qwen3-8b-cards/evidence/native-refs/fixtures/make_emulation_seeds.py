#!/usr/bin/env python3
"""Canonical RC2 emulation seeds (CHECKLIST row 45), from published labels only.

Each seed is SHA-256 of an ASCII label with no newline, read as a big-endian 256-bit number. The labels
are the ones the 8x8 card harnesses use (`test_group.cpp`, `test_group_arms.cpp` in
analysis/release-card-k3, posted on internal review):
  kv_entropy_seed_emulation of rank r = SHA-256("LKA1 emulation host kv seed r/8"),  r = 0..7
  peer_key (all ranks)                = SHA-256("LKA1 emulation host peer seed 8")
The die mixes peer_key with its own RTL label SHA-256("LKA1 emulation entropy seed p/N")
(link_emulation_identity.svh); that label is listed for reference and is not a host input.

The single-die native references (card_rank, RANK=0, LINK_POSITION=0) use rank 0's kv seed and the
peer seed. `words_lsb_first` is the card harness packing: word i is bits 32*i+31:32*i.

usage: make_emulation_seeds.py [OUT_JSON] [--check TEST_GROUP_CPP ...]
  --check verifies that each file's LABELLED_RECORD_SEED / LABELLED_PEER_SEED arrays equal these words.
"""
import hashlib
import json
import re
import sys

RANKS = 8
KV_LABEL = "LKA1 emulation host kv seed {r}/{n}"
PEER_LABEL = "LKA1 emulation host peer seed {n}"
DIE_LABEL = "LKA1 emulation entropy seed {p}/{n}"


def seed(label):
    d = hashlib.sha256(label.encode("ascii")).digest()
    v = int.from_bytes(d, "big")
    return {
        "label": label,
        "value_hex": d.hex(),
        "words_lsb_first": ["0x%08x" % ((v >> (32 * i)) & 0xFFFFFFFF) for i in range(8)],
        "value_file_sha256": hashlib.sha256(d).hexdigest(),
    }


def build():
    kv = [seed(KV_LABEL.format(r=r, n=RANKS)) for r in range(RANKS)]
    peer = seed(PEER_LABEL.format(n=RANKS))
    return {
        "schema": "rc2-emulation-seeds/1",
        "derivation": "SHA-256(label as ASCII, no newline), read as a big-endian 256-bit number",
        "value_file_sha256": "sha256 of the 32-byte digest (big-endian value)",
        "ranks": RANKS,
        "kv_entropy_seed_emulation": kv,
        "peer_key": peer,
        "single_die_native_refs": {
            "kv_entropy_seed_emulation": kv[0]["value_hex"],
            "peer_key": peer["value_hex"],
            "note": "card_rank RANK=0, LINK_POSITION=0; analysis/rc2-native-refs labelled set",
        },
        "die_side_labels_reference_only": [DIE_LABEL.format(p=p, n=RANKS) for p in range(RANKS)],
    }


def check(doc, path):
    text = open(path, encoding="utf-8").read()

    def arr(name):
        m = re.search(name + r"\[\d+\]\s*=\s*\{([^}]*)\}", text)
        if not m:
            raise SystemExit("%s: %s not found" % (path, name))
        return [int(x.strip().rstrip("uU"), 16) for x in m.group(1).split(",") if x.strip()]

    want_kv = [int(w, 16) for s in doc["kv_entropy_seed_emulation"] for w in s["words_lsb_first"]]
    want_peer = [int(w, 16) for w in doc["peer_key"]["words_lsb_first"]]
    ok = arr("LABELLED_RECORD_SEED") == want_kv and arr("LABELLED_PEER_SEED") == want_peer
    print("%s %s (72 words)" % ("MATCH" if ok else "DIFFER", path))
    return ok


def main(argv):
    out = None
    checks = []
    i = 0
    while i < len(argv):
        if argv[i] == "--check":
            checks.append(argv[i + 1])
            i += 2
        else:
            out = argv[i]
            i += 1
    doc = build()
    text = json.dumps(doc, indent=1) + "\n"
    if out:
        with open(out, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    if checks and not all([check(doc, p) for p in checks]):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
