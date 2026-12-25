#!/usr/bin/env python3
"""LAYOUT of an Ergo die build: the digest rtl/ergo_layout_bind.sv recomputes on the die.

  python3 layout_id.py SCHED_HEX --kv-lo N --kv-hi N --ctx-max N [--page 68] [--lanes 128]
      [--root-check 1] [--expert-hide 0] [--hash-share 1] --root-pages N [--root-split -1] [--root-hi-base 0]
      [--hide-gap 12288] [--rpb 1024] [--verify-buffer 1]
prints 64 hex digits. SCHED_HEX is sim/sched_rom.py's file (one 44-bit word per line). Numbers may be 0x...
The definition is in the header of rtl/ergo_layout_bind.sv ("ERGO-LAYOUT-v3"): the switches are the die build's
parameters of the same names (LAYOUT_BIND is 1: the binding exists only then). The die hashes the registers its
schedule words loaded, so a word whose data the register cannot hold, or a word with no register, would never
match: such a schedule is refused here.
"""
import argparse, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import page_roots as pr

# ergo_token_seq's registers (rtl/ergo_die.sv): data bits each field keeps (fields 0-7 per role, 8-30 constants)
REG_BITS = {0: 32, 1: 32, 2: 16, 3: 16, 4: 8, 5: 3, 6: 3, 7: 8, 22: 1}
REG_BITS.update({f: 32 for f in range(8, 31) if f != 22})


def check_words(words):
    for i, w in enumerate(words):
        if w >> 42:
            sys.exit("schedule word %d: bits 43:42 are not zero" % i)
        f, d = (w >> 37) & 31, w & 0xFFFFFFFF
        bits = REG_BITS.get(f, 0)
        if d >> bits:
            sys.exit("schedule word %d: field %d holds %d bits, data 0x%x does not fit (the die would read back another value)" % (i, f, bits, d))


def layout_id(words, kv_lo, kv_hi, ctx_max, page=68, lanes=128, root_check=1, expert_hide=0, hash_share=1,
              root_pages=0, root_split=-1, root_hi_base=0, hide_gap=12288, rpb=1024, verify_buffer=1):
    check_words(words)
    split = root_pages if root_split < 0 else root_split
    msg = b"ERGO-LAYOUT-v3\0" + bytes([verify_buffer]) + b"".join(int(v).to_bytes(4, "big") for v in (kv_lo, kv_hi, ctx_max, page, lanes, len(words)))
    msg += bytes([root_check, 1, expert_hide, hash_share])
    msg += b"".join(int(v).to_bytes(4, "big") for v in (root_pages, split, root_hi_base, hide_gap, rpb))
    assert len(msg) == 64
    msg += b"".join(int(w).to_bytes(8, "big") for w in words)
    msg += b"\0" * (-len(msg) % 64)
    s = pr._iv(1)
    for i in range(0, len(msg), 64):
        s = pr.compress(s, pr._words(np.frombuffer(msg[i:i + 64], dtype=np.uint8).reshape(1, 64)))
    return pr.digest_bytes(s).hex()


def read_sched(path):
    return [int(l.split()[0], 16) for l in open(path) if l.strip() and not l.startswith("//")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sched")
    n = lambda v: int(v, 0)
    ap.add_argument("--kv-lo", type=n, required=True); ap.add_argument("--kv-hi", type=n, required=True)
    ap.add_argument("--ctx-max", type=n, required=True)
    ap.add_argument("--page", type=n, default=68); ap.add_argument("--lanes", type=n, default=128)
    ap.add_argument("--root-check", type=n, default=1); ap.add_argument("--expert-hide", type=n, default=0)
    ap.add_argument("--hash-share", type=n, default=1); ap.add_argument("--root-pages", type=n, required=True)
    ap.add_argument("--root-split", type=n, default=-1); ap.add_argument("--root-hi-base", type=n, default=0)
    ap.add_argument("--hide-gap", type=n, default=12288); ap.add_argument("--rpb", type=n, default=1024)
    ap.add_argument("--verify-buffer", type=n, default=1)
    a = ap.parse_args()
    print(layout_id(read_sched(a.sched), a.kv_lo, a.kv_hi, a.ctx_max, a.page, a.lanes, a.root_check, a.expert_hide,
                    a.hash_share, a.root_pages, a.root_split, a.root_hi_base, a.hide_gap, a.rpb, a.verify_buffer))


if __name__ == "__main__":
    main()
