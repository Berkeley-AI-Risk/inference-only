#!/usr/bin/env python3
"""Write a K/V record image for tb_kv.cpp, sealed by the independent pyca/cryptography model.

The GCM records are sealed with ../src/base-gcm/peer_gcm.py (a byte copy of
../../peer-gcm/src-gcm/integrated/kv/peer_gcm.py): nonce record_nonce(generation, tape_rank, layer,
position), header (AAD) struct.pack("<4I", generation, layer, tape_rank, position), 576-byte record
{header, 0^16} || ciphertext(512) || {tag, 0^16}. The HMAC control arm uses header || 0^16 ||
payload || HMAC-SHA256(key, b"kv" || header || payload).

Image layout (little-endian u32 fields, then raw bytes):
  magic 'KVIM', N, layer, tape_rank, generation, arm (0 GCM, 1 HMAC), key[32]
  plaintext[N][512]                   current layer
  record[N][576]                      current generation and layer, every position (N-1 is the
                                      append; the bench writes its own and checks it)
  stale[N][576]                       generation-1, same layer
  other_layer[N][576]                 current generation, layer+1
  other_plain[N][512]                 plaintexts of other_layer
Usage: gen_image.py OUT N --layer L --rank R --tape T --generation G --seed S [--hmac] [--bf16]
"""
import argparse, hmac, os, random, struct, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cryptography.hazmat.primitives.ciphers.aead import AESGCM  # noqa: E402
import peer_gcm  # noqa: E402


def header(generation, layer, tape_rank, position):
    return struct.pack("<4I", generation, layer, tape_rank, position)


def seal_gcm(key, generation, layer, tape_rank, position, plain):
    h = header(generation, layer, tape_rank, position)
    nonce = peer_gcm.record_nonce(generation, tape_rank, layer, position)
    sealed = AESGCM(key).encrypt(nonce, plain, h)
    rec = h + bytes(16) + sealed[:512] + sealed[512:] + bytes(16)
    assert len(rec) == 576
    assert peer_gcm.open_record(key, h, rec, generation, tape_rank, layer, position) == plain
    return rec


def seal_hmac(key, generation, layer, tape_rank, position, plain):
    h = header(generation, layer, tape_rank, position)
    return h + bytes(16) + plain + hmac.digest(key, b"kv" + h + plain, "sha256")


def bf16_payload(rng):
    """256 BF16 Key then Value coordinates of moderate size, little-endian, as the attention bus uses."""
    out = bytearray()
    for _ in range(256):
        sign = rng.getrandbits(1) << 15
        exponent = rng.randint(120, 127)  # about 2^-7 .. 1
        out += struct.pack("<H", sign | (exponent << 7) | rng.getrandbits(7))
    return bytes(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out"); ap.add_argument("n", type=int)
    ap.add_argument("--layer", type=int, default=3); ap.add_argument("--rank", type=int, default=5)
    ap.add_argument("--tape", type=int, default=0); ap.add_argument("--rank-bits", type=int, default=3)
    ap.add_argument("--generation", type=int, default=0x1234567)
    ap.add_argument("--seed", type=int, default=1); ap.add_argument("--hmac", action="store_true")
    ap.add_argument("--bf16", action="store_true")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    key = bytes(rng.getrandbits(8) for _ in range(32))
    tape_rank = (a.tape << a.rank_bits) | a.rank
    seal = seal_hmac if a.hmac else seal_gcm
    payload = (lambda: bf16_payload(rng)) if a.bf16 else (lambda: bytes(rng.getrandbits(8) for _ in range(512)))
    plains = [payload() for _ in range(a.n)]
    other = [payload() for _ in range(a.n)]
    with open(a.out, "wb") as f:
        f.write(b"KVIM" + struct.pack("<5I", a.n, a.layer, tape_rank, a.generation, int(a.hmac)) + key)
        for p in plains: f.write(p)
        for i, p in enumerate(plains): f.write(seal(key, a.generation, a.layer, tape_rank, i, p))
        for i, p in enumerate(plains): f.write(seal(key, a.generation - 1, a.layer, tape_rank, i, p))
        for i, p in enumerate(other): f.write(seal(key, a.generation, a.layer + 1, tape_rank, i, p))
        for p in other: f.write(p)


if __name__ == "__main__":
    main()
