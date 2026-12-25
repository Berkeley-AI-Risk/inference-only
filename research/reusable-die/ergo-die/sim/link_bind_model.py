#!/usr/bin/env python3
"""Reference model of the die-link share binding: rtl/link_bind_hash.sv and rtl/link_share_bind.sv.

The hash is a sponge over Keccak-p[1600, 12 rounds] (the permutation of TurboSHAKE, RFC 9861: the last 12 rounds
of Keccak-f[1600]). Rate 1,088 bits = 17 lanes, capacity 512 bits, as TurboSHAKE256, but with its own block
format, so it is NOT byte-compatible with TurboSHAKE256:

  a message is a kind (8 bits) and a whole number of blocks of FOUR 256-bit words;
  block lanes 0..15 = the four words, word k in lanes 4k..4k+3, lane 4k+j = bits 64j+63..64j of word k;
  lane 16 (the control lane) = (kind << 8) | (last << 3) | 4, last = 1 on the final block of the message;
  absorb = XOR the 17 lanes into the state (which starts at zero), then the 12 rounds;
  the digest is lanes 0..3 after the last block (lane j = bits 64j+63..64j of the 256-bit digest).

Messages shorter than a multiple of four words are filled with zero words; every message starts with a header
word (or has a fixed length), so the filling is unambiguous.

    link_bind_model.py --selftest     checks keccak_p against hashlib (24 rounds: SHA3-256) and TurboSHAKE128 (12)
    link_bind_model.py --kat N SEED   prints N random sponge vectors for the RTL unit test (tb_link_bind_hash.cpp)
    link_bind_model.py --bindkat N SEED   prints N random vectors of each binding message (root, chain, token) for
                                      the check of the C++ copy, sim/link_bind_model.h (tb_link_bind_hash.cpp, mode model)
"""
import hashlib, random, sys

M64 = (1 << 64) - 1
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]  # index x + 5y


def rol(v, n):
    n %= 64
    return ((v << n) | (v >> (64 - n))) & M64 if n else v


def keccak_round(a, rc):
    c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
    d = [c[(x + 4) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
    a = [a[i] ^ d[i % 5] for i in range(25)]
    b = [0] * 25
    for x in range(5):
        for y in range(5):
            b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], ROT[x + 5 * y])
    a = [b[i] ^ ((~b[(i % 5 + 1) % 5 + 5 * (i // 5)]) & M64 & b[(i % 5 + 2) % 5 + 5 * (i // 5)]) for i in range(25)]
    a[0] ^= rc
    return a


def keccak_p(a, rounds):
    for r in range(24 - rounds, 24):
        a = keccak_round(a, RC[r])
    return a


def sponge_bytes(msg, rate, suffix, rounds, outlen):
    """Byte-oriented sponge (SHA-3 / TurboSHAKE padding), for the self-test only."""
    a = [0] * 25
    m = bytearray(msg) + bytes([suffix])
    while len(m) % rate:
        m.append(0)
    m[-1] ^= 0x80
    for off in range(0, len(m), rate):
        for i in range(rate // 8):
            a[i] ^= int.from_bytes(m[off + 8 * i: off + 8 * i + 8], "little")
        a = keccak_p(a, rounds)
    out = b""
    while len(out) < outlen:
        out += b"".join(a[i].to_bytes(8, "little") for i in range(rate // 8))
        if len(out) < outlen:
            a = keccak_p(a, rounds)
    return out[:outlen]


MASK256 = (1 << 256) - 1


def bind_hash(kind, words):
    """The link-bind sponge: kind 0..255, words = list of 256-bit integers. Returns the 256-bit digest."""
    w = list(words)
    assert w, "a message has at least one word"
    while len(w) % 4:
        w.append(0)
    a = [0] * 25
    for off in range(0, len(w), 4):
        last = off + 4 == len(w)
        for k in range(4):
            for j in range(4):
                a[4 * k + j] ^= (w[off + k] >> (64 * j)) & M64
        a[16] ^= (kind << 8) | (int(last) << 3) | 4
        a = keccak_p(a, 12)
    return a[0] | (a[1] << 64) | (a[2] << 128) | (a[3] << 192)


# ---- the binding's messages (rtl/link_share_bind.sv) ----
MAGIC = int.from_bytes(b"LINK-SHARE-BIND1", "big")          # 128 bits
K_LEAF, K_ROOT, K_CHAIN, K_TOKEN = 1, 2, 3, 5


def header(kind, lane, origin, ctx):
    """ctx = dict(generation (32 bits), position (16), layer, stage, words)."""
    return ((MAGIC << 128) | (kind << 88) | (lane << 80) | (origin << 72) | (ctx["words"] << 64) | (ctx["stage"] << 56) |
            (ctx["layer"] << 48) | (ctx["position"] << 32) | ctx["generation"])


def halves(words_list, nwords):
    """The two halves of an origin's share as the link carries them: `half` words each, zero past the count."""
    half = (nwords + 1) // 2
    w = list(words_list[:nwords]) + [0] * (2 * half - nwords)
    return w[:half], w[half:2 * half]


def leaf(lane, origin, ctx, half_words):
    return bind_hash(K_LEAF, [header(K_LEAF, lane, origin, ctx)] + list(half_words))


def root(origin, ctx, chain, share):
    h0, h1 = halves(share, ctx["words"])
    return bind_hash(K_ROOT, [header(K_ROOT, 0, origin, ctx), chain, leaf(0, origin, ctx, h0), leaf(1, origin, ctx, h1)])


def chain_next(roots):
    assert len(roots) == 8
    return bind_hash(K_CHAIN, roots)


def chain_token(chain, token):
    return bind_hash(K_TOKEN, [chain, token & 0xFFFFFFFF])


def selftest():
    ok = True
    for n in (0, 1, 135, 136, 137, 300):
        m = bytes((7 * i + n) & 0xFF for i in range(n))
        ok &= sponge_bytes(m, 136, 0x06, 24, 32) == hashlib.sha3_256(m).digest()
        ok &= sponge_bytes(m, 168, 0x1F, 24, 48) == hashlib.shake_128(m).digest(48)
    print("keccak_p, 24 rounds, against hashlib SHA3-256 and SHAKE128 (6 lengths):", "PASS" if ok else "FAIL")
    # TurboSHAKE128 (RFC 9861), M = empty, D = 0x1F, 32 bytes
    want = bytes.fromhex("1E415F1C5983AFF2169217277D17BB538CD945A397DDEC541F1CE41AF2C1B74C")
    got = sponge_bytes(b"", 168, 0x1F, 12, 32)
    t = got == want
    print("keccak_p, 12 rounds, TurboSHAKE128(empty, D=1F) first 32 bytes:", "PASS" if t else "FAIL (%s)" % got.hex())
    return ok and t


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        sys.exit(0 if selftest() else 1)
    if len(sys.argv) > 3 and sys.argv[1] == "--kat":
        rnd = random.Random(int(sys.argv[3]))
        for _ in range(int(sys.argv[2])):
            kind = rnd.randrange(256)
            n = rnd.choice([1, 2, 3, 4, 4, 5, 8, 9, 12, 33])
            w = [rnd.getrandbits(256) for _ in range(n)]
            print(kind, n, " ".join("%064x" % x for x in w), "%064x" % bind_hash(kind, w))
        return
    if len(sys.argv) > 3 and sys.argv[1] == "--bindkat":
        rnd = random.Random(int(sys.argv[3]))
        h = lambda x: "%064x" % x
        for _ in range(int(sys.argv[2])):
            ctx = dict(generation=rnd.getrandbits(32), position=rnd.getrandbits(16), layer=rnd.randrange(256),
                       stage=rnd.randrange(256), words=rnd.choice([1, 2, 3, 4, 5, 7, 8, 16, 33, 64, 65, 127, 128]))
            origin = rnd.randrange(8); chain = rnd.getrandbits(256)
            share = [rnd.getrandbits(256) for _ in range(ctx["words"])]
            print("R", origin, ctx["generation"], ctx["position"], ctx["layer"], ctx["stage"], ctx["words"], h(chain),
                  " ".join(h(x) for x in share), h(root(origin, ctx, chain, share)))
            roots = [rnd.getrandbits(256) for _ in range(8)]
            print("C", " ".join(h(x) for x in roots), h(chain_next(roots)))
            tok = rnd.getrandbits(32)
            print("T", h(chain), tok, h(chain_token(chain, tok)))
        return
    print(__doc__)


if __name__ == "__main__":
    main()
