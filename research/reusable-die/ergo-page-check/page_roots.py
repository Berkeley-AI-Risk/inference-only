"""Fixed-shape plaintext roots using SHA-256 compression without length padding.

Each 64-byte beat is reversed into SHA message order. Eight strands of
floor(j*68/8) through floor((j+1)*68/8)-1 beats feed a header and four
strand pairs. Slice roots commit to the page roots in lane order.
"""
import numpy as np

K = np.array([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2], dtype=np.uint32)
IV = np.array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
              dtype=np.uint32)
PAGE_DOMAIN = b"ERGO-PAGE-ROOT-1"
SLICE_DOMAIN = b"ERGO-SLICE-ROOT1"
STRANDS = 8


def _rotr(x, n):
    return (x >> np.uint32(n)) | (x << np.uint32(32 - n))


def compress(state, block):
    """state uint32 [n, 8], block uint32 [n, 16] (message words in order) -> the next chaining values [n, 8]."""
    w = [block[:, i].copy() for i in range(16)]
    a, b, c, d, e, f, g, h = (state[:, i].copy() for i in range(8))
    for t in range(64):
        if t >= 16:
            s0 = _rotr(w[t - 15], 7) ^ _rotr(w[t - 15], 18) ^ (w[t - 15] >> np.uint32(3))
            s1 = _rotr(w[t - 2], 17) ^ _rotr(w[t - 2], 19) ^ (w[t - 2] >> np.uint32(10))
            w.append(w[t - 16] + s0 + w[t - 7] + s1)
        t1 = h + (_rotr(e, 6) ^ _rotr(e, 11) ^ _rotr(e, 25)) + ((e & f) ^ (~e & g)) + K[t] + w[t]
        t2 = (_rotr(a, 2) ^ _rotr(a, 13) ^ _rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))
        h, g, f, e, d, c, b, a = g, f, e, d + t1, c, b, a, t1 + t2
    return state + np.stack([a, b, c, d, e, f, g, h], axis=1)


def _iv(n):
    return np.broadcast_to(IV, (n, 8)).copy()


def _words(b):
    """bytes-like [n, 64] in SHA message order -> uint32 [n, 16]."""
    return np.ascontiguousarray(b).view(">u4").astype(np.uint32).reshape(-1, 16)


def strand_starts(leaves, strands):
    return [(j * leaves) // strands for j in range(strands + 1)]


def tree(leaf_blocks, header, strands):
    """leaf_blocks uint32 [n, LEAVES, 16], header uint32 [n, 16] -> roots uint32 [n, 8] (the shape in the docstring)."""
    n, leaves, _ = leaf_blocks.shape
    st = strand_starts(leaves, strands)
    digs = []
    for j in range(strands):
        s = _iv(n)
        for i in range(st[j], st[j + 1]):
            s = compress(s, leaf_blocks[:, i, :])
        digs.append(s)
    if strands % 2:
        digs.append(np.zeros((n, 8), dtype=np.uint32))
    r = compress(_iv(n), header)
    for m in range(0, len(digs), 2):
        r = compress(r, np.concatenate([digs[m], digs[m + 1]], axis=1))
    return r


def page_header(page_numbers, page_beats, blind=b"\0" * 32):
    n = len(page_numbers)
    h = np.zeros((n, 16), dtype=np.uint32)
    h[:, 0:4] = np.frombuffer(PAGE_DOMAIN, dtype=">u4").astype(np.uint32)
    h[:, 4] = page_beats
    h[:, 5] = np.asarray(page_numbers, dtype=np.uint32)
    h[:, 8:16] = np.frombuffer(blind, dtype=">u4").astype(np.uint32)
    return h


def page_roots(pages, page_numbers, blind=b"\0" * 32):
    """pages uint8 [n, PAGE * 64] (beats in order, each as stored: little endian) -> uint32 [n, 8]."""
    n = pages.shape[0]
    pb = pages.shape[1] // 64
    beats = pages.reshape(n, pb, 64)[:, :, ::-1]                     # each beat's bytes reversed: SHA message order
    blocks = _words(beats.reshape(n * pb, 64)).reshape(n, pb, 16)
    return tree(blocks, page_header(page_numbers, pb, blind), STRANDS)


def slice_header(rank, p, lanes):
    n = len(p)
    h = np.zeros((n, 16), dtype=np.uint32)
    h[:, 0:4] = np.frombuffer(SLICE_DOMAIN, dtype=">u4").astype(np.uint32)
    h[:, 4] = lanes
    h[:, 5] = (np.uint32(rank) << np.uint32(29)) | np.asarray(p, dtype=np.uint32)
    return h


def slice_roots(roots, rank, p):
    """roots uint32 [n, N, 8] (lane order) -> uint32 [n, 8]."""
    n, lanes, _ = roots.shape
    lv = max(1, lanes // 2)
    r = roots
    if lanes % 2:
        r = np.concatenate([roots, np.zeros((n, 1, 8), dtype=np.uint32)], axis=1)
    blocks = r.reshape(n, lv, 16)
    return tree(blocks, slice_header(rank, p, lanes), max(1, lv // 8))


def digest_bytes(x):
    return x.astype(">u4").tobytes()
