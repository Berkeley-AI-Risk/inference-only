#!/usr/bin/env python3
"""Page roots of an Ergo die image.

The die checks every weight page against the admitted roots before a word of it is used (rtl/ergo_page_audit.sv).
This file is the reference for what is hashed, and the tool that derives the admitted root table from an image.

DEFINITIONS (f = the SHA-256 compression function, IV = the SHA-256 initial value; chain(B0, B1, ..) =
f(.. f(f(IV, B0), B1) ..); no length padding anywhere: every shape below is fixed by build parameters).

  beat block     a 64-byte beat as the 512-bit word the opener gives (bit 0 = bit 0 of the beat's first byte), with
                 SHA-256's first message word in bits [511:480]: the beat's bytes in reverse order.
  page root      r = chain(H, {s0,s1}, {s2,s3}, {s4,s5}, {s6,s7}) with strand digests
                 s_j = chain(beat blocks start_j .. start_{j+1} - 1), start_j = floor(j * PAGE / 8) (8 strands of
                 consecutive beats; 68 beats: 8,9,8,9,8,9,8,9), and the header block
                 H = "ERGO-PAGE-ROOT-1" (16 B) || PAGE (32) || page number (32) || 0^64 || blind (256).
                 page number = {rank[2:0], lane[6:0], page index[21:0]}, the number in the page's GCM IV and AAD.
  slice root     one per page index p, over the N lanes' page roots of that index: with LV = N / 2 pair blocks
                 P_m = {r_2m, r_2m+1} (a missing odd lane is 0^256), G = max(1, LV / 8) groups of consecutive pair
                 blocks, g_k = chain(P of group k), S = chain(Hs, {g0,g1}, {g2,g3}, ..) (a missing last g is 0^256),
                 Hs = "ERGO-SLICE-ROOT1" (16 B) || N (32) || {rank, 7'd0, p} (32) || 0^320.
  admitted table ROOT_PAGES slice roots in blocks of ROOTS_PER_BLOCK, each block hashed as
                 awic_root_block_verifier does (standard SHA-256 of header || roots, sim/gen_controls_vectors.py);
                 the block digests are the die's digest ROM. Entry t is page index t for t < ROOT_SPLIT and page
                 index ROOT_HI_BASE + (t - ROOT_SPLIT) above (the layout has one large hole below the expert
                 regions; `table` finds it). A page index no region of the image covers has the slice root 0^256,
                 which no page can meet.

The roots are hashes of the PLAINTEXT (the lane key depends on the digest ROM, so the ROM cannot depend on the
sealed pages). With blind = 0 the table is a public commitment to the weights: anyone who holds the weights can
check it, and a guessed page can be confirmed against it. A secret blind (delivered like the weight key) removes
that; in this release the die's port for it is tied to zero.

  python3 page_roots.py selftest
  python3 page_roots.py table IMAGE OUT_DIR --rank R --tag MODEL_TAG_HEX [--rpb 1024] [--page 68] [--lanes 128]
        [--blind HEX] [--pages ROOT_PAGES]
      IMAGE, IMAGE.idx: sim/build_image.py's plaintext image. Prints ROOT_PAGES, ROOT_SPLIT and ROOT_HI_BASE (the
      build's parameters of the same names). Writes OUT_DIR/roots.hex (the root blocks' 512-bit
      beats in block order, what the board feeds at admission), OUT_DIR/root-block-digests.hex (the digest ROM),
      OUT_DIR/slice-roots.bin (ROOT_PAGES x 32 B) and OUT_DIR/roots.params (ROOT_PAGES, ROOTS_PER_BLOCK, ...).
"""
import argparse, hashlib, os, sys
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


def root_blocks(table, tag, rpb):
    """table: bytes of ROOT_PAGES x 32 B. Returns (beats: list of 64-byte, digests: list of 32-byte)."""
    pages = len(table) // 32
    blocks = (pages + rpb - 1) // rpb
    beats, digests = [], []
    for b in range(blocks):
        count = rpb if b < blocks - 1 else pages - (blocks - 1) * rpb
        header = bytes.fromhex("415749432d524f4f54532d7631000000") + tag + (0).to_bytes(4, "big") + \
            b.to_bytes(4, "big") + count.to_bytes(4, "big") + rpb.to_bytes(4, "big")
        roots = table[b * rpb * 32:(b * rpb + count) * 32]
        roots += b"\0" * (rpb * 32 - len(roots))
        digests.append(hashlib.sha256(header + roots).digest())
        beats += [roots[64 * k:64 * k + 64] for k in range(rpb // 2)]
    return beats, digests


def image_table(image, rank, page=68, lanes=128, blind=b"\0" * 32, chunk=256, log=None):
    """The slice-root table of a plaintext image (IMAGE, IMAGE.idx). Returns bytes (ROOT_PAGES x 32) and the page count."""
    regs = []
    for line in open(image + ".idx"):
        if not line.strip() or line.startswith("#"):
            continue
        role, name, layer, expert, base, n, off = line.split()
        regs.append((name, int(base), int(n), int(off)))
    top = 0
    for name, base, n, off in regs:
        if base % page:
            sys.exit("region %s base %d not on a page boundary" % (name, base))
        top = max(top, base // page + (n + page - 1) // page)
    table = np.zeros((top, 8), dtype=np.uint32)
    seen = np.zeros(top, dtype=bool)
    img = np.memmap(image, dtype=np.uint8, mode="r")
    served = 0
    for name, base, n, off in regs:
        bp, npg = base // page, (n + page - 1) // page
        reg = img[off:off + lanes * n * 64].reshape(lanes, n * 64)
        for k0 in range(0, npg, chunk):
            k1 = min(npg, k0 + chunk)
            data = np.zeros((lanes, (k1 - k0) * page * 64), dtype=np.uint8)
            have = min(n * 64, k1 * page * 64) - k0 * page * 64
            data[:, :have] = reg[:, k0 * page * 64:k0 * page * 64 + have]
            pg = data.reshape(lanes * (k1 - k0), page * 64)
            idx = np.tile(np.arange(bp + k0, bp + k1, dtype=np.uint32), lanes)
            ln = np.repeat(np.arange(lanes, dtype=np.uint32), k1 - k0)
            nums = (np.uint32(rank) << np.uint32(29)) | (ln << np.uint32(22)) | idx
            r = page_roots(pg, nums, blind).reshape(lanes, k1 - k0, 8).transpose(1, 0, 2)
            s = slice_roots(np.ascontiguousarray(r), rank, np.arange(bp + k0, bp + k1, dtype=np.uint32))
            if seen[bp + k0:bp + k1].any() and not np.array_equal(table[bp + k0:bp + k1][seen[bp + k0:bp + k1]], s[seen[bp + k0:bp + k1]]):
                sys.exit("region %s overlaps an earlier region with other contents" % name)
            table[bp + k0:bp + k1] = s
            seen[bp + k0:bp + k1] = True
            served += lanes * (k1 - k0)
        if log:
            log.write("  %s: pages %d..%d\n" % (name, bp, bp + npg - 1))
    # two runs of page indexes: split at the largest hole if it is worth it (more than 65,536 uncovered indexes)
    cov = np.flatnonzero(seen)
    split, hi_base = top, 0
    if len(cov) > 1:
        gaps = np.diff(cov)
        g = int(np.argmax(gaps))
        if gaps[g] > 65536:
            split, hi_base = int(cov[g]) + 1, int(cov[g + 1])
    dense = np.concatenate([table[:split], table[hi_base:top]]) if hi_base else table
    return digest_bytes(dense), len(dense), int(seen.sum()), served, split, hi_base


def selftest():
    rng = np.random.default_rng(577)
    # 1. the compression function against hashlib, on padded messages of several lengths
    for ln in (0, 3, 55, 56, 64, 119, 120, 1000):
        m = rng.integers(0, 256, ln, dtype=np.uint8).tobytes()
        p = m + b"\x80" + b"\0" * ((55 - ln) % 64) + (8 * ln).to_bytes(8, "big")
        s = _iv(1)
        for i in range(0, len(p), 64):
            s = compress(s, _words(np.frombuffer(p[i:i + 64], dtype=np.uint8).reshape(1, 64)))
        assert digest_bytes(s) == hashlib.sha256(m).digest(), ln
    # 2. batch = one at a time; a changed bit, page number, blind or beat order changes the root
    pages = rng.integers(0, 256, (5, 68 * 64), dtype=np.uint8)
    nums = np.arange(5, dtype=np.uint32) + 7
    r = page_roots(pages, nums)
    for i in range(5):
        assert np.array_equal(page_roots(pages[i:i + 1], nums[i:i + 1])[0], r[i])
    q = pages.copy(); q[0, 4351] ^= 0x80
    assert not np.array_equal(page_roots(q, nums)[0], r[0]) and np.array_equal(page_roots(q, nums)[1:], r[1:])
    assert not np.array_equal(page_roots(pages[:1], nums[:1] + 1)[0], r[0])
    assert not np.array_equal(page_roots(pages[:1], nums[:1], blind=b"\1" * 32)[0], r[0])
    q = pages[:1].copy(); q[0, 0:64], q[0, 64:128] = pages[0, 64:128].copy(), pages[0, 0:64].copy()
    assert not np.array_equal(page_roots(q, nums[:1])[0], r[0])
    # 3. slice roots: lane order and index matter; shapes for 1, 2, 4, 16 and 128 lanes
    for lanes in (1, 2, 4, 16, 128):
        rr = rng.integers(0, 2 ** 32, (3, lanes, 8), dtype=np.uint32)
        s = slice_roots(rr, 3, np.array([0, 1, 2], dtype=np.uint32))
        assert not np.array_equal(slice_roots(rr, 3, np.array([1, 1, 2], dtype=np.uint32))[0], s[0])
        assert not np.array_equal(slice_roots(rr, 2, np.array([0, 1, 2], dtype=np.uint32))[0], s[0])
        if lanes > 1:
            assert not np.array_equal(slice_roots(rr[:, ::-1], 3, np.array([0, 1, 2], dtype=np.uint32))[0], s[0])
    print("page_roots selftest: PASS")
    print("vector: page of bytes (i * 7 + 3) mod 256, page number 0x60c00005, blind 0: root",
          digest_bytes(page_roots((np.arange(68 * 64) * 7 + 3).astype(np.uint8).reshape(1, -1),
                                  np.array([0x60c00005], dtype=np.uint32))).hex())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["selftest", "table"])
    ap.add_argument("image", nargs="?"); ap.add_argument("out", nargs="?")
    ap.add_argument("--rank", type=int, default=0); ap.add_argument("--tag")
    ap.add_argument("--rpb", type=int, default=1024); ap.add_argument("--page", type=int, default=68)
    ap.add_argument("--lanes", type=int, default=128); ap.add_argument("--blind", default="00" * 32)
    ap.add_argument("--pages", type=int, default=0, help="ROOT_PAGES of the build: pad the table with zero roots to it")
    a = ap.parse_args()
    if a.cmd == "selftest":
        return selftest()
    os.makedirs(a.out, exist_ok=True)
    with open(os.path.join(a.out, "roots.log"), "w") as log:
        table, top, covered, served, split, hi_base = image_table(a.image, a.rank, a.page, a.lanes, bytes.fromhex(a.blind), log=log)
    if a.pages:
        if a.pages < top:
            sys.exit("--pages %d is below the image's table length %d" % (a.pages, top))
        table += b"\0" * (32 * (a.pages - top))
        if not hi_base:
            split = a.pages
    write_table(a.out, table, bytes.fromhex(a.tag), a.rpb, extra="ROOT_SPLIT=%d ROOT_HI_BASE=%d\nrank %d page %d lanes %d covered_slices %d lane_pages %d blind %s image %s\n" % (
        split, hi_base, a.rank, a.page, a.lanes, covered, served, "zero" if int(a.blind, 16) == 0 else "set", a.image))


def write_table(out, table, tag, rpb, extra=""):
    beats, digests = root_blocks(table, tag, rpb)
    open(os.path.join(out, "roots.hex"), "w").write("".join(b.hex() + "\n" for b in beats))
    open(os.path.join(out, "root-block-digests.hex"), "w").write("".join(d.hex() + "\n" for d in digests))
    open(os.path.join(out, "slice-roots.bin"), "wb").write(table)
    pages = len(table) // 32
    open(os.path.join(out, "roots.params"), "w").write(
        "ROOT_PAGES=%d ROOTS_PER_BLOCK=%d ROOT_BLOCKS=%d MODEL_TAG=%s\n%sslice-roots.bin sha256 %s\n" % (
            pages, rpb, len(digests), tag.hex(), extra, hashlib.sha256(table).hexdigest()))
    print(open(os.path.join(out, "roots.params")).read(), end="")


if __name__ == "__main__":
    main()
