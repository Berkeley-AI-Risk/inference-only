"""Synthetic root table for sim/start_ring.sv: python3 gen_start_table.py ENTRIES NAME
Writes digestsNAME.hex (one 256-bit digest per block of 1,024 entries, $readmemh: the die's digest ROM) and
rootsNAME.bin (the blocks as the board sends them, 64 B a beat, first message byte first). Entry i is
SHA-256("ergo start test root i"); a table that is not a whole number of blocks ends in zero entries. The block digest
is the one awic_root_block_verifier checks (as in sim/gen_controls_vectors.py)."""
import hashlib, sys
pages, name, RPB = int(sys.argv[1]), sys.argv[2], 1024
TAG = bytes.fromhex("2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7")
blocks = -(-pages // RPB)
with open("digests%s.hex" % name, "w") as d, open("roots%s.bin" % name, "wb") as o:
    for b in range(blocks):
        n = min(RPB, pages - b * RPB)
        body = b"".join(hashlib.sha256(b"ergo start test root %d" % (b * RPB + i)).digest() for i in range(n))
        body += bytes(32 * (RPB - n))
        head = bytes.fromhex("415749432d524f4f54532d7631000000") + TAG + bytes(4) + \
            b"".join(v.to_bytes(4, "big") for v in (b, n, RPB))
        d.write(hashlib.sha256(head + body).hexdigest() + "\n"); o.write(body)
print("table %s: %d entries, %d blocks, %d B" % (name, pages, blocks, blocks * RPB * 32))
