"""Test root set for tb_controls_ring (revision 2, the design team): 8 pages, 4 roots per block, 2 blocks.
Writes OUT/test-root-digests.hex (one 256-bit digest per block, $readmemh) and OUT/test-roots.hex (the blocks'
512-bit beats in block order). Digest = SHA-256(header || roots), the message awic_root_block_verifier hashes:
header = "AWIC-ROOTS-v1" padded to 16 B || MODEL_TAG || 0^32 || block (32) || root count (32) || roots per block (32),
big-endian, first message byte at bit 511."""
import hashlib, sys
out = sys.argv[1]
PAGES, RPB = 8, 4
BLOCKS = (PAGES + RPB - 1) // RPB
MODEL_TAG = bytes.fromhex("2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7")
# Standalone controls keep their historical test value. In an integrated
# fixture the root header must use the same MODEL as the page AAD.
if len(sys.argv) == 3:
    MODEL_TAG = bytes.fromhex(sys.argv[2])
    if len(MODEL_TAG) != 32:
        raise ValueError("Expected 32-byte model identity")
digests, beats = [], []
for b in range(BLOCKS):
    count = RPB if b < BLOCKS - 1 else PAGES - (BLOCKS - 1) * RPB
    header = bytes.fromhex("415749432d524f4f54532d7631000000") + MODEL_TAG + (0).to_bytes(4, "big") + \
        b.to_bytes(4, "big") + count.to_bytes(4, "big") + RPB.to_bytes(4, "big")
    roots = b"".join(hashlib.sha256(b"ergo test page root %d" % (b * RPB + i)).digest() for i in range(RPB))
    digests.append(hashlib.sha256(header + roots).hexdigest())
    beats += [roots[64 * k:64 * k + 64].hex() for k in range(RPB // 2)]
open(out + "/test-root-digests.hex", "w").write("\n".join(digests) + "\n")
open(out + "/test-roots.hex", "w").write("\n".join(beats) + "\n")
print("test roots: %d blocks, %d beats" % (BLOCKS, len(beats)))
