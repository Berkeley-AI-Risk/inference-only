#!/usr/bin/env python3
"""Open every record the RTL wrote (tb_kv's .writes dump) with the independent pyca model.

Each line: address generation layer tape_rank position record_hex other. The record must open under
peer_gcm.open_record with the image key to the bench's plaintext for that position (current layer,
or the image's other layer when other=1), its ciphertext must differ from the plaintext, and its
address must be {rank, layer, position, 10'b0}. With --hmac the HMAC control format is checked.
Usage: check_writes.py IMAGE WRITES [--hmac]
"""
import hmac, struct, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import peer_gcm  # noqa: E402


def main():
    image, writes = sys.argv[1], sys.argv[2]
    hmac_arm = "--hmac" in sys.argv
    raw = Path(image).read_bytes()
    assert raw[:4] == b"KVIM"
    n, layer, tape_rank, generation, arm = struct.unpack("<5I", raw[4:24])
    key = raw[24:56]
    off = 56
    plain = [raw[off + 512 * i: off + 512 * (i + 1)] for i in range(n)]
    off += 512 * n + 3 * 576 * n
    other = [raw[off + 512 * i: off + 512 * (i + 1)] for i in range(n)]
    count = 0
    for line in Path(writes).read_text().split("\n"):
        if not line.strip():
            continue
        addr, gen, lay, tr, pos, rec_hex, is_other = line.split()
        addr, gen, lay, tr, pos = map(int, (addr, gen, lay, tr, pos))
        rec = bytes.fromhex(rec_hex)
        expect = (other if is_other == "1" else plain)[pos]
        rank = tr & 7
        assert addr == ((tr * 64 + lay) * 32768 + pos) * 1024, ("address", line[:60])
        header = struct.pack("<4I", gen, lay, tr, pos)
        if hmac_arm:
            assert rec == header + bytes(16) + expect + hmac.digest(key, b"kv" + header + expect, "sha256"), pos
        else:
            got = peer_gcm.open_record(key, header, rec, gen, tr, lay, pos)
            assert got == expect, ("plaintext", pos)
            assert rec[32:544] != expect, ("ciphertext equals plaintext", pos)
        count += 1
    print(f"check_writes: {count} RTL-sealed records opened by pyca/cryptography, all equal to the appended rows")
    return 0


if __name__ == "__main__":
    sys.exit(main())
