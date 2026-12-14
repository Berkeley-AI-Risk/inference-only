"""Remeasure the cold projection cost on all four trained vocabulary shards."""
import argparse
import hmac
import json
from pathlib import Path
import struct
import subprocess
import numpy as np
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from reference import IMAGE, LAYOUT, digest

here = Path(__file__).resolve().parent


class ProjectionRTL:
    """Clock one physical projection instance per rank, with independent demo keys."""
    def __init__(self, child, width):
        self.child = child
        self.width = width
        if child.stdout.read(4) != struct.pack("<I", width):
            raise ValueError(f"expected a {width}-lane worker")

    def run(self, address, weights, activation, damage=None):
        key = hmac.digest(b"Qwen W4 public demonstration projection fixture", address, "sha256")
        opener = AESGCM(key)
        rows, columns = weights.shape
        rpl = (rows+self.width-1)//self.width
        stream = self.child.stdin
        stream.write(struct.pack("<2I", columns//64, rpl) + key + bytes.fromhex(IMAGE + LAYOUT))
        stream.write(activation.tobytes())
        for lane in range(self.width):
            data = weights[lane::self.width].tobytes()
            data += bytes(columns*rpl-len(data))
            pages = len(data)//4096
            tags = bytearray(64*((pages+3)//4))
            for page in range(pages):
                nonce = ((lane << 24) + page).to_bytes(12, "big")
                aad = b"NDIE-IMMUTABLE-PAGE-v1\0" + bytes.fromhex(IMAGE + LAYOUT) + nonce
                sealed = opener.encrypt(nonce, data[4096*page:4096*(page+1)], aad)
                ciphertext = sealed[:-16]
                # RTL tag slots are big-endian 128-bit values on a little-endian bus.
                tags[16*page:16*(page+1)] = sealed[-16:][::-1]
                if damage == "payload" and lane == page == 0:
                    ciphertext = bytes([ciphertext[0]^1]) + ciphertext[1:]
                stream.write(ciphertext)
            if damage == "tag" and lane == 0:
                tags[0] ^= 1
            stream.write(tags)
        stream.flush()
        header = self.child.stdout.read(40)
        if len(header) != 40:
            raise RuntimeError("RTL worker exited during a projection")
        fault, count, clocks, consume, wait = struct.unpack("<5q", header)
        if count < 0 or count > self.width*rpl or (not fault and count != self.width*rpl):
            raise ValueError("bad projection row count")
        result = self.child.stdout.read(8*count)
        if len(result) != 8*count:
            raise ValueError("truncated projection results")
        sums = np.frombuffer(result, dtype="<i8")
        if np.any(sums[rows:]):
            raise ValueError("nonzero padded vocabulary rows")
        return fault, sums[:rows], clocks, consume, wait


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("model", type=Path)
    args = parser.parse_args()
    layout = here.parents[1] / "qwen3-8b-cards/inputs/card-layout/layout.json"
    if digest(layout) != LAYOUT or digest(args.model) != IMAGE:
        raise ValueError("Image or layout mismatch")
    m = next(m for m in json.loads(layout.read_text())["matrices"] if m["kind"] == 7)
    n, cols = m["rows"], m["columns"]
    packed = np.memmap(args.model, mode="r", dtype=np.int8, offset=m["codes_offset"],
                       shape=(4, n//128, cols//8, 32, 8))
    # Timing depends on the schedule, not the activation values. Use the
    # first projection's input so this check needs no 36-layer forward pass.
    path = args.work / "fixture/l0s0.act"
    if digest(path) != json.loads((here / "evidence/fixture-hashes.json").read_text())[path.name]:
        raise ValueError("Activation mismatch")
    codes = np.fromfile(path, dtype="<i2")
    physical = np.einsum("stcbi,ci->stb", packed, codes.reshape(-1, 8), dtype=np.int64)
    sums = physical.transpose(1, 0, 2).reshape(n)
    saved = json.loads((here / "evidence/head.json").read_text())
    worker = args.work / "pod/obj/Vhbm_die_stream"
    with subprocess.Popen([worker], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        rtl = ProjectionRTL(child, 128)
        for rank in range(4):
            first, stop = rank*n//4, (rank+1)*n//4
            ids = np.arange(first, stop)
            tile = ids//32
            weights = packed[tile%4, tile//4, :, ids%32, :].reshape(stop-first, cols)
            address = struct.pack(">6I", 128, rank, m["layer"], 7, first, stop)
            fault, actual, clocks, mac, wait = rtl.run(address, weights, codes)
            if fault or not np.array_equal(sums[first:stop], actual):
                raise ValueError(f"Head projection mismatch at rank {rank}")
            result = dict(rank=rank, rows=len(actual), clocks=clocks, mac=mac,
                          waiting_for_verified_data=wait)
            if any(s["ranks"][rank] != result for s in saved):
                raise ValueError(f"Head timing mismatch at rank {rank}")
            print(json.dumps(result), flush=True)
        child.stdin.close()
        if child.wait():
            raise ValueError("Projection worker failed")


if __name__ == "__main__":
    main()
