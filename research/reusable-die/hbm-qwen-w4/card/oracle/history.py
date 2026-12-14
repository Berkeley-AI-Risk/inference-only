"""Simulation-only AES-GCM history for w4_record.sv. No plaintext is exported."""
import struct

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

LONG_SESSION = 65537
POSITIONS = 4095


def gf(x, y):
    """Bit-serial multiplication in the same bit order as GHASH."""
    z = 0
    for bit in range(127, -1, -1):
        if (x >> bit) & 1:
            z ^= y
        y = (y >> 1) ^ ((0xe1 << 120) if y & 1 else 0)
    return z


def slow_check(row, pos, multiplier):
    y = pos
    for (i,) in struct.iter_unpack(">16s", row):
        y = gf(y ^ int.from_bytes(i, "big"), multiplier)
    fold = pos
    for i, w in enumerate(struct.unpack("<32Q", row)):
        fold ^= ((w << i) | (w >> (64-i))) & ((1 << 64) - 1)
    return struct.pack(">QQ", y >> 64, fold)


class History:
    """Seal a rank's K0,K1,V0,V1 streams in logical address order."""
    def __init__(self, key, files):
        self.aead = AESGCM(key)
        self.files = files
        aes = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
        self.m = int.from_bytes(aes.update(bytes(15)+b"\1") + aes.finalize(), "big")
        # The high half of K14's polynomial check is linear. Tabulate the
        # contribution of each possible byte at each offset, under this key.
        t = np.zeros((256, 256), dtype=np.uint64)
        power = self.m
        for block in range(15, -1, -1):
            for j in range(16):
                for bit in range(8):
                    t[block*16+j, 1 << bit] = gf(1 << (120-8*j+bit), power) >> 64
            power = gf(power, self.m)
        for bit in range(8):
            n = 1 << bit
            t[:, n:2*n] = np.bitwise_xor(t[:, :n], t[:, n:n+1])
        self.table = t
        self.count = 0

    def checks(self, rows):
        pos = np.arange(POSITIONS, dtype=np.uint64)
        work = rows.copy()
        work[:, 14:16] ^= pos.astype(">u2").view(np.uint8).reshape(-1, 2)
        mac = np.bitwise_xor.reduce(self.table[np.arange(256), work], axis=1)
        w = rows.view("<u8")
        bits = np.arange(32, dtype=np.uint64)
        f = np.bitwise_xor.reduce((w << bits) | (w >> (64-bits)), axis=1) ^ pos
        checks = np.column_stack((mac, f)).astype(">u8").view(np.uint8)
        for i in (0, 27, 4094):
            if checks[i].tobytes() != slow_check(rows[i], i, self.m):
                raise ValueError("K14 linear table differs from scalar recurrence")
        return checks

    def write(self, layer, rank, stream, source):
        out = self.files[rank]
        if out.tell() != ((layer*4+stream)*4096)*320 or source.shape != (4096, 128):
            raise ValueError("record order or shape")
        # The die computes position 4,095. Never supply it via the preload.
        rows = source[:POSITIONS].astype("<u2", copy=False).view(np.uint8)
        block = np.column_stack((rows, self.checks(rows)))
        prefix = b"QW3\x01W4" + struct.pack(">IBB", LONG_SESSION,
                                        (rank << 6) | (rank << 4) | (stream >> 1),
                                        0x40 | layer)
        for pos, plain in enumerate(block):
            aad = prefix + struct.pack(">HH", pos, stream & 1)
            sealed = self.aead.encrypt(aad[4:], plain.tobytes(), aad)
            frame = sealed[:256] + sealed[272:] + sealed[256:272] + aad + bytes(16)
            # Reconstruct the wire payload from its permuted fields and
            # verify the AEAD round trip for every record before writing.
            opened = self.aead.decrypt(aad[4:], frame[:256]+frame[272:288]+frame[256:272],
                                       frame[288:304])
            if opened != plain.tobytes() or len(frame) != 320:
                raise ValueError("record round trip")
            out.write(frame)
            self.count += 1
        out.write(bytes(320))
