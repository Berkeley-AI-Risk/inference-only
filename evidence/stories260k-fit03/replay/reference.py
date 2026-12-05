"""stories260K integer reference. Numeric operations use int64 and the M1 scales."""
import hashlib
import math
from pathlib import Path
import struct

import numpy as np


CHECKPOINT_HASH = "b0a507e7ad0f626624f17112325e66691f9076d622e1d3274d103d00299f2696"
TOKENIZER_HASH = "037cb335abb25d1fa9e8ecae30ed2a3a8ace9302862ebcdc05d51a6bbb10c312"
EXP_HASH = "c3e491c6abcd545f73dce0fabb37f86d2eed31a0334268da1e035a75f4c62a3f"
EXP_PATH = Path(__file__).resolve().parents[1] / "rtl/exp.hex"
# Shape is layer, row, column. Divisors convert W10 mantissas to real units.
LAYOUT = (
    ("emb", (1, 512, 64), 256), ("an", (5, 1, 64), 64),
    ("wq", (5, 64, 64), 256), ("wk", (5, 32, 64), 256),
    ("wv", (5, 32, 64), 512), ("wo", (5, 64, 64), 512),
    ("fn", (5, 1, 64), 64), ("w1", (5, 172, 64), 512),
    ("w2", (5, 64, 172), 512), ("w3", (5, 172, 64), 512),
    ("final", (1, 1, 64), 64),
)


def checked(path, digest):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected input: {path}")
    return data


def load_rom(checkpoint, exp_path):
    data = checked(checkpoint, CHECKPOINT_HASH)
    if struct.unpack_from("<7i", data) != (64, 172, 5, 8, 4, 512, 512):
        raise ValueError("unexpected model geometry")
    fp = np.frombuffer(data, dtype="<f4", offset=28)
    offset = 0
    rom = {}
    for key, shape, scale in LAYOUT:
        size = math.prod(shape)
        values = fp[offset:offset + size].reshape(shape).astype(np.float64)
        quantized = np.rint(values * scale).astype(np.int64)
        if np.any(quantized < -512) or np.any(quantized > 511):
            raise ValueError(f"{key} exceeds W10")
        rom[key] = quantized
        offset += size
    for key in ("cos", "sin"):
        table = fp[offset:offset + 2048].reshape(1, 512, 4)
        rom[key] = np.rint(table[:, :128].astype(np.float64) * 16384).astype(np.int64)
        offset += 2048
    if offset != len(fp):
        raise ValueError("extra checkpoint data")
    table = Path(exp_path).read_bytes()
    if hashlib.sha256(table).hexdigest() != EXP_HASH:
        raise ValueError("unexpected SimpleStories exponent table")
    rom["exp"] = np.array([int(v, 16) for v in table.split()], dtype=np.int64).reshape(1, 1, 4097)
    return rom


class Tokenizer:
    """The upstream tok512.bin byte vocabulary and highest-score BPE merges."""

    def __init__(self, path):
        data = checked(path, TOKENIZER_HASH)
        offset = 4
        self.pieces, self.scores = [], []
        for _ in range(512):
            score, size = struct.unpack_from("<fi", data, offset)
            offset += 8
            self.pieces.append(data[offset:offset + size])
            self.scores.append(score)
            offset += size
        if offset != len(data):
            raise ValueError("extra tokenizer data")
        self.ids = {p: i for i, p in enumerate(self.pieces)}

    def encode(self, text, bos=True, eos=False):
        # Upstream accepts a NUL-terminated UTF-8 C string.
        text = text.split("\0", 1)[0]
        tokens = [1] if bos else []
        if text:
            tokens.append(self.ids[b" "])
        for char in text:
            code = char.encode("utf8")
            if code in self.ids:
                tokens.append(self.ids[code])
            else:
                tokens.extend(b + 3 for b in code)
        while len(tokens) > 1:
            best_score, best_pair, where = -1e10, None, None
            for i, (a, b) in enumerate(zip(tokens, tokens[1:])):
                tok = self.ids.get(self.pieces[a] + self.pieces[b])
                if tok is not None and self.scores[tok] > best_score:
                    best_score, best_pair, where = self.scores[tok], tok, i
            if where is None:
                break
            tokens[where:where + 2] = [best_pair]
        return tokens + ([2] if eos else [])

    def decode_piece(self, previous, token):
        piece = self.pieces[token]
        if previous == 1 and piece.startswith(b" "):
            piece = piece[1:]
        if len(piece) == 6 and piece.startswith(b"<0x") and piece.endswith(b">"):
            return bytes([int(piece[3:5], 16)])
        return piece


def rne(num, den):
    q, r = np.divmod(num, den)
    return q + ((2 * r > den) | ((2 * r == den) & ((q & 1) == 1)))


def sat(x):
    return np.clip(x, -32768, 32767)


def rms(x, gain):
    den = math.isqrt(256 * int(x @ x) + 10737)
    return sat(rne(x * gain * 512, den))


def project(x, w, scale):
    return sat(rne(w @ x, scale))


def rotate(x, cos, sin):
    pairs = x.reshape(-1, 4, 2)
    a, b = pairs[..., 0], pairs[..., 1]
    return sat(rne(np.stack((a * cos - b * sin, a * sin + b * cos), axis=-1),
                   16384)).reshape(-1)


class Reference:
    def __init__(self, rom):
        self.rom = rom
        self.position = 0
        self.keys = np.empty((5, 128, 4, 8), dtype=np.int64)
        self.values = np.empty_like(self.keys)

    def forward(self, token):
        pos = self.position
        if not 0 <= token < 512 or pos >= 128:
            raise ValueError("token or context out of range")
        w = self.rom
        x = w["emb"][0, token].copy()
        cos, sin = w["cos"][0, pos], w["sin"][0, pos]
        exp = w["exp"][0, 0]
        for l in range(5):
            n = rms(x, w["an"][l, 0])
            q = rotate(project(n, w["wq"][l], 256), cos, sin).reshape(8, 8)
            k = rotate(project(n, w["wk"][l], 256), cos, sin)
            self.keys[l, pos] = k.reshape(4, 8)
            self.values[l, pos] = project(n, w["wv"][l], 512).reshape(4, 8)
            keys = self.keys[l, :pos + 1].repeat(2, axis=1)
            values = self.values[l, :pos + 1].repeat(2, axis=1)
            scores = rne((keys * q).sum(axis=2) * 11585, 8388608)
            probs = exp[np.minimum(4096, scores.max(axis=0) - scores)]
            att = rne((values * probs[..., None]).sum(axis=0),
                      probs.sum(axis=0)[:, None])
            x = sat(x + project(att.reshape(64), w["wo"][l], 512))
            n = rms(x, w["fn"][l, 0])
            g = project(n, w["w1"][l], 512)
            u = project(n, w["w3"][l], 512)
            e = exp[np.minimum(4096, np.abs(g))]
            gated = sat(rne(g * u * np.where(g < 0, e, 1 << 30), ((1 << 30) + e) * 256))
            x = sat(x + project(gated, w["w2"][l], 512))
        self.position += 1
        return int(np.argmax(w["emb"][0] @ rms(x, w["final"][0, 0])))


def greedy(rom, tokens):
    if not tokens:
        raise ValueError("STEP requires a nonempty tape")
    machine = Reference(rom)
    for token in tokens:
        result = machine.forward(token)
    return result
