"""Fresh whole-tape fixed-point logits and the stories260K temperature-one sampler."""
from bisect import bisect_right
from itertools import accumulate

import numpy as np

from reference import project, rms, rne, rotate, sat


MASK = (1 << 64) - 1


def initial(seed):
    if not 0 <= seed < 1 << 128:
        raise ValueError("expected a 128-bit seed")
    return (seed & MASK, seed >> 64) if seed else (1, 0)


def rotl(x, count):
    x &= MASK
    return ((x << count) | (x >> (64 - count))) & MASK


def draw(state):
    lo, hi = state
    word = (rotl(lo + hi, 17) + lo) & MASK
    mixed = lo ^ hi
    return word, ((rotl(lo, 49) ^ mixed ^ (mixed << 21)) & MASK, rotl(mixed, 28))


def fresh_logits(rom, tokens):
    if not 1 <= len(tokens) <= 128 or any(tok < 0 or tok >= 512 for tok in tokens):
        raise ValueError("expected 1 to 128 tokens from the stories260K vocabulary")
    # Evaluate layer by layer across positions. No serving cache survives this call.
    vectors = rom["emb"][0, list(tokens)].copy()
    exp = rom["exp"][0, 0]
    for layer in range(5):
        norm = [rms(x, rom["an"][layer, 0]) for x in vectors]
        keys, values = [], []
        for pos, n in enumerate(norm):
            cos, sin = rom["cos"][0, pos], rom["sin"][0, pos]
            keys.append(rotate(project(n, rom["wk"][layer], 256), cos, sin).reshape(4, 8))
            values.append(project(n, rom["wv"][layer], 512).reshape(4, 8))
        keys = np.repeat(np.stack(keys), 2, axis=1)
        values = np.repeat(np.stack(values), 2, axis=1)
        for pos, n in enumerate(norm):
            q = rotate(project(n, rom["wq"][layer], 256),
                       rom["cos"][0, pos], rom["sin"][0, pos]).reshape(8, 8)
            scores = rne((keys[:pos + 1] * q).sum(axis=2) * 11585, 8388608)
            prob = exp[np.minimum(4096, scores.max(axis=0) - scores)]
            att = rne((values[:pos + 1] * prob[..., None]).sum(axis=0), prob.sum(axis=0)[:, None])
            x = sat(vectors[pos] + project(att.reshape(64), rom["wo"][layer], 512))
            f = rms(x, rom["fn"][layer, 0])
            gate = project(f, rom["w1"][layer], 512)
            up = project(f, rom["w3"][layer], 512)
            e = exp[np.minimum(4096, np.abs(gate))]
            gated = sat(rne(gate * up * np.where(gate < 0, e, 1 << 30), ((1 << 30) + e) * 256))
            vectors[pos] = sat(x + project(gated, rom["w2"][layer], 512))
    return rom["emb"][0] @ rms(vectors[-1], rom["final"][0, 0])


def masses(scores, table):
    if len(scores) != 512:
        raise ValueError("expected all 512 logits")
    best = int(max(scores))
    indices = [(best - int(value)) >> 8 for value in scores]
    return [int(table[i]) if i < 4096 else 0 for i in indices]


def sample(scores, table, state):
    cumulative = list(accumulate(masses(scores, table)))
    word, successor = draw(state)
    target = (word * cumulative[-1]) >> 64
    return bisect_right(cumulative, target), successor
