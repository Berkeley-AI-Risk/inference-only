"""Host arithmetic used to generate the four-layer reference."""
import hashlib
import numpy as np

IMAGE="611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df"
LAYOUT="47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a"


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as src:
        for chunk in iter(lambda: src.read(2**20), b""):
            result.update(chunk)
    return result.hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expand(bits):
    return (bits.astype(np.uint32) << 16).view(np.float32)


def round_bf16(values):
    bits = values.view(np.uint32)
    return ((bits + 0x7fff + ((bits >> 16) & 1)) >> 16).astype("<u2")


def quantize(values):
    a = expand(values)
    require(np.isfinite(a).all(), "nonfinite fixture")
    maximum = np.max(np.abs(a))
    scale = maximum / np.float32(32767) if maximum else np.float32(1)
    return scale, np.clip(np.rint(a / scale), -32767, 32767).astype("<i2")


def norm(x,weight):
    v=expand(x)
    sums=np.add.accumulate(v*v,axis=-1,dtype=np.float32)[...,-1:]
    inv=np.float32(1)/np.sqrt(sums*np.float32(1/len(weight))+np.float32(1e-6))
    return round_bf16(expand(round_bf16(v*inv))*expand(weight))


def rotate(x,cos,sin):
    v=expand(x)
    swapped=np.concatenate((-v[...,64:],v[...,:64]),axis=-1)
    return round_bf16(expand(round_bf16(v*cos))+expand(round_bf16(swapped*sin)))
