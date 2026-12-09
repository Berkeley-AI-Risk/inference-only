"""Read a local Ergo safetensors checkpoint, keeping weight arrays memory mapped."""
import json
import os
import struct
import numpy as np

def configure(directory):
    global WDIR, INDEX, CFG, EPS, GLOBAL_EVERY
    WDIR = directory
    with open(os.path.join(WDIR, "config.json")) as f:
        CFG = json.load(f)
    with open(os.path.join(WDIR, "model.safetensors.index.json")) as f:
        INDEX = json.load(f)["weight_map"]
    EPS = CFG["rms_norm_eps"]
    GLOBAL_EVERY = CFG["global_attention_every_n_layers"]
    HDR.clear()

HDR = {}


def tensor(name):
    shard = INDEX[name]
    path = os.path.join(WDIR, shard)
    if shard not in HDR:
        with open(path, "rb") as fh:
            n = struct.unpack("<Q", fh.read(8))[0]
            HDR[shard] = (8 + n, json.loads(fh.read(n)))
    base, h = HDR[shard]
    meta = h[name]
    dt = {"F32": np.float32, "BF16": np.uint16, "U8": np.uint8}[meta["dtype"]]
    a, _ = meta["data_offsets"]
    arr = np.memmap(path, dtype=dt, mode="r", offset=base + a, shape=tuple(meta["shape"]))
    return ("bf16" if meta["dtype"] == "BF16" else "raw"), arr


def f32(name):
    kind, arr = tensor(name)
    if kind == "bf16":
        return (np.asarray(arr).astype(np.uint32) << 16).view(np.float32)
    return np.array(arr, dtype=np.float32)


E2M1 = np.array([0, .5, 1, 1.5, 2, 3, 4, 6, -0., -.5, -1, -1.5, -2, -3, -4, -6], np.float32)


def mxfp4(blocks, scales):
    """blocks [R, C/2] uint8 (low nibble = even element, E2b), scales [R, C/32] E8M0 -> float32 [R, C]."""
    b = np.asarray(blocks)
    w = np.empty((b.shape[0], b.shape[1] * 2), np.float32)
    w[:, 0::2], w[:, 1::2] = E2M1[b & 15], E2M1[b >> 4]
    s = np.ldexp(np.float32(1), np.asarray(scales).astype(np.int32) - 127).astype(np.float32)
    return (w.reshape(b.shape[0], -1, 32) * s[:, :, None]).reshape(b.shape[0], -1)


