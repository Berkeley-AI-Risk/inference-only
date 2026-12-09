#!/usr/bin/env python3
"""Router constants for the the first revision RTL (the design team).

  python3 router_tables.py lut OUT.hex          sigmoid table: T[i] = round(sigmoid(i/1024) * 2^32), i = 0..32768
  python3 router_tables.py layer WDIR L OUTDIR  layer L's gate_kernel (bf16 bits, raw [8192, 256]),
                                                router_bias as round(b * 2^32) (int64 raw [256]) and float32 raw,
                                                and the layer's largest weight exponent (ewmax.txt)
The sigmoid is evaluated in float64 (error ~1e-16, far below the table's 2^-33 rounding).
"""
import json
import math
import os
import struct
import sys

if sys.argv[1] == "lut":
    with open(sys.argv[2], "w") as fh:
        for i in range(32769):
            fh.write(f"{round(2 ** 32 / (1 + math.exp(-i / 1024))):09x}\n")
else:
    import numpy as np
    wdir, L, out = os.path.expanduser(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    os.makedirs(out, exist_ok=True)
    idx = json.load(open(os.path.join(wdir, "model.safetensors.index.json")))["weight_map"]

    def t(name):
        sh = os.path.join(wdir, idx[name])
        with open(sh, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            m = json.loads(f.read(n))[name]
        a, _ = m["data_offsets"]
        dt = {"BF16": np.uint16, "F32": np.float32}[m["dtype"]]
        return np.array(np.memmap(sh, dtype=dt, mode="r", offset=8 + n + a, shape=tuple(m["shape"])))
    W = t(f"layers.{L}.feed_forward.gate_kernel")
    b = t(f"layers.{L}.feed_forward.router_bias")
    W.astype(np.uint16).tofile(os.path.join(out, "wr.bin"))
    np.array([round(float(v) * 2 ** 32) for v in b], np.int64).tofile(os.path.join(out, "bias_q32.bin"))
    b.astype(np.float32).tofile(os.path.join(out, "bias_f32.bin"))
    open(os.path.join(out, "ewmax.txt"), "w").write(f"{int(((W >> 7) & 255).max())}\n")
    print("layer", L, "ewmax", int(((W >> 7) & 255).max()))
