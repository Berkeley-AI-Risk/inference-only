"""Regenerate short and seeded long Qwen3-8B oracles from the pinned W8 image."""
import argparse
import gzip
import hashlib
import json
from contextlib import ExitStack
from pathlib import Path
import sys

import numpy as np

from history import History, LONG_SESSION

SHORT_GZ = "3f769b6a6263d37c1a7b874279c780682df2d59f5009488ad7999cbf4779e475"
SHORT_IMAGE = "a1e8a91912dfa79fb602601e256a4a07da64c57dda146529c08886532d42f833"
KEYS = "35918b089c1bb52812605da887913273bac656d1dbbebd184cd4aecd2c994f59"
FIXTURE = "9e592b12eca5b2364573e8e859edd38fbd7556f9a6a8511087e4d809fac81262"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("public", "model", "keys", "out"):
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    package = a.public / "research/reusable-die/hbm-qwen-w4"
    cards = a.public / "research/qwen3-8b-cards"
    layout = cards / "inputs/card-layout/layout.json"
    oracle = cards / "rtl/card/memory-fabric/validation/full-decoder/receipts/oracle.json.gz"
    fixture = package / "evidence/fixture.json"
    sys.path[:0] = [str(package), str(a.public / "demos/qwen3-1.7b/reference")]
    from reference import IMAGE, LAYOUT, digest, expand, norm, quantize, rotate, round_bf16
    from fixed_softmax import FixedSoftmax
    from tree_attention import tree_qk_bits, ordered_av_bits
    from model_image import checked_asset

    for path, expected in ((a.model, IMAGE), (layout, LAYOUT), (a.keys, KEYS),
                           (oracle, SHORT_GZ), (fixture, FIXTURE)):
        if digest(path) != expected:
            raise ValueError(f"input hash mismatch {path}")
    short = json.loads(gzip.decompress(oracle.read_bytes()))
    if (short["image"] != SHORT_IMAGE or short["prompt"] != [9707] or
            [s["token"] for s in short["steps"][:2]] != [11, 358]):
        raise ValueError("unexpected short oracle")
    long_prefix = json.loads(fixture.read_text())["layers"]
    m = json.loads(layout.read_text())
    mats = {(x["layer"], x["kind"]): x for x in m["matrices"]}
    softmax = FixedSoftmax()
    silu = np.fromfile(checked_asset("silu"), dtype="<u2")

    def read(offset, n, dtype="<u2"):
        return np.fromfile(a.model, dtype=dtype, offset=offset, count=n)

    vectors = {x["name"][:-7]: read(x["offset"], x["bytes"]//2) for x in m["vectors"]}

    def project(layer, kind, operand):
        # Contract the release layout directly. This does not consult the die
        # image builder, the four-rank memory files, or the simulated outputs.
        g = mats[layer, kind]
        rows, cols = g["rows"], g["columns"]
        scale, codes = quantize(operand)
        w = np.memmap(a.model, mode="r", offset=g["codes_offset"], dtype=np.int8,
                      shape=(4, rows//128, cols//8, 32, 8))
        sums = np.einsum("agkbc,kc->gab", w, codes.reshape(-1,8), dtype=np.int64).reshape(rows)
        scales = read(g["scales_offset"], rows, "<f4")
        return round_bf16((sums.astype("<f4") * scales) * scale)

    cache = {}

    def step(token, position, history=None):
        rng = np.random.default_rng(533)
        boundaries = {}

        def note(name, bits):
            boundaries[name] = hashlib.sha256(bits.astype("<u2", copy=False).tobytes()).hexdigest()
            return bits

        x = note("model.embed_tokens", read(m["embedding"]["offset"] + token*8192, 4096))
        trig = expand(read(m["rotary"]["offset"] + position*256, 128)).reshape(64, 2)
        cos, sin = np.tile(trig, (2, 1)).T
        residuals = []
        for layer in range(36):
            p = f"model.layers.{layer}"
            att = p + ".self_attn"
            z = note(p+".input_layernorm", norm(x, vectors[p+".input_layernorm"]))
            q = note(att+".q_proj", project(layer, 0, z)).reshape(32,128)
            q = note(att+".q_norm", norm(q, vectors[att+".q_norm"]))
            k = note(att+".k_proj", project(layer, 1, z)).reshape(8,128)
            k = note(att+".k_norm", norm(k, vectors[att+".k_norm"]))
            v = note(att+".v_proj", project(layer, 2, z)).reshape(8,128)
            q = note(att+".q_rotary", rotate(q, cos, sin))
            k = note(att+".k_rotary", rotate(k, cos, sin))
            heads = []
            for rank in range(4):
                q8 = q[rank*8:rank*8+8]
                stores = []
                for kind, current in enumerate((k, v)):
                    pair = current[rank*2:rank*2+2]
                    if history is not None:
                        # Draw even the two slots that get overwritten. This
                        # keeps the seed sequence identical to fixture.py.
                        rows = round_bf16(rng.standard_normal((2,4096,128), dtype=np.float32))
                        rows[:, -1] = pair
                        for idx in range(2):
                            history.write(layer, rank, 2*kind+idx, rows[idx])
                    else:
                        key = layer, rank, kind
                        cache.setdefault(key, []).append(pair)
                        rows = np.stack(cache[key], axis=1)
                    stores.append(rows)
                for idx in range(2):
                    score = tree_qk_bits(q8[4*idx:4*idx+4,None,:], stores[0][idx,None,:,:])
                    heads.append(ordered_av_bits(softmax.bits(score), stores[1][idx,None,:,:]).reshape(-1))
            joined = note(att+".attention", np.concatenate(heads))
            o = note(att+".o_proj", project(layer, 3, joined))
            x = note(p+".attention_residual", round_bf16(expand(x) + expand(o)))
            z = note(p+".post_attention_layernorm", norm(x, vectors[p+".post_attention_layernorm"]))
            gate = note(p+".mlp.gate_proj", project(layer, 4, z))
            up = note(p+".mlp.up_proj", project(layer, 5, z))
            sig = note(p+".mlp.silu", silu[gate])
            product = note(p+".mlp.gate_product", round_bf16(expand(sig)*expand(up)))
            down = note(p+".mlp.down_proj", project(layer, 6, product))
            x = note(p, round_bf16(expand(x) + expand(down)))
            residuals.append(boundaries[p])
            if history is not None and layer < 4:
                if residuals[-1] != long_prefix[layer]["residual_sha256"]:
                    raise ValueError(f"long prefix layer {layer}")
            if layer % 6 == 5:
                print(f"position={position} layers={layer+1}", flush=True)
        normalized = note("model.norm", norm(x, vectors["model.norm"]))
        logits = note("lm_head", project(0, 7, normalized))
        winner = int(np.argmax(expand(logits)))
        if history is None:
            saved = short["steps"][position]
            if boundaries != saved["boundaries"]:
                first = next(k for k in sorted(boundaries.keys() | saved["boundaries"].keys())
                             if boundaries.get(k) != saved["boundaries"].get(k))
                raise ValueError(f"short reference mismatch {first} {boundaries.get(first)} "
                                 f"{saved['boundaries'].get(first)}")
            if saved["token"] != winner or len(boundaries) != 651:
                raise ValueError("short winner or boundary count")
            residuals = [saved["boundaries"][f"model.layers.{i}"] for i in range(36)]
        return dict(position=position, input=token, token=winner, residual_sha256=residuals,
                    head_sha256=boundaries["lm_head"])

    a.out.mkdir()
    def report(name, steps, **extra):
        obj = dict(image=IMAGE, layout=LAYOUT, steps=steps, **extra)
        (a.out / (name+".json")).write_text(json.dumps(obj, indent=2)+"\n")
        with (a.out / (name+".txt")).open("x") as f:
            for s in steps:
                print(s["position"], s["input"], s["token"], *s["residual_sha256"], file=f)
        print("PASS", name, [s["token"] for s in steps], flush=True)

    first = step(9707, 0)
    second = step(first["token"], 1)
    report("short", [first, second], pinned_oracle_sha256=SHORT_GZ, matched_boundaries=1302)
    with ExitStack() as stack:
        files = [stack.enter_context((a.out/f"history{r}.bin").open("xb")) for r in range(4)]
        h = History(bytes.fromhex(a.keys.read_text().splitlines()[5]), files)
        last = step(9707, 4095, h)
        if h.count != 4*36*4*4095 or any(f.tell() != 36*4*4096*320 for f in files):
            raise ValueError("record count")
    report("long", [last], session=LONG_SESSION, seed=533, matched_prefix_layers=4, records=h.count)
    manifest = {f.name: digest(f) for f in sorted(a.out.iterdir()) if f.is_file()}
    (a.out/"sha256.json").write_text(json.dumps(manifest, indent=2)+"\n")


if __name__ == "__main__":
    main()
