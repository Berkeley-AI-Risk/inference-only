"""One- and two-rank trained C65 layer-0 FFN replay using the synthesizable MAC."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np


ARCHIVE = "inputs/c65-reference"
PREPARED_SHA = "2a755938b4572d8071d2d16c62d73e728ee0f007100d824516deb79e99f3ab22"
# op, logical rows/columns, layer 0 weight and scale base, from qwen_model_address.sv
PROJECTIONS = {
    "gate_proj": (4, 12288, 4096, 41943040, 7568138240),
    "up_proj": (5, 12288, 4096, 92274688, 7568187392),
    "down_proj": (6, 4096, 12288, 142606336, 7568236544),
}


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


def exchange(shards):
    """Each destination reconstructs its full vector from its own shard and peer bytes."""
    n = len(shards)
    vectors = []
    for dst in range(n):
        pieces = [None] * n
        pieces[dst] = shards[dst]
        for src in range(n):
            if src != dst:
                pieces[src] = np.frombuffer(shards[src].tobytes(), dtype="<u2")
        vectors.append(np.concatenate(pieces))
    return vectors


def execute(root, build, work):
    archive = root / ARCHIVE
    manifest = archive / "PREPARED.json"
    require(digest(manifest) == PREPARED_SHA, "C65 reference manifest")
    prepared = json.loads(manifest.read_bytes())
    pins = {Path(k).name: v for k, v in prepared["inputs_external"].items()}
    model = root / "inputs/card-layout/model.bin"
    require(digest(model) == pins["model.bin"]["sha256"], "model image")
    fixture = root / "inputs/c65-fixtures"
    lut_path = archive / "runtime-on16/silu-bf16.hex"
    require(digest(lut_path) == prepared["rom_members"][lut_path.name]["sha256"], "SiLU ROM")
    lut = np.array([int(x, 16) for x in lut_path.read_text().split()], dtype="<u2")
    expected = {}
    def read(name, dtype):
        filename = "job2-" + name + ".bin"
        if filename not in expected:
            data = (fixture / filename).read_bytes()
            require(hashlib.sha256(data).hexdigest() == pins[filename]["sha256"], filename)
            expected[filename] = data
        return np.frombuffer(expected[filename], dtype=dtype)

    post = read("post_attention_norm", "<u2")
    residual = read("attention_residual", "<u2")
    record = {"context": 65, "layer": 0, "image_sha256": pins["model.bin"]["sha256"],
              "prepared_sha256": PREPARED_SHA, "runs": {}}
    for n in (1, 2):
        checks = {}
        traffic = []
        def compare(name, value, dtype):
            golden = read(name, dtype)
            require(value.shape == golden.shape and np.array_equal(value, golden), name)
            checks[name] = len(golden)
        def project(name, vectors):
            number, rows, cols, base, scale_base = PROJECTIONS[name]
            prefix = "kind" + str(number)
            scale_rows = np.memmap(model, mode="r", dtype="<f4", offset=scale_base, shape=(rows,))
            outputs, all_sums = [], []
            for rank, vec in enumerate(vectors):
                activation_scale, codes = quantize(vec)
                compare(prefix+"-scale", np.array([activation_scale], dtype="<f4").view("<u4"), "<u4")
                compare(prefix+"-codes", codes, "<i2")
                codes.tofile(work / "codes")
                binary = build / ("dot-" + str(cols//8)) / "Vbanked_dot"
                subprocess.run([str(binary), str(model), str(work/"codes"), str(work/"sums"),
                                str(cols), str(rows), str(base), str(rank), str(n)], check=True)
                sums = np.fromfile(work / "sums", dtype="<i8")
                require(len(sums) == rows // n, "incomplete rank")
                local_scale = scale_rows[rank*rows//n:(rank+1)*rows//n]
                outputs.append(round_bf16((sums.astype(np.float32)*local_scale)*activation_scale))
                all_sums.append(sums)
            compare(prefix+"-sums", np.concatenate(all_sums), "<i8")
            compare(name, np.concatenate(outputs), "<u2")
            return outputs
        gate = project("gate_proj", [post]*n)
        up = project("up_proj", [post]*n)
        silu = [lut[part] for part in gate]
        compare("silu", np.concatenate(silu), "<u2")
        products = [round_bf16(expand(s)*expand(u)) for s, u in zip(silu, up)]
        middle = exchange(products)
        for vec in middle:
            compare("gate_product", vec, "<u2")
        down = project("down_proj", middle)
        output_hashes = []
        for vec in exchange(down):
            compare("down_proj", vec, "<u2")
            output = round_bf16(expand(vec)+expand(residual))
            compare("layer_output", output, "<u2")
            output_hashes.append(hashlib.sha256(output.tobytes()).hexdigest())
        require(len(set(output_hashes)) == 1, "ranks disagree on final output")
        for parts in (products, down):
            traffic.append(parts[0].nbytes * (n-1))
        record["runs"][str(n)] = {"matched_coordinates_by_boundary": checks,
                                  "peer_payload_bytes_per_rank_by_exchange": traffic,
                                  "layer_output_sha256": output_hashes[0]}
    return record


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("evidence_root", type=Path)
    ap.add_argument("build", type=Path)
    args = ap.parse_args()
    require(sys.byteorder == "little", "this replay expects a little-endian host")
    with tempfile.TemporaryDirectory() as out:
        print(json.dumps(execute(args.evidence_root, args.build.resolve(), Path(out)), indent=2))
