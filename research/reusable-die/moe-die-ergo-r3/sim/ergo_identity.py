"""Derive domain-separated fixture identities for the Ergo die and card benches."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LANES, BEAT, PAGE = 128, 64, 68
LUTS = ("softmax-exp2.hex", "sigmoid_q32.hex")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def commitment(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return sha256((text + "\n").encode("ascii")).hexdigest()


def run(tool, *args):
    return subprocess.check_output([sys.executable, "-I", "-S", "-B", HERE / tool, *args],
                                   stderr=subprocess.PIPE)


def configuration(build, layers):
    files = {name: (build / name).read_bytes() for name in ("run.cfg", "sched.hex", "fence.txt")}
    rows = [line.split() for line in files["run.cfg"].decode("ascii").splitlines()
            if line and not line.startswith("#")]
    params = {r[1]: r[2] for r in rows if r[0] == "param"}
    require(int(params["layers"]) == layers and 1 <= layers <= 64, "layer profile mismatch")
    require(int(params["lanes"]) == LANES and int(params["page"]) == PAGE,
            "expected 128 lanes and 68 beats per page")
    options = ["--" + key.replace("_", "-") + "=" + value for key, value in params.items()]
    expected = run("token_shapes.py", *options).decode("ascii").splitlines()
    require(rows == [line.split() for line in expected if line and not line.startswith("#")],
            "run.cfg differs from the declared Ergo profile")
    cfg = {k: int(v) for k, v in (r for r in rows if len(r) == 2)}
    require(files["sched.hex"] == run("sched_rom.py", build / "run.cfg"), "wrong schedule")
    require(files["fence.txt"].split() == [str(cfg[k]).encode() for k in ("kv_base", "kv_hi")],
            "wrong K/V fence")
    roles = {int(r[1]): r[2] for r in rows if r[0] == "role"}
    layout = {name: sha256(raw).hexdigest() for name, raw in files.items()}
    return params, cfg, roles, layout


def region_rows(raw, rank, size, layers, cfg, roles):
    rows = []
    for line in raw.decode("utf-8").split("\n"):
        if not line or line.startswith("#"):
            match = re.match(r"# (?:build_image|make_card_idx64)\.py: die (\d+)\b", line)
            require(not match or int(match[1]) == rank, f"index rank differs from rank {rank}")
            continue
        fields = line.split()
        require(len(fields) == 7 and line.isascii(), "invalid region index line")
        role, name, layer, expert, base, beats, offset = fields
        numbers = (role, layer, expert, base, beats, offset)
        require(all(re.fullmatch("-?[0-9]+", n) for n in numbers), "invalid region integer")
        role, layer, expert, base, beats, offset = map(int, numbers)
        require(role in roles and name == roles[role] and role not in (1, 2, 9, 10),
                f"unexpected weight region {name}")
        require(-1 <= layer <= layers and -1 <= expert < 256, "invalid layer or expert")
        require(base >= 0 and beats > 0 and base % PAGE == beats % PAGE == 0
                and base + beats <= cfg["kv_base"], "unaligned region or K/V overlap")
        require(offset >= 0 and offset + LANES * BEAT * beats <= size, "region outside image")
        rows.append([role, name, layer, expert, base, beats, offset])
    require(rows, "empty region index")
    spans = sorted((r[4], r[4] + r[5]) for r in rows)
    require(all(a[1] <= b[0] for a, b in zip(spans, spans[1:])), "overlapping lane addresses")
    return rows


def hash_bytes(stream, count):
    h = sha256()
    while count:
        data = stream.read(min(count, 1 << 20))
        require(data, "short image read")
        h.update(data)
        count -= len(data)
    return h.hexdigest()


def shard(directory, suffix, rank, layers, cfg, roles):
    image = directory / f"die{rank}.img"
    raw = (directory / f"die{rank}{suffix}").read_bytes()
    size = image.stat().st_size
    rows = region_rows(raw, rank, size, layers, cfg, roles)
    # Repeated-layer fixtures can address one physical slice many times.
    # Hash it once but commit each logical assignment in the index's order.
    slices, regions = {}, []
    with image.open("rb") as stream:
        image_sha = hash_bytes(stream, size)
        require(not stream.read(1), "image grew during hashing")
        for role, name, layer, expert, base, beats, offset in rows:
            length = LANES * BEAT * beats
            key = (offset, length)
            if key not in slices:
                stream.seek(offset)
                slices[key] = hash_bytes(stream, length)
            regions.append([role, name, layer, expert, length, slices[key]])
    logical = {"rank": rank, "image_sha256": image_sha, "bytes": size,
               "regions": len(rows), "ordered_regions_sha256": commitment(regions),
               "reused_slices": len(rows) - len(slices)}
    physical = {"rank": rank, "index_sha256": commitment(rows)}
    return logical, physical, sha256(raw).hexdigest()


def derive(args):
    require(0 <= args.rank < 8 and (args.target == "die" or args.rank == 0), "invalid target rank")
    require(re.fullmatch(r"\.[A-Za-z0-9_.-]+", args.index_suffix), "invalid index suffix")
    params, cfg, roles, files = configuration(args.build, args.layers)
    luts = {name: sha256((args.build / name).read_bytes()).hexdigest()
            for name in LUTS if (args.build / name).exists()}
    require(len(luts) in (0, 2), "incomplete numerical tables")
    ranks = [args.rank] if args.target == "die" else range(8)
    shards, placements, indices = [], [], {}
    for rank in ranks:
        logical, physical, raw_sha = shard(args.images, args.index_suffix, rank, args.layers,
                                           cfg, roles)
        shards.append(logical)
        placements.append(physical)
        indices[str(rank)] = raw_sha
    layout = {"schema": "ergo-layout-v1", "lanes": LANES, "beat_bytes": BEAT,
              "page_beats": PAGE, "packing": "lane-major little-endian", "files": files,
              "ranks": placements}
    layout_sha = commitment(layout)
    model = {
        "schema": "ergo-model-v1", "fixture_only": True, "target": args.target,
        "layers": args.layers, "parameters": params, "layout_sha256": layout_sha,
        "fixture": "aliased-regions" if any(s["reused_slices"] for s in shards) else "partial",
        "geometry": {"ranks": 8, "hidden": 8192, "query_heads": 64, "kv_heads": 8,
                     "head_width": 128, "experts": 256, "selected": 8, "vocabulary": 262144},
        "encoding": {"expert": "MXFP4 E8M0", "projection": params["wfmt"],
                     "head": "BF16", "embedding": "FP32", "lut_sha256": luts},
        "shards": shards,
    }
    model_sha = commitment(model)
    require(args.expect is None or args.expect == model_sha, "unexpected Ergo fixture model")
    return {"model_sha256": model_sha, "layout_sha256": layout_sha, "model": model,
            "layout": layout, "index_file_sha256": indices}


def header(record):
    model = record["model"]
    images = {s["rank"]: s["image_sha256"] for s in model["shards"]}
    indices = record["index_file_sha256"]
    files = {**record["layout"]["files"], **model["encoding"]["lut_sha256"]}
    lines = ["#pragma once", "namespace ergo_identity {"]
    for key in ("model_sha256", "layout_sha256"):
        lines.append(f'constexpr char {key}[] = "{record[key]}";')
    for name, values in (("images", [images.get(r, "") for r in range(8)]),
                         ("indices", [indices.get(str(r), "") for r in range(8)])):
        lines.append(f"constexpr const char* {name}[] = {{" + ", ".join(map(json.dumps, values)) + "};")
    lines.append("constexpr const char* files[][2] = {")
    lines.extend(f'    {{"{name}", "{digest}"}},' for name, digest in files.items())
    return "\n".join(lines + ["};", "}", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--images", required=True, type=Path)
    parser.add_argument("--layers", required=True, type=int)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--target", choices=("die", "card"), required=True)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--index-suffix", default=".img.idx")
    parser.add_argument("--expect", help="preselected lowercase fixture model SHA-256")
    args = parser.parse_args()
    record = derive(args)
    (args.build / "src/ergo_identity_values.h").write_text(header(record), encoding="ascii")
    (args.build / "identity.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n",
                                               encoding="ascii")
    print(record["model_sha256"], record["layout_sha256"])


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Ergo identity refused: {exc}")
