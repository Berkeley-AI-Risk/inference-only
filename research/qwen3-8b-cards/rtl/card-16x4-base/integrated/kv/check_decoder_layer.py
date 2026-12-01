"""Verify four authenticated exchanges and the eight delivered copies of the complete layer residual."""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import hmac
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_residual import trained_inputs, require

STAGES = (
    ("self_attn.attention", 512),
    ("self_attn.o_proj", 512),
    ("mlp.gate_product", 1536),
    ("mlp.down_proj", 512),
)
FLITS_PER_LANE = 707


def verify_links(raw, boundaries, generation, position, key_index, layer=0):
    require(len(raw) == 16 * FLITS_PER_LANE * 33, "incomplete physical link capture")
    lanes = [[] for _ in range(16)]
    for index in range(0, len(raw), 33):
        lane = raw[index]
        require(lane < 16, "link number")
        lanes[lane].append(raw[index+1:index+33])
    require(all(len(lane) == FLITS_PER_LANE for lane in lanes), "per-link coverage")
    key = b"".join((0x01020304 + key_index + i).to_bytes(4, "big") for i in reversed(range(8)))
    offset = 0
    summaries = {}
    for stage, (tensor, half_bytes) in enumerate(STAGES):
        chunks = [min(1024, half_bytes - i) for i in range(0, half_bytes, 1024)]
        flits_per_phase = sum(1 + size // 32 for size in chunks)
        sources = {}
        for phase in range(7):
            for lane, packets in enumerate(lanes):
                rank, direction = divmod(lane, 2)
                hop = -1 if direction else 1
                origin = (rank - phase * hop) % 8
                cursor = offset + phase * flits_per_phase
                byte_offset = 0
                for size in chunks:
                    header = struct.pack("<HHBBBBBBHHH", generation & 65535, position, layer, stage, phase,
                                         rank, (rank+hop) % 8, origin, byte_offset, size, generation >> 16)
                    body = b"".join(packets[cursor+1:cursor+1+size//32])
                    expected = header + hmac.digest(key, header + body, "sha256")[:16]
                    require(packets[cursor] == expected, (tensor, lane, phase, byte_offset, "header or HMAC"))
                    identity = (origin, direction, byte_offset)
                    if phase == 0:
                        sources[identity] = body
                    else:
                        require(body == sources[identity], (tensor, lane, phase, byte_offset, "relay payload"))
                    byte_offset += size
                    cursor += 1 + size // 32
        whole = b"".join(sources[k] for k in sorted(sources))
        digest = sha256(whole).hexdigest()
        require(len(whole) == 16*half_bytes and digest == boundaries[f"model.layers.{layer}." + tensor], tensor)
        summaries[tensor] = {"frame_count": 112*len(chunks), "bytes": len(whole), "sha256": digest}
        offset += 7 * flits_per_phase
    require(offset == FLITS_PER_LANE, "stage coverage")
    return summaries


def check_complete_job(folder, name, oracle, position, generation, key):
    boundaries = oracle["steps"][position]["boundaries"]
    stages = verify_links((folder / (name + ".wire")).read_bytes(), boundaries, generation, position, key)
    expected = boundaries["model.layers.0"]
    for rank in range(8):
        word = (folder / f"{name}-{rank}.bin").read_bytes()
        require(len(word) == 8192 and sha256(word).hexdigest() == expected, (name, rank, "layer residual"))
    return {"exchanges": stages, "eight_residual_copies_sha256": expected}


def check_suite(root, binary, capture):
    model, metadata, rom, offsets, inputs, oracle, pin = trained_inputs(root)
    layout = json.loads((model.parent / "layout.json").read_bytes())
    matrices = {m["kind"]: m for m in layout["matrices"] if m["layer"] == 0}
    vectors = {v["kind"]: v["offset"] for v in layout["vectors"] if v["layer"] == 0}
    offsets.extend(matrices[k][field] for k in range(3, 7) for field in ("codes_offset", "scales_offset"))
    offsets.append(vectors[3])
    counts = {}
    if capture is not None:
        capture.mkdir(parents=True, exist_ok=False)
    with (TemporaryDirectory() if capture is None else nullcontext(capture)) as tmp:
        folder = Path(tmp)
        cmd = [binary, model, metadata, folder, *map(str, offsets)]
        output = subprocess.check_output(cmd, cwd=rom, text=True)
        for line in output.splitlines():
            name, *fields = line.split()
            require(name not in counts and len(fields) == 5, line)
            clocks, writes, reads, flits, held = map(int, fields)
            counts[name] = dict(clocks=clocks, writes=writes, reads=reads, flits=flits, held=held)
        require(list(counts) == ["first", "second", "prior-generation", "wrong-tag", "bad-record", "withdraw", "after-clear"],
                "trial order")
        for name, pos, gen, key in (("first", 0, 1, 0), ("second", 1, 1, 0), ("after-clear", 0, 65541, 31)):
            row = counts[name]
            require((row["writes"], row["reads"], row["flits"]) == (8, 8*(pos+1), 16*FLITS_PER_LANE)
                    and row["held"] >= 17, (name, "transaction accounting"))
            row.update(check_complete_job(folder, name, oracle, pos, gen, key))
        for name in ("prior-generation", "wrong-tag", "bad-record", "withdraw"):
            require(not list(folder.glob(name + "-*.bin")), (name, "unexpected output"))
        require(16*588 < counts["prior-generation"]["flits"] < 16*FLITS_PER_LANE, "wrong replay stage")
        require(16*238 < counts["wrong-tag"]["flits"] < 16*FLITS_PER_LANE, "wrong corruption stage")
        require(counts["bad-record"]["flits"] == 0 and counts["bad-record"]["reads"] > 0, "record corruption")
        require(counts["withdraw"]["flits"] == 16*FLITS_PER_LANE and counts["withdraw"]["held"] == 9, "held withdrawal")
    return {"oracle_sha256": pin, "input_tokens": inputs, "layer": 0, "physical_ranks": 8, "jobs": counts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "binary", "receipt"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--capture", type=Path, help="Keep raw link and receiver bytes in a new directory")
    args = parser.parse_args()
    result = check_suite(args.root.resolve(), args.binary.resolve(), args.capture.resolve() if args.capture else None)
    args.receipt.write_text(json.dumps(result, indent=2) + "\n")
    print("All trained layer residuals, 1680 neighbor frames and four fail-closed cases checked.")
