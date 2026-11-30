"""Verify four authenticated exchanges and the eight delivered copies of the complete layer residual.

GCM arm (internal review): every frame is AES-256-GCM; the checker opens each frame with peer_gcm.py and
compares plaintexts. Relayed frames carry different ciphertext on each hop.
"""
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
from peer_gcm import open_frame

# Gathered tensor and its size in bytes (BF16). A rank's shard is 1/ranks of it, sent as two halves.
STAGES = (
    ("self_attn.attention", 8192),
    ("self_attn.o_proj", 8192),
    ("mlp.gate_product", 24576),
    ("mlp.down_proj", 8192),
)
# Stage byte of the frame header: eight ranks send the bare stage; sixteen bind the group width
# into it with the reference model's code (qwen_card_shape.sv STAGE_WIDTH_CODE, full-decoder/ring.py).
WIDTH_CODE = {8: 0x00, 16: 0x30}


def frame_sizes(half_bytes):
    return [min(1024, half_bytes - i) for i in range(0, half_bytes, 1024)]


def flits_per_lane(ranks=8):
    """Flits one lane sends in the four exchanges of a layer: ranks-1 phases of one half-shard each."""
    return (ranks - 1) * sum(1 + size // 32 for _, total in STAGES for size in frame_sizes(total // (2 * ranks)))


FLITS_PER_LANE = flits_per_lane(8)
require(FLITS_PER_LANE == 707 and flits_per_lane(16) == 780, "ring flit counts")


def verify_links(raw, boundaries, generation, position, key_index, layer=0, ranks=8, sequence=0):
    per_lane = flits_per_lane(ranks)
    require(len(raw) == 2 * ranks * per_lane * 33, "incomplete physical link capture")
    lanes = [[] for _ in range(2 * ranks)]
    for index in range(0, len(raw), 33):
        lane = raw[index]
        require(lane < 2 * ranks, "link number")
        lanes[lane].append(raw[index+1:index+33])
    require(all(len(lane) == per_lane for lane in lanes), "per-link coverage")
    key = b"".join((0x01020304 + key_index + i).to_bytes(4, "big") for i in reversed(range(8)))
    offset = 0
    summaries = {}
    for stage, (tensor, total_bytes) in enumerate(STAGES):
        half_bytes = total_bytes // (2 * ranks)
        chunks = frame_sizes(half_bytes)
        flits_per_phase = sum(1 + size // 32 for size in chunks)
        sources = {}
        for phase in range(ranks - 1):
            for lane, packets in enumerate(lanes):
                rank, direction = divmod(lane, 2)
                hop = -1 if direction else 1
                origin = (rank - phase * hop) % ranks
                cursor = offset + phase * flits_per_phase
                byte_offset = 0
                for size in chunks:
                    header = struct.pack("<HHBBBBBBHHH", generation & 65535, position, layer, WIDTH_CODE[ranks] | stage, phase,
                                         rank, (rank+hop) % ranks, origin, byte_offset, size, generation >> 16)
                    cipher = b"".join(packets[cursor+1:cursor+1+size//32])
                    require(packets[cursor][:16] == header, (tensor, lane, phase, byte_offset, "header"))
                    try:
                        body = open_frame(key, header, packets[cursor][16:], cipher, sender=rank,
                                          receiver=(rank+hop) % ranks, generation=generation, position=position,
                                          layer=layer, stage=WIDTH_CODE[ranks] | stage, phase=phase, origin=origin,
                                          byte_offset=byte_offset, sequence=sequence)
                    except Exception:
                        require(False, (tensor, lane, phase, byte_offset, "GCM tag"))
                    require(cipher != body, (tensor, lane, phase, byte_offset, "payload sent in clear"))
                    identity = (origin, direction, byte_offset)
                    if phase == 0:
                        sources[identity] = body
                    else:
                        require(body == sources[identity], (tensor, lane, phase, byte_offset, "relay payload"))
                    byte_offset += size
                    cursor += 1 + size // 32
        whole = b"".join(sources[k] for k in sorted(sources))
        digest = sha256(whole).hexdigest()
        require(len(whole) == total_bytes and digest == boundaries[f"model.layers.{layer}." + tensor], tensor)
        summaries[tensor] = {"frame_count": 2*ranks*(ranks-1)*len(chunks), "bytes": len(whole), "sha256": digest}
        offset += (ranks - 1) * flits_per_phase
    require(offset == per_lane, "stage coverage")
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
