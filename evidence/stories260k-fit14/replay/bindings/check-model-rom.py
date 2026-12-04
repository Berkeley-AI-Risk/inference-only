"""Regenerate the fit14 ACL2 ROM book from the public checkpoint and synthesis output."""
import argparse
import hashlib
import math
import re
import struct
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parents[2]
EXP_TABLE = (EVIDENCE.parents[1] / "demos/simplestories-v2-5m/hardware/project"
             / "model_rtl_evidence/attention_sublayer/exp_neg_q30.memh")

LAYOUT = (
    ("emb", (1, 512, 64), 256), ("an", (5, 1, 64), 64),
    ("wq", (5, 64, 64), 256), ("wk", (5, 32, 64), 256),
    ("wv", (5, 32, 64), 512), ("wo", (5, 64, 64), 512),
    ("fn", (5, 1, 64), 64), ("w1", (5, 172, 64), 512),
    ("w2", (5, 64, 172), 512), ("w3", (5, 172, 64), 512),
    ("final", (1, 1, 64), 64),
)

CHECKPOINT = "b0a507e7ad0f626624f17112325e66691f9076d622e1d3274d103d00299f2696"
EXP = "c3e491c6abcd545f73dce0fabb37f86d2eed31a0334268da1e035a75f4c62a3f"
NETLIST = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"


def checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Incorrect input: {path}")
    return data


def acl2_array(values, shape):
    if len(shape) == 1:
        return "(" + " ".join(str(next(values)) for _ in range(shape[0])) + ")"
    return "(" + "\n".join(acl2_array(values, shape[1:]) for _ in range(shape[0])) + ")"


def initializer_rows(netlist):
    text = netlist.read_text()
    cells = {name: body for name, body in re.findall(r"^\s*pROM (\w+) \((.*?)\n\);",
                                                     text, re.M | re.S)}
    weights = [[f"weight_rom_weight_rom_{bank}_{bit}_s" for bit in range(10)]
               for bank in range(16)]
    exp = [f"value_mem_value_mem_0_{lane}_s" for lane in range(8)]
    groups = [*weights, ["rotary_rom"], exp]
    expected = {name for group in groups for name in group}
    if set(cells) != expected:
        raise ValueError("Native pROM inventory differs")
    params = {}
    for name, slot, raw in re.findall(r"defparam (\w+)\.INIT_RAM_([0-9A-F]{2})=256'h([0-9A-Fa-f]+);", text):
        if name in expected:
            key = name, int(slot, 16)
            if key in params or key[1] >= 64:
                raise ValueError(f"Duplicate or invalid initializer {key}")
            params[key] = int(raw, 16)
    widths = dict(re.findall(r"defparam (\w+)\.BIT_WIDTH=(\d+);", text))
    for group, width in [*((g, 1) for g in weights), (["rotary_rom"], 16), (exp, 4)]:
        for name in group:
            if widths.get(name) != str(width) or ".CLK(core_clk)" not in cells[name]:
                raise ValueError(f"Unexpected width or clock at {name}")
    def rows(planes):
        return [[params.get((name, slot), 0) for name in planes] for slot in range(64)]
    return {"weight": [row for bank in weights for row in rows(bank)],
            "rotary": rows(["rotary_rom"]), "exp": rows(exp)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--netlist", type=Path, default=EVIDENCE / "netlist/stories260k.vg")
    parser.add_argument("--exp-table", type=Path, default=EXP_TABLE)
    parser.add_argument("--book", type=Path, default=EVIDENCE / "sources/rom-inputs.lisp")
    args = parser.parse_args()
    data = checked(args.checkpoint, CHECKPOINT)
    checked(args.netlist, NETLIST)
    if struct.unpack_from("<7i", data) != (64, 172, 5, 8, 4, 512, 512):
        raise ValueError("Unexpected stories260K geometry")
    fp = [value for value, in struct.iter_unpack("<f", data[28:])]
    lines = ['(in-package "ACL2")', '(include-book "program" :ttags nil)',
             '(include-book "ihs/logops-definitions" :dir :system :ttags nil)',
             "(defconst *s14-trained-rom* '("]
    pos = 0
    for key, shape, factor in LAYOUT:
        end = pos + math.prod(shape)
        weights = [round(v * factor) for v in fp[pos:end]]
        if min(weights) < -512 or max(weights) > 511:
            raise ValueError(f"{key} exceeds signed 10-bit range")
        lines.append(f"(:{key} . {acl2_array(iter(weights), shape)})")
        pos = end
    for key in ("cos", "sin"):
        values = (round(v * 16384) for v in fp[pos:pos+512])
        lines.append(f"(:{key} . {acl2_array(values, (1, 128, 4))})")
        pos += 2048
    if pos != len(fp):
        raise ValueError("Unexpected checkpoint length")
    exp = [int(word, 16) for word in checked(args.exp_table, EXP).split()]
    if len(exp) != 4097:
        raise ValueError("Unexpected exponential table length")
    lines.extend([f"(:exp . {acl2_array(iter(exp), (1, 1, 4097))})", "))"])
    for kind, rows in initializer_rows(args.netlist).items():
        lines.append(f"(defconst *s14-{kind}-rows* '(")
        lines.extend("(" + " ".join(map(str, row)) + ")" for row in rows)
        lines.append("))")
    if ("\n".join(lines) + "\n").encode("ascii") != args.book.read_bytes():
        raise ValueError("Regenerated ROM book differs from the proof input")
    print("Matched rom-inputs.lisp byte for byte: 260,032 trained W10 weights,"
          " 1,024 rotary entries, 4,097 exponential entries and 169 fitted ROM instances.")


if __name__ == "__main__":
    main()
