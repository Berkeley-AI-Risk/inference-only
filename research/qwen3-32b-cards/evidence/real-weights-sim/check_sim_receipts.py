#!/usr/bin/env python3
"""Check the receipts of the Qwen3-32B real-weight card simulations against the dense reference hashes.

usage: python3 -I -B check_sim_receipts.py FOLDER --json OUT

FOLDER  evidence/real-weights-sim (REFERENCE.json, SHA256SUMS and one folder per cluster job)

Each job folder holds the simulation runner's log and the job's result lines; cluster paths in them are written
CLUSTER/<run>/... (two runner logs are rewritten in their first line only, see README.md). The runner compares each
die's copy of the residual with the reference after each layer and prints STAGE_BOUNDARY_OK (or, for a card's output,
PROFILE_HANDOFF_OUT_OK per die) only when all of them match. This script checks, from the receipts alone:
  1. every file listed in FOLDER/SHA256SUMS has that hash, and no other file is present;
  2. in REFERENCE.json, each card's input is the previous card's last-layer output;
  3. every reference hash printed by a runner equals REFERENCE.json at that layer, boundaries come in layer order
     with rising clocks, and the expected runs, lines and counts are present (listed in the JSON it writes).
It does not rerun anything: the die source, the stage images and the reference tools are not part of this release.
It writes a JSON summary and exits 1 on any failure.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

MODEL = "Qwen/Qwen3-32B"


def main():
    args = sys.argv[1:]
    if len(args) != 3 or args[1] != "--json":
        sys.exit(__doc__)
    root, out = Path(args[0]), Path(args[2])
    fails, checked, figures = [], [], {}

    def need(cond, what):
        (checked if cond else fails).append(what)

    listed = {}
    for line in (root / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        listed[name] = h
    present = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} - {"SHA256SUMS"}
    need(set(listed) == present, f"SHA256SUMS lists exactly the {len(present)} files present")
    for name, h in sorted(listed.items()):
        p = root / name
        need(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == h, f"sha256 {name}")

    ref = json.loads((root / "REFERENCE.json").read_text())
    layer = {}
    for c in ref["cards"]:
        for L, h in c["layer_output_sha256"].items():
            layer[int(L)] = h
    need(sorted(layer) == list(range(64)), "reference covers layers 0-63")
    for k in range(1, 4):
        prev, cur = ref["cards"][k - 1], ref["cards"][k]
        need(cur["input_sha256"] == prev["layer_output_sha256"][str(prev["last_layer"])],
             f"card {k} input = card {k - 1} output (layer {prev['last_layer']})")

    def read(job, name):
        return (root / job / name).read_text()

    def boundaries(text):
        rows = [(int(m[1]), int(m[2]), m[3]) for m in re.finditer(r"^STAGE_BOUNDARY_OK (\d+) (\d+) ([0-9a-f]{64})$",
                                                                    text, re.M)]
        for L, clk, h in rows:
            need(layer.get(L) == h, f"boundary {L} = reference")
        need(all(a[0] + 1 == b[0] and a[1] < b[1] for a, b in zip(rows, rows[1:])), "boundaries in order, clocks rise")
        return rows

    # step (a): card 0 to the layer-0 stop, with the 8B and Mistral identity control in the same job
    j = "step-a-42412598"
    r, res = read(j, "runner-card0-layer0.log"), read(j, "RESULT-LINES.txt")
    need("PASS position 0 authenticated 5120 embedding components on all eight dies at 409787 clocks" in r,
         f"{j}: embedding authenticated on all eight dies")
    m = re.search(rf"^PROFILE_LAYER0_OK {MODEL} 9707 (\d+) (\d+) ([0-9a-f]{{64}})$", r, re.M)
    need(bool(m) and m[3] == layer[0] and m[2] == "20048", f"{j}: layer 0 = reference, 20,048 ring flits")
    figures["card0_layer0_clocks"] = int(m[1]) if m else None
    need("STEPA_CARD0_LAYER0_OK" in res, f"{j}: STEPA_CARD0_LAYER0_OK")
    need("MODE_RUN_OK idq ATTEST" in res and "LAYER0_STOP 0 9707 785443 11312 8 8 222298112 3833856" in res,
         f"{j}: Qwen3-8B identity control reproduces the published 8x8 layer-0 stop line")
    need("PROFILE_LAYER0_OK mistral 1 814977 12208" in res, f"{j}: Mistral-7B identity control line present")

    # step (b): card 0, layers 0-3 and 0-15
    j = "step-b-42418348"
    cut, full, res = read(j, "runner-card0-layers0-3.log"), read(j, "runner-card0-layers0-15.log"), read(j, "RESULT-LINES.txt")
    bc, bf = boundaries(cut), boundaries(full)
    need([b[0] for b in bc] == list(range(4)) and [b[0] for b in bf] == list(range(15)),
         f"{j}: boundaries 0-3 and 0-14")
    need(bc == bf[:4], f"{j}: the two runs agree on boundaries 0-3 (layer, clock, hash)")
    need(bf[0][1] == figures["card0_layer0_clocks"], f"{j}: layer-0 clock equals step (a)")
    need("PASS position 0 authenticated 5120 embedding components on all eight dies" in full, f"{j}: embedding")
    need("STEPB_CARD0_LAYERS_0_14_OK" in res and "STEPB_CARD0_LAYERS_0_3_OK" in res, f"{j}: both stage lines OK")
    m = re.search(r"STAGE_TAIL fault (\d+) boundaries 15", res)
    need(bool(m), f"{j}: tail line recorded (build without card ports; layer 15 output not compared)")
    figures["card0_boundary_clocks"] = {str(L): c for L, c, _ in bf}
    figures["card0_tail_fault_clock"] = int(m[1]) if m else None
    gaps = [b[1] - a[1] for a, b in zip(bf, bf[1:])]
    figures["card0_layer_clocks_1_14"] = {"min": min(gaps), "max": max(gaps), "mean": round(sum(gaps) / len(gaps))}

    # hand-off: card 0's output (one-layer stage-0 card) and card 1's input, plaintext and over the card link
    def outs(job, name, done):
        r, res = read(job, name), read(job, "RESULT-LINES.txt")
        ranks = sorted(int(m[1]) for m in re.finditer(rf"^PROFILE_HANDOFF_OUT_OK (\d) 0 \d+ {layer[0]}$", r, re.M))
        need(ranks == list(range(8)), f"{job}: card OUT = reference layer 0 on all 8 dies")
        need(re.search(rf"^PROFILE_HANDOFF_OK {MODEL} 9707 layers 0 0 card_in 0 out_clock \d+ done_clock {done} "
                       rf"flits 20048 {layer[0]}$", r, re.M) is not None, f"{job}: PROFILE_HANDOFF_OK done {done}")
        return r, res

    def ins(job, name, clocks):
        r, res = read(job, name), read(job, "RESULT-LINES.txt")
        need(re.search(rf"^PROFILE_HANDOFF_IN_OK \S+ {ref['cards'][1]['input_sha256']}$", r, re.M) is not None,
             f"{job}: card IN = reference layer 15")
        b = boundaries(r)
        need([x[:2] for x in b] == [(16, clocks)], f"{job}: layer 16 = reference at {clocks}")
        return r, res

    r, res = outs("handoff-42424206", "runner-card0-out.log", 1096502)
    need("HANDOFF_CARD_OUT_OK" in res, "handoff-42424206: HANDOFF_CARD_OUT_OK")
    need("HANDOFF_CARD_IN_FAILED" in res, "handoff-42424206: its card-IN half recorded as FAILED (runner script)")
    r, res = ins("handoff-42424484", "runner-card1-in.log", 1078957)
    need("HANDOFF_CARD_IN_OK" in res, "handoff-42424484: HANDOFF_CARD_IN_OK")
    r, res = ins("handoff-link-42424483", "runner-card1-in.log", 747793)
    need("CARD_LINK_LINKED 6386591 waited 331164" in r and "HANDOFF_LINK_CARD_IN_OK" in res,
         "handoff-link-42424483: card IN over the card link, HANDOFF_LINK_CARD_IN_OK")
    need("HANDOFF_LINK_CARD_OUT_FAILED" in res, "handoff-link-42424483: its card-OUT run recorded as FAILED (harness)")
    r, res = outs("handoff-link-42429660", "runner-card0-out.log", 774158)
    need("CARD_LINK_RETIRE 0 772430" in r and "HANDOFF_LINK_CARD_OUT_OK" in res and "HANDOFF_LINK_JOB_OK" in res,
         "handoff-link-42429660: card OUT over the card link, HANDOFF_LINK_CARD_OUT_OK")

    res = {"folder": root.as_posix(), "result": "PASS" if not fails else "FAIL", "checked": checked,
           "failed": fails, "figures": figures}
    out.write_text(json.dumps(res, indent=1, sort_keys=True) + "\n")
    print(f"Q32_SIM_RECEIPTS {res['result']} checks={len(checked)} fails={len(fails)}")
    for f in fails:
        print("FAIL", f)
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
