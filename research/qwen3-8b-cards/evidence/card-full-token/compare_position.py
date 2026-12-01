#!/usr/bin/env python3
"""Full card, one position: compare the captured layer outputs and the published tokens with the dense oracle.

  python3 -I compare_position.py make DIES POSITION RUN_DIR OUT_DIR
      RUN_DIR holds the card run's runner.log and wire/position-P-rank-N.bin (N = 0..DIES-1). Writes
      OUT_DIR/POSITION-P-LINES.txt (the run's BIND_READY, COMMAND and WEIGHT_KEYS lines, its BOUNDARY P lines
      and its TOKEN lines for positions 0..P, in log order) and OUT_DIR/CAPTURE-SHA256.txt (for each die: the
      sha256 of the whole position-P capture and of each 8,192-byte layer slice). The captures are not kept.

  python3 -I compare_position.py check DIES POSITION ORACLE_JSON_GZ RUN_A RUN_B [--json OUT]
      RUN_A and RUN_B are folders written by `make` (a full run and its rerun). Checks:
      - the oracle file's sha256, its prompt [9707] and its tokens for steps 0..P;
      - in each run, all 35 layers (0..34) on every die: the layer slice's sha256 equals the oracle's digest
        of model.layers.L at step P (35 x DIES checks per run);
      - in each run, one BOUNDARY P line per layer 0..34, and one TOKEN q line for each q = 0..P whose input
        is the prompt token (q = 0) or the oracle's step q-1 token, and whose output is the oracle's step q token;
      - the two runs' line files and capture hashes are identical (the rerun agrees bit for bit).
      Exits 1 on any difference.

Scope: position P only. Layer 35 and the output head are checked only through the token. Simulation only.
With DIES=8 and POSITION=0 it makes the same checks as evidence/card-8x8-position0/compare_position0.py.
"""
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

ORACLE_SHA256 = "3f769b6a6263d37c1a7b874279c780682df2d59f5009488ad7999cbf4779e475"
LAYERS, SLICE, PROMPT = 35, 8192, 9707


def sha(b):
    return hashlib.sha256(b).hexdigest()


def wanted(line, pos):
    if line.startswith(("BIND_READY ", "COMMAND ", "WEIGHT_KEYS ", f"BOUNDARY {pos} ")):
        return True
    m = re.match(r"^TOKEN (\d+) ", line)
    return bool(m) and int(m.group(1)) <= pos


def make(dies, pos, run, out):
    out.mkdir(parents=True, exist_ok=False)
    lines = [l for l in (run / "runner.log").read_text().splitlines() if wanted(l, pos)]
    (out / f"POSITION-{pos}-LINES.txt").write_text("".join(l + "\n" for l in lines))
    rows = []
    for d in range(dies):
        data = (run / "wire" / f"position-{pos}-rank-{d}.bin").read_bytes()
        if len(data) != LAYERS * SLICE:
            sys.exit(f"die {d}: {len(data)} bytes, expected {LAYERS * SLICE}")
        rows.append(f"{sha(data)}  die-{d} all-layers {len(data)}\n")
        for layer in range(LAYERS):
            rows.append(f"{sha(data[layer * SLICE:(layer + 1) * SLICE])}  die-{d} layer-{layer}\n")
    (out / "CAPTURE-SHA256.txt").write_text("".join(rows))
    print(f"MADE {out} lines={len(lines)} capture_rows={len(rows)}")


def read_run(dies, pos, folder, oracle, bad, name):
    lines = (folder / f"POSITION-{pos}-LINES.txt").read_text().splitlines()
    caps = {}
    for l in (folder / "CAPTURE-SHA256.txt").read_text().splitlines():
        h, _, rest = l.partition("  ")
        caps[tuple(rest.split()[:2])] = h
    if len(caps) != dies * (LAYERS + 1):
        bad.append(f"{name}: {len(caps)} capture rows, expected {dies * (LAYERS + 1)}")
    step = oracle["steps"][pos]
    checks = mismatches = 0
    for d in range(dies):
        for layer in range(LAYERS):
            checks += 1
            if caps.get((f"die-{d}", f"layer-{layer}")) != step["boundaries"][f"model.layers.{layer}"]:
                mismatches += 1
                bad.append(f"{name}: die {d} layer {layer} differs from the oracle")
    bounds = sorted(int(l.split()[2]) for l in lines if l.startswith(f"BOUNDARY {pos} "))
    if bounds != list(range(LAYERS)):
        bad.append(f"{name}: BOUNDARY {pos} lines for layers {bounds}")
    token_lines = []
    for q in range(pos + 1):
        tok = [l.split() for l in lines if l.startswith(f"TOKEN {q} ")]
        want_in = PROMPT if q == 0 else oracle["steps"][q - 1]["token"]
        if len(tok) != 1 or int(tok[0][2]) != want_in or int(tok[0][3]) != oracle["steps"][q]["token"]:
            bad.append(f"{name}: TOKEN {q} line {tok}")
        token_lines.append(" ".join(tok[0]) if tok else None)
    return {"layer_checks": checks, "mismatches": mismatches, "token_lines": token_lines,
            "lines_sha256": sha((folder / f"POSITION-{pos}-LINES.txt").read_bytes()),
            "captures_sha256": sha((folder / "CAPTURE-SHA256.txt").read_bytes())}


def check(dies, pos, oracle_path, a, b, out):
    bad = []
    raw = oracle_path.read_bytes()
    if sha(raw) != ORACLE_SHA256:
        sys.exit(f"oracle sha256 {sha(raw)} is not {ORACLE_SHA256}")
    oracle = json.loads(gzip.decompress(raw))
    if oracle["prompt"] != [PROMPT]:
        bad.append(f"oracle prompt {oracle['prompt']}")
    runs = {"full": read_run(dies, pos, a, oracle, bad, "full"), "rerun": read_run(dies, pos, b, oracle, bad, "rerun")}
    for f in (f"POSITION-{pos}-LINES.txt", "CAPTURE-SHA256.txt"):
        if (a / f).read_bytes() != (b / f).read_bytes():
            bad.append(f"rerun differs: {f}")
    result = {"schema": "qwen3-8b-card-position-v1", "oracle_sha256": ORACLE_SHA256, "prompt": oracle["prompt"],
              "position": pos, "oracle_tokens": [oracle["steps"][q]["token"] for q in range(pos + 1)],
              "dies": dies, "layers_checked": f"0..{LAYERS - 1}", "runs": runs,
              "rerun_identical": not any(x.startswith("rerun differs") for x in bad),
              "verdict": "PASS" if not bad else "FAIL", "problems": bad,
              "scope": f"position {pos} only; layers 0-34 bit-exact on every die; layer 35 and the head checked "
                       "only through the token; simulation only"}
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(text)
    for r, v in runs.items():
        print(f"{r}: {v['layer_checks']} layer checks, {v['mismatches']} mismatches; {v['token_lines'][-1]}")
    print(f"POSITION{pos} DIES{dies} {result['verdict']} rerun_identical={result['rerun_identical']}")
    sys.exit(0 if not bad else 1)


def main():
    a = sys.argv[1:]
    if len(a) == 5 and a[0] == "make":
        make(int(a[1]), int(a[2]), Path(a[3]), Path(a[4]))
    elif len(a) in (6, 8) and a[0] == "check":
        out = a[7] if len(a) == 8 and a[6] == "--json" else None
        check(int(a[1]), int(a[2]), Path(a[3]), Path(a[4]), Path(a[5]), out)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
