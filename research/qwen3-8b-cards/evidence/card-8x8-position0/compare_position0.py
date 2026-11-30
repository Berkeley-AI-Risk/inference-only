#!/usr/bin/env python3
"""8x8 card, position 0: compare the captured layer outputs and the published token with the dense oracle.

  python3 -I compare_position0.py make RUN_DIR OUT_DIR
      RUN_DIR holds the card run's runner.log and wire/position-0-rank-N.bin (N = 0..7). Writes
      OUT_DIR/POSITION-0-LINES.txt (the run's BIND_READY, COMMAND, WEIGHT_KEYS, BOUNDARY 0 and TOKEN 0 lines,
      in log order) and OUT_DIR/CAPTURE-SHA256.txt (for each die: the sha256 of the whole position-0
      capture and of each 8,192-byte layer slice). The captures themselves are not kept.

  python3 -I compare_position0.py check ORACLE_JSON_GZ RUN_A RUN_B [--json OUT]
      RUN_A and RUN_B are folders written by `make` (a full run and its rerun). Checks:
      - the oracle file's sha256, its prompt [9707] and its step-0 token;
      - in each run, all 35 layers (0..34) on every one of the 8 dies: the layer slice's sha256 equals the
        oracle's digest of model.layers.L at step 0 (280 checks per run);
      - in each run, the TOKEN 0 line reports input 9707 and the oracle's step-0 token, and there is one
        BOUNDARY 0 line per layer 0..34;
      - the two runs' line files and capture hashes are identical (the rerun agrees bit for bit).
      Exits 1 on any difference.

Scope: position 0 only. Layer 35 and the output head are checked only through the token. Simulation only.
"""
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

ORACLE_SHA256 = "3f769b6a6263d37c1a7b874279c780682df2d59f5009488ad7999cbf4779e475"
DIES, LAYERS, SLICE = 8, 35, 8192
LINE = re.compile(r"^(BIND_READY |COMMAND |WEIGHT_KEYS |BOUNDARY 0 |TOKEN 0 )")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def make(run, out):
    out.mkdir(parents=True, exist_ok=False)
    lines = [l for l in (run / "runner.log").read_text().splitlines() if LINE.match(l)]
    (out / "POSITION-0-LINES.txt").write_text("".join(l + "\n" for l in lines))
    rows = []
    for d in range(DIES):
        data = (run / "wire" / f"position-0-rank-{d}.bin").read_bytes()
        if len(data) != LAYERS * SLICE:
            sys.exit(f"die {d}: {len(data)} bytes, expected {LAYERS * SLICE}")
        rows.append(f"{sha(data)}  die-{d} all-layers {len(data)}\n")
        for layer in range(LAYERS):
            rows.append(f"{sha(data[layer * SLICE:(layer + 1) * SLICE])}  die-{d} layer-{layer}\n")
    (out / "CAPTURE-SHA256.txt").write_text("".join(rows))
    print(f"MADE {out} lines={len(lines)} capture_rows={len(rows)}")


def read_run(folder, oracle, bad, name):
    lines = (folder / "POSITION-0-LINES.txt").read_text().splitlines()
    caps = {}
    for l in (folder / "CAPTURE-SHA256.txt").read_text().splitlines():
        h, _, rest = l.partition("  ")
        caps[tuple(rest.split()[:2])] = h
    step0 = oracle["steps"][0]
    checks = mismatches = 0
    for d in range(DIES):
        for layer in range(LAYERS):
            checks += 1
            got = caps.get((f"die-{d}", f"layer-{layer}"))
            if got != step0["boundaries"][f"model.layers.{layer}"]:
                mismatches += 1
                bad.append(f"{name}: die {d} layer {layer} differs from the oracle")
    bounds = sorted(int(l.split()[2]) for l in lines if l.startswith("BOUNDARY 0 "))
    if bounds != list(range(LAYERS)):
        bad.append(f"{name}: BOUNDARY 0 lines for layers {bounds}")
    tok = [l.split() for l in lines if l.startswith("TOKEN 0 ")]
    if len(tok) != 1 or tok[0][2] != "9707" or int(tok[0][3]) != step0["token"]:
        bad.append(f"{name}: TOKEN 0 line {tok}")
    return {"layer_checks": checks, "mismatches": mismatches, "token_line": " ".join(tok[0]) if tok else None,
            "lines_sha256": sha((folder / "POSITION-0-LINES.txt").read_bytes()),
            "captures_sha256": sha((folder / "CAPTURE-SHA256.txt").read_bytes())}


def check(oracle_path, a, b, out):
    bad = []
    raw = oracle_path.read_bytes()
    if sha(raw) != ORACLE_SHA256:
        sys.exit(f"oracle sha256 {sha(raw)} is not {ORACLE_SHA256}")
    oracle = json.loads(gzip.decompress(raw))
    if oracle["prompt"] != [9707]:
        bad.append(f"oracle prompt {oracle['prompt']}")
    runs = {"full": read_run(a, oracle, bad, "full"), "rerun": read_run(b, oracle, bad, "rerun")}
    for f in ("POSITION-0-LINES.txt", "CAPTURE-SHA256.txt"):
        if (a / f).read_bytes() != (b / f).read_bytes():
            bad.append(f"rerun differs: {f}")
    result = {"schema": "qwen3-8b-card-position0-v1", "oracle_sha256": ORACLE_SHA256, "prompt": oracle["prompt"],
              "oracle_token_step0": oracle["steps"][0]["token"], "dies": DIES, "layers_checked": f"0..{LAYERS - 1}",
              "runs": runs, "rerun_identical": not any(x.startswith("rerun differs") for x in bad),
              "verdict": "PASS" if not bad else "FAIL", "problems": bad,
              "scope": "position 0 only; layers 0-34 bit-exact on every die; layer 35 and the head checked only "
                       "through the token; simulation only"}
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if out:
        Path(out).parent.mkdir(parents=True, exist_ok=True)
        Path(out).write_text(text)
    for r, v in runs.items():
        print(f"{r}: {v['layer_checks']} layer checks, {v['mismatches']} mismatches; {v['token_line']}")
    print(f"POSITION0 {result['verdict']} rerun_identical={result['rerun_identical']}")
    sys.exit(0 if not bad else 1)


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "make":
        make(Path(sys.argv[2]), Path(sys.argv[3]))
    elif len(sys.argv) in (5, 7) and sys.argv[1] == "check":
        out = sys.argv[6] if len(sys.argv) == 7 and sys.argv[5] == "--json" else None
        check(Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4]), out)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
