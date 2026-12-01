#!/usr/bin/env python3
"""Check an F2 run's receipts against the published native reference traces.

usage: python3 -I -B check_f2_receipts.py SHAPE RECEIPTS REFS --json OUT

SHAPE     z2sc  (eight-bank die split over two FPGAs, cut 0x2a)
          s16c  (four-bank die split over two FPGAs, cut s16c, tag 0x16042C)
          z2s16 (four-bank die, whole, one FPGA, tag 0x16042B)
RECEIPTS  the run's receipt folder (for example evidence/fpga-f2/z2sc-pair)
REFS      the folder holding the published native traces native-pins.hex.gz,
          native-trained-pins.hex.gz and native-trained-damaged-pins.hex.gz

The traces themselves are not shipped with the receipts (they are hundreds of megabytes). On the F2
instance each trace was compared with `cmp` to the native reference and its sha256 was recorded in the
receipts. This script checks, from the receipts alone:
  1. every file listed in RECEIPTS/SHA256SUMS has that hash, and no other file is present;
  2. the sha256 of each decompressed native reference equals the trace sha256 in the receipts
     (TRACE-SHA256.txt, the per-replay check files and the F2 strict checker's rows);
  3. each replay's check file says `cmp: identical`, `RESULT <row> PASS`, and gives the expected edge count,
     and each run log ends rc=0 with the same edge count on every side;
  4. every identity read reports the expected identity tag and PROBE_BITS=0 on every slot;
  5. the F2 strict checker (strict-f2/STRICT.txt; for s16c, whose run script runs only the F2 variant,
     strict/STRICT.txt) reports STRICT_FINAL PASS rows=3/3.
It writes a JSON summary of what it checked (no hashes of the receipt files themselves) and exits 1 on any
failure.
"""
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

SHAPES = {
    # rows: (row name, reference file, edge count); identity: per-slot tag regex
    "z2sc": {
        "rows": [("49", "native-pins.hex.gz", 499636),
                 ("clean", "native-trained-pins.hex.gz", 299105),
                 ("damaged", "native-trained-damaged-pins.hex.gz", 269174)],
        "slots": {"0": "0x00002a", "1": "0x00002a"},
        "sides": ["A", "B"],
        "strict": "strict-f2/STRICT.txt",
    },
    "s16c": {
        "rows": [("49", "native-pins.hex.gz", 499636),
                 ("clean", "native-trained-pins.hex.gz", 299105),
                 ("damaged", "native-trained-damaged-pins.hex.gz", 269174)],
        "slots": {"0": "0x16042c", "1": "0x16042c"},
        "sides": ["A", "B"],
        "strict": "strict/STRICT.txt",
    },
    "z2s16": {
        "rows": [("49", "native-pins.hex.gz", 499636),
                 ("clean", "native-trained-pins.hex.gz", 299105),
                 ("damaged", "native-trained-damaged-pins.hex.gz", 269174)],
        "slots": {"0": "0x16042b"},
        "sides": ["A"],
        "strict": "strict-f2/STRICT.txt",
    },
}


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha_gz(p):
    h = hashlib.sha256()
    with gzip.open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def main():
    args = sys.argv[1:]
    if len(args) != 5 or args[3] != "--json" or args[0] not in SHAPES:
        sys.exit(__doc__)
    shape, rec, refs, out = args[0], Path(args[1]), Path(args[2]), Path(args[4])
    spec = SHAPES[shape]
    fails, checked = [], {"shape": shape, "rows": {}}

    # 1. the receipts' own hash list
    sums = {}
    for line in (rec / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        sums[name] = h
    present = sorted(p.relative_to(rec).as_posix() for p in rec.rglob("*") if p.is_file())
    for name in present:
        if name != "SHA256SUMS" and name not in sums:
            fails.append(f"unlisted file {name}")
    for name, h in sums.items():
        if not (rec / name).is_file():
            fails.append(f"missing {name}")
        elif sha_file(rec / name) != h:
            fails.append(f"hash mismatch {name}")
    checked["receipt_files"] = len(sums)

    traces = {}
    for line in (rec / "TRACE-SHA256.txt").read_text().splitlines():
        h, name = line.split()
        traces[name] = h
    strict = (rec / spec["strict"]).read_text()
    for row, ref, edges in spec["rows"]:
        r = {}
        ref_sha = sha_gz(refs / ref)
        r["reference_sha256"] = ref_sha
        trace_name = {"49": "host-pins.hex", "clean": "host-trained-pins.hex",
                      "damaged": "host-trained-damaged-pins.hex"}[row]
        if traces.get(trace_name) != ref_sha:
            fails.append(f"{row}: TRACE-SHA256 {traces.get(trace_name)} != reference {ref_sha}")
        chk = (rec / f"check-{row}.txt").read_text()
        if "cmp: identical" not in chk:
            fails.append(f"{row}: check file has no 'cmp: identical'")
        if f"sha256 {ref_sha} OK" not in chk:
            fails.append(f"{row}: check file sha256 line differs from the reference")
        if f"RESULT {row} PASS" not in chk:
            fails.append(f"{row}: no RESULT {row} PASS")
        if f"edges {edges}" not in chk.splitlines()[0]:
            fails.append(f"{row}: expected edges {edges}")
        log = (rec / f"{row}.log").read_text()
        if not log.rstrip().endswith("rc=0"):
            fails.append(f"{row}: run log does not end rc=0")
        m = re.search(r"^HOST edges=(\d+)((?: cycle_[AB]=\d+)+)", log, re.M)
        if not m or int(m.group(1)) != edges or any(int(c) != edges for c in re.findall(r"cycle_[AB]=(\d+)", m.group(2))):
            fails.append(f"{row}: HOST edges/cycle line differs from {edges}")
        if not re.search(r"^HOST backend=F2 .*probe=0$", log, re.M):
            fails.append(f"{row}: HOST line lacks backend=F2 ... probe=0")
        if not re.search(rf"^ROW \S+ {row} PASS trace=\[{ref_sha}\]", strict, re.M):
            fails.append(f"{row}: F2 strict checker row is not PASS on the reference hash")
        r["edges"] = edges
        r["result"] = "PASS" if not [f for f in fails if f.startswith(row + ":")] else "FAIL"
        checked["rows"][row] = r

    ident = sorted(p.name for p in rec.glob("identity-*.txt")) + ["smoke-info.txt"]
    for name in ident:
        text = (rec / name).read_text()
        for slot, tag in spec["slots"].items():
            m = re.search(rf"^SLOT {slot} .*tag {tag}\b.*PROBE_BITS=0\b", text, re.M | re.I)
            if not m:
                fails.append(f"{name}: slot {slot} lacks tag {tag} with PROBE_BITS=0")
    checked["identity_reads"] = len(ident)
    if "STRICT_FINAL PASS rows=3/3" not in strict:
        fails.append("F2 strict checker: no STRICT_FINAL PASS rows=3/3")
    checked["strict_f2"] = "PASS rows=3/3" if "STRICT_FINAL PASS rows=3/3" in strict else "FAIL"
    checked["fails"] = fails
    checked["result"] = "PASS" if not fails else "FAIL"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(checked, indent=1, sort_keys=True) + "\n")
    for f in fails:
        print("FAIL", f)
    print(f"F2_RECEIPTS {checked['result']} shape={shape} rows={len(spec['rows'])} files={len(sums)}")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
