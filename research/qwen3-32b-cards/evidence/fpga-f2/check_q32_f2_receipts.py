#!/usr/bin/env python3
"""Check the receipts of the F2 run of the Qwen3-32B four-bank die on two FPGAs.

usage: python3 -I -B check_q32_f2_receipts.py RECEIPTS --json OUT

RECEIPTS  the run's receipt folder (evidence/fpga-f2/q32s16-pair)

The traces and the whole-die reference traces are not shipped (several hundred megabytes each, and the die source
that produced the references is not part of this release). On the F2 instance each trace was compared with its
whole-die reference, and its sha256 was recorded. This script checks, from the receipts alone:
  1. every file listed in RECEIPTS/SHA256SUMS has that hash, and no other file is present;
  2. TRACE-SHA256.txt, each replay's check file and the expected values below give the same trace sha256;
  3. each replay's check file ends `RESULT <row> PASS`, its bench line equals the expected one, the host saw the
     same number of die clock edges on both sides, and its run log ends rc=0 with that edge count;
  4. every identity read reports identity tag 0x32042c, the expected port widths and PROBE_BITS=0 on both slots;
  5. the smoke tests pass and the run's final check reports CHECK_FINAL PASS rows=4/4.
It writes a JSON summary of what it checked and exits 1 on any failure.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

CUT = "dbc45010affbde16c3418e5687636936babec62f3de044fce8ddd02212d9f3ee"
PASS49 = ("PASS 507828 target rising edges, 1523486 phase comparisons; key withdrawal, two binds, stalled bank 0 "
          "burst, bad reply, invalid STEP")
ROWS = {
    # row: (edges, bench line, {trace: sha256})
    "h49": (507828, PASS49,
            {"h49/host-pins.hex": "8344b4c359751e8871c3d28143b96574ff81c6ecdd71fdb9039a31a07fb56e35"}),
    "db49": (507828, PASS49,
             {"db49/sw-pins.txt": "ad9821a1c1878fe72e732aa1321410e3e414586cb6089eb5bb9a243b77e21ba6",
              "db49/full-pins.hex": "5007cb74e422de23e009f6b54033eac881b3d113e939bb009926d6472778dace"}),
    "dbclear": (875117, "PASS clear scenario: 875117 edges, 5 checks, 30 die flits, 28 neighbour flits, 4 sessions",
                {"dbclear/sw-pins.txt": "e31ece01b2f4f5d1bd80a6da5b5ba261e0e71d9047836002004da4b2bb59d20f"}),
}
SLOTS = {"0": ("A", "2641", "61", "917", "4073"), "1": ("B", "1359", "1049", "4073", "917")}
IDENT = re.compile(r"^SLOT (\d) ID=0x52414e4b INFO=0x32042c4([12]) \(side '([AB])', tag 0x32042c\) IN_BITS=(\d+) "
                   r"OUT_BITS=(\d+) PEER_IN_BITS=(\d+) PEER_OUT_BITS=(\d+) PROBE_BITS=(\d+) ", re.M)


def main():
    args = sys.argv[1:]
    if len(args) != 3 or args[1] != "--json":
        sys.exit(__doc__)
    rec, out = Path(args[0]), Path(args[2])
    fails, checked = [], []

    def need(cond, what):
        (checked if cond else fails).append(what)

    listed = {}
    for line in (rec / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        listed[name] = h
    present = {p.relative_to(rec).as_posix() for p in rec.rglob("*") if p.is_file()} - {"SHA256SUMS"}
    need(set(listed) == present, f"SHA256SUMS lists exactly the {len(present)} files present")
    for name, h in sorted(listed.items()):
        p = rec / name
        need(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == h, f"sha256 {name}")

    traces = {}
    for line in (rec / "TRACE-SHA256.txt").read_text().splitlines():
        h, name = line.split("  ", 1)
        traces[name] = h
    for row, (edges, bench, want) in ROWS.items():
        chk = (rec / f"check-{row}.txt").read_text()
        log = (rec / f"{row}.log").read_text()
        for name, h in want.items():
            base = name.split("/", 1)[1]
            need(traces.get(name) == h, f"{row}: TRACE-SHA256 {name} = {h[:8]}")
            need(f"{base} sha256 {h} OK" in chk, f"{row}: check file records {base} sha256 {h[:8]} OK")
        need(f"bench line equals reference: {bench}" in chk, f"{row}: bench line equals the reference line")
        need(f"HOST edges/CYCLE = {edges} on both sides" in chk, f"{row}: {edges} edges on both sides")
        need(f"HOST cut={CUT}" in chk and "HOST probe=0" in chk, f"{row}: cut pin map and probe width 0")
        need(chk.rstrip().endswith(f"RESULT {row} PASS"), f"{row}: RESULT PASS")
        need(f"HOST edges={edges} cycle_A={edges} cycle_B={edges} " in log and bench in log
             and log.rstrip().endswith("rc=0"), f"{row}: run log edges, bench line and rc=0")
    if "cmp: host-pins.hex identical to refs/h49-native-pins.hex.gz" in (rec / "check-h49.txt").read_text():
        checked.append("h49: cmp identical to the native whole-die trace")
    else:
        fails.append("h49: cmp line")

    idents = 0
    for f in sorted(rec.glob("identity-*.txt")) + sorted(rec.glob("smoke-*.txt")):
        t = f.read_text()
        slots = {}
        for m in IDENT.finditer(t):
            slot, info_side, side, *w = m.groups()
            slots[slot] = (side,) + tuple(w[:4])
            need(w[4] == "0" and SLOTS.get(slot, ("",))[0] == side == "AB"[int(info_side) - 1],
                 f"{f.name}: slot {slot} side {side}, PROBE_BITS=0")
        need(slots == SLOTS, f"{f.name}: both slots, tag 0x32042c, expected widths")
        idents += 1
    smoke = (rec / "check-smoke.txt").read_text()
    need(all(f"smoke {m}: SMOKE PASS" in smoke for m in ("info", "step", "time")) and
         smoke.rstrip().endswith("RESULT smoke PASS"), "smoke info, step and time PASS")
    summary = (rec / "SUMMARY.txt").read_text()
    need("CHECK_FINAL PASS rows=4/4" in (rec / "check-final.txt").read_text() and
         "CHECK_FINAL PASS rows=4/4" in summary and ": 4 passed, 0 failed" in summary, "CHECK_FINAL PASS rows=4/4")

    res = {"receipts": rec.as_posix(), "result": "PASS" if not fails else "FAIL", "checked": checked,
           "failed": fails, "identity_files": idents,
           "traces": {k: v for _, (_, _, t) in sorted(ROWS.items()) for k, v in sorted(t.items())}}
    out.write_text(json.dumps(res, indent=1, sort_keys=True) + "\n")
    print(f"Q32_F2_RECEIPTS {res['result']} checks={len(checked)} fails={len(fails)}")
    for f in fails:
        print("FAIL", f)
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
