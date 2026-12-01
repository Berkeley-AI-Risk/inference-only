#!/usr/bin/env python3
"""Check the token-rate record of the Qwen3-32B four-card pipeline.

usage: python3 -I -B check_token_rate.py FOLDER --json OUT

FOLDER  evidence/token-rate (TOKEN-RATE.json, README.md, SHA256SUMS and, once measured, one folder per card job)

While TOKEN-RATE.json says "status": "pending", this checks that the record holds no figures, that no job folder
is present and that both READMEs say PENDING. Once it says "measured", it recomputes every figure from the job
folders card<k>-<job>/ (the runner log and the job's result lines) and compares them with the record:
  - every STAGE_BOUNDARY_OK hash equals ../real-weights-sim/REFERENCE.json at that layer, for every internal
    boundary of the card's stage, in order;
  - cards 0-2: card OUT on all eight dies equals the reference after the stage's last layer, and the stage retired
    (PROFILE_HANDOFF_OK, PIPE_CARD<k>_OK); stage clocks = done_clock;
  - card 3: the greedy token equals the reference token (PROFILE_HANDOFF_TOKEN_OK, PIPE_CARD3_OK); stage clocks =
    the token's clocks;
  - one user: clocks per token = the sum of the four stage clocks; four tapes in flight: the slowest stage;
    tokens/s/MHz = 1,000,000 / clocks, rounded to 4 decimals. Cable transit between cards is not simulated and not
    included.
It writes a JSON summary and exits 1 on any failure.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

MODEL = "Qwen/Qwen3-32B"
JOBS = {0: 42435983, 1: 42435984, 2: 42435985, 3: 42435986}


def compute(folder, ref):
    """Figures and the list of failed checks, from the job folders. Used by the checker and the fill tool."""
    fails, checked = [], []

    def need(cond, what):
        (checked if cond else fails).append(what)

    cards = {c["card"]: c for c in ref["cards"]}
    stage = {}
    for k, job in JOBS.items():
        d = folder / f"card{k}-{job}"
        if not (d / "runner.log").is_file() or not (d / "RESULT-LINES.txt").is_file():
            fails.append(f"card {k}: missing {d.name}/runner.log or RESULT-LINES.txt")
            continue
        r, res = (d / "runner.log").read_text(), (d / "RESULT-LINES.txt").read_text()
        c = cards[k]
        first, last = c["first_layer"], c["last_layer"]
        want = c["layer_output_sha256"]
        rows = [(int(m[1]), int(m[2]), m[3]) for m in
                re.finditer(r"^STAGE_BOUNDARY_OK (\d+) (\d+) ([0-9a-f]{64})$", r, re.M)]
        need([x[0] for x in rows] == list(range(first, last)), f"card {k}: boundaries {first}-{last - 1}")
        need(all(want.get(str(L)) == h for L, _, h in rows), f"card {k}: every boundary equals the reference")
        need(all(a[1] < b[1] for a, b in zip(rows, rows[1:])), f"card {k}: boundary clocks rise")
        need(f"PIPE_CARD{k}_OK" in res, f"card {k}: PIPE_CARD{k}_OK")
        if k < 3:
            outs = sorted(int(m[1]) for m in re.finditer(
                rf"^PROFILE_HANDOFF_OUT_OK (\d) {last} \d+ {want[str(last)]}$", r, re.M))
            need(outs == list(range(8)), f"card {k}: card OUT = reference layer {last} on all 8 dies")
            m = re.search(rf"^PROFILE_HANDOFF_OK {MODEL} 9707 layers {first} {last} card_in {int(k > 0)} "
                          rf"out_clock (\d+) done_clock (\d+) flits (\d+) {want[str(last)]}$", r, re.M)
            need(m is not None, f"card {k}: PROFILE_HANDOFF_OK")
            if m:
                stage[k] = int(m[2])
        else:
            m = re.search(rf"^PROFILE_HANDOFF_TOKEN_OK {MODEL} 9707 layers {first} {last} card_in 1 selected (\d+) "
                          rf"clocks (\d+) visible (\d+) boundaries (\d+)$", r + "\n" + res, re.M)
            need(m is not None and int(m[1]) == c["token_out"], f"card 3: token = reference token {c['token_out']}")
            if m:
                stage[k] = int(m[2])
        if k > 0:
            need(re.search(rf"^PROFILE_HANDOFF_IN_OK \S+ {c['input_sha256']}$", r, re.M) is not None,
                 f"card {k}: card IN = reference input")
    figs = None
    if len(stage) == 4:
        one = sum(stage.values())
        slow = max(stage.values())
        figs = {"stage_clocks": {str(k): v for k, v in sorted(stage.items())},
                "single_user_clocks_per_token": one,
                "single_user_tokens_per_s_per_mhz": round(1e6 / one, 4),
                "four_tapes_slowest_stage_clocks": slow,
                "four_tapes_tokens_per_s_per_mhz": round(1e6 / slow, 4),
                "card3_token": cards[3]["token_out"]}
    return figs, checked, fails


def main():
    args = sys.argv[1:]
    if len(args) != 3 or args[1] != "--json":
        sys.exit(__doc__)
    folder, out = Path(args[0]), Path(args[2])
    fails, checked = [], []

    def need(cond, what):
        (checked if cond else fails).append(what)

    listed = {}
    for line in (folder / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        listed[name] = h
    present = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()} - {"SHA256SUMS"}
    need(set(listed) == present, f"SHA256SUMS lists exactly the {len(present)} files present")
    for name, h in sorted(listed.items()):
        p = folder / name
        need(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == h, f"sha256 {name}")

    rec = json.loads((folder / "TOKEN-RATE.json").read_text())
    need({int(j["card"]): j["cluster_job_id"] for j in rec["jobs"]} == JOBS, "record lists the four cluster jobs")
    jobdirs = sorted(p.name for p in folder.iterdir() if p.is_dir())
    guide = (folder.parent.parent / "README.md").read_text()
    section = guide.split("\n## Token rate\n", 1)[-1].split("\n## ", 1)[0]
    if rec["status"] == "pending":
        need(rec["measured"] is None, "pending: no measured figures")
        need(jobdirs == [], "pending: no job folders")
        need("PENDING" in (folder / "README.md").read_text() and section.startswith("\n**PENDING."),
             "pending: both READMEs say PENDING")
        figs = None
    elif rec["status"] == "measured":
        ref = json.loads((folder.parent / "real-weights-sim" / "REFERENCE.json").read_text())
        figs, c2, f2 = compute(folder, ref)
        checked += c2
        fails += f2
        need(figs is not None and rec["measured"] == figs, "record figures = figures recomputed from the job folders")
        need("PENDING" not in section, "measured: the guide's section no longer says PENDING")
    else:
        fails.append(f"unknown status {rec['status']!r}")
        figs = None

    res = {"folder": folder.as_posix(), "status": rec["status"], "result": "PASS" if not fails else "FAIL",
           "checked": checked, "failed": fails, "figures": figs}
    out.write_text(json.dumps(res, indent=1, sort_keys=True) + "\n")
    print(f"Q32_TOKEN_RATE {rec['status'].upper()} {res['result']} checks={len(checked)} fails={len(fails)}")
    for f in fails:
        print("FAIL", f)
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
