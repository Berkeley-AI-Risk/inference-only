#!/usr/bin/env python3
"""Run the steps of REPRODUCE-STEPS.json and check every expected hash.

    python3 -I tools/run_reproduce.py --work WORK [--only a,b] [--skip c,d] [--input NAME=PATH ...]
                                      [--path PATH] [--report REPORT.json] [--list]

Run it from anywhere; the package root is the folder above tools/. WORK is any folder outside the package
({work} in the steps; it is created if needed). Each step runs from the package root (or its `cwd`) under a
minimal environment: PATH (--path, default the caller's PATH), HOME (a new folder in WORK), LC_ALL=C and
TMPDIR (in WORK). The runner checks a step's `needs` files (in the package) and `needs_work` files (outputs of
earlier steps in WORK), checks each named input against its sha256 in
`inputs`, links the step's `place` entries into the package for the duration of the step, runs `cmd` with
{work} and {input:NAME} filled in, and compares every `expect` file with its sha256. Steps run in file order;
a failed step does not stop later ones. The report (default WORK/REPRODUCE-REPORT.json) records each step's
exit code, time, output tails and hashes. Exit status 0 only if every selected step passed.

Inputs: the model step needs `--input qwen-w8-model=PATH/model.bin` (see `inputs` in REPRODUCE-STEPS.json for
how to make it), and step start-up-signer needs `--input lms-reference=../../demos/simplestories-v2-5m/variants/
signed-update/reference/signed_update.py` (the path from the package root in this repository). Heavy steps (model layout, sealing, the native and die-bench reruns) need the memory and time
listed in the card guide's Reproduce section. Standard library only.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 22), b""):
            h.update(c)
    return h.hexdigest()


def fill(s, work, inputs):
    s = s.replace("{work}", str(work))
    for k, v in inputs.items():
        s = s.replace("{input:%s}" % k, str(v))
    return s


def main():
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--work", type=Path)
    ap.add_argument("--path", default=os.environ.get("PATH", os.defpath), help="PATH for the steps (each entry is made absolute against the current folder)")
    ap.add_argument("--input", action="append", default=[], metavar="NAME=PATH")
    ap.add_argument("--only", default="", help="comma-separated step names")
    ap.add_argument("--skip", default="", help="comma-separated step names")
    ap.add_argument("--report", type=Path)
    ap.add_argument("--list", action="store_true", help="list the steps and exit")
    a = ap.parse_args()
    steps_file = root / "REPRODUCE-STEPS.json"
    d = json.loads(steps_file.read_text())
    names = [s["name"] for s in d["steps"]]
    if a.list:
        for s in d["steps"]:
            print(s["name"], " ".join(s["cmd"]).replace("\n", " ")[:110])
        return 0
    if not a.work:
        ap.error("--work is required")
    only = [x for x in a.only.split(",") if x]
    skip = [x for x in a.skip.split(",") if x]
    for n in only + skip:
        if n not in names:
            ap.error("unknown step " + n)
    work = a.work.resolve()
    if work == root or root in work.parents:
        ap.error("--work must be outside the package")
    (work / "home").mkdir(parents=True, exist_ok=True)
    (work / "tmp").mkdir(exist_ok=True)
    inputs = {}
    for x in a.input:
        k, _, v = x.partition("=")
        inputs[k] = str(Path(v).resolve())
    # steps run from subfolders, so a relative --path entry (for example VENV/bin) would name a different folder
    # in each step and silently fall through to another python; every entry is made absolute here, against the
    # folder the runner was started from (an empty entry means that folder)
    path = os.pathsep.join(os.path.abspath(e or ".") for e in a.path.split(os.pathsep))
    env = {"PATH": path, "HOME": str(work / "home"), "LC_ALL": "C", "TMPDIR": str(work / "tmp")}
    rep = {"root": str(root), "steps_sha256": sha(steps_file), "env": env, "steps": []}
    ok_all = True
    for s in d["steps"]:
        if (only and s["name"] not in only) or s["name"] in skip:
            continue
        r = {"name": s["name"]}
        missing = [n for n in s.get("needs", []) if not (root / n).exists()]
        # needs_work: files an earlier step writes into WORK (for example the sealed fixtures of model-layout
        # and seal); a step that needs them stops here, naming them, instead of failing inside its script
        missing += [f"{{work}}/{n} (run {', '.join(s.get('needs_work_from', [])) or 'the earlier steps'} first, "
                    f"in the same WORK)" for n in s.get("needs_work", []) if not (work / n).exists()]
        for n in s.get("inputs", []):
            if n not in inputs:
                missing.append("input:" + n)
                continue
            want, got = d["inputs"][n]["sha256"], sha(inputs[n])
            r.setdefault("inputs", {})[n] = {"path": inputs[n], "sha256": got, "ok": got == want}
            if got != want:
                missing.append("input-hash:" + n)
        if missing:
            r.update(status="FAIL", reason="missing " + " ".join(missing))
            rep["steps"].append(r)
            ok_all = False
            print("STEP FAIL ", s["name"], r["reason"], flush=True)
            continue
        placed = []
        for dst, src in s.get("place", {}).items():
            dp = root / dst
            if dp.exists() or dp.is_symlink():
                r.update(status="FAIL", reason=f"place target {dst} already exists")
                break
            os.symlink(Path(fill(src, work, inputs)).resolve(), dp)
            placed.append(dp)
        if r.get("status") == "FAIL":
            for dp in placed:
                dp.unlink()
            rep["steps"].append(r)
            ok_all = False
            print("STEP FAIL ", s["name"], r["reason"], flush=True)
            continue
        cmd = [fill(x, work, inputs) for x in s["cmd"]]
        cwd = root / s.get("cwd", ".")
        r["cmd"], r["cwd"] = cmd, str(cwd)
        t0 = time.time()
        try:
            p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=s.get("timeout", 3600))
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            rc, out, err = "timeout", str(e.stdout or ""), str(e.stderr or "")
        except OSError as e:
            rc, out, err = "not-run", "", str(e)
        finally:
            for dp in placed:
                dp.unlink()
        r["seconds"] = round(time.time() - t0, 1)
        r["exit"] = rc
        r["stdout_tail"], r["stderr_tail"] = out[-3000:], err[-3000:]
        good = rc == 0
        exp = {}
        for pth, want in s.get("expect", {}).items():
            pp = Path(fill(pth, work, inputs))
            got = sha(pp) if pp.is_file() else None
            exp[str(pp)] = {"want": want, "got": got, "ok": got == want}
            good = good and got == want
        r["expect"] = exp
        r["status"] = "PASS" if good else "FAIL"
        ok_all = ok_all and good
        rep["steps"].append(r)
        print("STEP", r["status"].ljust(5), s["name"], "exit=%s" % rc, "%ss" % r["seconds"],
              " ".join("%s=%s" % (Path(k).name, (v["got"] or "ABSENT")[:12]) for k, v in exp.items()), flush=True)
    rep["verdict"] = "PASS" if ok_all else "FAIL"
    report = a.report or work / "REPRODUCE-REPORT.json"
    report.write_text(json.dumps(rep, indent=1) + "\n")
    print("VERDICT", rep["verdict"], "report", report)
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
