#!/usr/bin/env python3
"""Check the native-replay bench folder without a simulator.

    python3 -I -B evidence/native-refs/bench/check_bench.py CARD_FOLDER --work DIR --json OUT.json

1. Every file of this folder matches its SHA256SUMS line, and every file is listed.
2. The harness generates the four native benches (8x8 and 16x4; control and trained) into DIR. The harness
   writes a bench and then calls Verilator; here that call is replaced by a stop, so nothing is built.
3. The 8x8 benches equal, byte for byte by sha256, the benches of the published reference runs
   (evidence/native-refs/results/studio-native/z2s-labelled/bench-sv.sha256).
The JSON lists the bench hashes. A full rerun with Verilator is rerun_native.sh.
"""
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
from pathlib import Path


class Stop(Exception):
    pass


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def generate(bench, card, shape, trained, run, tree16):
    if shape == "8x8":
        shutil.copyfile(bench / "ports-8x8.json", run / "core.json")
        args = ["--original-sv", str(card / "rtl/die-source")]
    else:
        args = ["--original-sv", str(tree16), "--rank-sv", "card_rank_shape.sv", "--pinmap",
                str(bench / "pinmap-16x4.json"), "--define", "QWEN_CARD_RANKS=16", "--define", "QWEN_CARD_BANKS=4"]
    if trained:
        args.append("--trained")
    script = bench / f"harness-{shape}" / "run_pin_replay.py"
    real_run, real_argv = subprocess.run, sys.argv

    def stop(*a, **k):
        raise Stop()
    subprocess.run, sys.argv = stop, [str(script), str(run), *args, "--jobs", "1"]
    try:
        runpy.run_path(str(script), run_name="__main__")
    except Stop:
        pass
    finally:
        subprocess.run, sys.argv = real_run, real_argv
    name = "native-trained_replay.sv" if trained else "native_replay.sv"
    return run / name


def main():
    a = sys.argv[1:]
    if len(a) != 5 or a[1] != "--work" or a[3] != "--json":
        sys.exit(__doc__)
    card, work, out = Path(a[0]).resolve(), Path(a[2]).resolve(), Path(a[4])
    bench = Path(__file__).resolve().parent
    fails = []
    listed = {}
    for line in (bench / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        listed[name] = h
        if sha(bench / name) != h:
            fails.append(f"hash {name}")
    files = {p.relative_to(bench).as_posix() for p in bench.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
    for f in sorted(files - set(listed) - {"SHA256SUMS"}):
        fails.append(f"unlisted {f}")
    work.mkdir(parents=True, exist_ok=True)
    tree16 = work / "tree16"
    if not tree16.exists():
        tree16.mkdir()
        os.symlink(card / "rtl/die-source/source", tree16 / "source")
        os.symlink(card / "rtl/die-source-16x4/card_rank_shape.sv", tree16 / "card_rank_shape.sv")
    blank = work / "no-fixture"
    blank.write_bytes(b"")
    for v in ("RANK_PLAINTEXT", "RANK_CIPHERTEXT", "RANK_TAGGED_ROOTS", "RANK_LAB_KEY"):
        os.environ[v] = str(blank)          # the trained bench only checks that these name files
    os.environ["BUILD_LOCK"] = str(work / "build.lock")
    benches = {}
    for shape in ("8x8", "16x4"):
        for trained in (False, True):
            run = work / f"bench-{shape}-{'trained' if trained else 'control'}"
            if run.exists():
                shutil.rmtree(run)
            run.mkdir()
            p = generate(bench, card, shape, trained, run, tree16)
            if not p.is_file():
                fails.append(f"no bench {shape} {p.name}")
                continue
            benches[f"{shape}/{p.name}"] = sha(p)
    refs = {}
    for line in (card / "evidence/native-refs/results/studio-native/z2s-labelled/bench-sv.sha256").read_text().splitlines():
        h, name = line.split()
        refs[name] = h
    for name, h in refs.items():
        if benches.get(f"8x8/{name}") != h:
            fails.append(f"8x8 {name} differs from the reference run's bench")
    doc = {"check": "native-bench", "files": len(listed), "benches": benches, "reference_benches_8x8": refs,
           "fails": fails, "verdict": "PASS" if not fails else "FAIL"}
    out.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    print(f"NATIVE_BENCH {doc['verdict']} files={len(listed)} benches={len(benches)}"
          + "".join(f"\n  FAIL {f}" for f in fails))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
