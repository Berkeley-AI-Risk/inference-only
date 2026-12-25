"""Compare expert-collective link timing for two synthetic routes.

Run: JOBS=2 python3 -B sim/check_route_timing.py NEW_BUILD_DIR
Use the core bench's vector model (tb_hide.cpp) to schedule the eight GQ_E and eight
SSQ operations. Replay the starts on the 16-unit RTL ring. The measurement
covers one token position. The die-top smoke test runs separately.
"""
import hashlib
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TRANSITIONS = ("27->28", "31->32")


def schedule(core, name):
    routes = core / (name + ".txt")
    data = subprocess.check_output([sys.executable, "-B", HERE / "hide_routes.py", name])
    routes.write_bytes(data)
    chosen = next(line.split()[2:] for line in data.decode().splitlines() if line.startswith("0 1 "))
    log = subprocess.check_output(
        [core / "Vergo_die", core / "run.cfg", core / "sched.hex", routes,
         "--tokens", "1", "--rate", "1.04", "--vec-trace", "1"], text=True)
    (core / (name + ".log")).write_text(log)
    # Require the RTL's memory requests to have exercised the intended experts.
    segments = [s for s in log.splitlines() if s.startswith("SEG token 0 layer 1 ")]
    if (not log.rstrip().endswith("TB_HIDE_PASS") or len(segments) != 1 or
            len(set(chosen)) != 8 or segments[0].partition(" list ")[2].split() != chosen):
        raise ValueError(f"route {name} incomplete or wrong experts")
    vec = [s.split() for s in log.splitlines() if s.startswith("VEC ")]
    steps = [(int(k), edge, int(clk)) for _, token, layer, k, edge, clk in vec
             if (token, layer) == ("0", "1") and edge in TRANSITIONS]
    if [(k, edge) for k, edge, _ in steps] != [(k, e) for e in TRANSITIONS for k in range(8)]:
        raise ValueError(f"route {name} missing, repeated or misordered expert collective")
    print(f"{name}: experts {' '.join(chosen)}, first launch {steps[0][2]}")
    return [int(e) for e in chosen], vec, [clk for _, _, clk in steps]


def read_trace(path, starts):
    # Native uint32 per pre-edge clock: TX offers in bits 31:16, RX accepts in 15:0.
    raw = path.read_bytes()
    trace = [v for (v,) in struct.iter_unpack("=I", raw)]
    counts = []
    for left, right in zip(starts, starts[1:] + [len(trace)]):
        window = trace[left:right]
        seen = 0
        for word in window:
            seen |= word
        if seen != 0xffffffff:
            raise ValueError(f"{path.name}: missing link traffic at clock {left}")
        counts.append(sum(bin(word & 0xffff).count("1") for word in window))
    print(f"{path.name}: {len(trace)} clocks, {sum(counts)} accepted flits, "
          f"sha256 {hashlib.sha256(raw).hexdigest()}")
    return trace, counts


def first_difference(a, b):
    for clock, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return clock
    return None if len(a) == len(b) else min(len(a), len(b))


def check(core, ring):
    a, va, ta = schedule(core, "A")
    b, vb, tb = schedule(core, "B")
    if a[0] == b[0]:
        raise ValueError("need routes with different first experts")
    if va != vb:
        raise ValueError("route-dependent vector timing")
    # Skip the same idle prefix for both runs. Preserve every relative clock.
    origin = ta[0] - 1
    plans = [[c - origin for c in starts] for starts in (ta, tb)]
    # Mutate the stimulus before driving the RTL, never the observed flits.
    # Delay only the first GQ_E by its expert index. The counts should survive.
    plans += [[plan[0] + experts[0], *plan[1:]] for plan, experts in zip(plans, (a, b))]
    plan_file = ring / "starts.txt"
    plan_file.write_text("".join(" ".join(map(str, p)) + "\n" for p in plans))
    result = subprocess.run([ring / "Vlink_ring", "route", "806", "0", plan_file],
                            cwd=ring, stdout=subprocess.PIPE, text=True)
    if result.returncode or "64 collectives finished and verified" not in result.stdout:
        for line in result.stdout.splitlines():
            if "FAIL" in line:
                print(line, file=sys.stderr)
        raise ValueError("incomplete or failed ring run")
    traces, counts = zip(*(read_trace(ring / f"route-{i}.bin", p) for i, p in enumerate(plans)))
    diff = first_difference(traces[0], traces[1])
    if diff is not None:
        raise ValueError(f"route-dependent flit timing at clock {origin + diff}")
    if any(n != counts[0] for n in counts[1:]):
        raise ValueError("flit count changed")
    mutant = first_difference(traces[2], traces[3])
    if mutant is None or mutant >= plans[0][1]:
        raise ValueError("first-collective timing mutant escaped")
    print(f"PASS: normal routes identical, timing mutant caught at clock {origin + mutant} "
          "with unchanged flit counts")


def main(build):
    # build_hide.sh takes an explicit mode. Refuse a changed production default.
    top = (HERE.parent / "rtl/ergo_die_top.sv").read_text()
    if not re.search(r"^\s*parameter\s+int\s+EXPERT_HIDE\s*=\s*0\s*,", top, re.M):
        raise ValueError("expected EXPERT_HIDE=0 in ergo_die_top")
    build.mkdir()
    core, ring = build / "core", build / "ring"
    env = dict(os.environ, JOBS=os.environ.get("JOBS", "2"), PY=sys.executable)
    subprocess.run(["sh", HERE / "build_hide.sh", core, "0"], check=True,
                   env=dict(env, LANES="8", LAYERS="2", OPEN="0", MAC="model"))
    subprocess.run(["sh", HERE / "build_link.sh", ring, "ring"], check=True,
                   env=dict(env, LU="16", BIND="1", OVL="1"))
    check(core, ring)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
