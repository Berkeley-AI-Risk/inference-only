#!/usr/bin/env python3
"""Fit the per-position cost of the release K/V unit from the bench logs and scale it to one die.

Inputs (logs/): preset-N.log (one job at position P = N-1), sweep-1024.log (JOB lines for positions
0..1023 from an empty history), sens-*.log (memory-model and consumer variations).

Model. A job appends one row at position P of one layer and, with RESCAN_VALUES=1 and
BUFFERED_ROWS=64, reads records 0..P (key pass) and 64..P (value pass), so it reads
R(P) = (P+1) + max(0, P-63) records. The unit cost is the clocks of one job (append handshake to
`done`). The fit is ordinary least squares of clocks on P over the preset series for P >= 64
(the regime of every context the README extrapolates to), with residuals. Per record, the AES
pipeline at FOLD 2 internal review block pairs, two clocks each, so 34 clocks per record and 68 clocks per
earlier position are expected once P >= 64.

Die scaling. One die (rank) instantiates one rank_kv_history (rank_authenticated_attention.sv:61,
once in residual_attention_rank.sv:117, once in qwen_compute_die.sv:170). K and V of a position share
one 576-byte record and one job. A token runs the 36 layers in sequence (append_layer < 36,
qwen_compute_die.sv:188 final_layer=layer==35), one job per layer, so the die's K/V clocks per token
at position P are 36 times the unit's job clocks.

Usage: fit.py LOGDIR [--json OUT]
"""
import json, re, sys
from pathlib import Path

LAYERS = 36


def kv(line):
    return dict(re.findall(r"(\w+)=([\d.]+)", line))


def ols(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs); sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    b = sxy / sxx; a = my - b * mx
    res = [y - (a + b * x) for x, y in zip(xs, ys)]
    return a, b, res


def main():
    logs = Path(sys.argv[1])
    out_json = sys.argv[sys.argv.index("--json") + 1] if "--json" in sys.argv else None
    preset = {}
    for f in sorted(logs.glob("preset-*.log")):
        text = f.read_text()
        assert "SCENARIO preset PASS" in text and "FAILURES 0" in text, f
        r = kv(next(l for l in text.splitlines() if l.startswith("RESULT preset")))
        n = int(r["N"]); preset[n - 1] = {"records": int(r["records"]), "clocks": int(r["clocks"])}
    sweep = {}
    text = (logs / "sweep-1024.log").read_text()
    assert "SCENARIO sweep:1024 PASS" in text and "FAILURES 0" in text
    for l in text.splitlines():
        if l.startswith("JOB "):
            r = kv(l); sweep[int(r["pos"])] = {"records": int(r["records"]), "clocks": int(r["clocks"])}
    assert sorted(sweep) == list(range(1024))

    rows = []
    for p in sorted(preset):
        expect = (p + 1) + max(0, p - 63)
        assert preset[p]["records"] == expect, (p, preset[p])
        rows.append(p)
    print("Main series (preset, lat=12, mq=8, full-rate bus, row_ready every clock)")
    print(f"{'P':>6} {'records':>8} {'clocks':>9} {'clk/rec':>8}  sweep-equal")
    for p in rows:
        c = preset[p]["clocks"]; eq = sweep[p]["clocks"] == c if p in sweep else None
        print(f"{p:>6} {preset[p]['records']:>8} {c:>9} {c / preset[p]['records']:>8.3f}  {eq}")
    fit_ps = [p for p in rows if p >= 64]
    a, b, res = ols(fit_ps, [preset[p]["clocks"] for p in fit_ps])
    print(f"\nFit over P in {fit_ps} ({len(fit_ps)} lengths): clocks(P) = {a:.3f} + {b:.6f} * P")
    print("Residuals (clocks): " + ", ".join(f"P={p}: {r:+.3f}" for p, r in zip(fit_ps, res)))
    span = max(fit_ps) - min(fit_ps)
    print(f"Max |residual| {max(abs(r) for r in res):.3f} clocks over a span of {span} positions")

    # Sweep: exact per-position increments from an empty history.
    inc = {p: sweep[p]["clocks"] - sweep[p - 1]["clocks"] for p in range(1, 1024)}
    from collections import Counter
    inc_hi = Counter(inc[p] for p in range(65, 1024)); inc_lo = Counter(inc[p] for p in range(1, 64))
    print(f"\nSweep increments clocks(P)-clocks(P-1): P in 1..63: {dict(inc_lo)}; P = 64: {inc[64]}; P in 65..1023: {dict(inc_hi)}")
    a_s, b_s, res_s = ols(list(range(64, 1024)), [sweep[p]["clocks"] for p in range(64, 1024)])
    print(f"Sweep fit over P = 64..1023 (960 jobs): clocks(P) = {a_s:.3f} + {b_s:.6f} * P, max |res| {max(abs(r) for r in res_s):.3f}")
    mism = [p for p in rows if p in sweep and sweep[p]["clocks"] != preset[p]["clocks"]]
    print(f"Preset vs sweep at the shared positions {[p for p in rows if p in sweep]}: mismatches {mism}")

    # Sensitivity.
    sens = {}
    for f in sorted(logs.glob("sens-*.log")):
        text = f.read_text(); m = re.match(r"sens-(\d+)-(\w+)\.log", f.name)
        ok = "SCENARIO preset PASS" in text and "FAILURES 0" in text
        r = kv(next(l for l in text.splitlines() if l.startswith("RESULT preset")))
        sens[f"{m.group(2)}@P={int(m.group(1)) - 1}"] = {"clocks": int(r["clocks"]), "pass": ok}
    if sens:
        print("\nSensitivity (one job; baseline lat=12 mq=8 full rate row=1):")
        for k, v in sens.items():
            p = int(k.split("=")[1]); base = preset[p]["clocks"]
            print(f"  {k:<22} clocks {v['clocks']:>9}  vs baseline {base:>9}  ({v['clocks'] - base:+d})  pass={v['pass']}")
        for opt in sorted({k.split("@")[0] for k in sens}):
            c1, c2 = sens[f"{opt}@P=1023"]["clocks"], sens[f"{opt}@P=4095"]["clocks"]
            print(f"  slope between P=1023 and P=4095 with {opt:<12}: {(c2 - c1) / 3072:.4f} clocks/position")

    # Die scaling and extrapolation.
    print(f"\nOne die, all {LAYERS} layers (one job per layer per token, K and V in one record and one unit):")
    die_b, die_a = LAYERS * b, LAYERS * a
    print(f"  per earlier position per token: {die_b:.3f} die clocks; intercept {die_a:.1f} die clocks per token")
    extra = {}
    for ctx in (2048, 8192):
        p = ctx - 1
        unit = a + b * p; die = LAYERS * unit
        measured_unit = preset.get(p, {}).get("clocks")
        extra[ctx] = {"position": p, "unit_clocks_per_layer": unit, "die_clocks_per_token": die,
                      "unit_measured_one_layer": measured_unit}
        print(f"  context {ctx} (new token at P={p}): {die:,.0f} die clocks per token (extrapolated);"
              f" one-layer unit fit {unit:,.1f}, one-layer unit measured {measured_unit}")
    if out_json:
        Path(out_json).write_text(json.dumps({
            "unit": "die clocks per job (one layer, one position) of rank_kv_history at RESCAN_VALUES=1, BUFFERED_ROWS=64, FOLD=2",
            "fit_positions": fit_ps, "intercept": a, "slope_per_position": b, "residuals": res,
            "sweep_fit": {"intercept": a_s, "slope": b_s},
            "layers": LAYERS, "die_slope_per_position_per_token": die_b, "die_intercept_per_token": die_a,
            "extrapolated": extra, "preset": preset, "sensitivity": sens}, indent=1) + "\n")


if __name__ == "__main__":
    main()
