# Native-replay benches: rerun the native references

This folder holds the harness that produced the native (unsplit) reference traces of both die shapes, so that a
reader can regenerate those traces with Verilator instead of only checking their hashes:

- 8x8 die: `../addon-k3/refs-labelled/` (control `748f9fb8…7322`, trained clean `ceaeb3f0…3b36`, trained damaged
  `435d9ee7…0918`; P1);
- 16x4 die: `../../16x4/native-refs/refs-labelled/` (`88aa9180…6c17`, `3e415048…c7ab`, `95267687…cc13`; P13).

The native replays drive the die source of `rtl/die-source/` (and, for 16x4, the shaped top of
`rtl/die-source-16x4/`) with the control fixture and the trained fixture (clean and with one damaged page),
using the demonstration key and the emulation seeds from the published labels. The pins they record are listed
in `../refs/PINS.md`.

## Files

| Path | What |
|---|---|
| `harness-8x8/` | `run_pin_replay.py` (writes the bench and builds it with Verilator), `trained_embedding.svh` (the trained stimulus) and `trained_memory.cpp` (reads the sealed image, the key file and the plaintext reference) |
| `harness-16x4/` | The same for the 16x4 die: four banks, 16-die link fixture and seeds |
| `ports-8x8.json` | The port list of `card_rank` (names, directions, widths, in order). The bench is generated from it |
| `pinmap-16x4.json` | The pin map of the 16x4 whole die, which gives the 16x4 bench its ports |
| `check_bench.py` | Checks this folder without a simulator (step `native-bench`) |
| `rerun_native.sh` | Reruns the native replays of one shape with Verilator and compares the traces with the references |
| `SHA256SUMS` | The files of this folder |

**Changes from the copies that were run.** In the two `run_pin_replay.py` files the module docstring named
internal tools and hashes of unpublished files. It was reworded. Nothing else changed. The docstring is not
part of any bench: from these files the harness writes benches byte-identical to those of the reference runs
(`../results/studio-native/z2s-labelled/bench-sv.sha256` for 8x8), which step `native-bench` checks.

`RANK_LAB_KEY` and `rank_lab_key` are the harness's names for the key file of the sealed image. Here the key is
always the published demonstration key `demo-key.bin` (`eabeae51…482b`), and `rerun_native.sh` refuses any
other key.

## Rerun

You need `bash`, `python3`, Verilator 5.050, a C++ compiler, `gzip`, and the demonstration fixtures from the
card guide's Reproduce steps 1 and 2: `{work}/out/sealed/` (`weights.bin`, `roots-tags.bin`, `demo-key.bin`)
and `{work}/out/layout/model.bin`. From the card folder:

```sh
bash evidence/native-refs/bench/rerun_native.sh 8x8  WORK/out/sealed WORK/native-8x8  WORK/out/layout/model.bin
bash evidence/native-refs/bench/rerun_native.sh 16x4 WORK/out/sealed WORK/native-16x4 WORK/out/layout/model.bin
```

The output folder must be new and outside the card folder; nothing is written into the package. Each run builds
one bench for the control replay and one for the trained replays (clean, then damaged), runs them, and prints
`SAME` or `DIFFERENT` for each of the three traces against the published reference, then
`NATIVE_REPLAY PASS <shape>`. The same commands are the steps `native-replay-8x8` and `native-replay-16x4` in
`REPRODUCE-STEPS.json`.

Resources, with `-j 1` (`JOBS` to change it): peak memory, build and simulation summed over the process tree,
was about 6.0 GB for 8x8 and 3.5 GB for 16x4 in the independent replay of this release (the 8x8 build alone
peaked at about 6.3 GB in the reference runs). A test rerun from this folder before release (Verilator 5.050,
macOS, one core per build) took about 11 minutes for 8x8 and 6 minutes for 16x4, and reproduced all six traces.

**Run steps 1 and 2 first.** The fixtures are outputs of the guide's Reproduce steps 1 and 2 (`model-layout`
and `seal`), which need the 16.4 GB model download and about 19 GB of memory. Run them in the same WORK as the
rerun steps; `tools/run_reproduce.py` stops a rerun step with the missing files named if they are not there.

**Not shipped.** The split-pin replays (the two FPGA halves joined pin to pin) need the cut netlist, which is
not in this package, so only the native replays can be rerun from here. The F2 host benches in
`fpga/f2-host-kit/` were generated from the same harness.
