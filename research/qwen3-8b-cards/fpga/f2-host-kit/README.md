# F2 host kit: rerun the FPGA replays

This folder holds the host programs and checkers that drove the F2 runs of the release images: the eight-bank
die split over two FPGAs (z2sc, result P17) and the four-bank die on two FPGAs (s16c, result P21). With an
AWS `f2.12xlarge` and the public images listed in `../release-images.json`, you can rerun the control,
trained-clean and trained-damaged replays and compare each trace with the native reference in this package.

The host plays the die's world: it drives the die's input pins and answers its memory and neighbour-link
requests from the demonstration fixtures, one die clock edge at a time, and records the output pins. On the
FPGA the host therefore holds or computes every key (see the card guide's "What this does not show").

## Files

| Path | What |
|---|---|
| `host/` | The host program: `main.cpp`, the pin relay `rank_link.cpp`, the F2 register backend `f2_backend.cpp` and `regs.h`, and `trained_memory.cpp` (the sealed-image and plaintext readers for the trained replays) |
| `z2sc-pair/` | The eight-bank pair: `build_o.sh`, `run_pair_o.sh`, the identity and timing probe `f2_smoke_onecfg.cpp`, the generated host benches and pin map (`host-gen/`), the trace checker and strict checkers (`addon-k3sc/`), and `SHA256SUMS` |
| `s16c-pair/` | The four-bank pair: the z2sc pair kit with the 16x4 inputs (`build_o.sh`, `run_pair_o.sh`, `f2_smoke_onecfg.cpp` with the s16c widths and tag, host benches and pin map in `host-gen/`, trace checker and F2 strict checker in `addon-k3sc/`, and `SHA256SUMS`) |
| `assemble.sh` | Lays the kit out on the instance as the release runs had it, with the native reference traces from `../../evidence/` |
| `check_kit.py` | Checks the kit's hash lists and identity settings without hardware (step `f2-host-kit` in `REPRODUCE-STEPS.json`) |
| `SHA256SUMS` | The files of this folder |

**Changes from the copies that were run.** Comment lines that named internal workers, tickets, hosts and
folders were reworded, and the run folders were renamed to `~/f2run`, `base/`, `z2sc/` and `s16c/` (the receipts in
`evidence/fpga-f2/` use the same names). Seven code lines changed with the names: in both `z2sc-pair/` and `s16c-pair/`, the default base-kit folder and an error message in `build_o.sh` and the AGFI prompts of `run_pair_o.sh`; and in `s16c-pair/run_pair_o.sh`, the label of its strict-checker line in `SUMMARY.txt`, which named an internal folder. Nothing
else in the code changed. Because of that, the kits' `SHA256SUMS` list the new hashes, and the checker
hashes printed in the strict outputs of the receipts (`evidence/fpga-f2/*/strict*/`) are those of the copies as
run, not of these files.

The environment variable `RANK_LAB_KEY` and the bench function `rank_lab_key` are the host program's names for
the key file of the sealed image. In every release run, and in the commands below, it is the published
demonstration key `demo-key.bin` (sha256 `eabeae51…482b`). The run scripts read it as `demo-key.bin` in the fixture folder.

## What you need

- An AWS `f2.12xlarge` with the AWS FPGA management tools (`fpga-load-local-image` and the others).
- The aws-fpga SDK at tag `v2.3.4` (`git clone -b v2.3.4 https://github.com/aws/aws-fpga`, then
  `source aws-fpga/sdk_setup.sh`, which sets `SDK_DIR`). The images use the F2 Small Shell `0x10212415`.
- Verilator 5.050 and a C++20 compiler (the host benches are compiled with Verilator), `bash`, and both
  `sha256sum` and `shasum` (on Amazon Linux, `shasum` comes with the `perl-Digest-SHA` package).
- The demonstration fixtures, made from public inputs with the card guide's Reproduce steps 1 and 2:
  `{work}/out/sealed/` gives `weights.bin` (`b824b5b1…f5ce`), `roots-tags.bin` (`3ec6754f…a8ba`) and
  `demo-key.bin` (`eabeae51…482b`); `{work}/out/layout/model.bin` (`611c8b86…19df`) is the plaintext
  reference. Copy them to one folder on the instance, say `~/fixtures-demo/`.

## The eight-bank pair (z2sc, two FPGAs)

From the card folder (`research/qwen3-8b-cards/`), on the instance:

```sh
bash fpga/f2-host-kit/assemble.sh z2sc . ~/f2run
source ~/aws-fpga/sdk_setup.sh
bash ~/f2run/z2sc/build_o.sh
cd ~/f2run
PLAIN=~/fixtures-demo/model.bin bash z2sc/run_pair_o.sh agfi-08c53985a8bea9259 agfi-062088f725a3738e6 ~/fixtures-demo
OUT=$(ls -d ~/f2run/out-z2sc-* | tail -1)
SEEDS=labelled IDENT=f2 bash z2sc/addon-k3sc/strict_k3sc_f2.sh z2sc z2sc-f2 "$OUT" z2sc/addon-k3sc "$OUT/strict-f2"
tail -1 "$OUT/strict-f2/STRICT.txt"
```

`run_pair_o.sh` reloads both images before every step, reads each slot's identity (tag `0x2a`, probe width
0), times register accesses, runs the three replays, and checks each trace with `cmp` against the native
reference. Expect `RESULT … PASS` for each replay in `SUMMARY.txt` and `STRICT_FINAL PASS rows=3/3` from the F2
strict checker. The unmodified simulation strict checker (`strict_k3sc.sh`, run by `run_pair_o.sh`) fails on
hardware, because it needs contract-monitor lines that only a simulation prints (see P17). The release run
took about eight minutes, most of it image reloads.

## The four-bank die (s16c, two FPGAs)

The four-bank die runs as a pair, the way z2sc does, with the same host program and the same build script:

```sh
bash fpga/f2-host-kit/assemble.sh s16c . ~/f2run16
source ~/aws-fpga/sdk_setup.sh
bash ~/f2run16/s16c/build_o.sh
cd ~/f2run16
PLAIN=~/fixtures-demo/model.bin bash s16c/run_pair_o.sh agfi-0a8e95a485cebc82d agfi-06df284c7bce5ab80 ~/fixtures-demo
OUT=$(ls -d ~/f2run16/out-s16c-* | tail -1)
tail -1 "$OUT/strict/STRICT.txt"
```

`run_pair_o.sh` here is the z2sc script with the tree name `s16c`: it reloads both images before every step,
checks tag `0x16042C` and the s16c pin widths on both slots with probe width 0, runs the three replays, checks
each trace with `cmp` against the 16x4 native reference, and ends with the F2 strict checker
(`strict_k3sc_f2.sh`, into `strict/`). Expect `RESULT … PASS` for each replay in `SUMMARY.txt` and
`STRICT_FINAL PASS rows=3/3`. Its argument prompts still name the z2sc images; give the s16c side A and side B
images in that order.

The host benches were generated from the same harness as the native references; the harness and the native
replays themselves can be rerun without an FPGA from `../../evidence/native-refs/bench/`.

## What a rerun shows, and what it does not

A passing rerun shows that the public images, driven by this host program with the demonstration key, produce
traces byte-identical to the native simulation references in this package. It is a functional test of one die
per run. It does not test a full card, timing at speed, or any protection against someone with the FPGA: on the
F2 the host holds or computes every key.
