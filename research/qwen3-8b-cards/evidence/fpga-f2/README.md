# F2 run receipts

Receipts of the AWS F2 runs of the release images, with the demonstration key and the emulation seeds from
the published labels. Each folder holds the run's own log lines and check outputs, copied from the F2
instance. `check_f2_receipts.py` checks a folder against the native reference traces published in this
package (step `f2-receipts-z2sc` and, for the 16x4 die, `f2-receipts-s16c` in `REPRODUCE-STEPS.json`).

| Folder | Image | Run |
|---|---|---|
| `z2sc-pair/` | The eight-bank die split over the two FPGAs of one `f2.12xlarge` along cut `0x2a` (z2sc, sides A and B; P17) | 2026-12-01, 01:30–01:38 UTC |
| `s16c-pair/` | The four-bank die split over the two FPGAs of one `f2.12xlarge` along cut s16c (s16c, sides A and B; P21) | 2026-12-01, 15:33–15:40 UTC |

**What a folder contains.**
- `SUMMARY.txt`: the run script's summary: smoke tests, the three replays and the strict checkers.
- `smoke-*.txt`, `identity-*.txt`, `reload-*.txt`: the identity reads (identity tag and probe width on every
  slot), the register access times and the image reload before each step.
- `49.log`, `clean.log`, `damaged.log`: the host bench lines of the control, trained-clean and
  trained-damaged replays, with die clock edges per side.
- `check-*.txt`: for each replay, the `cmp` of the F2 trace with the native reference and its sha256.
- `strict/STRICT.txt` and `strict-f2/STRICT.txt`: the unmodified simulation strict checker and its F2 variant,
  as run (see P17 for why the unmodified checker fails on hardware).
  The four-bank pair (`s16c-pair/`) runs only the F2 variant, into `strict/STRICT.txt`.
- `TRACE-SHA256.txt`: the sha256 of each F2 trace. The traces are not shipped (several hundred megabytes
  each); each one is byte-identical to the native reference in `evidence/native-refs/addon-k3/refs-labelled/`
  (8x8) or `evidence/16x4/native-refs/refs-labelled/` (16x4), which are shipped compressed.
- `SHA256SUMS`: the files of the folder.

**Changes from the files on the instance.** Three kinds of text were replaced, and nothing else:
- folder paths on the instance became `RUN/` (the run folder) and `FIXTURES` (the demonstration-key fixtures),
  and the run folders carry the public kit's names (`z2sc/`, `s16c/`), and an internal folder name was removed from the strict-checker line of the `s16c-pair/` summary, as in the kit;
- the virtual LED readout in `reload-*.txt` (four groups of four binary digits) is written with spaces instead
  of dashes, so that it cannot be mistaken for an account number;
- the image identifiers (AGFIs) printed in `SUMMARY.txt` and `reload-*.txt` were held out of these files until
  the images were given public load permission, and were then written back exactly as the instance printed
  them. They are the identifiers listed in `../../fpga/release-images.json`; the release build checks that
  each one equals the identifier in the run's own output. Each folder's `SHA256SUMS` lists the files as
  published.

Nothing identifying the instance or the account appears in these files.

The host programs and checkers that drove these runs are in `fpga/f2-host-kit/`, with the commands to rerun
them. The checker sha256 values printed in the strict outputs are those of the copies as run; the kit's copies
differ from them only in reworded comment lines and in the renamed run folders (see the kit's README).
