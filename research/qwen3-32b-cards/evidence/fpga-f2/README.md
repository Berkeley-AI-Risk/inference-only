# F2 run receipts: one Qwen3-32B die on two FPGAs

Receipts of the AWS F2 run of the four-bank Qwen3-32B card-0 die, split over the two FPGAs of one `f2.12xlarge`
(2026-12-01, 16:24–16:36 UTC). The benches used their own demonstration seeds; no weights, plaintext or keys were
loaded. `check_q32_f2_receipts.py` checks the folder (step `f2-receipts-q32s16` in `../../REPRODUCE-STEPS.json`).

**What `q32s16-pair/` contains.**
- `SUMMARY.txt`: the run script's summary: smoke tests, the three replays and the final check.
- `smoke-*.txt`, `identity-*.txt`, `reload-*.txt`: the identity reads (identity tag, port widths and probe width
  on both slots), the register access times, and the image reload before each step.
- `h49.log`, `db49.log`, `dbclear.log`: the host bench lines of the three replays, with die clock edges per side
  and the host's register reads and writes per edge.
- `check-*.txt`: for each step, the run's own check: the sha256 of each trace against the whole-die reference,
  the bench line against the reference line, and the edge counts. `check-final.txt` is the final line.
- `TRACE-SHA256.txt`: the sha256 of each F2 trace, computed again from the traces after the run.
- `SHA256SUMS`: the files of the folder.

**The references.** Each reference trace is the same bench run on the whole, unsplit 32B die in Verilator. The
h49 trace was also compared with `cmp` on the instance. The traces (several hundred megabytes each) and the die
source are not part of this release, so the receipts show what was compared and its result; a reader cannot
regenerate the references from this repository.

**Changes from the files on the instance.** Four kinds of text were replaced, and nothing else:
- the two image identifiers became `IMAGE-A` and `IMAGE-B` (the images have no public load permission);
- the run folder on the instance became `RUN`, and the host-kit folder `KIT/`;
- the virtual LED readout in `reload-*.txt` (four groups of four binary digits) is written with spaces instead of
  dashes, so that it cannot be mistaken for an account number;
- the host-bench run logs were renamed from `<step>/run.log` to `<step>.log`, and `check-final.out` to
  `check-final.txt`.

Nothing identifying the instance or the account appears in these files.
