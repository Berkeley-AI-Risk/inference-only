# Erasure on the whole die: residue bench

**Scope:** simulation only (Verilator 5.050), one die of each release shape:

| Folder | Die | Locations scanned |
|---|---|---|
| `8x8-z2s/` | 8x8 release die z2s (`rtl/die-source/`) | 9,090 (9,018 die, 72 weight path) |
| `16x4-z2s16/` | 16x4 die z2s16 (`rtl/die-source-16x4/`) | 4,739 (4,703 die, 36 weight path) |

**What the bench does.** Before each trial it writes nonzero values into every state location of the die
(registers and memory words; `rows.tsv` lists the inventory by module and class) and checks the fill. It then
applies a cause and reads every location on every clock edge through the 4,096-clock erase hold, up to the
first bind. An arm passes when every seeded location is zero by the end of the hold, nothing reappears after
the first all-zero edge, no key is ready or taken before the die reports itself erased, and no bind is accepted
before the hold ends.

There are 29 trials:
- CLEAR held for 1, 2, 64, 65, 4,096, 4,097 and 6,000 clocks, and a CLEAR on the first edge after the previous
  hold (zero gap);
- reset held for 1, 3 and 5,000 clocks, and a reset with a fresh entropy seed;
- the internal causes: permit loss (a weight port's format fault), die fault, arithmetic fault and layer fault;
- a weight-key offer held high through the hold;
- CLEAR, reset and each internal cause landing while the entropy source is seeding (`mid-SEED`) and while it
  is generating (`mid-GEN`).

**The r5 rule.** In a reset trial, after the reset is released and while the record-key derivation is running,
the derivation's two working registers (`aes_key` and `state_q` of the record-key KDF) are left out of the
recurrence scan. They count everywhere else: before the release, at the first all-zero edge and at the bind.
Each reset trial prints a `NEWKEY` line with the number of edges the exemption applied.

**Runs.** For each shape, r5r is the result run and r5n is a naming run. r5n differs only in that the bench no
longer blanks the name of the location in a FAIL line; the rule is unchanged. Apart from that name and the
timing lines, each shape's r5n log is line-identical to its r5r log.

| Folder | Run | `run.log` sha256 |
|---|---|---|
| `8x8-z2s/r5r-42390225/` | result | `8f9202b0…4c84` |
| `8x8-z2s/r5n-42407539/` | naming | `e312df24…28e2` |
| `16x4-z2s16/r5r-42390226/` | result | `47594010…8f08` |
| `16x4-z2s16/r5n-42407480/` | naming | `83f6c76e…119f` |

**Result, both shapes.**
- `STATUS COMPLETE`, `RESIDUE2_FAILS 1 trials=29 edges=269772`, rows unmatched 0, and the source-tree manifest
  check reports 0 failures.
- 28 of the 29 arms pass outright. Every CLEAR and internal-cause arm reads all zero by edge 4,095 or 4,096,
  with nothing reappearing.
- The one FAIL line is the reset held for 5,000 clocks. It names
  `dut.die.arithmetic.attention.record_key_source.source.entropy` at edge 5,001 (r5n).
- **Reading of that line.** With the reset held for 5,000 clocks, every seeded location is zero by edge 4,095.
  After the release at 5,000, the record-key derivation loads the next session's entropy word into its input
  register for one edge (5,001), inside the 4,096-clock hold, and the register is zero from edge 5,002. The key
  is not valid and no bind is accepted until edge 9,096 (`key_ready_before_erased=0`,
  `keys_taken_before_erased=0`). This is the new session's derivation, not state from before the reset.
- In all six reset arms the first all-zero edge is 4,095, and `NEWKEY` is 30 edges.
- **The claim** is that no state from before the cause reappears, and that the new key is unusable until the hold
  ends. It is not that every register reads zero until the bind.
- Reset erases the previous session. On the FPGA image the key derived after a reset is a deterministic
  function of the host-written emulation seed and repeats across resets (the `EMULATION` lines; see "What this
  does not show" in the card guide). On an ASIC with the specified entropy source it would be a fresh draw.

| File | What |
|---|---|
| `run.log` | The bench output, unedited: `FILL`, `ENTROPY`, `ZEROGAP`, `ERASE`, `TRIAL`, `NEWKEY`, `EMULATION`, `HELD`, `COLD` and `FAIL` lines and the `RESIDUE2_FAILS` total |
| `summary.txt` | The run's status line, location count and the same result lines without the `FILL` lines |
| `manifest-check.txt` | The source tree checked against its manifest before the build |
| `rows.tsv` | The residue inventory by module, row and class (r5r folders) |
| `verilator-version.txt` | The simulator version (r5r folders) |

The bench generator and its build scripts are not in this folder.
