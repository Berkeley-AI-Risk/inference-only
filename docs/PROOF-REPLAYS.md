# Which proofs have been replayed?

All five stories260K service results and four SimpleStories component
results passed a clean replay. The tables give the last recorded run
for each result on an Apple M2 Ultra or M3 Ultra. Follow a result’s
link for the exact statement and assumptions.

**What does CI check?** The [offline job](../.github/workflows/offline-checks.yml)
checks that the listed files, tool versions and hashes of external
inputs match the record of the last replay. It can flag a change
and name the affected theorems. It does not rerun these proofs,
inspect installed tools, download external inputs or test a board.

## stories260K

The source describes a circuit before synthesis. The netlist describes
the circuit the synthesis tools produced. The two seeded results differ
in scope. The source proof covers the order of internal work as well
as the serial output. The seeded netlist proof covers the output.

| Result and guide | Last replay (UTC) | Machine | Prover |
| --- | --- | --- | --- |
| [Greedy netlist](../evidence/stories260k-fit14/README.md) | 2026-12-04 | M3 Ultra | ACL2 8.7 |
| [Greedy source RTL](../evidence/stories260k-fit14-rtl/README.md) | 2026-12-24 | M3 Ultra | ACL2 8.7 |
| [Greedy netlist](../evidence/stories260k-fit14-lean/README.md) | 2026-12-31 | M3 Ultra | Lean 4.36.0 native arm64 |
| [Seeded netlist](../evidence/stories260k-fit03/README.md) | 2026-12-30 | M3 Ultra | ACL2 8.7 |
| [Seeded source RTL](../evidence/stories260k-fit03-rtl/README.md) | 2026-12-25 | M3 Ultra | ACL2 8.7 |

The Lean proof checks the exported circuit equations and relies on
the Lean compiler. The native replay did not test the Docker image.

## SimpleStories

These four proofs cover separate parts of the system. A successful
step links a reply to the hardware’s choice. The numerical proof
checks the first value vector in a reference model. A proof of the
[whole device](FORMAL-ARGUMENT.md) remains open.

| Result and guide | Last replay (UTC) | Machine | Prover |
| --- | --- | --- | --- |
| [Flash sampling and loader order](../evidence/simplestories-four-bank-boot/README.md) | 2026-11-25 | M2 Ultra | ACL2 8.7 |
| [First value vector in the numerical reference](../evidence/simplestories-first-v-profile/README.md) | 2026-12-30 | M3 Ultra | ACL2 8.7 |
| [Successful STEP history](../evidence/simplestories-g50-history/README.md) | 2026-12-20 | M2 Ultra | ACL2 8.7 |
| [CLEAR during a cache read](../evidence/simplestories-g50-clear/README.md) | 2026-12-17 | M3 Ultra | ACL2 8.7 |

For CLEAR the date is the report date. Its serial result follows one
execution. The boot date refers to the proof. A later simulation
repeated the boot tests separately.

A clean replay starts without earlier proof certificates or compiled
modules from the project. Some runs used certified ACL2 system books.

[Full run details, commands and input hashes](../tools/proof_replay/README.md#recorded-runs)
· [Machine-readable record](../tools/proof_replay/records.json)
