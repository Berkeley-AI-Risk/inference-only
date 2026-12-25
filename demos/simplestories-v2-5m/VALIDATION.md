# SimpleStories validation and limits

## Measured designs

- The [guarded capture](../../evidence/simplestories-tang-reset-guard/README.md)
  records 18 dependent outputs across three trials. The two speed trials
  matched all 256 reference outputs.
- The [encrypted design](ENCRYPTED-MEMORY.md#evidence-and-limits) matched
  all 256 outputs in the common benchmark.
- The [seeded capture](../../evidence/simplestories-tang-protected-seeded-board/README.md)
  checks the default rule, seeded replay after CLEAR and rejection of a change
  on a nonempty tape. Its [registration record](prebuilt/protected-seeded-sampling/BOARD-SMOKE.json)
  covers 45 exchanges and 19 expected outputs with the listed reader inputs.

The [speed results](../../benchmarks/fpga-speed/results.json) and
[reproduction guide](REPRODUCE.md) identify the measured configurations.

## Recorded negative timing slack

All three images have negative slack in the vendor DDR controller.
A memory reply can therefore be wrong. None has complete timing signoff.
The table gives failing endpoints and the worst slack in nanoseconds.

| Image | Setup: count (worst ns) | Hold: count (worst ns) | Recovery: count (worst ns) |
| --- | ---: | ---: | ---: |
| K/V-protected, reset-guarded (`0e9a1772`) | 36 (−6.379) | 10 (−1.146) | 109 (−9.266) |
| K/V protection + encrypted memory | 36 (−6.305) | 10 (−1.112) | 109 (−8.451) |
| K/V-protected seeded sampling | 36 (−5.518) | 8 (−1.137) | 109 (−8.960) |

The [timing checker](tools/check_timing_disclosure.py) compares the
[recorded counts](benchmarks/timing-disclosure.json) with the
[guarded receipt](prebuilt/kv-protected-reset-guarded/RELEASE.json),
[seeded input record](../../evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json)
and the [encrypted timing inspection](evidence/encrypted-memory/timing-inspection.json.gz).
For the two prebuilt releases the checker uses recorded breakdowns and
combined totals. The native reports are separate. Setup and recovery counts
can overlap in a global summary.

## Proof and physical boundaries

These are finite board trials. The [component results](FORMAL-STATUS.md)
have narrower interfaces and assumptions. An operator can replace the FPGA
configuration. A fixed-circuit claim assumes that the configuration and
trusted internal state stay intact.
