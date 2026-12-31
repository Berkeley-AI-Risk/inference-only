# When to replay a theorem

Run `python3 -I -S -B tools/proof_replay/check.py` from the repository root
with Python 3.12. CI uses this command on each change. If an input differs,
the checker names the affected proof replays and blocked package checks.
For a `Rerun` message, repeat the named proof from a clean checkout before
publication. For `Recheck`, repeat the indicated package check. If both
appear, do both. An edit to unrelated text needs no proof run.

The [table](../../docs/PROOF-REPLAYS.md) describes five stories260K
whole-service results and four SimpleStories components. Follow each
result’s guide for its assumptions, dependencies and replay procedure.
The [recorded runs](#recorded-runs) below give the exact versions,
outcomes, source revisions, theorem names, commands and fingerprints.
Some commands refer to the scheduler, checkout layout or driver used
at the time. The CLEAR date is the report date.

## What the check compares

[records.json](records.json) has a row per replay. Its `inputs` list
selects groups by name. Sharing a group makes its changes visible to all
the rows that use it. For example, a change to the SimpleStories model
image affects first V, STEP and CLEAR. Two books with the same name in
different directories are separate inputs.

- `files` maps repository paths to SHA-256 hashes of file bytes. This
  includes checked-in generated files, such as the Lean modules and wire
  map, and the manifests that pin system sources. Paths are relative to
  the root. Missing files and symbolic links fail the check.
- `discover` adds matches of the listed patterns to the file check. This
  catches additions to open sets of books and Lean sources. For a closed
  list such as the fit14 load graph, the list itself and the files it
  names are pinned. Each prerequisite subset uses its own file list.
- `package_checks` names groups read before certification. The seeded
  netlist runner calls the greedy source check on all 977 loaded files.
  Its proof depends on 158 of them. The 977 hashes already belong to
  the greedy netlist fingerprint. Only the 158 prerequisites enter the
  seeded fingerprint through that subset. For a change confined to the
  other 819, rerun the greedy proof and require
  `python3 -B evidence/stories260k-fit03/replay/rebuild.py --check`
  to pass again from the repository root. That check does not certify
  books. A change in a shared prerequisite requires both netlist proofs.
  The two RTL guides use separately pinned evidence snapshots.
- `generated` records the digests of inputs made during staging or a
  replay. `external` records digests for inputs obtained separately.
  `tools` lists versions. CI checks these pins and the checked-in
  sources that consume or produce them. It does not install a prover,
  redownload dependencies, generate certificates or inspect a local
  installation. Verify the external files, environment and generated
  bytes as part of the full replay.
- `input_sha256` is the SHA-256 of the selected group dictionary encoded
  as UTF-8 with Python’s `json.dumps(groups, sort_keys=True,
  separators=(",", ":"))`. The date, result, command, source and
  `evidence_sha256` identify the run separately. Evidence digests
  identify logs, receipts and any separate drivers. They do not make
  unpublished files available.

## After an input change

1. Check the changed proof’s imports, design files, scripts, generated
   files, toolchain and external pins. Update group membership for new
   dependencies. CI cannot infer a new dependency from the contents of a
   script. Start with a clean checkout and empty project build directories.
   Preserve the old receipts until the new result has been reviewed.
2. Follow the guide linked from the table. Check the exact events and
   the scope of the result. For ACL2, check the fresh readback after
   certification. For Lean, check the axiom report, exported machine,
   artifacts and simulations. Keep the run logs. Record only successful
   replays, including any differences between the run and the guide.
3. Edit the affected groups and rows in `records.json` from those
   observations. Record the commit, its role, date in UTC, machine type,
   versions, command, result and evidence hashes. For an offline checkout
   include the Git tree. Omit machine names and local paths. For each
   affected row run the following command, substituting its key for
   `first-v`. Put the output in that row’s `input_sha256`.

   ```sh
   python3 -I -S -B tools/proof_replay/check.py --fingerprint first-v
   ```

   This prints the digest of the recorded groups after checking the
   checkout. The command neither edits the record nor proves that a
   replay passed. A reviewer must compare the record with the actual
   inputs and logs. Updating hashes alone cannot establish a result.
4. Regenerate the visitor page and the run details below, then run
   both checks from the repository root. The guide command keeps the
   instructions above its marker. Write to a temporary file first so
   that the command can read the original guide.

   ```sh
   set -e
   tmp=$(mktemp -d)
   python3 -I -S -B tools/proof_replay/check.py --page > "$tmp/page"
   python3 -I -S -B tools/proof_replay/check.py --guide > "$tmp/guide"
   cp "$tmp/page" docs/PROOF-REPLAYS.md
   cp "$tmp/guide" tools/proof_replay/README.md
   python3 -I -S -B tools/proof_replay/check.py
   python3 -I -S -B tools/proof_replay/test_check.py
   ```

   The tests change files in a temporary copy. They check the list of
   affected theorems as well as the exit code. Update the release
   inventories and run strict release verification before publication.

## Interpreting the commands

Run from the evidence directory linked in each row. Use absolute paths
for inputs and fresh, space-free scratch directories. `FIT14` is the
greedy netlist evidence directory. `EVIDENCE` is its parent. `PROJECT`
is a staged RTL project, `PRIMITIVES` is the pinned GW5A library and
`BOARD` holds the pinned board examples. `HDL` holds the generated HDL.
`BASE` is the fit14 prerequisite build for the seeded netlist. The
recorded run used only the required 158 instances. The guide also works
with the complete fit14 build. `ACL2` and `CADICAL` are executables.
`BOOKS` and `ACL2_SYSTEM_BOOKS` name the corrected system library.
`WORK` is separate scratch space for each replay. `SOURCE` identifies
the design checkout used by the two original boot drivers.

The two November boot drivers ran Icarus before ACL2. Their logs do
not identify its version. The boot group pins the compiler and runtime
for a separate simulation on 30 December 2026. From the repository root,
`python3 -I -S -B evidence/simplestories-four-bank-boot/replay.py` ran
the two FIFO and three loader cases, including both expected refusals.
The version and simulation logs are filed under `simulation-20261230`
in the evidence record. They do not date or identify the November tools.

For native Lean, use the recorded Lean and Lake versions on the search
path. [native_icarus.py](native_icarus.py) invokes the freshly built
simulator directly and translates the temporary stimulus path. It runs
the same [Icarus comparisons](../../evidence/stories260k-fit14-lean/tools/validate_icarus.py)
as the container procedure. This adapter was supplied separately to the
clean checkout. The record lists its hash with the Lean inputs. The
native run leaves the container build untested.

<!-- Generated from records.json by check.py --guide -->

## Recorded runs

These commands summarize historical runs with paths replaced by
variables. For a new run, use the linked guide. A release comparison
identifies a matching export. The original checkout may be unavailable.
Local commits identify offline checkouts. The [record](records.json)
also gives their Git trees and the hashes of the logs or receipts.

### Greedy netlist in ACL2

[Guide](../../evidence/stories260k-fit14/README.md) · 2026-12-04 UTC · M3 Ultra

Source (release comparison) `c2a4c489e5bc74e9e1e04cd456fe19d2f23fc8e2`

An isolated scheduler rebuilt 1,190 instances. The final command checked both statements in fresh sessions with 1,186 and 1,190 project instances.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, SBCL 2.6.10

- `ACL2::STORIES260K-INFERENCE-ONLY`
- `ACL2::STORIES260K-INFERENCE-ONLY-FROM-CONFIGURED-POWERUP`

```sh
python3 -I -B replay/rebuild-loaded.py --acl2 "$ACL2" --hardware "$HDL" --work "$WORK" --jobs 6 --resume
```

Input SHA-256 for `fit14-netlist` is `f672c021151eb7720f73ceee24ed02b0287b2fdb00eefbfe8d801b0d65f6ff67`.

### Greedy source RTL in ACL2

[Guide](../../evidence/stories260k-fit14-rtl/README.md) · 2026-12-24 UTC · M3 Ultra

Source (release comparison) `3e1bd830d533966645948df8369940f75dfc4eb0`

411 project books, 459 theorem names and four exact statements passed. The export used its own staging scripts. The books, readback and 25 staged project inputs match.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, SBCL 2.6.10

- `SV::STORIES260K-RTL-INFERENCE-ONLY`
- `SV::STORIES260K-RTL-POST-RESET-PHYSICAL-TX-AND-ORDERED-EFFECTS-FOLLOW-THE-REFERENCE`
- `SV::STORIES260K-RTL-BOARD-INFERENCE-ONLY-FROM-THE-FIRST-RESET-EDGE`
- `SV::STORIES260K-RTL-ALL-MUTABLE-MEMORY-WRITES-HAVE-OBSERVED-PORTS`

```sh
python3 -u -B replay.py --acl2 "$ACL2" --evidence "$FIT14" --project "$PROJECT" --primitives "$PRIMITIVES" --work "$WORK"
```

Input SHA-256 for `fit14-rtl` is `2c6e1b0797dd5104c1c842c4cf7c5f359fe62518f5683c6699275bd17cce7cea`.

### Greedy netlist in Lean

[Guide](../../evidence/stories260k-fit14-lean/README.md) · 2026-12-31 UTC · M3 Ultra

Source (local checkout) `df223f54e57783c18576bc22df0f5f12ff1a2046`

Native Arm64 build from empty Lake state. All 97 axiom reports checked. The SVEX theorem relies on 438 native_decide and 88 bv_decide axioms and trusts the Lean compiler. Checks passed for 19 inputs, 25 primitives, 265,153 ROM words, 113,040 four-state values and 60,920 clock edges. This run did not test the Docker image.

ACL2 8.7, Community Books 8.7 with the VL nonblocking assignment correction, Icarus Verilog 13.0, Lake 5.0.0-src+611c117, Lean 4.36.0 native arm64, SBCL 2.6.10

`Stories260k.Proof.SvexTransfer.stories260k_inference_only_from_checked_svex_machine`

<details>
<summary>Other events in this replay</summary>

- `Stories260k.Proof.SvexTransfer.stories260k_inference_only_from_checked_svex_reset`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_gowin_prim_sim_initial`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_gowin_initial`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_cold2state`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_checked_verilog_lib`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_from_configured_powerup_verilog`
- `Stories260k.Proof.VerilogTransfer.stories260k_inference_only_verilog`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_gowin_sim_initial_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_bitstream_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_cold2state_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_cold2state_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_gowin`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_bitstream`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup_cold2state`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_from_configured_powerup`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only_cold2state`
- `Stories260k.Proof.TopTheorems.stories260k_inference_only`

</details>

```sh
export LEAN_NUM_THREADS=1
lake build Stories260k.Proof.SvexStepFacts
lake build Stories260k.Proof.SvexVerifySound
lake build
python3 -I -B tools/check_rom_binding.py --rom-lisp "$FIT14/sources/rom-inputs.lisp"
python3 -I -B ../../tools/proof_replay/native_icarus.py --netlist "$FIT14/netlist/stories260k.vg" --primitives "$PRIMITIVES"
python3 -I -B "$FIT14/replay/prepare-system.py" --books "$ACL2_SYSTEM_BOOKS"
python3 -I -B "$FIT14/replay/prepare-hardware.py" --primitives "$PRIMITIVES" --output "$HDL"
cp "$FIT14/sources/native-machine-inputs.lisp" "$HDL/"
PROOF=$PWD
(cd "$HDL" && cat "$PROOF/tools/export_svex_machine.lsp" "$PROOF/tools/export_svex_trace.lsp" | "$ACL2")
.lake/build/bin/verify-inputs "$FIT14" --primitives "$PRIMITIVES" --svex-machine "$HDL/s14-native-machine.dag"
lake env lean --run tools/CheckSvexTrace.lean "$HDL/s14-native-machine.dag" "$HDL/acl2_trace.txt"
```

Input SHA-256 for `fit14-lean` is `e9c749ae6ff5c9d47c6db243c709776e73a0c1bddf3cc52390525fef3b815563`.

### Seeded netlist in ACL2

[Guide](../../evidence/stories260k-fit03/README.md) · 2026-12-30 UTC · M3 Ultra

Source (local checkout) `3d125b012e3c1d1396298b7da61bd566f95b65b5`

158 shared prerequisites, five reference books and 327 sampled books certified from zero. A fresh session checked 306 exact event sets. The first 13 certificates were verified and retained after moving the compiler cache to writable scratch.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, Icarus Verilog 13.0, SBCL 2.6.10, Yosys 0.68+post c12172fbae8a

- `SV::TS-SAMPLED-CONFIGURED-FIT03-OBEYS-THE-FIXED-TEMPERATURE-ONE-INFERENCE-SERVICE`

```sh
python3 -B replay/rebuild.py --acl2 "$ACL2" --primitives "$PRIMITIVES" --fit14-build "$BASE" --work "$WORK"
```

Input SHA-256 for `fit03-netlist` is `44b2a96d093e691f09b62d60b31fb1dce57485679ed2b569b76b9d0d54b226c7`.

### Seeded source RTL in ACL2

[Guide](../../evidence/stories260k-fit03-rtl/README.md) · 2026-12-25 UTC · M3 Ultra

Source (release comparison) `3e1bd830d533966645948df8369940f75dfc4eb0`

1,541 project books, 1,828 theorem names and the exact statement passed. The audit driver scheduled up to two books at a time. The guide runs them serially.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, SBCL 2.6.10

- `SV::STORIES260K-FIT03-SOURCE-RTL-IS-INFERENCE-ONLY-FROM-THE-FIRST-EFFECTIVE-RESET`

```sh
python3 -I -u -B driver.py replay.py --acl2 "$ACL2" --evidence "$EVIDENCE" --board-examples "$BOARD" --primitives "$PRIMITIVES" --work "$WORK"
```

Input SHA-256 for `fit03-rtl` is `d29355f8da323be9d55a3362fc27d7e9ac72dfe98277dee3c32905d012160804`.

### Flash sampling and loader order

[Guide](../../evidence/simplestories-four-bank-boot/README.md) · 2026-11-25 UTC · M2 Ultra

Source (design) `b12eadcffd05a6052d648ec23869bc369c4cd16a`

Two cold 12-book builds checked nine and eight assertions respectively. Each used its own driver and fresh readback. The guide combines the two. The November records do not identify the Icarus version. On 30 December 2026 an M3 Ultra ran the five simulation cases separately with Icarus 13.0. All five passed. This did not repeat ACL2 certification.

ACL2 8.7, Community Books 8.7 with the VL nonblocking assignment correction, Icarus Verilog 13.0 (v13_0) for the separate 2026-12-30 simulations only, SBCL 2.6.10

- `SV::EVERY-BOOT-FIFO-WRITE-CONTAINS-ITS-SAMPLED-DQ1-BITS`
- `SV::EVERY-BOOT-LOADER-ACCEPTANCE-AFTER-COMMON-RESET-IS-AN-IN-ORDER-STORAGE-WRITE`

```sh
python3 check.py --public-repo "$SOURCE" --certify "$WORK"
```

Input SHA-256 for `boot` is `9d5324bd28513349f43148e47515410fa126e62526c1f022e5ff99c8342ecaa9`.

### First value vector in the numerical reference

[Guide](../../evidence/simplestories-first-v-profile/README.md) · 2026-12-30 UTC · M3 Ultra

Source (local checkout) `c23d914bf4951f273cc822ce50c9c07f2f28a6af`

Three books certified from zero. A fresh process printed the exact statement for all 4,019 token IDs in the numerical reference.

ACL2 8.7, SBCL 2.6.10

- `ACL2::EVERY-VOCABULARY-TOKEN-MEETS-FIRST-V-NUMERIC-PROFILE`

```sh
python3 -I -B replay.py --acl2 "$ACL2" --out "$WORK"
```

Input SHA-256 for `first-v` is `2a61c2dee55408d1cacc4deb194e4086792a6f58dc67ddf8f8025074e1436af3`.

### Successful STEP history

[Guide](../../evidence/simplestories-g50-history/README.md) · 2026-12-20 UTC · M2 Ultra

Source (release audit) `e7180a15a146594f4bafabf38765da3ec6e0a909`

809 certificates from zero and 161 theorem checks in four fresh sessions. The audit verified 332 certificates before continuing after a rejected LRAT trace. Both control suites passed.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, SBCL 2.6.10

- `SV::FQ684-G50-EVERY-SUCCESSFUL-STEP-REFINES-THE-INFERENCE-SERVICE`

```sh
python3 -IB replay.py certify --work "$WORK" --acl2 "$ACL2" --books "$BOOKS" --cadical "$CADICAL" --jobs 5
```

Input SHA-256 for `step` is `3bd3486c404419b57e8f1e2e683ded5cb389c0ea7a6b969d2b0f8c392c4c6f2d`.

### CLEAR during a cache read

[Guide](../../evidence/simplestories-g50-clear/README.md) · 2026-12-17 UTC · M3 Ultra

Source (release clone) `ea9ac4344fc474cac74917cf28921703cb2449b5`

32 books and three fresh readbacks passed, including 46 assertions. The serial result covers one execution.

ACL2 8.7, CaDiCaL 3.0.0, Community Books 8.7 with the VL nonblocking assignment correction, SBCL 2.6.10

`SV::D491-G50-SINGLE-READ-BUSY-CLEAR-DRAIN`

<details>
<summary>Other events in this replay</summary>

- `SV::Z641-RAW-ISSUE-FROM-RESET`
- `SV::Z641-G50-DRAIN-FROM-RESET`
- `SV::A644-SERIAL-RUN-COMPLETES`
- `SV::A644-UART-TO-MISS`
- `SV::A644-UART-TO-DRAIN`

</details>

```sh
python3.12 -I -S -B replay.py full --work "$WORK" --acl2 "$ACL2" --books "$BOOKS" --cadical "$CADICAL"
```

Input SHA-256 for `clear` is `815bb8e5c004373cc7216b9f5ff6bf334515c3dc0bd01c55dd73318b4a40b4df`.
