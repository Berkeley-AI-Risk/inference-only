# Independent review verdicts for the release die k3-lka1-z2s (and its predecessor z2)

Summary of the private review records, prepared for this preview on 2026-11-30 (times UTC). Reviewers are
named by role. Verdicts are quoted as the reviewers stated them; where the record is unclear, this says
so. The full review records are not published (pending a decision). This file is a summary, not a review.

## 1. Tree identity

| Tree | Source manifest SHA-256 | Relation |
|---|---|---|
| k3-lka1 (LKA1 integration) | `0fb6338b…62ee` | LKA1 link-key agreement rebased onto frozen k3-pre-LKA1 (`cd36e16c…5987`) |
| k3-lka1-ram | `02300319…d41e` | Four files changed: one-write-port RAM rewrites of `qwen_softmax.sv`, `ffn_sequence.sv`, `ffn_residual.sv` and `rank_authenticated_attention.sv` |
| k3-lka1-z | `c5521cf3…bf83` | Adds Z41 (weight-key admission waits for erasure) and Z42 (K/V KDF scratch cleared). Changes the rank and card wrappers, the weight-key gate and `kv_record_key.sv` |
| **k3-lka1-z2** | `af81a2ec…9ccb` | Adds Z43 (a flush aborts entropy commands). Four die files change: `link_entropy_source.sv` `2f621f8e…`, `link_entropy_die.sv` `17bcdb99…`, `qwen_compute_die.sv` `dc7d7ea3…`, `kv_record_key.sv` `9e53f2f6…` |
| **k3-lka1-z2s** | `14b547bc…a68c` | z2 with only `projection_bank.sv` changed (`ca656c00…` → `6075520c…`): one-port rewrites of the `activation` and `scales` arrays |

Each tree has 90 manifest entries. Several reviewers independently rehashed z, z2 and z2s at 90/90 each. The independent checker confirmed that z → z2 changes exactly the four Z43 files, and that z2 → z2s changes only `projection_bank.sv`. Anything reviewed on z2 therefore applies to z2s by byte identity unless it concerns `projection_bank.sv`.

Side B was selected as z2s for the release image (14:19 UTC). A side-A image was routed from the z2s cut. The side-B image was still being routed when this was compiled.

## 2. Verdicts at a glance (newest state per topic)

| # | Topic | Reviewer role | Verdict as stated | Applies to z2s |
|---|---|---|---|---|
| 1 | LKA1 ProVerif model, 4 security experiments + 3 weakened-design controls (7 runs) | Independent protocol reviewer; controls confirmed by the release coordinator (not the protocol author) | **PASS** ("VERDICT PASS, mismatches = 0"). Model verdicts were declared resolved by the protocol reviewer. | Yes. This is a model-level result and does not depend on tree bytes. |
| 2 | LKA1 RTL integration (k3-lka1) | Independent RTL reviewer | **PASS** on the confirmation gate, exchange-key withdrawal and global wipes. **HOLD** on the blanket handshake-erasure claim and ASIC security signoff because of an entropy-abort P2. | By carry-forward. The P2 was later closed by Z43 on z2. The independent checker marked LKA1 integration on the die **PASS** for z2/z2s. |
| 3 | Z43 entropy abort (z2) | Independent RTL reviewer | **PASS**. "The previously reported P2 is closed on this revision." | Yes, by byte identity. Restated after both z2 and z2s were rehashed. |
| 4 | Z41 weight-key admission, Z42 K/V KDF scratch (z) | Independent RTL reviewer | **PASS** for Z41 and Z42. **HOLD** on the whole-die erasure claim at that time. | Yes, by carry-forward. The gate is unchanged in z2/z2s. The KDF changed again in z2 (Z43), and that change was reviewed in row 3. |
| 5 | Per-record K/V history (the K/V freshness review) | Second independent RTL reviewer; carry-forward by the independent checker | **PASS on the ASIC structure**. Does **not** hold across reset on the FPGA emulation, which is a known qualification. | Yes, by byte identity: `rank_kv_history.sv` `e0954e57…48ef` and `kv_aes256_pipe.sv` `953b7d1c…`. The checker marked it "PASS by carry-forward". |
| 6 | On-die K/V record key (k2f3 bytes) | Second independent RTL reviewer | **PASS** for RTL structure and within-boot freshness. The P1 FPGA-image qualification stands. Three P3s. | By carry-forward, with later reviewed changes (Z42, Z43). The integration reviewer found k3's derivation behaviour matches k2f3. |
| 7 | Weight-port revocation (k2f3) | Second independent RTL reviewer | **PASS** for erasure, latch, permit, drain and the CLEAR race. One P2 (fault pin not sticky) and two P3s. | By carry-forward. The integration reviewer confirmed the k3 fixes for the P2 and P3s. Die-level latch evidence on z2s/z2 comes from the residue internal-cause arms (row 11). |
| 8 | Z3/Z10/Z32 wipe patch bundle | Independent RTL reviewer | **PASS** for the unit implementations. A P2 test gap on Z3 readback. | The patches are in the k3 trees. Z10 was later rewritten as one port (row 9). |
| 9 | Four one-port RAM rewrites (k3-lka1-ram) | Independent RTL reviewer | **PASS**. "The four RAM rewrites preserve defined-control, clocked RTL behavior." | By byte identity. No later revision's reported change list includes these four files. |
| 10 | z2s `projection_bank` one-port rewrite, including the shrunk-depth RAM ("SHRINK") proofs | Independent RTL reviewer (source equivalence); independent checker (full review) | **PASS** (source equivalence) and **PASS** (full review, with limits) | z2s only. |
| 11 | Whole-die residue matrix r4 | Independent checker (verdict on the one failing row) | z2s and z2: `RESIDUE2_FAILS 1` (`reset L=5000`). That row is **accepted** as a new-session key derivation inside the post-reset hold, not old-session residue. **The residue gate is "a FAIL as recorded" until r5 (or an r5b) passes.** | Both trees, measured separately with identical results. **r5 is pending.** |
| 12 | Card zero arms (fault-zero, kv-zero), r3 harness | Independent checker | r3 harness change **ACCEPTED**. Arms **pass on both trees** (`ARM_RESULT_OK`, `RUN_OK`). | Yes, measured on z2s and on z2. |
| 13 | Card harness r2 change (64-flit LKA1 setup allowance) | Independent checker | **ACCEPTED** | Yes. |
| 14 | Native references (unsplit and split-pin) | Native-reference gate worker (not a die author); cited by the independent checker | **PASS** on z2 and z2s. Split pins are 12/12 IDENTICAL to native. | Yes. z2s traces are byte-identical to z2. |
| 15 | Side-A z2s image receipts and routed timing | Independent checker | **"rehash OK"**. Timing figures and check_timing were verified later from the routed reports (section 6). | z2s side A only. |
| 16 | Overall independent release check | Independent protocol reviewer, then the independent checker | **HOLD**, the last explicit overall recommendation. The final ready/hold report had not been posted. | Both trees. |

## 3. Details per verdict

### 3.1 LKA1 ProVerif model (7 experiments: 4 security, 3 controls)

- **04:08 UTC, independent protocol reviewer.** The submitted model stopped at the parser because `expand` is a reserved word. With only the rename `expand` → `kdf_expand`, ProVerif 2.05 returned all 55 expected answers across the four security experiments (honest, initially public PSK, idealized broken DH, forward secrecy). Three of these experiments have 12 true properties and 3 reachable witnesses each; forward secrecy has 7 and 3. This run did not cover the controls.
- **04:57 UTC, same reviewer, on the corrected submission.** All seven inputs match the committed manifest. The checker returned "VERDICT PASS mismatches=0". All 43 security properties held and all 12 reachability witnesses were reachable. Input hashes: honest `cde1c27f…`, psk-public `b6541be0…`, dh-broken `0d983a42…`, forward-secrecy `d3d6cb0f…`. The three controls returned "cannot be proved" with trace reconstruction disabled. The reviewer called this "inconclusive" against the requirement for three `is false` results.
- **05:23 UTC, same reviewer, on revised control inputs.** Syntax and identity only. The reviewer did not reconstruct attack traces, and said the negative verdicts "remain open" from its side.
- **05:31 UTC, release coordinator (not the LKA1 author).** Replayed all seven experiments with trace reconstruction: "VERDICT PASS, mismatches = 0". Each control's query was `false` with a concrete trace: release-master (cross-boot replay of `(gen, j)`), emulation-seed (the same seed gives the same key), and no-zeroize (2 traces).
- **05:35 UTC, independent protocol reviewer.** Rehashed all seven inputs. "That resolves the outstanding model verdicts. The remaining release work concerns integration on the frozen k3 design."
- **Stated limits (protocol reviewer, 04:08 UTC):**
  - The model proves session separation under fresh entropy.
  - It does not model operational CLEAR, persistent counters, cancellation of an in-flight RTL operation, or hardware entropy quality.
  - It does not model leakage of live ephemerals, DRBG state or traffic buffers, or simultaneous compromise during the exchange.
  - Each role sends or accepts one frame in one direction. Repeated traffic, reverse-direction frames and generation/job floors need separate evidence.
  - ASIC OTP and TRNG are unimplemented macros.
  - The reviewer kept the release P1 open through integration testing, and asked that the deterministic FPGA emulation stay separately labelled.
- **Applicability.** Model-level, so it is independent of tree bytes. The independent checker later stated that the model "carries" to the 16×4 shape because the header binds the rank count.
- **Note on independence.** The four security experiments were independently run by the protocol reviewer. The three control counterexamples with traces were run by the coordinator. The protocol reviewer rehashed the inputs and accepted the result but did not reconstruct the traces itself.

### 3.2 LKA1 RTL integration review (k3-lka1, `0fb6338b…`)

- **06:45 UTC, independent RTL reviewer.** "PASS for the single-tape FPGA confirmation gate, exchange-key withdrawal, and existing global wipes. HOLD the blanket handshake-erasure claim and ASIC security signoff."
  - Provenance: rehashed pre-LKA1 at 82/82 and the integrated tree at 90/90. Changes are confined to LKA1, its integration and the documented lane-fault changes.
  - Z3, Z11 and Z21 are intact. All four causes (CLEAR, reset, permit loss, fault) reach the handshake clear.
  - No GCM data frame is accepted before CONFIRM. Withdrawal clears the masters and all four exchange-key copies.
  - Independently recomputed all 240 packed emulation-seed and identity fields for the 8- and 16-die tables.
  - The K/V derivation matches k2f3. The k3 revoker fixes (async-reset latches, `revoked` in the reported error, all eight ports ended, key gate closed) are present. This closes the k2f3 lost-error regression.
  - **P2 (entropy):** the entropy source missed withdrawal during an unfinished command. **Later closed by Z43; see 3.3.**
  - **P2 (wording):** a design sentence implies that host replay across reset cannot repeat a key. On FPGA, links and K/V can repeat across host-controlled reset. Qualify the sentence where it is used.
  - **Still open as stated:** ordinary exchange retirement can give scratch a shorter clear, and the local completion tracker from the standalone patch is absent. A full inter-exchange physical scrub "needs its own gate or a proved minimum idle interval". Fit, physical cut and whole-card replay have separate gates.
- **08:34 UTC, independent checker:** "the link-key review (b), LKA1 integration on the die: PASS. The 06:45Z integration verdict stands, and its entropy P2 is closed by the Z43 PASS on z2."

### 3.3 Z43 entropy abort (z2, `af81a2ec…`)

- **08:17 UTC, independent RTL reviewer:** "Z43 entropy abort — PASS on frozen k3-lka1-z2. The previously reported P2 is closed on this revision."
  - The flush aborts SEED, GEN and COLLECT. It clears the pending output, samples and HMAC.
  - A non-reset abort keeps the generator key and counter. Reset zeroes them.
  - Unit receipt: 208 checks passed. The no-abort control fails 31.
  - The die traces are unchanged from z: control 499,636 edges (`57769ade…a7f1`) and CLEAR 858,733 edges (`cd6568ab…0a47`).
  - **Precision limit:** the r4 checker compares the counter to its pre-cause floor. A strict per-edge counter-stability claim needs a pre-edge comparison in the integrated bench.
  - The same comment states that the z2s projection-bank delta "passes source equivalence review" (see 3.8).
- **10:24 UTC, same reviewer.** Verified all 90 entries on both z2 and z2s, and restated the closure. "FPGA cross-boot freshness still depends on the host seed. Whole-die residue and the physical release have their own gates."

### 3.4 Z41 weight-key admission and Z42 K/V derivation scratch (z, `c5521cf3…`)

- **07:29 UTC, independent RTL reviewer:** "PASS for Z41 weight-key admission and Z42 K/V derivation scratch. HOLD the whole-die erasure claim."
  - Z41: both wrappers use one rank-local handshake. Ready drops while `erased` is low, and a fresh idle-valid observation is required after erasure. In the seven-case probe there were zero key handshakes during the hold. The pre-fix control did accept a key.
  - Z42: the KDF zeroes its AES key and round state in READY and FAILED.
  - A 20M-clock FFN run closed the earlier SiLU coverage gap: 810,968 live SiLU writes, zero mismatches.
  - **Still open as stated:** the management-side bind command can be accepted before the rank-local bind can fire. "A claim about earliest host acceptance must use that interface explicitly." No closure of this point was found.
- Applies to z2/z2s by carry-forward. The gate and wrappers are byte-identical to z. The KDF changed again in z2, and Z43 covers that change.

### 3.5 Per-record K/V history (the K/V freshness review)

- **05:09 UTC, second independent RTL reviewer**, on `rank_kv_history.sv` `e0954e57…48ef`:
  - Rejects replayed, stale, reordered and relocated records within a key epoch, and records across a key rotation. "PASS on the ASIC structure."
  - The owner's suite rebuilt at release parameters (`RESCAN_VALUES=1, BUFFERED_ROWS=64, FOLD=2`) passed 103/103. New attacks passed: other key, other rank, other slot, and fresh key after reset.
  - **FPGA emulation:** with the same seed, boot 2 accepts all 94 boot-1 rows, and the same key and nonce are reused. "The release text must say that the FPGA image gives no K/V freshness across a host-driven reset."
  - Not covered: a host that withholds records. That gives denial of service only.
- **08:34 UTC, independent checker:** "the K/V freshness review: PASS by carry-forward." The history `e0954e57…` and AES pipe `953b7d1c…` are byte-identical in z2 and z2s. The history instance, parameters and ports are unchanged. The only `rank_authenticated_attention.sv` changes are the fail-closed entropy-fault OR and the Z10 one-port write, which already has a PASS.
- **16×4 note (15:22 UTC, independent checker):** the 103/103 suite must be **rerun** at the 16×4 parameters, because the record address and KDF rank input widen.

### 3.6 On-die K/V record key (reviewed on k2f3 bytes)

- **04:53 UTC, second independent RTL reviewer:** "PASS for the RTL structure and within-boot freshness. P1 qualification of the FPGA image stands; no new P1 in the RTL. Three P3s."
  - The key is re-derived on reset, CLEAR, permit loss and fault.
  - No external path sets the key or the generation.
  - The nonce is unique within a boot. The 32-bit generation refuses to wrap.
  - The KDF is domain-separated and matches AES-256 on 14 derivations. Mutants killed: 4 of 4.
  - **P1, FPGA qualification:** the host knows or chooses every record key on the FPGA image. No K/V confidentiality against the host, no cryptographic erasure on revocation, and no cross-reset nonce uniqueness.
  - The three P3s (TRNG guard, unconnected `entropy_fault`, contract wording) were addressed in k3, per the build owner. The integration reviewer (3.2) confirmed the TRNG guard is now an elaboration error.

### 3.7 Weight-port revocation (reviewed on k2f3)

- **05:07 UTC, second independent RTL reviewer:** "PASS for erasure, latch, permit, drain and the CLEAR race. One P2: the `errors` pin is no longer sticky … Two P3s."
  - The bench used all eight real encrypted weight ports. All opener state was zero 2 clocks after each cause and stayed zero for 1,000 clocks.
  - Mutants and controls were killed: 6 of 6 (the k2f2 control plus five mutants).
- **P2 status.** The independent RTL reviewer confirmed the P2 broke the k2f3 native control replay (HOLD on k2f3, 05:36 UTC). The k3 revoker includes `revoked` in the reported error. The pre-LKA1 k3 control replay then passed, and the integration review (3.2) confirmed the fix is present in the integrated tree.
- **Die-level latch evidence on z2s/z2 (12:58 and 13:41 UTC, independent checker).** The residue bench asserts `revoked` 3 clocks after each internal cause. The port-error, die-fault, rank-error and layer-error arms passed on z2s r4 and on z2 r4. "That is the evidence for the the erasure review weight-port revocation item on z2s." Card-level arms cannot show the latch (3.10).

### 3.8 z2s `projection_bank` one-port rewrite and the RAM SHRINK proofs

- **08:17 UTC, independent RTL reviewer (source equivalence):** only `projection_bank.sv` (`6075520c…55c7`) changes. "This preserves the next RAM contents and reads for every defined control combination. RAM inference and fit still require that revision's build evidence."
- **13:06 UTC, independent checker (full review):** "PASS." The checker states it authored none of the evidence.
  - Semantics checked by reading: one write per clock, same conditions, same address, same data (or 0 on the sweep).
  - SHRINK proofs (Yosys equivalence with both arrays shrunk to depth 8): z2 vs z2s, activation-only and scales-only each gave 16,705 proven, 0 unproven.
  - Valid mutant controls fail: 8, 1,024, and 8,192 (three mutants) unproven. One mutant passes because the term it drops is redundant. The checker confirmed that explanation and accepted the two replacement controls.
  - Unit bench: 40M clocks, fails = 0, with 478,762 live activation writes, 908 live scales writes and 826 jobs.
  - Die traces are byte-identical to z2.
  - **Limits, stated as non-blocking:** the proofs use depth 8 and default parameters; the die-level traces cover the instance parameters. Live scales writes are few (908) but nonzero.
- **16×4 note (15:22 UTC):** the argument carries, but the proofs as run elaborated the 8×8 shape. A rerun with the 16×4 defines is requested, because the `scales` address slice depends on the bank count.

### 3.9 Four one-port RAM rewrites (k3-lka1-ram, `02300319…`)

- **07:07 UTC, independent RTL reviewer:** "PASS — the four RAM rewrites preserve defined-control, clocked RTL behavior."
  - Files: softmax banks (Z6), FFN residual (Z23), FFN sequence (Z25) and the attention value array (Z10).
  - The reviewer's own SMT check returned `unsat` for unequal next memories, with each write mode reachable.
  - The die traces are byte-identical to the pre-rewrite tree.
  - **Limits:** BRAM inference, read-during-write mode and routed fit/timing need the build reports. A documentation correction: the declared FFN depths are 1,536 and 192.
  - SiLU coverage was zero at the time. It was closed later by the 20M-clock run (3.4).
- The build owner's own Yosys inductive proofs for these four files were "running" at 07:02 UTC. **No completed result for them was found in the threads.**

### 3.10 Card zero arms (fault-zero, kv-zero)

- **13:19 and 13:22 UTC, independent checker.** The r2 arms failed the harness release check on z2. The real tree's output was identical to the latch mutant's: `permit` was sampled one clock too early. This was read as a harness timing problem, not a design failure. "Record the r2 arms as FAILED by the harness."
- **13:29 UTC:** "r3 card zero-arm change: ACCEPTED." The change is only in the probe harness. It waits, bounded, for `permit` with `revoked==0` asserted on every clock. **Limit:** at card level the latch cannot be distinguished from the mutant, so these are wipe-and-release evidence only.
- **14:33 UTC:** "The card zero arms pass on both trees in r3."
  - fault-zero: 1,237 checks, permit back after 2 clocks.
  - kv-zero: 1,235 checks, 1 clock.
  - `ARM_RESULT_OK` ×2 and `RUN_OK` on z2 and on z2s.
- The independent checker also accepted the r2 harness change (12:58 UTC). The exact 64-flit LKA1 setup allowance follows from the RTL (4 flits × 2 ports × 8 dies).
- The layer-0 and CLEAR-mid arms passed on both trees. These are owner-reported, and the checker noted CLEAR-mid `RUN_OK` on z2s.

### 3.11 Residue r4 `reset L=5000` (z2s, then z2)

- **12:55 UTC, build owner (not a review).**
  - z2s r4: STATUS COMPLETE, `RESIDUE2_FAILS 1 trials=29 edges=269772 locations=9090`. The single FAIL is `reset L=5000`, with last nonzero at edge 5031.
  - The 28 other arms pass. They cover cold boot; CLEAR at several lengths; reset at 1 and 3; the four internal causes; entropy mid-SEED and mid-GEN for all six causes; and held-valid Z41.
  - An r5 bench change was proposed. "The r4 FAIL stands as recorded."
- **12:57 UTC, independent checker:**
  - (a) **ACCEPT** the classification "new-session derivation inside the hold, not old-session residue". All seeded locations read zero from edge 4,095 to 5,000. After reset release, the K/V KDF derives the next key inside the 4,096-clock hold. The key is not valid, and no bind occurs until edge 9,096.
  - On the FPGA this re-derived key is **not fresh**: it repeats across resets with the same host seed, which is the existing qualification.
  - (b) The r5 rule is **ACCEPTED with two corrections**. A third derivation register (the entropy word) must also be exempted, so r5 as written is expected to still report edge 5001. The exemption must not affect first-zero.
  - The pass criterion for r5 is `RESIDUE2_FAILS 0 trials=29`, `FAIL_LINES 0`, first-zero unchanged from r4, and all other lines as in r4.
  - (c) Suggested README row and sentence: report the L=5000 row as measured, including the 5,001–5,031 derivation window. The claim should be "no state from before the cause reappears, and the new key is unusable until the hold ends", not "every register reads zero until the bind".
- **12:58 UTC:** "Until r5 (or an r5b) passes, `the residue gate` is a FAIL as recorded for z2s and is pending for z2."
- **13:41 UTC, independent checker, z2 r4:** "One failure, the same as z2s." Every ERASE, ENTROPY, HELD and COLD line matched z2s. The pre-fix RAM-tree control failed 67 times, catching Z41 and Z43, so the checker is not vacuous. "What the residue gate now waits on. For both trees, it rests on r5."
- **Status: r5 results for z2 and z2s had not been posted. The residue gate is open.**

### 3.12 Native references

- **10:25 and 12:20 UTC, native-reference gate worker** (a release-gate worker, not a die author):
  - Native control, trained-clean and trained-damaged replays PASS on z2 and z2s with the demo key, for both the labelled (published) seeds and the owner-constant seeds. The errors criterion PASSed on every run.
  - Split-pin replays: "12 of 12 IDENTICAL to native".
  - z2s traces are byte-identical to z2. Labelled traces: control 499,636 edges `748f9fb8…7322`, clean 299,105 `ceaeb3f0…3b36`, damaged 269,174 `435d9ee7…0918`.
  - Found a checker bug in an older (k2-era) trace-check script. It does not affect k3.
- The independent checker cites these 12/12 results as supporting evidence in its z2s review (13:06 UTC). A separate independent re-verification of the native-refs gate was not found.

### 3.13 Identity and staging checks (independent checker, 08:34 UTC)

- **"freeze check: PASS for z2 and for z2s."**
  - Manifests check 90/90.
  - Cuts were made from the read-only trees after the freeze. The key-taint check found zero crossing secret bits on all four cuts.
  - Staged half hashes match: z2 A `191974bc…`, B `a78d2421…`; z2s A `3557090d…`, B `6167a1e4…`. Build tags are 0x27 (z2) and 0x28 (z2s).
  - Side A is canonically equal to z's side A, except `projection_bank` in z2s.
- No PROBE logic in the staged images (all 136 probe bits tied to 0).
- The same die is used in the card simulation and in the FPGA image: 88 non-top files are byte-identical.
- The demo key is used on the card runs. All 72 emulation-seed words were recomputed from the published labels and match.
- The independent checker read the r4 residue-checker source and gave it a PASS, independent of the RTL reviewer's reading.
- **14:20 UTC, z2s side-A image:** "rehash OK" for the tar and routed checkpoint, and the debug-probe file holds an empty probe set. **The checker cannot yet verify** the timing figures, check_timing, or the staged-half input hash. It has requested those reports.

## 4. Earlier HOLDs and how they were superseded

| Earlier HOLD (time, UTC) | Tree | Superseded by |
|---|---|---|
| 01:20, P1: attention values and queries survive revocation; cross-boot freshness not established | Earlier FOLD 2 release die (pre-k2) | Z10/Z32 wipes (patch PASS at 04:04, in all k3 trees). Cross-boot freshness became the permanent FPGA qualification. |
| 03:35, P1: divider state survives CLEAR | k2 attention bench | Fixed in the Z32 bundle (PASS at 04:04, 64/64 trials). |
| 03:51 and 04:00, P1: weight-port openers outside the die wipe on internal fault | k2f2 | Revocation fix in k2f3 (PASS at 05:07). |
| 05:36, HOLD release: fault indication lost in native replay | k2f3 | k3 revoker exports `revoked`. Pre-LKA1 k3 replay passed, and the fix was confirmed in the LKA1 integration review (06:45). **The HOLD on k2f3 itself "still stands".** |
| 06:45, HOLD blanket handshake-erasure claim (entropy-abort P2) | k3-lka1 | Z43 PASS on z2 (08:17), restated on z2 and z2s (10:24). |
| 07:20 and 07:54, request changes to the residue checker (generator-key oracle, first-zero overwrite, falling-edge sampling, launcher) | z bench r3 | r4 checker accepted by the RTL reviewer (08:17) and the independent checker (08:34). |
| 07:05 to 08:16, independent HOLD on k3-lka1-z, then on z2 | z, z2 | **Not superseded.** Gates are closing one by one, but no overall PASS has been issued (section 5). |

A warm-reset PASS and a cold-start HOLD on an earlier 16×4 block-sealed K/V unit (03:48 UTC) concern a different K/V design. The independent reviewer stated that the release uses the line-rate per-record unit instead. These verdicts do not apply to z2/z2s.

## 5. Still open or pending (as of about 15:30 UTC)

1. **Residue r5 on z2 and z2s.** The r4 `reset L=5000` row is "a FAIL as recorded" until r5 or r5b passes under the accepted rule with its two corrections.
2. **Overall independent release recommendation: HOLD.** The independent checker's final ready/hold report was planned "by 16:00Z" and had not been posted.
3. **Full-token card runs and reruns on both trees:** still running at the time of writing.
4. **Physical release:** side-B z2s image not yet routed. Side-A timing and check_timing are not yet verified by the checker. The F2 board run had not started.
5. **Management-side bind interface** can accept a bind command before rank-local bind (raised at 07:29). No closure found. Any "earliest host acceptance" claim must use that interface explicitly.
6. **Exchange-retirement scratch clear** is shorter than a full scrub (raised at 06:45). It "needs its own gate or a proved minimum idle interval". No closure found.
7. **Z3 lane bench test gap** (P2, 04:04): the bench holds `output_enable` low, so it does not exercise the readback mask. No closure found.
8. **Counter-stability precision** in the integrated bench (08:17): this is a limit on what can be claimed, not a defect.
9. **Author's Yosys proofs for the four k3-lka1-ram files:** no completed result was found. The RTL reviewer's PASS rests on its own SMT check and trace equality.
10. **Permanent qualifications to carry into public text:**
    - On the FPGA image, K/V record keys and link keys are a deterministic function of host-written emulation seeds and repeat across a host-driven reset. There is no K/V confidentiality or freshness against the host, and no cross-reset nonce uniqueness.
    - ASIC TRNG/DRBG and OTP are placeholders in this tree.
    - The DRBG must provide backtracking resistance.
    - The generator key is intentionally kept across non-reset withdrawal.
11. **16×4 card, added at 15:20 UTC.** It uses a new shaped tree (`k3-lka1-z2s16`), not byte-identical to z2s. Source-text reviews and the ProVerif model carry over. The RAM SHRINK proofs and the kv-fresh suite must be rerun at the 16×4 shape. Residue, die bench, native refs, card runs, fit, image and F2 must be redone. The shaped `card_rank` needs its own freeze, review and equivalence check.

## 6. Update, about 16:15 UTC: the four findings without a closing reply

Section 5 items 5, 6, 7 and 9 now have replies from a findings reviewer, who read the frozen `k3-lka1-z2s` and
`k3-lka1-z2s16` trees in place (no RTL change, no new tree). Every new test has a negative control that fails.

| Section 5 item | Status | What was measured |
|---|---|---|
| 5, management-side bind | **Known limitation** | A unit test of the real decode control: the management interface accepts the bind command at clock 5 and holds it; no die binds before its own erasure (8 of 8 and 16 of 16 bound between clocks 4,234 and 5,523); the card is ready to start only after the last die. The control (local bind ignoring the die's readiness) binds 8 dies at clock 8 and fails. |
| 6, exchange-retirement scratch | **Known limitation** | The RTL has no minimum idle interval: two consecutive exchanges can leave time for only two sweep writes, against a 384-word scratch. A ring bench of 8 and 16 dies (17 exchanges per die, every scratch word scanned every clock) read 0 stale words out of scratch; a retired exchange's word outlived at most 8 sweep writes (bound from the RTL: fewer than 384). Controls: 136,832 wrong reads when some frames are not copied; 2,864 words still nonzero when CLEAR is held 200 clocks instead of 385. A true per-exchange scrub needs an RTL change. |
| 7, Z3 lane readback gap | **Closed** by a new test | The frozen lane with `output_enable` high on every clock: 0 residue readbacks after CLEAR, reset and an internal fault, scratch empty at the end of each cause, on both shapes. Controls: readback not gated by the live state reads residue back (on 331, 278 and 224 clocks); a 100-clock hold leaves 284 words. |
| 9, author's Yosys proofs of the four RAM rewrites | **Closed** | The author's proofs finished between 07:42 and 08:29 UTC, all EQUIV_PASS: `ffn_residual` 2,542 cells, `ffn_sequence` 3,230, `qwen_softmax` 4,993, `rank_authenticated_attention` 51,904. The independent checker: "completed at reduced depth (8) with the module's default 8x8 parameters; negative controls only for ffn_residual and projection_bank". Full depth is covered by the RTL reviewer's SMT check (3.9). The findings reviewer's replay added data mutants that fail for `ffn_residual`, `ffn_sequence` and `qwen_softmax`, and passed those three at the 16x4 shape; the attention replay was still running. |

**Side-A timing (section 5, item 4).** The independent checker read the routed reports of the side-A z2s
image: setup WNS +0.711 ns and TNS 0, hold WHS +0.009 ns and THS 0, asynchronous recovery +57.378 ns and
removal +0.784 ns, `check_timing` with 0 unconstrained internal endpoints and 0 loops. Its stated limit: the
reports are tied to the routed checkpoint by its path and a provenance note, not by a hash recorded by the
tool. Side B, the images and the F2 run remain pending.

The overall independent release recommendation is still **HOLD** (section 5, item 2) until the independent
checker says otherwise.
