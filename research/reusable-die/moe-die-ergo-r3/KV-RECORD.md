# K/V record protection for the Ergo streaming die

revision 2, "Attention in RTL": the K/V record write and read with the record protection, K and V as separate records (the memory architecture D9). Worker `the design team`, 2026-12-05.

Labels: [M] measured in this folder, [D] derived from measured numbers, [G] guess.

Files:

| File | What it is |
|---|---|
| `rtl/ergo_kv_record.sv` | `ergo_kv_pkg`, `ergo_kv_ks`, `ergo_kv_ctx`, `ergo_kv_open`, `ergo_kv_seal` |
| `sim/kv_record_test_top.sv` | one context, one sealer, one opener (one lane) |
| `sim/tb_kv_record.cpp` | the tests, with OpenSSL AES-256-GCM as the independent reference |
| `sim/build_kv_record.sh` | build, lint and the mutant control |
| `results/20261205-kv-record/` | logs, the exact commands, the area script |

## 1. The design in one page

The scheme is the hardened tree's (`rank_kv_history`, k3-lka1-z2s-fh r4). One record is one AES-256-GCM message under the on-die record key. The header is the AAD. A row leaves the opener only after its tag has compared equal twice and its K14 check holds. No new security mechanism is added.

**Record: 320 bytes, 5 beats of 512 bits in one lane.**

| Bytes | Content |
|---|---|
| 0..255 | row ciphertext: 128 BF16 values, 16 AES blocks, block i under counter i + 2 (beats 0-3) |
| 256..271 | GCM tag (beat 4) |
| 272..287 | check block ciphertext, counter 18. Plaintext: `mac` (8 bytes) then `frow` (8 bytes), as K14 |
| 288..303 | header = AAD: generation, {kind, layer}, {slot, rank}, position, each a little-endian u32 |
| 304..319 | zero |

- Nonce (96 bits): `"KV"`, generation (32), rank (8), layer (8), position (16), slot (8), kind (8). `kind` is 0 for K and 1 for V.
- GCM: J0 = nonce ‖ 1. AAD is the 16 header bytes. Plaintext is 272 bytes (row ‖ check). Lengths block {128, 2176}.
- `mac` = Y[127:64], Y0 = position, Y ← (Y ⊕ P_i)·M over the 16 row blocks, M = AES_K(0^127 ‖ 1). `frow` = fold64(row, position). Both as in K14.
- A beat carries 64 bytes in memory order, byte k at bits [8k+7:8k], as `ergo_page_open` does.

**Modules.**

- `ergo_kv_ctx`, one per die. It holds `kv_record_kdf` (unchanged), the bind generation counter, the slot table (bound, generation), the expanded round keys with parity, H to H⁴ and M to M⁴, and the latched fault. A bind takes the KDF's key. The first bind expands it (15 clocks), makes H and M through one iterative `kv_aes256_pipe` (15 clocks) and the powers (3 clocks). The KDF's `rotate` is `!live || FAILED`, as in `rank_authenticated_attention`.
- `ergo_kv_open`, one per HBM lane. The lane announces each record with a descriptor (slot, layer, kind, position, parity) before its data. The opener makes that record's keystream ahead of the data: two `kv_aes256_pipe` at FOLD = 1 give one 512-bit keystream beat per clock. It decrypts each beat as it arrives into one of two record buffers, hashes four blocks per clock, checks the tag in two stages, then the K14 check, then shows the row.
- `ergo_kv_seal`, one per die. One append carries a position's K row and V row. It seals the K record, then the V record. `next_position[slot][layer]` admits each position once per bind.
- `ergo_kv_ks`, inside the opener and the sealer: the keystream generator, the two pipes and the keystream FIFO with IDs and parity.

**Rules kept from `rank_kv_history`.**

- The nonce is unique per (record key, generation, layer, position, kind). The sealer seals each (slot, layer, position) once per bind, and every bind has a new generation. A cancelled write leaves its slot unbound.
- The header binds generation, layer, kind, slot, rank and position. The opener hashes the header it expects, not the one on the bus, and also compares the stored header.
- A bad tag, a record of another position, layer, kind, user or die, a stale generation, an old key, a bad frame and a memory error flag all fault. A fault releases nothing from that record or after it.
- A slot's release cancels its work: the sealer drops the job, and the opener shows no row of that slot read under the released generation (E13).
- A fault in any opener or the sealer puts the context in FAILED. That unbinds every slot, wipes the keys and rotates the KDF key. Only CLEAR leaves FAILED.
- On CLEAR, permit loss and fault every register that holds key, keystream, hash key, digest, tag or plaintext is zeroed in one clock. A keystream entry is zeroed when used. A row buffer is zeroed when its row is taken. The sealed plaintext is zeroed when its record is written.

**What the integrator connects.** `live`, `halt`, the key bus and the slot table from the context to every opener and the sealer. The OR of all faults back to `fault_in`. Descriptors from the lane's region walk, at least 17 clocks before the record's first beat. The absolute position goes in the descriptor, never a ring-buffer index (see E6).

## 2. What changed in each hardened module

| Hardened module | Status here | What changed and why |
|---|---|---|
| `kv_aes256_pipe.sv` | **Copied unchanged, instantiated unchanged.** | Two per opener (FOLD 1), two per sealer (FOLD 2), one in the context (FOLD 14). Its `parity_error` (K8) feeds the fault in each place. |
| `kv_record_key.sv` (module `kv_record_kdf`) with `kv_entropy_source.sv` | **Copied unchanged, instantiated unchanged.** | One per die, in `ergo_kv_ctx`, `RANK_BITS = 3`. `rotate` is wired as in `rank_authenticated_attention`. |
| `qwen_gcm_math.sv`, `qwen_aes256_math.sv` | **Copied unchanged.** | `mul`, `subword`, `xt`. |
| `rank_kv_history.sv` | **Adapted** into `ergo_kv_record.sv`. Not instantiated. | It is fixed at 36 layers, 576-byte records with K and V together, 256-bit beats and one read schedule per append. The deltas are E1-E13 below. The checks K1-K14 are carried line for line where the structure allows (section 4). |
| `rank_authenticated_attention.sv` | **Not used as a module.** Three things are carried into `ergo_kv_ctx`. | Carried: the KDF instance and its `rotate`; the generation counter (bind uses generation + 1 and needs `key_valid` and a counter that has not wrapped); `entropy_fault` in the fault. Not carried: the attention pairs (the die has `ergo_attention`), the buffered-V RAM and its sweep and erase lines (A2, A3, A5), and the A4 re-check of kept V rows. V is its own record stream here and no V row is kept in this module. |
| `qwen_zeroize.sv` | **Not used.** | This path has no SRAM. Every secret is in flops and is zeroed in one clock, as in `rank_kv_history`. If the record buffers or the keystream FIFO move to SRAM, they need `qwen_zeroize_sweep_checked` and an erase hold. |

## 3. Deltas forced by the streaming die, with risks

| # | Delta | Risk | What carries the property |
|---|---|---|---|
| E1 | **Record of 5 × 512 bits (320 B)** in place of 18 × 256 bits (576 B). 16 row blocks, check block at counter 18, lengths {128, 2176}. The header moves from the first beat to the last. | A new record format. Tools for K14 records do not read it. A wrong header is seen at the tag beat, not the first beat. | Still standard AES-256-GCM: 576 records sealed in RTL open in OpenSSL, and 10,003 sealed by OpenSSL open in RTL [M]. Nothing is released before the tag beat in either design. |
| E2 | **K and V are separate records** (the memory architecture D9). | Two record streams for one (layer, position). Without a kind field they would share a nonce, which breaks GCM. | The kind byte in the nonce and the kind bit in the AAD. A K record offered as V faults: 2,000 of 2,000 [M]. |
| E3 | **User slot in the nonce and AAD** (the memory architecture D12). The tape bit is gone. All bound slots share the die's record key. Each bind has its own generation from one counter. | Cross-user reads. One user leaving does not rotate the key, so that user's old records stay decryptable by the die until the next revocation. The hardened two-tape design has the same property. | The slot byte and the generation. Another user's record faults: 2,000 of 2,000 [M]. A released slot's old generation faults: 250 of 250 [M]. |
| E4 | **One opener per lane, one sealer, one shared key context**, in place of one module per rank. Round keys and hash keys fan out to 128 openers. | A fault in the shared key state hits every lane at once. H and M have no parity, as in the hardened module, and now live longer (E5). One lane's fault halts the other lanes one clock later; a row another lane had already verified can leave in that clock. | K7 parity on the round keys. A wrong H or M makes tags and checks fail, which faults. Parity on H and M would be a new mechanism and is not added. |
| E5 | **Round keys, H and M live from the first bind to the last unbind, a clear or a fault**, not for one job. | The expanded key sits in flops for the whole session. The hardened module already held the raw key in `keys[]` for the whole bind, so the class of exposure is the same; the amount is larger (1,920 + 1,024 bits). | Zeroized on CLEAR, permit loss, fault and when no slot is bound: 1,233,253 probe samples, none non-zero [M]. |
| E6 | **Reads are announced by descriptors from the lane's region walk.** The hardened module derives every read from one append position. | The token sequencer now decides which records are read. A wrong descriptor gives a fault, or a genuine record of another position released with its true label. For the sliding window, a descriptor that carried the ring-buffer index instead of the absolute position would reuse a nonce on the write side. | K12 parity on the descriptor from where it is made. The row leaves with its own slot, layer, kind and position, which the consumer must use. The sequencer rule (absolute positions) is the integrator's to keep. |
| E7 | **Four GCM blocks per clock**: two pipes, four GHASH multipliers, four MAC multipliers, H³, H⁴, M³, M⁴. The hardened module does two. | More logic in the tag path. Timing at 1 GHz is not measured. | The aggregated GHASH equals the serial one; shown against OpenSSL [M]. |
| E8 | **Keystream read-ahead FIFO of 20 beats of 512 bits per lane** (hardened: 34 of 256). Up to four records' keystream exists before the data. | More keystream at rest. | Zeroed on wipe and when used. K9 IDs bind each entry to its record and beat. |
| E9 | **No record bus in these modules.** The hardened module issues read and write commands with addresses. Here the lane walk reads, and the sealer hands {slot, layer, kind, position} and five beats to the die. | On an HBM die K/V writes share the stacks with the weights. The fence that keeps a K/V write out of a weight region is not in this file. | Not built here. It belongs to the die top (controls map, section 8.3 point 4). |
| E10 | **`next_position` is per (slot, layer)** for SLOTS users and 64 layers. | 16 bits × SLOTS × LAYERS flops: 65,536 at 64 users [D]. | Same rule as the hardened module. A smaller form (one counter per user) would be a change of rule and is not made. |
| E11 | **The two pipes must deliver the same entry together.** The disagreement is registered and faults one clock later. | One clock of delay. | The entry it wrote cannot be used before that clock; the fault wipes it. |
| E12 | **A stream that stops in the middle of a record** raises no fault by itself. The hardened module also waits for the bus. | A stuck lane. Nothing is released. | The lane or the token sequencer must time out. |
| E13 | **A released slot with records still in flight.** The hardened module wipes its one job when its tape is released. A lane carries several users' records, so the opener cannot wipe. It keeps reading; a verified row whose slot is no longer bound under the generation it was read for is zeroed and not shown. | Without this, a slot bound again at once would receive the earlier user's rows. A descriptor for an unbound slot is a fault, so the sequencer must stop announcing a released user's records. | The generation compare at release (`row_live`). Tested with a control build that lacks it (section 5). |

## 4. Hardening items K1-K14 of `rank_kv_history`

| Item | Status | Where and why |
|---|---|---|
| K1 two tag decisions in two clocks on two operand copies, with a token | **Kept** | `tag_stage1` at the tag beat writes `btok`; `tag_stage2` on complemented registered operands the next clock; VERIFIED needs both. |
| K2 a failed check stays pending | **Kept** | `check_pending` is held while the operands differ, so `bad_tag` faults on every later clock. |
| K3 the operand load wins over the clear | **Kept** | Same block order: stage 2 before the beat block. |
| K4 buffer state codes at distance 4, consistency every clock | **Kept** | FREE 00, FILLING 0F, VERIFIED F0, and the same five consistency terms. |
| K5 release needs VERIFIED and the token; data follow a separate decode; a bad take faults | **Kept** | `row_open`, `row_valid`, `bad_release_q`. Row outputs were zero in all 5,405,795 clocks without `row_valid` [M]. |
| K6 controller state codes at distance 4 | **Adapted** | The context and the sealer use the same (8,4,4) codewords. The opener has no controller left; its RUN/FAILED latch is two such codewords. |
| K7 round-key parity | **Kept, moved** | In `ergo_kv_ctx`, because the round keys are shared (E4). |
| K8 AES stage parity and phase rail | **Kept** | The pipe is unchanged; every instance's `parity_error` faults. |
| K9 keystream entry ID | **Adapted** | ID = {written, beat, seal, kind, pos[2:0], ^pos[14:3], ^layer, ^slot}. It rides through both pipes as their tag and is compared when the entry is used. New: the two pipes' tags and valids must agree (E11). |
| K10 keystream and buffer parity, predicted from the bus word | **Adapted** | 16 bits per 512-bit word, the same one bit per 32. Checked at release and on the seal path. |
| K11 a beat is only written into a FILLING buffer | **Kept** | |
| K12 descriptor parity | **Adapted** | The lane makes the parity with the descriptor. It is checked in the descriptor ring while in use and in the buffer at release. The sealer keeps a job parity; the context keeps a parity per slot generation. The opener's copy of the generation has no parity; a flip there fails the tag. |
| K13 a key with a zero half is refused | **Kept** | In the context's bind. A later bind must also offer the key already expanded. |
| K14 keyed check block inside the record | **Adapted** | 17th ciphertext block at counter 18, in the tag beat. `mac` over 16 blocks, four per clock with M to M⁴; forgery bound 17/2⁶⁴ (hardened: 33/2⁶⁴). `frow` covers one row. Release is in its own clock, the mac from registers, the fold from the row as the release mux shows it. The MAC has its own XOR of bus word and keystream. |

Not carried from the hardened tree: the K1-K14 evidence. No fault-injection campaign, formal run or equivalence check was made on this module (section 6).

## 5. Measured numbers

Default build: opener FOLD 1, sealer FOLD 2, KS_DEPTH 20, DESC_DEPTH 8, 2 record buffers, 4 slots, 64 layers. Verilator 5.050. `results/20261205-kv-record/test-main.log`, seed 486.

**Function.**

| Test | Result |
|---|---|
| RTL-sealed records opened by OpenSSL (tag, row, check block, header) | 576 of 576 [M] |
| Nonces repeated by the sealer | 0 of 576 [M] |
| Those 576 records opened again in RTL | 576 rows equal [M] |
| OpenSSL-sealed records opened in RTL (random slot, layer, kind, position; burst and lane rate; consumer stalls) | 10,003 of 10,003 rows equal, no fault [M] |
| Negative cases, 23 cases × 1,000 random trials | 23,000 faults; **0 rows released from a bad record or after it** [M] |
| Permit loss in the middle of a stream | 250 trials, no row after the loss [M] |
| All slots released, then bound again (same key, larger generations) | 250 trials pass [M] |
| One user's slot released mid-stream, three users on the lane | 250 trials: no fault, 20 of 20 rows of the other two users, no row of the released user after the release; 479 announced records cancelled in the opener [M] |
| Append at a position already sealed or out of order | 500 faults of 500, 0 beats written [M] |
| Residue probes after a fault, a clear or permit loss | 1,233,253 samples, 0 non-zero [M] |
| Record key after each of 24,251 clears | differs from the key before it each time [M] |
| Control: opener that does not cancel a released slot's rows (`norowlive`) | **Detected.** The release test fails in 25 of 25 trials; no other check fails [M] |
| Control: opener built with the tag checks forced to pass (`notag`) | **Detected.** With 100 trials per case, the flipped-tag records left the opener in 100 of 100 trials (370 rows, no fault). The other 22 cases still faulted through the K14 check, the header compare and the framing [M] |

Negative cases, each 1,000 trials, each 1,000 faults and 0 rows released: flipped payload bit; flipped tag bit; flipped check-block bit; flipped header bit; flipped pad bit; record of position p offered at q; the same with the header rewritten; wrong layer; the same with the header rewritten; K offered as V; the same with the header rewritten; another user's record; the same with the header rewritten; another die's record; stale generation; the same with the header rewritten; record under the previous key; record cut short with the frame mark early; record cut short with later beats shifted in; memory error flag; a record no descriptor announced; a descriptor with wrong parity; a descriptor for an unbound slot.

**Throughput.**

| Quantity | Value |
|---|---|
| Clocks from a record's last beat to its row at the output | **2** (min 2 and max 2 in every run with the consumer ready) [M] |
| Does the 40-clock budget (VERIFY_LAT) hold | **Yes**, with 38 clocks to spare for the lane's own use [D] |
| Sustained rate, one beat per clock | 256 records in 1,282 clocks = **0.1997 records/clock** = 63.9 B/clk, no stall [M] |
| At the lane's 37.5 B/clk (token bucket, bursts of 8 beats) | 0.1178 records/clock, set by the supply; no stall [M] |
| Needed for the lane | 0.1172 records/clock (one record per 8.53 clocks) [D] |
| Smallest descriptor lead with no stall | 17 clocks before the record's first beat [M] |
| Keystream FIFO depth | 20 by default. 16 gives the same rate with no stall [M]. 10 does not keep up: 0.1252 records/clock in a burst (762 stalled beats) and 45 stalled beats at the lane rate [M] |
| Opener at FOLD 2 | 0.1002 records/clock, under the 0.1172 the lane needs: it does not keep up (1,272 stalled beats) [M] |
| Descriptor at request time (lead 120, DESC_DEPTH 32) | same rates, no stall [M] |
| Sealer, one append (K and V records), memory always ready | 56 to 57 clocks at FOLD 2 (default); 47 at FOLD 1; 171 to 172 at FOLD 14 [M] |
| Reset release to keys ready (KDF, three binds, expansion, H, powers) | 81 clocks [M] |

The opener keeps up with one lane at its peak rate, not only at its average. One `kv_aes256_pipe` at FOLD 1 gives two blocks per clock; a record needs 18, so one pipe gives 0.111 records/clock [D], which is 5% under the lane's average. That is why the opener has two.

**Lint.** `verilator --lint-only -Wall` on `ergo_kv_ctx`, `ergo_kv_open`, `ergo_kv_seal`: no errors [M]. Warning classes in `ergo_kv_record.sv`: DECLFILENAME, GENUNNAMED, UNUSEDPARAM, UNUSEDSIGNAL. In the hardened files: DECLFILENAME, PINMISSING (`kv_record_kdf` leaves `valid_token_n` open, as in the hardened tree).

**Area.** ASAP7 RVT TT cell area from Yosys + ABC, synthesis only, by parts (`results/20261205-kv-record/area/SUMMARY.txt`). Built at 4 slots.

| Part | µm² |
|---|---|
| One GF(2^128) multiplier | 1,391 [M] |
| One stage of `kv_aes256_pipe` at FOLD 1 | 1,339 [M] |
| `kv_aes256_pipe` FOLD 1 = 14 stages | 18,749 [D]. The whole pipe did not finish in Yosys inside the 1,500 s guard. |
| `kv_aes256_pipe` FOLD 2 / FOLD 14 | 9,271 / 1,526 [M] |
| Opener without pipes and multipliers | 9,836 [M] |
| **`ergo_kv_open`** = rest + 2 pipes + 8 multipliers | **58,463** [D]: AES 64%, multipliers 19%, rest 17% |
| `ergo_kv_seal` = rest 7,705 [M] + 2 pipes (FOLD 2) + 8 multipliers | 37,376 [D] |
| `ergo_kv_ctx` = rest 5,187 [M] (KDF 3,234 of it) + 1 pipe (FOLD 14) + 2 multipliers | 9,496 [D] |
| **One die: 128 openers + sealer + context** | **7.53 mm²** [D] |

The 128 openers are 7.48 mm² of that. Each lane now has two AES-256-GCM openers of four cores: the weight page opener and this one. Sharing them is the first area lever. It changes a hardened module and is not done here. At 64 users the sealer's `next_position` adds about 18,000 µm² [D].

## 6. What is NOT done

- **Not wired into the die.** `ergo_stream_lane` still uses its fold stand-in with VERIFY_LAT = 40, and `ergo_die` has no K/V write. The lane has to send descriptors, hand record beats to the opener, and store rows (4 beats) instead of raw records (5 beats).
- **No fault campaign, no formal run, no equivalence check.** K1-K14 are carried by construction. The tests here are fault-free runs and tampered records. The hardened tree's evidence (0 bypass in its SEU and glitch campaigns) does not transfer to this module.
- **No timing.** The tag beat does two 128-bit multiplies, an XOR and a compare in one clock; a row beat does four multiplies in parallel. Neither was run against 1 GHz.
- **No address fence for K/V writes** in HBM stacks shared with the weights (E9). No region allocation, no sliding-window addressing.
- **One opener and 4 slots in the test.** No test with 128 lanes or 64 users. A slot released while its record is being written (the sealer's cancel) is not tested; the opener's side of a release is (E13).
- **No ASIC entropy source.** `kv_entropy_source` is the hardened tree's emulation. On an FPGA or in simulation the record key gives no secrecy against whoever sets the seed.
- **Synthesis constraints.** The `keep` and `dont_touch` attributes mark the registers and decodes that must stay apart (tokens, state codes, operand copies, `plain` and `mac_plain`). No constraint file was written.
- **A stream that stops mid-record** raises no fault here (E12).
