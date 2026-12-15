# Inference-only controls of the Ergo MoE die, revision 2 (revision 2)

Worker **the design team**, 2026-12-05. This covers the acceptance item "Inference-only controls in the die top,
copied unchanged from the hardened tree". The baseline is the single-fault-hardened tree **k3-lka1-z2s-fh** (r4),
`analysis/fault-hardening-z2s/integrated/k3-lka1-z2s-fh/source/`.

Labels: [M] measured in `results/20261205-controls/`, [D] derived from [M] or from the RTL, [G] assumed.

## 1. What was built

| File | What it is |
|---|---|
| `copied/hardened/` | Byte-identical copies of every hardened module used: 21 added here, plus 3 that were already there and match the source (`kv_record_key`, `kv_aes256_pipe`, `qwen_zeroize`). Their SHA-256 lines are in `copied/hardened-SHA256SUMS`; `shasum -a 256 -c` gives 49 OK, 0 failures [M]. |
| `rtl/ergo_controls.sv` | The die's control block. It instantiates hardened modules unchanged, and its glue re-expresses `qwen_compute_die.sv` and `card_rank_shape.sv`. One instance per die. |
| `rtl/ergo_page_open.sv` | `qwen_weight_page_open` with one change: PAGE_BEATS is a parameter (default 1,024). `rtl/ergo_page_open.diff` holds the whole difference, 46 changed lines. MODEL and LAYOUT stay build-time parameters, and G1-G4 are unchanged. |
| `rtl/ergo_stream_lane_open.sv` | `ergo_stream_lane.sv` with the fold stand-in replaced by the real opener (`ergo_page_open`, 34-beat pages). It also adds the receive queue and credit, the tag queue, and the ring sweep (`qwen_zeroize_sweep_checked`) on the ring's one write port. It is a drop-in for `ergo_stream_lane`: same ports plus session, key, page base, wipe and erase-done ports. |
| `sim/` | `build_controls.sh`, `run_controls.sh`, `tb_controls_lane.cpp`, `tb_open_equiv.cpp` + `open_equiv_top.sv`, `tb_controls_ring.cpp` + `controls_ring.sv`, `gen_controls_vectors.py`, `check_no_weight_write.py`. |

Files I did not edit: `ergo_die.sv`, `ergo_attention.sv`, `ergo_stream_lane.sv`, the lane MAC, `golden/`, and revision 1.
The die top still needs to instantiate `ergo_controls` and swap in `ergo_stream_lane_open` (§5).

## 2. Property table

"Test" refers to the tests in `results/20261205-controls/README.md`. (a) is the lane test, (b) the eight-die ring test, (c) the no-write check, and (eq) the opener equivalence test.

| Hardened property | Hardened module (unchanged copy) | Where it lives in r2 | Test |
|---|---|---|---|
| Weight pages are authenticated (AES-256-GCM) under the die's MODEL, LAYOUT and page number before any word is used. G1 Hamming states, G2 second tag decision, G3 four-flop `failed`, G4 release-index check. | `qwen_weight_page_open` (+ `qwen_aes256_math`, `qwen_gcm_math`) | `ergo_page_open` inside each `ergo_stream_lane_open`. The ring releases a page only on the opener's last-word event (`page_done`), which the G2 tag gates. | (eq) at 1,024 beats: 0 mismatching clocks against the hardened opener, both arms. (a): wrong tag, MODEL, LAYOUT, page number or payload at page 0 or 14, both arms. Each gives a fault, 0 wrong words, and 0 MAC beats from the bad page or any later page. |
| Release is re-decided in the clock a beat is used (the memory architecture D6). | (none; the memory architecture's rule) | `ergo_stream_lane_open`: the consume check is kept from `ergo_stream_lane`. `beat_avail` also needs `!fault`. | (a). The control `early_release` releases per word, before the tag; then 20 beats of the tampered page reach a MAC and the test fails [M]. |
| Admission: the die's page roots, by block, are hashed and compared with the build-time digest ROM under MODEL_TAG. W1-W9. | `awic_root_block_verifier`, `awic_root_digest_rom`, `qwen_sha256_pipeline` | `ergo_controls` admission FSM; `admitted` gates the weight key and `run_enable`. | (b) S1: a wrong root block on die 2 means die 2 is revoked, never admitted and never offered a key. The other seven admit [M]. |
| The weight key is taken once per session, only after erasure. K1-K4. | `qwen_rank_weight_key_gate` | `ergo_controls`; the key goes to every lane's opener (`lane_key_valid`, `lane_key`). Its erased lines are ANDed with `admitted` (C5). | (b) E2 checked on every clock: no key without admission and erasure. The control `key_no_admit` fails [M]. |
| Operating permission: the live pin (DENY, lease loss, CLEAR), lane faults and die faults revoke; revocation is latched. | `qwen_rank_revocation` (BANKS = N_LANES) | `ergo_controls`; `live`, `lane_fault[127:0]`, `die_fault`. | (b) S2 DENY, S3 lane fault, S4 die fault: revoked, permit 0, `lane_session_n` 0, zeroize [M]. |
| Zeroize on every revocation cause, held ≥ ZEROIZE_CLOCKS+1, with two erase-complete lines. E1-E3; `qwen_compute_die` D1-D4. | `qwen_zeroize_hold` ×2, `qwen_zeroize_sweep_checked` | The hold is in `ergo_controls`; the ring sweep is in each lane (on the ring's write port). | (b) S2: zeroize held 8,195 clocks [M]. (a) `--wipe`: the lane's `erase_done` is reported after the sweep and the ring word read back is zero [M]. |
| K/V record key: derived from entropy (KDF) at reset and rotated on every revocation cause; zero unless valid. F1-F8. | `kv_record_kdf` (`kv_record_key.sv`), `kv_entropy_source` | `ergo_controls` → `kv_key_valid`, `kv_record_key` (for the K/V record unit, not built: C6). | (b) S2: the key is low for 8,194 clocks, then rotated (K1 ≠ K2 ≠ K3) [M]. |
| Link keys per handshake with both ring neighbours (LKA1, X25519 + HMAC); `linked` as a token pair. H-L1..H-L8. | `link_key_agreement`, `lka_*`, `link_identity`, `link_entropy_die` | `ergo_controls`: bind → LKA → `linked`. A bad linked-token pair is a fault. | (b): all eight dies link after every bring-up, 245,705 clocks each time [M]. Negative LKA cases were not re-run. |
| Die-link frames: AES-256-GCM sealed all-gather; session keys from LKA masters; nonces from the schedule. H-G1..H-G4, H-F1. | `gather_rank`, `gather_lane`, `qwen_peer_gcm_frame` | `ergo_controls` `gx_*` ports. The link lanes are muxed to the LKA while linking and to `gather_rank` afterwards, masked by `allowed`. | Revision 2: lint and elaboration only. **Revision 3 (revision 3):** driven by `rtl/ergo_gather_seq.sv` and exercised on an eight-die ring with the hardened frames, §7. |
| Token egress only while live, unfaulted, unflushed, admitted, keyed and linked. | (glue: `qwen_compute_die` `allowed`) | `ergo_controls`: `run_enable`; `token_valid = run_enable && tok_in_valid`; `token_out` is zero otherwise. | (b) E1 checked on every clock for 8 dies over 1,158,262 clocks: 0 failures [M]. Controls `egress_open` and `run_admit_only` fail [M]. |
| No write path to weight memory; no readback. | (by construction, the memory architecture D11) | `ergo_die` pseudo-channel ports are read-only. | (c) W1-W4 pass. The controls `write_port` and `data_addr` fail [M]. |

The ring test checks E1-E3 on every clock and every die, and E4 after each bring-up. E1: a released token needs admission, the key,
the link and `live`, and equals the head's token. E2: the weight key is offered only after admission and the erase. E3:
the lanes' key equals the provisioned key and `keyed` follows. E4: after full bring-up every die does release tokens, so
the gate is not simply shut. The scenario checks (zeroize length, K/V key rotation, revocation, which dies are offered
a key) are separate, per scenario.

## 3. Deltas forced by the streaming die

**C4 still applies to the released die and card.** The [card interface](../ergo-card/rtl/ergo_card.sv)
receives operating permission and weight keys from the board. The sealer
must select the approved weights. A separate [two-lane experiment](../ergo-page-check/README.md)
checks an independently supplied root table before releasing synthetic
weights to the multipliers. Its admission verdicts are modeled. The check
is absent from the benchmark builds.

| # | Delta | Risk | What carries the property |
|---|---|---|---|
| C1 | **Page size 64 KiB → 34 beats (2,176 B)** via `ergo_page_open` (PAGE_BEATS parameter; `&index` tests become `== PAGE_BEATS-1`). | The fixed cost per page (tag check, drain, AAD) is about 23 clocks and does not shrink with the page. With the hardened arm (PRIVATE_VERIFY_BUFFER=1), one opener takes at most **0.5947 beats/clk = 38.1 B/clk** [M], against the 37.5 B/clk [G] each lane needs: about **1.5% margin**. At the offered 37.5 B/clk it keeps up (0.5792 consumed, including the 120-clock start) [M]. revision 2's lane worker measured the same limit for the memory architecture's opener (about 38.5 B/clk, `results/20261205-opener-34/`). An overflow is a lane fault, not corruption. | G1-G4 unchanged. At 1,024 beats it is clock-for-clock the hardened opener (eq) [M]. To gain margin: 2 openers per lane (alternating pages), 68-beat pages, or the quarantine arm (C10). |
| C2 | **MODEL and LAYOUT stay build-time parameters**, as in the hardened tree (not ports as in the memory architecture D2). | The die serves one model and one layout. A dense-model run on the same die needs a different build. | Unchanged from the hardened tree. Ports would need the S-AWIC admitted descriptor (the design review G1/G3), which is not built. |
| C3 | **Page number = `page_base` + page index per lane.** `PAGE_COUNT = 2^32-1` turns off the opener's bound check. | If two lanes or two dies share a `page_base`, a page from one opens on the other (the memory architecture D3, the design review R7). | The die top must drive `page_base = {rank, lane} << 22` (C14). Set `PAGE_COUNT` to the lane's real page count once the layout is fixed. |
| C4 | **No per-page SHA-256 root check**; P1-P6 (the page-auth worker) are not carried (the memory architecture D4). Admission checks the root blocks against the ROM, but the roots are not compared per page. | GCM binds a page to the key, not to an approval. That is safe only if the sealer is the approver. | Policy decision (the memory architecture D4). Per-page roots at full rate need 128 SHA-256 pipelines per die. |
| C5 | **Admission is ANDed into the key gate's erased lines** (`erased && admitted`, `erased_b && admitted`). `qwen_compute_die` instead sequences it in its FSM. `admitted` is one line, not dual-rail. | One upset that raises `admitted` early lets the key in before admission. Both erased lines still have to be high. | `awic_root_block_verifier` W4 (VERIFIED needs both tokens). Follow-up: take `admitted` from both W2/W3 tokens, as a pair. |
| C6 | **K/V records: the K14 record unit is not instantiated** (the memory architecture D9, D12). The lane keeps the fold stand-in for K/V record beats; `ergo_controls` exports only the key. | Until the record unit is in, K/V integrity in r2 is the stand-in's. K and V need separate nonce spaces; batched users need a user slot in the nonce/AAD. | `kv_record_kdf` key (rotated, [M]). Record unit: the memory architecture D9/D12. Proposed assertion in §4. |
| C7 | **Glue re-expressed**, not copied: `live_q`, `failed_sticky`, flush, erased lines, `fault`, `allowed`, as in `qwen_compute_die`, without its bank FSM. | The glue itself is not hardened (single wires). One upset on `run_enable` can release one token early or late. | All terms are registered or come from hardened modules, and `token_out` is zero unless valid. The hardened tree's formal single-fault proofs were **not** re-run on this glue. |
| C8 | **Gather frames**: the clear is registered (lags one clock; it breaks a combinational loop). Per-lane link width is 256 bits (the memory architecture D8), MAX_WORDS ≤ 64. | Nonce reuse if two collectives share `(layer_id, stage_id, generation, position)`. `gather_lane` derives keys when enabled, so `gx_clear` must stay high outside exchanges. | The collective sequencer (die top) must give each collective a distinct (layer_id, stage_id). Revision 2: exercised by lint only. **Revision 3:** `rtl/ergo_gather_seq.sv` refuses (die fault) a request that repeats a (generation, position, layer, stage) under one set of link masters, keeps `gx_clear` high except from an accepted request until its result is given up, and drives every `gx_*` from its own registers (a second loop through `run_enable` otherwise). §7. |
| C9 | **Sweeps**: the ring sweep is in each lane. Staging, activation and attention SRAM sweeps are not built. | Plaintext left in those SRAMs after revocation. | `erase_done_in` must be the AND of every sweep, two lines (D4). The die top must add the missing sweeps. |
| C10 | **Opener arm and receive queue.** Default is the hardened arm (VERIFY_BUFFER=1). The quarantine arm (0: whole page authenticated before decrypt, one tag compare, no G2/G4) runs at 0.783 beats/clk [M]. RXQ = 128; at 64 the lane is credit-bound (0.444 beats/clk at 37.5 B/clk offered) [M]. | Choosing arm 0 for speed drops G2/G4. A too-small RXQ costs rate, not security. | Keep arm 1 and fix the margin by C1's options. RXQ ≥ rate × latency (70 beats at 120 clocks) plus slack. |
| C11 | **Revocation with BANKS = 128** (the module default is 8). | A wide OR of port errors; same logic. | `qwen_rank_revocation` unchanged; only the parameter. |
| C12 | **Digest ROM size.** Ergo is about 79 GB per die, about 36M pages, 35.5K root blocks at 1,024 roots per block [D]. That is a ROM of about 1.1 MB (284 KB at 4,096 roots per block). The tests use 8 pages. | Area; the ROM contents come from the sealing tool. | Placeholder parameters in `ergo_controls`; sized here only. |
| C13 | **Token width 18 bits** (Ergo vocabulary < 2^18). | None: no range check is needed. | — |
| C14 | **The bound rank should feed `page_base`.** `ergo_controls` outputs `link_rank`, the rank taken at bind (the rank LKA1 and the K/V KDF use). The die top must use it, not a separate strap. | A strap that disagrees with the bound rank breaks C3. | Die top: `page_base = {link_rank, lane} << 22`. Not built here. |

Carried over unchanged: G1-G4, W1-W9, K1-K4, E1-E3, F1-F8, H-L1..L8, H-G1..G4, H-F1, the revocation logic. Not tested here: LKA
negative cases, an entropy health fault, the hardened tree's formal single-fault proofs. Gather frames: not in revision 2; revision 3, §7.

## 4. K/V writes: the no-write check and the proposed assertion

The die has no K/V write path yet. `ergo_die`'s pseudo-channel ports are `req_valid/tag/addr` and `rsp_valid/tag/data` (W1 [M]).
When the K/V record unit adds a write port, it must be a separate bus (the hardened tree keeps K/V on its own
`KV_ADDRESS_BITS` bus), and these two assertions should hold:

```systemverilog
// every K/V write lands inside the current user's K/V region
assert property (@(posedge clk) disable iff (!rst_n)
  kv_wr_valid |-> (kv_wr_addr >= kv_base[user] && kv_wr_addr + KV_REC_BEATS <= kv_base[user] + kv_len[user]));
// no K/V write goes below the K/V base, i.e. into a weight region
assert property (@(posedge clk) disable iff (!rst_n) kv_wr_valid |-> kv_wr_addr >= KV_BASE);
```

`kv_base` and `kv_len` must be fixed at admission (part of the layout), not set by the host. `check_no_weight_write.py`
should then accept that one bus and still reject any other write-like output (W2).

## 5. How the die top instantiates `ergo_controls`

- AND `run_enable` into `go`. Drive every lane's `wipe` and the staging/SRAM clears from `zeroize`.
- The datapath's `permit` is `dp_permit`, not `run_enable` (C19): a same-clock path from `run_enable` through the K/V
  context's fault back to `die_fault` is a combinational loop.
- `lane_fault[i]` = lane i's `fault`. `die_fault` = `attn_err` | any other datapath fault.
- `erase_done_in` = the AND of every sweep's done, on two independent lines.
- Each lane: `session_n = lane_session_n`, `key_valid = lane_key_valid`, `private_key = lane_key`, `key_ready → lane_key_ready[i]`,
  `page_base = {link_rank, i} << 22`.
- The head's argmax goes to `tok_in`; `token_*` goes to the board. The K/V key goes to the K/V record unit.
- `link_*` goes to the board PHY; `gx_*` goes to the collective sequencer. The `adm_*` data comes from HBM root blocks at bring-up.

## 6. Die-top test (`results/20261205-die-top-controls/`, 23 of 23 as expected)

**Setup.** The die top (`rtl/ergo_die_top.sv`: `ergo_controls` + `ergo_die`(OPENER=1) + head argmax) runs at rank 3, with:
- 4 lanes with the hardened opener (VERIFY_BUFFER=1);
- seven bare `ergo_controls` on the board ring;
- real bring-up (erase, admission, key, bind + LKA1);
- the schedule from the die's ROM;
- OpenSSL-sealed pages under the die's MODEL, LAYOUT and {rank, lane} page numbers;
- 3 decode steps.

The README there has the full table. In short:

| Property | Positive run | Negative cases (each: expected = observed) |
|---|---|---|
| a. Rows and token are right, and the token leaves only after admitted ∧ keyed ∧ linked ∧ live | 408 rows = reference; 3 tokens = rank × 64 + reference argmax; `cand_sum` = reference | Checked on every clock in every scenario (I1, I3) |
| b. A wrong page never reaches a MAC; the lane faults, the die revokes, no token follows | — | Wrong tag, MODEL, LAYOUT; another lane's page; another rank's page; this lane's page replayed at another position; payload bit. For each: the tampered lane's release counter never passes the page's first beat (I4), opener fault, revoked, no token after step 0 |
| c. No token without each condition, and none for the rest of the session | — | No admission; wrong root block; no key; no link: 0 tokens and **0 read requests**. DENY after token 0, unrequested beats (lane fault), out-of-vocabulary token id (no embedding read, die revokes): 1 token, then none |
| d. Zeroize mid-run | — | DENY in step 1: run_enable 0 and no read from the next clock on; zeroize 8,195 clocks; erase lines drop and return; every ring word zero; table and consumer back to 0; idle until the next bring-up; the new session's tokens equal the step-0 reference |
| e. No write path; the schedule does not reach a pin | `check_die_top_ports.py` passes | Controls `write_port`, `cfg_pin`, `table_out` fail |
| f. Controls | — | `go_ungated` → I2 fails; `rankless` (page_base without the rank) → every page faults; `early_release` → I4 fails |

One check is needed for the tag cases: with a tag-only tamper the plaintext is honest, so row sums cannot show a leak. The control
`early_release` let beats of the tampered page through with all 144 rows still correct. The page-release counter (I4) is the observation that catches it.

**On the points of the revision 2 comment of 2026-12-05 16:41Z:**
- **Page roots.** Pages are approved by their GCM tag under the weight key. The admitted root blocks are verified but not compared per page
  (C4), so approval equals the sealer's tag unless the per-page root check is built.
- **No write path.**
  - The die top has no write port: memory-facing pins are `req_valid/tag/addr` out and `rsp_*` in, and the memory model takes reads only.
  - The K/V record unit (another helper's) is not instantiated. When it is, it needs the address fence of §4, plus the memory-model
    assertion that no write lands below the K/V base.
- **K/V nonces** must carry the absolute position (and K/V and user bits, C6/D9/D12). There is no record unit here to test it.
- **The schedule reaches no pin.** It is a ROM written only by `$readmemh`, and its index only counts. This is checked structurally (T3).

**Lane fix.** `ergo_stream_lane_open`'s `have` is now `walk_idx != desc_count`: the region index wraps (the design review review, D6).
- The suite reran 39 of 39 (`results/20261205-controls-wrapfix/`).
- The lane's other counter compares are differences or equalities.
- The ring index truncation needs BUF_BEATS to be a power of two; no assertion enforces this yet.

**Not covered:**
- the board-level reduction of the eight candidates;
- the K/V record unit and its writes;
- attention arithmetic (ACH=0) and its SRAM sweep (C9);
- VERIFY_BUFFER=0 at die level;
- gather frames and LKA failure cases;
- more than 4 lanes, more than one user, other HBM rates;
- formal single-fault proofs.

## 7. Revision 3 (revision 3): the collective sequencer on the gather frames (C8)

Worker `the design team`, 2026-12-05. `rtl/ergo_gather_seq.sv` (one per die) drives `ergo_controls`' `gx_*` ports;
`ergo_controls.sv` and the hardened modules are unchanged. Record: `results/20261205-r3-link-ring/` (21 runs, 21 as
expected [M]).

**What it adds to C8.**
- **Nonces.** The sequencer's `link_sequence` is 0; with link units (below and DESIGN.md §6) `ergo_controls` puts the unit's number u in its low log2(units) bits and the sequencer's value above them, so a unit's frames carry `link_sequence` = u. Under one set of link masters (the register is cleared only by reset or while
  `linked` is low) a request is refused unless {generation, position, layer} is not below the last accepted one and,
  when equal, the stage id was not used under it (a 32-bit map: DESIGN.md §2's stage numbers are not monotonic in
  time). Also refused: 0 or more than 128 words, a stage id of 32 or more, position bit 15. A refusal is a die fault
  (the die top must OR `fault` into `die_fault`) and starts no exchange: with all eight dies repeating a collective,
  all eight revoke and no flit is offered on any link [M]. Unit test: 200,000 random requests, 162,300 exchanges at
  the endpoint, none with a reused (generation, position, layer, stage) [M].
- **Clear.** `gx_clear` is high except from an accepted request until its result is given up (the next request,
  `rd_release`, or `run_enable` low). Between two collectives it is high for one clock: enough to reset
  `gather_lane` and re-derive its keys, not enough to sweep scratch (512 clocks); the sweep runs whenever the lane
  stays in clear, and on every revocation. The die top ties `rd_release` to 0, so between collectives the sweep does not
  complete: a link unit that the next collective does not use keeps the last collective's plaintext in its scratch
  until a fault or idle, and in the hold all units keep both traffic keys (16-unit link review, L3). It is not
  readable (`output_enable` only for used units; H-G3), and keys are zeroed at once on clear.
- **Synchronisation.** No board signal starts a phase. The link's ready/valid aligns the eight sequencers: a die that
  asks late stalls the ring, a die on another (generation, position, layer, stage) or word count faults a neighbour's
  descriptor compare [M]. Every die must therefore issue the same sequence of collectives.

**New deltas.**

| # | Delta | Risk | What carries the property |
|---|---|---|---|
| C15 | **No card-level commit unless the board provides it.** `qwen_compute_group` commits a stage only when all eight dies are prepared. Here `col_prepared`/`col_commit` exist; without a board AND, `col_commit` is tied high. | A die shows a result when its own seven phases verified. If die f faults in phase p, dies at ring distance k with p + k > 6 still finish that collective, then stall [M]. No unverified word is readable either way. | With the AND, nobody finishes [M]. The barrier is not a security control. |
| C16 | **The sequencer is single-rail** (state, phase counter, latched request, refusal register and map, read path, and with link units the interleave counters `n_j`, `n_u`, `c_u`, `c_wi`, `rd_unit_q`, `rd_index_q`), as `die_exchange.sv` is. | An upset that ends an exchange before phase 6 is not caught by `gather_lane` (H-G3 is per phase; it does not count phases): that die reads old or zero words for the missing origins [M: control `early_done`]. Other upsets of the state or fields end as a frame fault. An upset of an interleave counter can put an own word in the wrong unit or slot, where it is sealed and accepted on every die, or return another verified word on a read: a wrong payload under a fault (16-unit link review, L5). | With C15's barrier that die cannot pass alone [D]. Not hardened, no formal run. |
| C17 | **`ses_generation` must be equal on the eight dies** and must change before a position is used again under the same masters. Its source is the die top's choice (not built). | Unequal values: every collective faults (fail closed, but no way out short of a reset if it is a per-die counter that fell out of step). A stale value: refused. | The refusal register. |
| C18 | **One stream of positions (B = 1).** | Batched users interleave positions: the refusal rule would fault. | Per-slot registers and the slot in `link_sequence`: not built. The low log2(units) bits of a frame's `link_sequence` are the link unit's number; a slot or chunk field goes in the sequencer's `gx_link_sequence`, which `ergo_controls` shifts above them. |
| C19 | **The datapath's permit is `dp_permit`, one clock behind a fault** (revision 3, earlier RTL). `ergo_die_dp`'s `permit` (the K/V context, its glue, the session bind) is `run_enable` without the same clock's `fault` term; a fault drops it in the next clock (`failed_sticky` → `flush`), as the gather frames' clear does (C8). Loss of `live`, of `permit` (a lane fault, a revocation) or of admission, key or link drops it in the same clock. Its `!flush` term is redundant by construction. `admitted` includes the root verifier's `verified`, and that is gated by `alive = rst_n && !clear`, where the verifier's clear is `flush`. So `admitted` implies `!flush` in the same clock. That is why the controls-5 mutant without the term survives. A probe of that mutant in S3's lane-fault clock shows die 3 with `zeroize` 1 and `admitted` 0, while `keyed` and `linked`, both registers, are still 1. The term is kept, so as not to rest on the verifier's gating alone. Before, `permit = run_enable` closed a combinational loop: `run_enable` → `permit` → the K/V context's `fault` (gated by its `live`, which is its permit) → `dp_fault` → `die_fault` → `fault` → `run_enable`, which oscillates on any K/V fault while the die is otherwise enabled (the go_ungated die-top control stopped with Verilator DIDNOTCONVERGE). | In the clock a fault that is not the K/V path's own rises (a link, attention, numeric or token fault), the K/V context is still live: one more sealed K/V write beat and K/V reads can happen in that clock, though `go` and token egress are already closed. The record is incomplete and the next clock's flush rotates the record key, so it cannot be opened. | Controls suite P1-P4 on every clock and die (`tb_controls_ring.cpp`: never during zeroize; equal to `run_enable` without a fault; low the clock after a fault; no same-clock dependence on `die_fault`), with mutants `dp_permit_rune`, `dp_permit_nolink`, `dp_permit_live`; the die-top `link_tamper` scenario with `--after-fault` measures the clock on the real die. |

**Cost.** A collective of `w` words per die takes 338 + 245 × ceil(w / 2) clocks up to 64 words (583 for one word,
8,178 for 1,024 BF16 per die), and 15,981 clocks at 128 words (2,048 BF16, two frames per phase) [M]: `qwen_peer_gcm_frame` is an iterative AES-GCM, about 35 clocks
per word and phase. With DESIGN.md §2's schedule that is about 4.79 M link clocks per token [D]; the results README
lists what would lower it.
