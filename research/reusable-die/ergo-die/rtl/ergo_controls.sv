// ergo_controls: the inference-only controls of the Ergo MoE die.
//
// Every control here is a module of the hardened set, instantiated from ../copied/hardened/ (hardened-SHA256SUMS). This file is the glue between them;
// CONTROLS.md describes them.
//
//   hardened module                     role here
//   qwen_rank_revocation (BANKS=N_LANES) operating permission: live pin, lane (port) faults, die fault -> permit,
//                                        revoked, port_session_end
//   qwen_zeroize_hold x2                 the flush and its two erase-complete lines
//   awic_root_block_verifier             admission: each root block of this die's pages is hashed (SHA-256) and
//   + awic_root_digest_rom                compared with the build-time digest ROM before the die counts as
//   + qwen_sha256_pipeline                admitted
//   ergo_wkey_kdf_gate (ergo_wkey_kdf.sv) the weight key reaches the lanes' openers once per session, only after
//   + lka_hmac                            the erase and admission; the openers get
//                                         KDF(wkey; MODEL, LAYOUT, admit_digest, wkey_salt), not wkey itself
//   ergo_admit_digest                     admit_digest: SHA-256 of the admitted digest table, through root_sha
//   kv_record_kdf (kv_record_key.sv)     the K/V record key: KDF(entropy) at reset and at every revocation cause
//   + kv_entropy_source
//   link_identity, link_entropy_die,     per-handshake link keys with both ring neighbours, the linked token
//   ergo_link_pqc (+ lka_*)               pair. ergo_link_pqc (LKA2-EPH) is a module of this die, not of the
//                                         hardened set; lka_x25519 and lka_hmac are hardened copies
//   gather_rank (gather_lane,            the die-link frames: AES-256-GCM sealed all-gather, session keys derived
//   qwen_peer_gcm_frame)                  from the link masters, nonces from the schedule
//
// The token egress gate and run_enable need: live, no fault, admission done, the weight key delivered, the links up,
// a lease and no flush.
//
// PORTS (driver in brackets; "die" = the die top, "board" = the board / card controller):
//   clk, rst_n                 [board]  clock; synchronous reset (asynchronous where the hardened module has one)
//   live                       [board]  operating permission pin. Low = DENY, lease loss or
//                                       CLEAR. Drives qwen_rank_revocation.session_n and the die's clear.
//   die_fault                  [die]    any datapath fault (attention out_error, consumer faults); -> revocation
//                                       arithmetic_error through `fault`
//   lane_fault[N_LANES]        [die]    each lane's fault (opener, queue, K/V record check) -> revocation
//                                       port_error
//   erase_done_in[1:0]         [die]    the die's sweeps complete (AND of every lane's erase_done and the die's
//                                       SRAM sweeps), two independent lines
//   run_enable                 [here]   the die may stream and compute: live, no fault, no flush, admitted, keyed,
//                                       linked. AND it into the die top's `go`.
//   dp_permit                  [here]   the datapath's permit (ergo_kv_path): run_enable without this clock's
//                                       fault term; a fault drops it one clock later (failed_sticky -> flush).
//                                       The K/V context's fault depends on its permit in the same clock, so
//                                       run_enable there would be a combinational loop that oscillates on any
//                                       K/V fault while the die is otherwise enabled
//   zeroize                    [qwen_zeroize_hold] the flush: clear rings, staging, activation SRAM; hold the
//                                       datapath in clear. At least ZEROIZE_CLOCKS+1 clocks per episode.
//   erased, erased_b           [qwen_zeroize_hold + erase_done_in] erasure complete (two lines)
//   permit, revoked, die_error [qwen_rank_revocation] permit; latched revocation; sticky error (board errors[r])
//   fault                      [here]   this die's fault
//   adm_data_*                 [die->awic_root_block_verifier] the root blocks of this die's pages, in block
//                                       order, ROOTS_PER_BLOCK/2 beats each (data_last on the last beat)
//   admitted                   [here, from awic_root_block_verifier.verified] every root block verified this session
//   adm_busy, adm_error        [awic_root_block_verifier] hashing; digest mismatch or protocol error (-> fault)
//   adm_read_*, adm_root_*     [awic_root_block_verifier] read port of the last verified block's roots
//   wkey_valid, wkey, wkey_ready [board <-> ergo_wkey_kdf_gate] the image's master weight key (fresh-valid rule)
//   wkey_salt                  [board]  the image's 256-bit salt, held with wkey (nonzero)
//   keyed                      [ergo_wkey_kdf_gate] the derived key was delivered to the openers this session
//   lane_session_n             [qwen_rank_revocation] each opener's session_n (rst_n && !port_session_end)
//   lane_key_valid, lane_key   [ergo_wkey_kdf_gate] the derived key, broadcast to every opener in one clock
//   lane_key_ready[N_LANES]    [lanes]  each opener's key_ready (ANDed: all_banks_ready)
//   tok_in_valid, tok_in       [die]    the head's argmax token for this step
//   tok_in_ready               [here]   the board took it (token_ready while the gate is open)
//   token_valid, token_out     [here]   released token to the board: only while run_enable
//   token_ready                [board]
//   kv_emulation_seed          [board]  SIMULATION AND EMULATION ONLY: sets the K/V record key (kv_entropy_source).
//                                       A chip must use its own random source instead
//   kv_key_valid, kv_record_key [kv_record_kdf] the K/V record key for the K/V record unit; zero unless valid
//                                       and not flushing. Rotated at reset and at every revocation cause.
//   link_bind_valid/ready, link_bind_rank [board] bind this die to its ring rank; starts the handshake
//   link_emu_material          [board]  SIMULATION AND EMULATION ONLY: seeds the link's and the lease's secrets
//   linked, link_busy          [ergo_link_pqc] linked = the link's token pair says linked
//   link_selftest_pass/fail    [ergo_link_pqc] the ML-KEM-1024 power-on CAST of the link engines
//   link_rank                  [here]   the rank taken at bind; the die top derives page_base from it
//   link_tx_*, link_rx_*       [ergo_link_pqc while linking, then gather_rank] the two die-link lanes
//                                       (lane 0 to rank+1, lane 1 to rank-1), 256 bits per flit
//   gx_*                       [die <-> gather_rank] the all-gather endpoint (ports of gather_rank.sv; the
//                                       masters stay inside this module)
//
// Permission, pins, rate limit and fault count (CONTROLS.md section 4):
// token pairs, on-die permission, one fault
// line, rate limiter, persistent fault counter. The new modules are at the end of this file (ergo_ctl_gates,
// ergo_live_permit, ergo_live_authority_key) and in ergo_fault_counter.sv.
//   run_enable, run_enable_n   [ergo_ctl_gates] the run token pair: true rail and false rail. A consumer acts only
//                                       on run_enable && !run_enable_n. (run_enable alone is the true rail.)
//   dp_permit, dp_permit_n     [ergo_ctl_gates] the datapath permit pair, as above
//   fault_out                  [here]   the ONE fault line for the board: any fault, revocation, back-off or stop.
//                                       It is end_q, "the session has ended": also
//                                       a lease that ran out, not ready at PIN_RUN_AT, not erased at PIN_ERASE_AT
//   run_enable_q, zeroize_q    [here]   the board's run_enable and zeroize pins: run_enable_q rises at
//                                       the fixed public clock PIN_RUN_AT + 2 of the live session unless the session
//                                       has ended; zeroize_q falls at PIN_ERASE_AT + 2 unless it has ended. Report
//                                       only: the die's own gating is the run / dp pairs and the wipe
//   lp_chal_valid, lp_chal, lp_lease_no, lp_ready [ergo_live_permit -> board] this session's challenge, the number
//                                       of the lease the die will take next, and that it will take a tag now
//   lp_valid, lp_tag           [board]  the authority's tag for that lease (protocol ERGO-LIVE-v1, below)
//   fc_stopped, fc_backoff, fc_l_count, fc_d_count [ergo_fault_counter] observation for the die and the benches;
//                                       ergo_die_top does not make them pins
//   live                       [board]  can only deny. Low ends the session. High permits nothing by itself: the
//                                       die also needs a lease (ergo_live_permit) and the fault counter's allow pair.
module ergo_controls import qwen_card_shape::*; #(
    parameter int N_LANES        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int LINK_EMULATION = -1,           // 1 FPGA/simulation (published identity), 0 ASIC (OTP, TRNG)
    parameter int RO_SEL = -1,                   // time reference: -1 by LINK_EMULATION, 0 the ASIC macro, 1 emulation
    parameter int LINK_POSITION  = -1,           // physical ring position (emulation identity)
    // admission: this die's page roots, in blocks of ROOTS_PER_BLOCK, checked against DIGEST_FILE (an immutable
    // ROM in the ASIC) under MODEL_TAG. Placeholders: the Ergo values come from the sealing tool.
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    // weight-key derivation (ergo_wkey_kdf.sv): the page AAD's MODEL and LAYOUT (ergo_die_top's), bound
    // into the lanes' key with the admitted digest table
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    // the build's weakening word in the key derivation (ergo_wkey_kdf.sv; 0 = the protective build)
    parameter logic [31:0] BUILD_WORD = 32'd0,
    parameter int LINK_MAX_WORDS   = 64,         // 32 B words per origin and direction, over all link units
    // Link units (the die link's rate): LINK_UNITS hardened gather_rank endpoints side by side, each with
    // MAX_WORDS = LINK_MAX_WORDS / LINK_UNITS, on one physical link per direction (see "LINK UNITS" below).
    // 1 = a single endpoint (the default).
    parameter int LINK_UNITS       = 1,
    // Share binding (rtl/link_share_bind.sv): LINK_BIND = 1 adds one more hardened gather_rank endpoint,
    // the commit unit, with one word per lane (unit number LINK_UNITS). It carries each die's commitment to its
    // share in both ring directions. The default is 1 (an instantiation that leaves it
    // out gets the binding); 0, set explicitly, is the endpoint without the binding (test harnesses only).
    parameter bit LINK_BIND        = 1'b1,
    parameter int LINK_NU          = LINK_UNITS + (LINK_BIND ? 1 : 0),            // derived: endpoint units
    parameter int LINK_UB          = LINK_NU > 1 ? $clog2(LINK_NU) : 1,          // derived: width of a unit tag
    // TOKEN_MIN_CLOCKS: clocks between two released tokens (0 = no limit; ergo_die_top always sets it).
    // LEASE_*: what one lease of the authority covers. FC_*: ergo_fault_counter's limits (see that file).
    parameter longint TOKEN_MIN_CLOCKS = 0,
    parameter longint LEASE_TOKENS     = 64'd1048576,
    parameter longint LEASE_CLOCKS     = 64'd1099511627776,
    parameter int FC_L_LIMIT           = 16,
    parameter int FC_D_LIMIT           = 255,
    parameter int FC_FREE_FAULTS       = 3,
    parameter int FC_BACKOFF_BASE_LOG2 = 20,
    parameter int FC_BACKOFF_MAX_SHIFT = 16,
    parameter longint FC_FORGIVE_TOKENS = 64'd4194304,
    parameter int FC_NV_WRITE_CLOCKS   = 16,
    // the on-die time reference (a ring oscillator, divided; ergo_ring_osc_*), in board
    // clocks per tick at the rated board clock. The tick interval must stay inside [RO_CPT_MIN, RO_CPT_MAX] board
    // clocks, or it is a fault (the board clock is too fast for the oscillator, or the oscillator is stopped or too
    // fast). TOKEN_MIN_TICKS: ticks between two released tokens (0 = no limit on the reference). The lease's clock
    // budget counts ticks: LEASE_CLOCKS / RO_CPT_NOM of them.
    parameter int RO_CPT_NOM           = 64,
    parameter int RO_CPT_MIN           = RO_CPT_NOM / 2,
    parameter int RO_CPT_MAX           = RO_CPT_NOM + RO_CPT_NOM / 8,
    parameter longint TOKEN_MIN_TICKS  = -1,     // -1: TOKEN_MIN_CLOCKS / RO_CPT_NOM
    parameter bit FC_UNCLEAN_L         = 1,        // an unclean end counts in class L
    // the board's pins read one session-ended register (end_q) and a
    // public session clock (sc_q: clocks since rst_n and `live` last rose). PIN_ERASE_AT: the clock of the session at
    // which the wipe must have ended on both sides (else the session ends); zeroize_q can fall only after it.
    // PIN_RUN_AT: the clock at which the die must be admitted, keyed, linked and leased on both sides (else the
    // session ends); run_enable_q can rise only after it. Both are fixed at build time, so the clock at which a pin
    // changes doesn't depend on anything inside the die. Defaults: the erase measured on the die top ends at
    // about clock 8,199 (ZEROIZE_CLOCKS = 8194) with the emulated 16-clock cell, so PIN_ERASE_AT = 16,384 = 2^14
    // (2x; the check below sets the floor from the cell's write time).
    // PIN_RUN_AT = 4,194,304 = 2^22 (the start deadline, CONTROLS.md section 4). It must cover the hash
    // of the whole root table, which grows with the model: about 19,020 clocks per 1,024 entries. A 64-layer Ergo table has
    // 141,312 entries on every rank. Measured with that size and a board that never waits (sim/run_start.sh): admitted at
    // clock 2,633,093, and linked at 2,959,904 if the board binds the link only after the weight key. The other 1.23
    // million clocks are for the board, slow peers and the lease authority. The authority's answer must arrive before
    // PIN_RUN_AT too; the challenge is shown at about clock 39,000, while the table is still being hashed, so a board that
    // forwards it at once leaves the authority nearly the whole time. Every session waits this long for the run_enable
    // pin; a larger value costs start-up time only, so raise it at build time for a distant authority or a slow board. The
    // check below refuses a value that cannot cover the build's own table. A board must not drop the die for a late
    // run_enable before that clock. Benches with small tables set smaller values, just above their measured bring-up.
    parameter longint PIN_ERASE_AT     = 64'd16384,
    parameter longint PIN_RUN_AT       = 64'd4194304
)(
    input  logic clk, rst_n,
    // operating permission and faults
    input  logic live,
    input  logic die_fault,
    // The datapath's numeric range errors (attn_err, num_err), apart from die_fault. They revoke
    // and zeroize as die_fault does (both fault cones), but the fault counter takes them as class L (a hardware
    // or arithmetic fault), not class D (data authentication): on an authenticated image they are unreachable,
    // because the down projection's underflow is flushed to zero.
    input  logic num_fault,
    input  logic [N_LANES-1:0] lane_fault,
    input  logic [1:0] erase_done_in,
    output logic run_enable, zeroize, erased, erased_b,
    output logic dp_permit,
    output logic permit, revoked, die_error, fault,
    // the false rails of the two pairs, the one fault line, the lease port, the fault counter's status
    output logic run_enable_n, dp_permit_n, fault_out,
    // the board's copies of run_enable and zeroize, from session-sticky registers only
    // (end_q and the public session clock sc_q)
    output logic run_enable_q, zeroize_q,
    output logic lp_chal_valid, output logic [255:0] lp_chal, output logic [31:0] lp_lease_no, output logic lp_ready,
    input  logic lp_valid, input logic [255:0] lp_tag,
    output logic fc_stopped, fc_backoff, output logic [7:0] fc_l_count, fc_d_count,
    // admission
    input  logic adm_data_valid, output logic adm_data_ready,
    input  logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_busy, adm_error,
    output logic adm_block_ok,                  // the verifier's verdict on the block being loaded (its `verified`)
    input  logic adm_read_valid, output logic adm_read_ready, input logic [31:0] adm_read_index,
    output logic adm_root_valid, output logic [255:0] adm_root_data, output logic [31:0] adm_root_block,
    // weight key
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey,
    input  logic [255:0] wkey_salt,             // the image's salt, offered with wkey
    output logic keyed,
    output logic lane_session_n, lane_key_valid, output logic [255:0] lane_key,
    input  logic [N_LANES-1:0] lane_key_ready,
    // token egress
    input  logic tok_in_valid, input logic [17:0] tok_in, output logic tok_in_ready,
    output logic token_valid, input logic token_ready, output logic [17:0] token_out,
    // K/V record key
    input  logic [255:0] kv_emulation_seed,
    output logic kv_key_valid, output logic [255:0] kv_record_key,
    // die link: bind, handshake, lanes
    input  logic link_bind_valid, output logic link_bind_ready, input logic [RANK_BITS-1:0] link_bind_rank,
    input  logic [255:0] link_emu_material,
    output logic linked, link_busy,
    output logic [RANK_BITS-1:0] link_rank,
    // the ML-KEM-1024 power-on self-test (CAST) of the link engines: passed / failed (latched until rst_n;
    // a failure is also `fault` while live, so it shows on die_error, and linked never rises)
    output logic link_selftest_pass, link_selftest_fail,
    output logic [1:0] link_tx_valid, input logic [1:0] link_tx_ready, output logic [1:0][255:0] link_tx_data,
    input  logic [1:0] link_rx_valid, output logic [1:0] link_rx_ready, input logic [1:0][255:0] link_rx_data,
    // die link: the unit tag of each flit (a sideband beside the 256 bits; 0 and ignored with LINK_UNITS = 1)
    output logic [1:0][LINK_UB-1:0] link_tx_unit, input logic [1:0][LINK_UB-1:0] link_rx_unit,
    // die link: all-gather endpoints (gather_rank), one set of per-unit ports for each link unit
    input  logic gx_clear, gx_loading,
    input  logic [LINK_NU-1:0] gx_tx_hold,       // unit u's flits are not offered on the link while high
    input  logic [LINK_NU-1:0] gx_phase_start, gx_output_enable,   // per unit: a collective may use fewer units
    input  logic [RANK_BITS-1:0] gx_phase,
    input  logic [15:0] gx_generation, gx_generation_high, gx_position,
    input  logic [31:0] gx_link_sequence,
    input  logic [7:0] gx_layer_id, gx_stage_id,
    input  logic [6:0] gx_half_words,
    input  logic [LINK_NU-1:0][1:0] gx_local_valid, output logic [LINK_NU-1:0][1:0] gx_local_ready, gx_filled,
    input  logic [LINK_NU-1:0][1:0][255:0] gx_local_data,
    output logic [LINK_NU-1:0][1:0] gx_phase_done, gx_fault,
    input  logic [RANK_BITS-1:0] gx_read_origin, input logic [5:0] gx_read_index,
    output logic [LINK_NU-1:0][1:0][255:0] gx_result_data
);
    if (LINK_UNITS < 1 || LINK_UNITS > 16 || (LINK_UNITS & (LINK_UNITS - 1)) != 0 || LINK_MAX_WORDS % LINK_UNITS != 0 ||
        LINK_NU != LINK_UNITS + (LINK_BIND ? 1 : 0) || LINK_UB != (LINK_NU > 1 ? $clog2(LINK_NU) : 1))
        begin: bad_units $fatal(1, "ergo_controls: LINK_UNITS 1, 2, 4, 8 or 16, dividing LINK_MAX_WORDS; leave LINK_NU and LINK_UB alone"); end
    // The lanes must be the gated lane (tx_data gated on the key schedule):
    // rtl/gated_lane/gather_lane.sv, or the copy sim/patch_gather_lane.py makes, each of which defines ERGO_GATED_LANE.
    // A flow that reads copied/hardened/gather_lane.sv (unchanged) is refused here. (Read the lane file
    // before this one.)
`ifndef ERGO_GATED_LANE
    // ($fatal is only a warning in a Verilator build with -Wno-fatal: the instance of a module that does not exist
    // stops every flow)
    if (1) begin: lane_not_gated
        $fatal(1, "ergo_controls: gather_lane.sv is not the gated lane (use rtl/gated_lane/gather_lane.sv, read before this file)");
        ergo_gated_lane_required_see_rtl_gated_lane refuse ();
    end
`endif
    if (LINK_EMULATION!=0 && LINK_EMULATION!=1) begin: bad_mode $fatal(1,"ergo_controls: set LINK_EMULATION (1 FPGA emulation, 0 ASIC)"); end
    if (LINK_EMULATION==1 && (LINK_POSITION<0 || LINK_POSITION>=CARD_RANKS)) begin: bad_position $fatal(1,"ergo_controls: set LINK_POSITION"); end
    localparam int ROOT_BLOCKS = (ROOT_PAGES + ROOTS_PER_BLOCK - 1) / ROOTS_PER_BLOCK;
    // the erase is due before the run, both after the start of the session, and the erase cannot be
    // due before the flush can have ended (else no session could ever run). The flush cannot end before the fault
    // counter opens its allow pair, which waits for the non-volatile cell: at power-on a read and perhaps the fix of
    // an unclean end, then perhaps the previous session's close write, then this session's arm write. Each write
    // either ends within FC_NV_TIMEOUT clocks or is a self-fault (which ends the session anyway). So the erase is due
    // no earlier than ZEROIZE_CLOCKS + 4 x FC_NV_TIMEOUT + 1,024 (a slower cell
    // needs a later PIN_ERASE_AT). FC_NV_WRITE_CLOCKS
    // must be the real cell's write time on the ASIC (ergo_fault_nv_macro), and PIN_ERASE_AT set from it.
    localparam longint FC_NV_TIMEOUT = 4 * longint'(FC_NV_WRITE_CLOCKS) + 16;
    localparam longint PIN_ERASE_MIN = longint'(ZEROIZE_CLOCKS) + 4 * FC_NV_TIMEOUT + 1024;
    if (PIN_ERASE_AT <= 0 || PIN_RUN_AT <= 0 || PIN_ERASE_AT >= PIN_RUN_AT || PIN_ERASE_AT < PIN_ERASE_MIN)
        begin: bad_pin_clocks $fatal(1, "ergo_controls: need ZEROIZE_CLOCKS + 4 NV_TIMEOUT + 1024 <= PIN_ERASE_AT < PIN_RUN_AT"); end
    // the deadline must cover this build's own bring-up, or every session would be reported as ended. The latest
    // honest start: the wipe ends as late as PIN_ERASE_AT allows, then every root block is hashed one compression at a
    // time (ROOTS_PER_BLOCK / 2 beats, a header and the padding, 37 clocks each, and 4 clocks per block), then the digest
    // table is hashed and the weight key derived, and only then the board binds the link. The link's power-on self-test
    // runs beside the table from the end of the wipe, so the longer of the two counts. The two link figures are measured
    // (sim/run_start.sh: self-test 310,965 clocks, handshake in the ring of eight 323,563) and rounded up: CHANGE THEM
    // WITH THE LINK (a masked ML-KEM or key derivation takes longer). Not in the sum: the board's own delays beyond
    // 1,024 clocks, a peer with a larger table, and the lease authority; the builder adds those.
    localparam longint RUN_TABLE = longint'(ROOT_BLOCKS) * ((longint'(ROOTS_PER_BLOCK) / 2 + 2) * 37 + 4);
    localparam longint RUN_KEY   = (longint'(ROOT_BLOCKS) / 2 + 3) * 42 + 1024;
    localparam longint RUN_CAST  = 64'd311500;
    localparam longint RUN_LINK  = 64'd324500;
    localparam longint PIN_RUN_MIN = PIN_ERASE_AT + (RUN_TABLE + RUN_KEY > RUN_CAST ? RUN_TABLE + RUN_KEY : RUN_CAST) + RUN_LINK + 1024;
    if (PIN_RUN_AT < PIN_RUN_MIN) begin: bad_run_clock
        // (the instance of a module that does not exist stops the flows in which $fatal is only a warning)
        $fatal(1, "ergo_controls: PIN_RUN_AT %0d cannot cover this build's root table (%0d entries) and the link: at least %0d", PIN_RUN_AT, ROOT_PAGES, PIN_RUN_MIN);
        ergo_pin_run_at_too_small_for_root_pages refuse ();
    end

    // ---------------- operating permission ----------------
    logic port_session_end;
    /* verilator lint_off UNUSEDSIGNAL */
    logic halted, group_fence, ent_seeded;   // not used on this die
    /* verilator lint_on UNUSEDSIGNAL */
    // the pin can only deny. Each side has its own effective live line: the pin, the fault counter's
    // allow rail of that side and the lease not expired on that side. Side B has its own revocation latch
    // (revocation_b, the same hardened module), so one upset of `revoked` cannot bring the permit back.
    logic fc_allow_a, fc_allow_b, lp_expired_a, lp_expired_b, fault_b;
    logic admp_t, admp_f;                      // the admitted pair (ergo_ctl_gates)
    // the pin is registered twice on each side before any use but the closing one, so
    // a fall acts two clocks later, after the fault counter and the revocation latches have taken that clock's
    // verdicts; a board that drops `live` in the clock it sees a fault cannot keep the fault out of the count. The
    // bare pin still closes the run, datapath and egress pairs at once (ergo_ctl_gates, pin_*): it can only deny.
    (* keep = "true", dont_touch = "true" *) logic [1:0] live_sa_q, live_sb_q;
    always_ff @(posedge clk)
        if (!rst_n) begin live_sa_q <= 2'b00; live_sb_q <= 2'b00; end
        else begin live_sa_q <= {live_sa_q[0], live}; live_sb_q <= {live_sb_q[0], live}; end
    wire live_ra = live_sa_q[1], live_rb = live_sb_q[1];
    // the pin as the run, datapath and egress pairs read it: the bare pin and every synchronizer stage, so a fall of
    // the pin keeps them closed from its own clock until the registered pin ends the session two clocks later (a
    // one-clock glitch cannot close them for one clock and reopen them before the session ends). Only closes: each term is ANDed.
    wire pin_ok = live && (&live_sa_q) && (&live_sb_q);
    // A lease that ran out ends the live session: the die stays closed until the board drops `live` (one hold per
    // side), so every session's end is seen by
    // the board and the board's status pins show one session per `live`.
    (* keep = "true", dont_touch = "true" *) logic xh_a_q, xh_b_q;
    always_ff @(posedge clk) begin
        if (!rst_n || !live) begin xh_a_q <= 1'b0; xh_b_q <= 1'b0; end
        else begin if (lp_expired_a) xh_a_q <= 1'b1; if (lp_expired_b) xh_b_q <= 1'b1; end
    end
    (* keep *) wire live_ea = live_ra && fc_allow_a && !lp_expired_a && !xh_a_q;
    (* keep *) wire live_eb = live_rb && fc_allow_b && !lp_expired_b && !xh_b_q;
    qwen_rank_revocation #(.BANKS(N_LANES)) revocation(.clk, .rst_n, .session_n(live_ea),
        .arithmetic_error(fault), .port_error(lane_fault), .halted, .revoked, .port_session_end, .group_fence,
        .permit, .error(die_error));
    /* verilator lint_off UNUSEDSIGNAL */
    logic halted_b, group_fence_b;
    /* verilator lint_on UNUSEDSIGNAL */
    logic permit_b, revoked_b, die_error_b, port_session_end_b;
    (* keep_hierarchy = "yes", dont_touch = "true" *) qwen_rank_revocation #(.BANKS(N_LANES)) revocation_b(.clk, .rst_n,
        .session_n(live_eb), .arithmetic_error(fault_b), .port_error(lane_fault), .halted(halted_b), .revoked(revoked_b),
        .port_session_end(port_session_end_b), .group_fence(group_fence_b), .permit(permit_b), .error(die_error_b));
    // live = rst_n && permission && no revocation, once per side
    wire live_q = rst_n && live_ea && permit;
    (* keep *) wire live_q_b = rst_n && live_eb && permit_b;

    // ---------------- flush and erase lines ----------------
    (* keep = "true", dont_touch = "true" *) logic [3:0] failed_sticky;
    always_ff @(posedge clk)
        if (!live_q) failed_sticky <= 4'h0;
        else if (fault) failed_sticky <= 4'hf;
    wire flush_request = !live_ea || !permit || (|failed_sticky);
    logic zeroizing, zeroizing_b;
    qwen_zeroize_hold #(.CLOCKS(ZEROIZE_CLOCKS)) zeroize_hold(.clk, .rst_n, .trigger(flush_request), .hold(zeroizing));
    wire flush = flush_request || zeroizing;
    assign erased = !flush && erase_done_in[0];
    // The second line decides for itself: its own sticky register, set by the same fault and
    // cleared by the same loss of `live`, kept apart from the first in synthesis. A register of one line that fails
    // to set leaves the other line's flush and erase report standing.
    (* keep = "true", dont_touch = "true" *) logic [3:0] failed_sticky_b;
    always_ff @(posedge clk)
        if (!live_q_b) failed_sticky_b <= 4'h0;
        else if (fault_b) failed_sticky_b <= 4'hf;
    wire flush_request_b = !live_eb || !permit_b || (|failed_sticky_b);
    (* keep *) wire flush_b = flush_request_b || zeroizing_b;               // side B's flush
    (* keep_hierarchy = "yes", dont_touch = "true" *) qwen_zeroize_hold #(.CLOCKS(ZEROIZE_CLOCKS)) zeroize_hold_b(
        .clk, .rst_n, .trigger(flush_request_b), .hold(zeroizing_b));
    assign erased_b = !(flush_request_b || zeroizing_b) && erase_done_in[1];
    // the wipe is either side's flush
    (* keep *) wire wipe_any = flush || flush_b;
    assign zeroize = wipe_any;

    // ---------------- admission (awic_root_block_verifier) ----------------
    typedef enum logic [2:0] {A_IDLE, A_ROM, A_LOAD, A_WAIT, A_DONE, A_FAIL} adm_t;
    adm_t adm;
    logic [31:0] adm_idx;
    logic [255:0] rom_digest;
    logic v_load_ready, v_verified, v_error;
    logic sha_req_valid, sha_req_ready, sha_rsp_valid, sha_rsp_ready;
    logic [511:0] sha_block;
    logic [255:0] sha_initial, sha_digest;
    logic [15:0] sha_tag, sha_rsp_tag;
    // after admission, ergo_admit_digest reads the digest table again (rom_index) and hashes it through
    // root_sha under its own tag; the verifier never sees that tag's responses, and is idle (VERIFIED) meanwhile.
    logic ad_active, ad_req_valid, ad_valid, ad_fault;
    logic [31:0] ad_rom_index;
    logic [511:0] ad_block, v_sha_block;
    logic [255:0] ad_init, v_sha_initial, admit_digest;
    logic v_sha_req_valid, v_sha_rsp_ready;
    logic [15:0] v_sha_tag;
    localparam logic [15:0] AD_TAG = 16'hFFFF;
    awic_root_digest_rom #(.ENTRIES(ROOT_BLOCKS), .FILE(DIGEST_FILE)) digests(.clk, .index(ad_active ? ad_rom_index : adm_idx),
        .digest(rom_digest));
    awic_root_block_verifier #(.PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .MODEL_TAG(MODEL_TAG)) roots(
        .clk, .rst_n, .clear(flush),
        .load_valid(adm == A_LOAD), .load_ready(v_load_ready), .load_block(adm_idx), .expected_digest(rom_digest),
        .data_valid(adm_data_valid), .data_ready(adm_data_ready), .data(adm_data), .data_last(adm_data_last),
        .verified(v_verified), .busy(adm_busy), .error(v_error),
        .read_valid(adm == A_DONE && adm_read_valid), .read_ready(adm_read_ready), .read_index(adm_read_index),
        .root_valid(adm_root_valid), .root_data(adm_root_data), .root_block(adm_root_block),
        .sha_request_valid(v_sha_req_valid), .sha_request_ready(sha_req_ready && !ad_active), .sha_block(v_sha_block),
        .sha_initial(v_sha_initial), .sha_tag(v_sha_tag),
        .sha_response_valid(sha_rsp_valid && sha_rsp_tag != AD_TAG), .sha_response_ready(v_sha_rsp_ready), .sha_digest,
        .sha_response_tag(sha_rsp_tag));
    assign sha_req_valid = ad_active ? ad_req_valid : v_sha_req_valid;
    assign sha_block = ad_active ? ad_block : v_sha_block;
    assign sha_initial = ad_active ? ad_init : v_sha_initial;
    assign sha_tag = ad_active ? AD_TAG : v_sha_tag;
    assign sha_rsp_ready = sha_rsp_tag == AD_TAG ? 1'b1 : v_sha_rsp_ready;
    ergo_admit_digest #(.ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_BLOCKS(ROOT_BLOCKS),
        .MODEL_TAG(MODEL_TAG), .TAG(AD_TAG)) admit_fold(.clk, .rst_n, .clear(flush), .start(admp_t && !admp_f),
        .active(ad_active), .rom_index(ad_rom_index), .rom_digest, .req_valid(ad_req_valid), .req_ready(sha_req_ready),
        .req_block(ad_block), .req_init(ad_init), .rsp_valid(sha_rsp_valid), .rsp_digest(sha_digest), .rsp_tag(sha_rsp_tag),
        .digest_valid(ad_valid), .digest(admit_digest), .fault(ad_fault));
    qwen_sha256_pipeline root_sha(.clk, .rst_n, .clear(flush), .in_valid(sha_req_valid), .in_ready(sha_req_ready),
        .block_data(sha_block), .initial_state(sha_initial), .in_tag(sha_tag), .out_valid(sha_rsp_valid),
        .out_ready(sha_rsp_ready), .final_state(sha_digest), .out_tag(sha_rsp_tag),
        /* verilator lint_off PINCONNECTEMPTY */ .busy() /* verilator lint_on PINCONNECTEMPTY */);
    assign adm_error = v_error || adm == A_FAIL;
    // `admitted` is a token pair. Side A is this line; side B is the witness in ergo_ctl_gates. The
    // key gate takes one rail on each of its two erase lines; the output is for the board's sequencing only.
    (* keep *) wire adm_a = adm == A_DONE && v_verified;
    assign admitted = admp_t && !admp_f;
    assign adm_block_ok = v_verified;
    always_ff @(posedge clk) begin
        if (!rst_n || flush) begin adm <= A_IDLE; adm_idx <= 0; end
        else case (adm)
            A_IDLE: if (live_q) adm <= A_ROM;                 // the ROM read of block adm_idx takes one clock
            A_ROM:  adm <= A_LOAD;
            A_LOAD: if (v_load_ready) adm <= A_WAIT;
            A_WAIT: if (v_error) adm <= A_FAIL;
                    else if (v_verified) begin
                        if (adm_idx + 1 == 32'(ROOT_BLOCKS)) adm <= A_DONE;
                        else begin adm_idx <= adm_idx + 1; adm <= A_ROM; end
                    end
            A_DONE: if (!v_verified) adm <= A_FAIL;           // the last block must stay verified
            default: ;
        endcase
    end

    // ---------------- weight key (ergo_wkey_kdf.sv) ----------------
    // The board's wkey is the image's master key: the gate takes it once per session (same conditions: erase
    // lines, admission, every opener ready, fresh valid), derives lane_key = KDF(wkey; MODEL, LAYOUT, admit_digest, wkey_salt)
    // (SP 800-108r1, HMAC-SHA256), wipes the master key, and broadcasts the derived key to the openers in one clock.
    logic kdf_fault;
    // the session ends on either revocation side's session end
    (* keep *) wire sess_n = rst_n && !port_session_end && !port_session_end_b;
    ergo_wkey_kdf_gate key_gate(.clk, .rst_n, .session_n(sess_n),
        .erased(erased && admp_t), .erased_b(erased_b && !admp_f), .admitted(admp_t && !admp_f && ad_valid),
        .model_id(MODEL), .layout_id(LAYOUT), .admit_digest, .build_word(BUILD_WORD),
        .all_banks_ready(&lane_key_ready), .provision_valid(wkey_valid), .provision_ready(wkey_ready),
        .wkey_master(wkey), .wkey_salt, .lane_key_valid, .lane_key, .keyed, .fault(kdf_fault));
    assign lane_session_n = sess_n;

    // ---------------- bind and handshake ----------------
    logic bound;
    logic [RANK_BITS-1:0] bound_rank;
    logic [255:0] peer_key;
    assign link_rank = bound_rank;
    assign link_bind_ready = live_q && !flush && !bound && !fault && live_q_b && !flush_b && !fault_b;
    always_ff @(posedge clk) begin
        if (!live_q || fault || !live_q_b || fault_b) begin bound <= 0; peer_key <= '0; end
        else if (link_bind_valid && link_bind_ready) begin bound <= 1; bound_rank <= link_bind_rank; peer_key <= link_emu_material; end
    end
    logic [7:0] lka_linked_token, lka_linked_token_n;
    logic lka_linked, lka_fault, ent_valid, ent_gen, ent_ready, ent_done, ent_fault;
    /* verilator lint_off UNUSEDSIGNAL */
    logic link_cast_busy;                    // the CAST is running (observation only)
    /* verilator lint_on UNUSEDSIGNAL */
    logic [255:0] ent_word;
    logic [1:0] lka_tx_valid, lka_rx_ready;
    logic [1:0][255:0] lka_tx_data, link_tx_master, link_rx_master;
    logic [63:0] link_die_id;
    logic [255:0] link_static_sk, link_static_pk, link_entropy_label;
    logic [1:0][63:0] link_peer_id;
    logic [1:0][255:0] link_peer_pk, link_psk;
    link_identity #(.EMULATION(LINK_EMULATION==1), .CARD_RANKS(CARD_RANKS), .POSITION(LINK_POSITION<0 ? 0 : LINK_POSITION)) link_ident(
        .die_id(link_die_id), .static_sk(link_static_sk), .static_pk(link_static_pk),
        .peer_id(link_peer_id), .peer_pk(link_peer_pk), .psk(link_psk), .entropy_label(link_entropy_label));
    // ONE link_entropy_die
    // serves both the link (ergo_link_pqc) and the lease (ergo_live_permit), so the die carries one pair of entropy
    // lane fault latches instead of two. The hardened source is unchanged. The arbiter grants the unit, when no
    // command is in progress, to the user that requests (both: the one that did not own the last command); the
    // owner is held from the accepted command until its done (or a clear that reaches it, or a fault). Only the
    // owner sees ready, done and the word; both see the fault (a fault of the one generator is a fault of the die).
    // Each user keeps its own clear: the link's (flush) clears the unit; the lease's (wipe_any)
    // aborts only the lease's command (see the module). In emulation the seed material and label follow the
    // requester (link: the peer key latched at bind and the link's label; lease: the bare material pin and
    // the label XOR the lease constant).
    // The unit's fault ends the session
    // (it is a term of both fault cones and of class D, below) and ends with the session. Once that fault
    // has been counted, the counter's pair has closed and its record is written, ent_restart (one clock, from two
    // registers that must agree; set after end_q, below) holds the unit's reset: the hardened unit and the arbiter
    // restart from their reset state (K, ctr, seeded, the lane faults, fq, fp, the samples and, on the ASIC, the TRNG
    // macro with its start-up tests), so the next session's users seed it again before any draw. In emulation
    // ent_ep_q counts these restarts since rst_n and is mixed into both seed labels, so no two epochs of one power-on
    // seed alike when the board repeats its material (labels are public; across power cycles nothing changes:
    // labelled emulation). The ASIC conditions TRNG samples and does not read the label, so there ent_ep_q is 0.
    (* keep = "true", dont_touch = "true" *) logic ent_restart_q, ent_restart_b_q;
    (* keep = "true", dont_touch = "true" *) logic [31:0] ent_ep_q;
    logic ent_ep_full;
    wire ent_restart = ent_restart_q && ent_restart_b_q;
    wire ent_rst_n = rst_n && !ent_restart;
    wire [255:0] ent_ep_label = {224'd0, ent_ep_q};
    logic lp_ent_valid, lp_ent_gen, lp_ent_ready, lp_ent_done, es_fault;
    logic [255:0] lp_ent_word;
    ergo_entropy_share #(.EMULATION(LINK_EMULATION==1)) link_entropy(.clk, .rst_n(ent_rst_n), .clear_a(flush), .clear_b(wipe_any),
        .a_valid(ent_valid), .a_gen(ent_gen), .a_ready(ent_ready), .a_done(ent_done), .a_word(ent_word),
        .a_material(peer_key), .a_label(link_entropy_label ^ ent_ep_label),
        .b_valid(lp_ent_valid), .b_gen(lp_ent_gen), .b_ready(lp_ent_ready), .b_done(lp_ent_done), .b_word(lp_ent_word),
        .b_material(link_emu_material),
        .b_label(link_entropy_label ^ 256'h7f6b893e8e56b84f562dc1ba2537ec693e20022cbd9aa7042a406d9ae9a2d4da ^ ent_ep_label),
        .seeded(ent_seeded), .fault(es_fault));
    assign ent_fault = es_fault;
    wire linking = bound && !(lka_linked_token == 8'h3C && lka_linked_token_n == 8'hC3);
    // LKA2-EPH (ergo_link_pqc): X25519 and a pre-shared key plus one ephemeral ML-KEM-1024 exchange per link, and
    // the ML-KEM power-on self-test (CAST).
    // otp_min_version: 8 OTP bits in the ASIC (enrolled as 2; placeholder below), the constant 2 in emulation.
    logic [7:0] link_otp_min_version;
    if (LINK_EMULATION == 1) begin: floor_emu
        assign link_otp_min_version = 8'd2;
    end else begin: floor_otp
        link_otp_floor floor_fuses(.otp_min_version(link_otp_min_version));
    end
    ergo_link_pqc #(.CARD_RANKS(CARD_RANKS)) link_keys(.clk, .rst_n, .clear(flush),
        .start(link_bind_valid && link_bind_ready), .my_rank(bound_rank), .otp_min_version(link_otp_min_version),
        .die_id(link_die_id), .static_sk(link_static_sk), .static_pk(link_static_pk),
        .peer_id(link_peer_id), .peer_pk(link_peer_pk), .psk(link_psk),
        .ent_valid, .ent_gen, .ent_ready, .ent_done, .ent_fault, .ent_word,
        .tx_valid(lka_tx_valid), .tx_ready(link_tx_ready), .tx_data(lka_tx_data),
        .rx_valid(linking ? link_rx_valid : 2'b00), .rx_ready(lka_rx_ready), .rx_data(link_rx_data),
        .linked(lka_linked), .linked_token(lka_linked_token), .linked_token_n(lka_linked_token_n), .busy(link_busy),
        .fault(lka_fault), .tx_master(link_tx_master), .rx_master(link_rx_master),
        .cast_pass(link_selftest_pass), .cast_fail(link_selftest_fail), .cast_busy(link_cast_busy));
    // D5
    (* keep *) wire lka_token_linked = lka_linked_token == 8'h3C && lka_linked_token_n == 8'hC3;
    (* keep *) wire lka_token_idle = lka_linked_token == 8'h00 && lka_linked_token_n == 8'hFF;
    wire lka_token_bad = !lka_token_linked && !lka_token_idle;
    assign linked = lka_linked && lka_token_linked;

    // ---------------- K/V record key ----------------
    logic kdf_key_valid, kv_entropy_fault;
    logic [255:0] kdf_key;
    kv_record_kdf #(.RANK_BITS(RANK_BITS)) record_key_source(.clk, .rst_n, .rotate(!live_q || (|failed_sticky) || !live_q_b || (|failed_sticky_b)),
        .rank(bound_rank), .emulation_seed(kv_emulation_seed), .key_valid(kdf_key_valid), .record_key(kdf_key),
        .entropy_fault(kv_entropy_fault));
    assign kv_key_valid = kdf_key_valid && live_q && !flush && live_q_b && !flush_b;
    assign kv_record_key = kv_key_valid ? kdf_key : '0;

    // ---------------- on-die permission, fault counter ----------------
    // The lease (ergo_live_permit, protocol ERGO-LIVE-v1) draws from the link's entropy unit (shared, above);
    // in emulation its seed label is the link's label XOR a constant. The fault counter (ergo_fault_counter.sv): class L = a disagreement in
    // the die's own redundant logic; class D = every other fault or revocation cause.
    logic lp_lease_a, lp_lease_b, lp_fault_l, lp_fault_d, fc_self_fault, pair_fault_a, pair_fault_b, pair_bad_now;
    logic token_taken;
    ergo_live_permit #(.EMULATION(LINK_EMULATION == 1), .MODEL(MODEL), .LAYOUT(LAYOUT), .MODEL_TAG(MODEL_TAG),
        .LEASE_TOKENS(LEASE_TOKENS), .LEASE_CLOCKS(LEASE_CLOCKS), .RO_CPT_NOM(RO_CPT_NOM)) permit_chk(.clk, .rst_n, .clear(wipe_any),
        .start_ok(live_q && !flush && live_q_b && !flush_b), .ro_tick, .adm_ok(admp_t && !admp_f && ad_valid), .admit_digest,
        .ent_valid(lp_ent_valid), .ent_gen(lp_ent_gen), .ent_ready(lp_ent_ready), .ent_done(lp_ent_done), .ent_fault(es_fault),
        .ent_word(lp_ent_word),
        .chal_valid(lp_chal_valid), .chal(lp_chal), .lease_no(lp_lease_no), .tag_ready(lp_ready),
        .tag_valid(lp_valid), .tag(lp_tag), .token_taken,
        .lease_a(lp_lease_a), .lease_b(lp_lease_b), .expired_a(lp_expired_a), .expired_b(lp_expired_b),
        .fault_l(lp_fault_l), .fault_d(lp_fault_d));
    (* keep *) wire twin_bad = permit != permit_b || revoked != revoked_b;
    // num_fault: class L, gated as the class D terms are (both registered live pins)
    wire fc_fault_l = pair_fault_a || pair_fault_b || pair_bad_now || lp_fault_l || (live_q && lka_token_bad) ||
                      (rst_n && live_ra && live_rb && num_fault);
    // Class D for the counter: the revocation lines, and the fault terms themselves
    // gated only by the registered pin, so neither the pin nor the revocation's own state can hide them. The
    // revocation lines also rise for a class L fault (its consequence, not a second event): they are not read as
    // class D while a class L fault of this session is present or has been seen (l_seen_q holds until both
    // registered pins and both revocation lines are low). The class D terms themselves are never masked.
    (* keep = "true", dont_touch = "true" *) logic l_seen_q;
    logic fc_back_soon, fc_rec_pending;
    always_ff @(posedge clk)
        l_seen_q <= rst_n && (fc_fault_l || (l_seen_q && (live_ra || live_rb || die_error || die_error_b)));
    wire fc_fault_d = ((die_error || die_error_b) && !fc_fault_l && !l_seen_q) ||
                      (rst_n && live_ra && live_rb && fault_terms_d);
    ergo_fault_counter #(.EMULATION(LINK_EMULATION == 1), .L_LIMIT(FC_L_LIMIT), .D_LIMIT(FC_D_LIMIT),
        .FREE_FAULTS(FC_FREE_FAULTS), .BACKOFF_BASE_LOG2(FC_BACKOFF_BASE_LOG2), .BACKOFF_MAX_SHIFT(FC_BACKOFF_MAX_SHIFT),
        .FORGIVE_TOKENS(FC_FORGIVE_TOKENS), .NV_WRITE_CLOCKS(FC_NV_WRITE_CLOCKS), .NV_TIMEOUT(int'(FC_NV_TIMEOUT)), .UNCLEAN_L(FC_UNCLEAN_L)) fault_ctr(.clk, .rst_n,
        .want(live_ra && live_rb && !lp_expired_a && !lp_expired_b && !xh_a_q && !xh_b_q), .fault_l(fc_fault_l), .fault_d(fc_fault_d), .token_taken,
        .allow_a(fc_allow_a), .allow_b(fc_allow_b), .stopped(fc_stopped), .backing_off(fc_backoff), .back_soon(fc_back_soon),
        .self_fault(fc_self_fault), .l_count(fc_l_count), .d_count(fc_d_count), .rec_pending(fc_rec_pending));
    // The one fault line (M14, M15): which check failed stays inside the die.
    // Every verdict that reaches a pin is in a register that, once set,
    // stays set until rst_n or the live pin falls. A flow check would count each such register as 1 + 32 bits per
    // session, because the clock at which it is set is free. One register for each kind of fault and for each step
    // of the start would tell the board far more than it needs. So there is
    // ONE such register, end_q ("the session has ended"),
    // and a public session clock sc_q that fixes when the pins may change:
    //   sc_q    0 while rst_n or live is low, else counts the clocks of the live session and stops once past
    //           PIN_RUN_AT. It reads rst_n and the live pin only: it carries nothing out of the die.
    //   end_q   set by a revocation error of either side, the counter's stop or self-fault, a lease that ran out
    //           (xh_a_q, xh_b_q), not admitted, keyed, linked and leased at clock PIN_RUN_AT (not_ready_at_t), or
    //           the wipe not ended on both sides at clock PIN_ERASE_AT (not_erased_at_e); and by the counter's
    //           back_soon, which keeps it high through a whole back-off whatever live does. Cleared
    //           only by rst_n, or by live low outside a back-off. Next state with end_q = 1, rst_n and
    //           live high is 1: sticky in the sense of an information-flow check.
    //   fault_out = end_q. The board can't tell a fault from an expiry, a back-off, not
    //           ready at PIN_RUN_AT or not erased at PIN_ERASE_AT: each says "drop live and retry".
    //   run_enable_q rises at the fixed clock PIN_RUN_AT + 2 of the session unless end_q is set (">": the T check
    //           is in end_q one clock before rep_q can first rise); zeroize_q falls at PIN_ERASE_AT + 2 unless
    //           end_q is set. Each pin therefore changes at most twice per session, at clocks the board knows, or
    //           with end_q. The die's own gating is unchanged (the run and dp pairs, the wipe): these pins report.
    localparam int SC_W = $clog2(PIN_RUN_AT + 64'd2);          // 23 bits at the default PIN_RUN_AT = 2^22
    (* keep = "true", dont_touch = "true" *) logic [SC_W-1:0] sc_q;
    always_ff @(posedge clk)
        if (!rst_n || !live) sc_q <= '0;
        else if (sc_q <= SC_W'(PIN_RUN_AT)) sc_q <= sc_q + SC_W'(1);
    wire at_run_t = sc_q == SC_W'(PIN_RUN_AT);
    wire at_erase_t = sc_q == SC_W'(PIN_ERASE_AT);
    // the wipe has ended on both sides, registered (so end_q's next state reads one flop for it, which keeps
    // that logic small enough for an information-flow check)
    (* keep = "true", dont_touch = "true" *) logic ers_set_q;
    always_ff @(posedge clk) ers_set_q <= rst_n && !wipe_any && erased && erased_b;
    wire not_ready_at_t = at_run_t && !(admp_t && !admp_f && keyed && linked && lp_lease_a && lp_lease_b);
    wire not_erased_at_e = at_erase_t && !ers_set_q;
    wire end_set = die_error || die_error_b || fc_stopped || fc_self_fault || xh_a_q || xh_b_q || not_ready_at_t || not_erased_at_e;
    (* keep = "true", dont_touch = "true" *) logic end_q;
    always_ff @(posedge clk) end_q <= rst_n && (fc_back_soon || (live && (end_q || end_set)));
    assign fault_out = end_q;
    (* keep = "true", dont_touch = "true" *) logic rep_q, zp_q;
    always_ff @(posedge clk) begin
        rep_q <= rst_n && live && (sc_q > SC_W'(PIN_RUN_AT)) && !end_q;
        zp_q <= !rst_n || !live || (sc_q <= SC_W'(PIN_ERASE_AT)) || end_q;
    end
    assign run_enable_q = rep_q;
    assign zeroize_q = zp_q;

    // The restart of the link entropy
    // unit after its fault, so that end_q is the die's one register that holds a fault until rst_n or the board's
    // CLEAR. The unit's fault (es_fault) is a term of both fault cones and of class D (below): it revokes and zeroizes
    // the die, and end_q follows through die_error, as for every other fault.
    //   ent_seen_q   the fault has been taken by the counter: es_fault with its class D input high in a state that
    //                counts (F_OPEN the level; F_HIT, F_HITC and F_DEAD a rise: fc_allow_a || fc_rec_pending). If
    //                another fault of the session already holds the class D input high, the entropy fault has no
    //                count of its own (the counter's rule for every term) but is still taken. A fault while live is
    //                low, or while the pair is closed outside F_HITC, waits until a session opens the pair and counts
    //                it. From then on the fault isn't a class D term (its revocation and end_q hold the
    //                session's verdict), so it is not counted again.
    //   ent_restart  one clock, when in addition the counter's pair is closed and no fault record is being written
    //                (rec_pending: F_HIT, F_HITC); in practice it comes in F_BACK (or in F_STOP at a limit). With
    //                the pair closed live_ea is low, so flush (clear_a) is high in the same clock, neither user
    //                has a command in the unit, and none can start one for ZEROIZE_CLOCKS after the pair reopens.
    //                The pair cannot reopen before the restart: from F_HITC or F_DEAD the counter passes F_BACK,
    //                F_IDLE and the arm write. So the fault is counted once, in class D, and recorded before the unit
    //                forgets it, and no later session sees it again. The restart does not wait for the board's CLEAR
    //                (a board that raised live again while the record was written,
    //                or dropped it only during a back-off, could reopen the pair on the faulted unit); end_q still
    //                holds the session's verdict until the CLEAR. Two registers with the same next state must agree
    //                (ent_restart_q, ent_restart_b_q), so one upset in one of them cannot restart a healthy unit (both
    //                lockstep lanes share this reset); one that drops one of them delays the restart by a clock. A
    //                fault in a signal that both follow isn't covered.
    //   ent_ep_q     (emulation only) the restarts since rst_n, saturating: at all-ones no further restart, and the
    //                die then keeps the fault until rst_n. It is mixed into the seed labels.
    // Each register is cleared only by rst_n or the restart it leads to (none is sticky); the restart clears every
    // register of the unit, including its two lane fault latches and fq, which are therefore not sticky either.
    (* keep = "true", dont_touch = "true" *) logic ent_seen_q;
    wire ent_restart_d = rst_n && !ent_restart && ent_seen_q && !fc_allow_a && !fc_rec_pending && !ent_ep_full;
    always_ff @(posedge clk) begin
        ent_seen_q <= rst_n && !ent_restart && (ent_seen_q || (es_fault && fc_fault_d && (fc_allow_a || fc_rec_pending)));
        ent_restart_q <= ent_restart_d;
        ent_restart_b_q <= ent_restart_d;
    end
    if (LINK_EMULATION == 1) begin: ent_epoch_emu
        always_ff @(posedge clk)
            if (!rst_n) ent_ep_q <= '0;
            else if (ent_restart && !ent_ep_full) ent_ep_q <= ent_ep_q + 32'd1;
        assign ent_ep_full = &ent_ep_q;
    end else begin: ent_epoch_asic
        assign ent_ep_q = '0;
        assign ent_ep_full = 1'b0;
    end

    // ---------------- fault, run enable, token egress ----------------
    // two cones of the same fault terms, one per side (fault for side A, fault_b for side B), and the
    // token pairs of ergo_ctl_gates in place of the single lines. `run_enable` and `dp_permit` are the true rails.
    logic [1:0] g_fault;
    logic clk_bad;                               // the board clock is outside the window of the on-die reference
    // (the link entropy unit's fault is a term of both cones and of class D. Its class D term ends once
    // the counter has taken it (ent_seen_q): the fault stays latched in the unit until the restart, which waits for
    // the record's write, and the next session's registered pins would otherwise raise it again while the counter
    // is still in F_HITC, where a rise is counted (a second count for one fault).)
    wire ent_unit_fault = es_fault;
    assign fault = live_q && ((|failed_sticky) || (|failed_sticky_b) || lka_fault || lka_token_bad || adm_error || kv_entropy_fault ||
                              kdf_fault || ad_fault || ent_unit_fault ||
                              die_fault || num_fault || (|g_fault) || pair_fault_a || lp_fault_l || lp_fault_d || fc_self_fault || clk_bad);
    (* keep *) wire fault_b_cone = live_q_b && ((|failed_sticky) || (|failed_sticky_b) || lka_fault || lka_token_bad || adm_error ||
                              kv_entropy_fault || kdf_fault || ad_fault || ent_unit_fault ||
                              die_fault || num_fault || (|g_fault) || pair_fault_b || lp_fault_l || lp_fault_d || fc_self_fault || clk_bad);
    // the class D terms of the fault cones, without the live gate (for the counter, above); num_fault is not one
    // of them (class L, above), and die_fault doesn't carry it (ergo_die_top)
    wire fault_terms_d = lka_fault || adm_error || kv_entropy_fault || kdf_fault || ad_fault || (ent_unit_fault && !ent_seen_q) || die_fault ||
                         (|lane_fault) || (|g_fault) || lp_fault_d || clk_bad;
    assign fault_b = fault_b_cone;
    // the link outputs are masked by both sides (and the bare pin)
    wire allowed = live && live_q && !fault && live_q_b && !fault_b;
    logic run_f, dp_t, dp_f;
    // the on-die time reference
    logic ro_tick;
    if (RO_SEL == 1 || (RO_SEL < 0 && LINK_EMULATION == 1)) begin: ro_emu
        ergo_ring_osc_emu #(.PERIOD(RO_CPT_NOM)) ro(.clk, .rst_n, .tick(ro_tick));
    end else begin: ro_asic
        ergo_ring_osc_macro ro(.clk, .rst_n, .tick(ro_tick));
    end
    localparam longint TMIN_TICKS = TOKEN_MIN_TICKS >= 0 ? TOKEN_MIN_TICKS : TOKEN_MIN_CLOCKS / longint'(RO_CPT_NOM);
    ergo_ctl_gates #(.ROOT_BLOCKS(ROOT_BLOCKS), .TOKEN_MIN_CLOCKS(TOKEN_MIN_CLOCKS), .TOKEN_MIN_TICKS(TMIN_TICKS),
        .RO_CPT_MIN(RO_CPT_MIN), .RO_CPT_MAX(RO_CPT_MAX)) gates(.clk, .rst_n, .pin(pin_ok), .ro_tick, .clk_bad,
        .live_a(live_q), .live_b(live_q_b), .flush_a(flush), .flush_b, .fault_a(fault), .fault_b,
        .adm_a, .v_busy(adm_busy), .v_load_ready, .v_error, .v_load_take(adm == A_LOAD && v_load_ready), .v_load_block(adm_idx),
        .keyed_a(keyed), .key_delivered(lane_key_valid), .session_n(lane_session_n),
        .linked_a(linked), .linked_b(lka_linked_token_n == 8'hC3), .lease_a(lp_lease_a), .lease_b(lp_lease_b), .twin_bad,
        .tok_in_valid, .tok_in, .token_ready, .token_valid, .tok_in_ready, .token_out, .token_taken,
        .run_t(run_enable), .run_f, .dp_t, .dp_f, .adm_t(admp_t), .adm_f(admp_f),
        .pair_fault_a, .pair_fault_b, .pair_bad(pair_bad_now));
    assign run_enable_n = run_f;
    assign dp_permit = dp_t;
    assign dp_permit_n = dp_f;
    wire run_enable_nf = dp_t && !dp_f;   // run_enable without the fault term, both rails (the frames' clear below)

    // ---------------- die-link frames (gather_rank) ----------------
    // The frames' clear follows run_enable one clock late (gx_en_q): gather_rank's fault is part of `fault`, so a
    // clear taken from run_enable directly would be a combinational loop. Its lane outputs are masked by `allowed`
    // in the same clock (below), and gather_lane clears itself on its own fault.
    // the frames read BOTH rails of the run pair (true rail high, false rail low). Any other
    // reading closes them at the next edge; ergo_ctl_gates counts the disagreement as a fault (pair_bad).
    logic gx_en_q;
    always_ff @(posedge clk) gx_en_q <= rst_n && run_enable && !run_enable_n;     // both rails
    //
    // LINK UNITS (the die link's rate). Unit u is a hardened gather_rank, unchanged, with
    // link_sequence = gx_link_sequence with its low LINK_UB bits replaced by u. gather_lane puts link_sequence
    // first in every frame nonce ({link_sequence, position, layer, stage, phase, origin, offset}), so the units'
    // nonces are disjoint under the traffic keys they share (each unit derives the same two traffic keys from the
    // same masters with the same KDF nonce: the same one-word seal, the same output, as every collective already
    // re-derives them). The sequencer gives every unit the same half_words and starts and ends every phase of
    // every unit it uses together; each unit carries its own interleaved slice of the payload. A collective with
    // fewer words per lane than there are units uses only that many units (the others are loaded with nothing,
    // never started and never read; their own half_words check is not reached).
    // Transmit, per direction: a round-robin multiplexer with a REGISTERED selection `sel_q` (no path from one unit's registers through the selection to another unit's tx_ready and its sealer's release).
    // The link is offered the flit of unit sel_q, if that unit has one; a unit's tx_ready is the link's ready, its
    // own tx_valid and sel_q == u, so it does not depend on any other unit. sel_q stays while its flit is offered
    // and not taken (gather_lane holds tx_valid and tx_data until tx_ready, so an offered flit is held until it is
    // taken); otherwise it moves to the next unit (in ring order after sel_q) that has a flit now, and stays if
    // no other unit has one. One clock is lost when sel_q's unit has no flit while another has. The flit goes out
    // with its unit's number on link_tx_unit. Receive, per direction: link_rx_unit picks the one unit that is
    // offered the flit; ready is that unit's ready. The unit tag is not authenticated: a flit given to a unit that
    // is receiving is opened under the wrong nonce (another link_sequence) and fails that unit's descriptor or tag
    // check (a fault); a flit given to a unit that is not receiving is never taken, and the link stalls until the
    // collective's time-out faults every die still waiting (as a cut link does). So a wrong, swapped or forged tag
    // can stop the die but cannot make a unit accept a word.
    // with LINK_BIND the commit unit is unit LINK_UNITS: the same hardened gather_rank with MAX_WORDS = 1
    // and half_words = 1, its own unit number in link_sequence (so its nonces are disjoint from the data units'),
    // on the same link, masters and schedule fields. NU units in all; the unit tag is UB = clog2(NU) bits (5 wires
    // per direction for 16 data units and the commit unit). gx_tx_hold[u] keeps unit
    // u's flits off the link (the sequencer holds the data units in phase 0 until the commit unit's phase 0 is
    // complete); it is a register in the sequencer, so the selection still has no path from one unit's lane
    // registers to another unit's grant.
    localparam int UB = LINK_UB;
    localparam int NU = LINK_NU;
    logic [NU-1:0][1:0] u_tx_valid, u_tx_offer, u_tx_ready, u_rx_valid, u_rx_ready, u_fault;
    logic [NU-1:0][1:0][255:0] u_tx_data;
    for (genvar u = 0; u < NU; u++) begin: units
        // the unit's number goes below the sequencer's link_sequence, which is shifted up (a
        // future field in gx_link_sequence is never overwritten; its top UB bits are dropped, and they are 0)
        wire [31:0] lseq = NU == 1 ? gx_link_sequence : {gx_link_sequence[31-UB:0], UB'(u)};
        assign u_tx_offer[u] = u_tx_valid[u] & {2{!gx_tx_hold[u]}};
        gather_rank #(.SESSION_KEYS(1), .BOUND_RANK(1), .MAX_WORDS(u < LINK_UNITS ? LINK_MAX_WORDS / LINK_UNITS : 1)) frames(
            .clk, .rst_n, .clear(!gx_en_q || !run_enable_nf || gx_clear),
            .bound_rank, .tx_master(link_tx_master), .rx_master(link_rx_master), .generation(gx_generation),
            .generation_high(gx_generation_high), .position(gx_position), .link_sequence(lseq),
            .layer_id(gx_layer_id), .stage_id(gx_stage_id), .phase(gx_phase), .phase_start(gx_phase_start[u]),
            .loading(gx_loading), .output_enable(gx_output_enable[u]), .half_words(u < LINK_UNITS ? gx_half_words : 7'd1),
            .local_valid(gx_local_valid[u]), .local_ready(gx_local_ready[u]), .local_data(gx_local_data[u]),
            .filled(gx_filled[u]),
            .tx_valid(u_tx_valid[u]), .tx_ready(u_tx_ready[u]), .tx_data(u_tx_data[u]),
            .rx_valid(u_rx_valid[u]), .rx_ready(u_rx_ready[u]), .rx_data(link_rx_data),
            .phase_done(gx_phase_done[u]), .fault(u_fault[u]), .read_origin(gx_read_origin), .read_index(gx_read_index),
            .result_data(gx_result_data[u]));
    end
    assign gx_fault = u_fault;
    logic [1:0] g_tx_valid, g_rx_ready;
    logic [1:0][255:0] g_tx_data;
    logic [1:0][UB-1:0] sel_q, sel_nx;
    for (genvar d = 0; d < 2; d++) begin: mux
        // sel_q is always < NU (reset 0, and the search below stays in range); a unit tag >= NU on the receive
        // side (NU is not a power of two with the commit unit) picks no unit, is never taken, and faults the die
        wire [UB-1:0] sel = NU == 1 ? '0 : sel_q[d];
        always_comb begin
            sel_nx[d] = sel_q[d];
            if (!(g_tx_valid[d] && !link_tx_ready[d]))      // the offered flit is not left waiting: look further
                for (int k = NU - 1; k >= 1; k--)
                    if (u_tx_offer[(int'(sel_q[d]) + k) % NU][d]) sel_nx[d] = UB'((int'(sel_q[d]) + k) % NU);
        end
        always_comb begin
            g_fault[d] = 1'b0;
            g_rx_ready[d] = 1'b0;
            for (int u = 0; u < NU; u++) begin
                g_fault[d] = g_fault[d] | u_fault[u][d];
                u_tx_ready[u][d] = link_tx_ready[d] && (NU == 1 || (sel == UB'(u) && u_tx_offer[u][d]));
                u_rx_valid[u][d] = !linking && link_rx_valid[d] && (NU == 1 || link_rx_unit[d] == UB'(u));
                if (NU == 1 || link_rx_unit[d] == UB'(u)) g_rx_ready[d] = g_rx_ready[d] | u_rx_ready[u][d];
            end
            // a tag that names no unit (possible only when NU is not a power of two): the die faults at once
            if (linked && !linking && link_rx_valid[d] && int'(link_rx_unit[d]) >= NU) g_fault[d] = 1'b1;
        end
        assign g_tx_valid[d] = u_tx_offer[sel][d];
        // the data wires are zero unless a flit is offered (a held unit's flit doesn't show on them; each
        // lane's tx_data is itself zero unless its key schedule is ready, sim/patch_gather_lane.py)
        assign g_tx_data[d] = g_tx_valid[d] ? u_tx_data[sel][d] : '0;
        always_ff @(posedge clk)
            if (!rst_n || NU == 1) sel_q[d] <= '0;
            else sel_q[d] <= sel_nx[d];
        assign link_tx_unit[d] = !allowed || linking || !g_tx_valid[d] || NU == 1 ? '0 : sel;
    end
    // While linking, the handshake owns both lanes; afterwards the frames do.
    assign link_tx_valid = !allowed ? '0 : linking ? lka_tx_valid : g_tx_valid;
    assign link_tx_data  = !allowed ? '0 : linking ? lka_tx_data : g_tx_data;
    assign link_rx_ready = !allowed ? '0 : linking ? lka_rx_ready : g_rx_ready;
`ifndef SYNTHESIS
    // Simulation only, every clock: outside the handshake the die's link data is zero unless a frame flit is offered
    always @(posedge clk)
        for (int d = 0; d < 2; d++)
            if (!linking && !link_tx_valid[d] && link_tx_data[d] != '0)
                $fatal(1, "ergo_controls: link_tx_data[%0d] not zero while no flit is offered", d);
`endif
endmodule

// =====================================================================================================================
// CONTROLS.md section 4.
// New gates of ergo_controls. In these modules every flop's name ends in _q (or _qn for a complemented copy) and
// every rail of a token pair is a wire whose name ends in _t (true rail, high = open) or _f (false rail, low = open).
// sim/tb_ctl_harden.cpp (test `upset`) forces a single upset on every bit of every such flop and a one-clock inversion
// of every such rail, in the closed states of the die, and checks that nothing is released.
// =====================================================================================================================

// ergo_ctl_gates: the token pairs of `admitted`, `run_enable`, `dp_permit` and the token egress gate, the rate
// limiter, and the pair check.
//
// A token pair is two rails that carry the same decision with opposite polarity, each built from its own sources
// (side A, side B). A consumer acts only on (true rail = 1, false rail = 0). Any other reading keeps the consumer
// closed in the same clock, and the two equal rails are a fault from the next clock (pbad_q / pbad_b_q: four flops
// each, one per fault cone, sticky until that side's `live` falls), which flushes and zeroizes the die and is a
// class L event for ergo_fault_counter. One upset or one glitch on one rail can therefore close the die but cannot
// open it. A fault in something that both rails depend on isn't covered.
//
//   condition   side A (true rails)                         side B (false rails)
//   live        revocation.permit, the pin, allow_a,        revocation_b.permit, the pin, allow_b, expired_b
//               expired_a
//   no fault    fault_a (one cone of the fault terms)       fault_b (a second cone of the same terms)
//   no flush    failed_sticky, zeroize_hold                 failed_sticky_b, zeroize_hold_b
//   admitted    the admission FSM at A_DONE and the         the witness below: its own count of verified blocks
//               verifier's `verified` line                  (complemented copy), its own token, the verifier's
//                                                           load_ready, busy and error lines
//   keyed       the key gate's `keyed` line         a token written here by the delivery (lane_key_valid)
//   linked      the handshake's linked line and token       the handshake's complemented token
//               (3C)
//   lease       ergo_live_permit's token A and budgets      its token B and the complemented budgets
//   rate        the down counter is at zero                 the up counter is at TOKEN_MIN_CLOCKS
//
// The rate limiter: after a released token the egress pair stays closed for TOKEN_MIN_CLOCKS clocks; after
// reset it is closed for the same time. The two counters must add up to TOKEN_MIN_CLOCKS; if not, both restart
// (closed for a full interval) and it is a pair fault. TOKEN_MIN_CLOCKS = 0 builds no limit (bare ergo_controls in
// the ring benches, which offer a token on every clock); ergo_die_top always sets it.
module ergo_ctl_gates #(
    parameter int ROOT_BLOCKS = 1,
    parameter longint TOKEN_MIN_CLOCKS = 0,
    parameter longint TOKEN_MIN_TICKS = 0,     // ticks of the on-die reference between two tokens (0 = none)
    parameter int RO_CPT_MIN = 32,             // window of board clocks per reference tick
    parameter int RO_CPT_MAX = 72
)(
    input  logic clk, rst_n,
    input  logic pin,                          // the bare live pin: it can only close the pairs
    input  logic ro_tick,                      // a tick of the on-die time reference
    output logic clk_bad,                      // sticky until reset: the board clock left the window (4)
    input  logic live_a, live_b, flush_a, flush_b, fault_a, fault_b,
    input  logic adm_a,                        // side A of admitted
    input  logic v_busy, v_load_ready, v_error, v_load_take, input logic [31:0] v_load_block,
    input  logic keyed_a, key_delivered, session_n,
    input  logic linked_a, linked_b, lease_a, lease_b,
    input  logic twin_bad,                     // a disagreement of two copies outside this module (revocation twins)
    input  logic tok_in_valid, input logic [17:0] tok_in, input logic token_ready,
    output logic token_valid, tok_in_ready, output logic [17:0] token_out, output logic token_taken,
    output logic run_t, run_f, dp_t, dp_f, adm_t, adm_f,
    output logic pair_fault_a, pair_fault_b,   // sticky, one per fault cone
    output logic pair_bad                      // this clock's disagreement (observation; registered into the above)
);
    localparam logic [7:0] WIT_DONE = 8'hA5, KEYED = 8'h5A;
    // ---- admitted, side B: the witness ----
    (* keep = "true", dont_touch = "true" *) logic [31:0] wcnt_q, wcnt_qn;   // blocks seen verified; complement
    (* keep = "true", dont_touch = "true" *) logic [7:0] wtok_q;
    (* keep = "true", dont_touch = "true" *) logic wbusy_q;
    wire blk_done = wbusy_q && !v_busy && v_load_ready && !v_error;          // busy fell into VERIFIED
    (* keep *) wire wit_bad = wcnt_q != ~wcnt_qn || (wtok_q != 8'h00 && wtok_q != WIT_DONE) ||
                              (v_load_take && v_load_block != wcnt_q);        // the block loaded is the next one
    always_ff @(posedge clk) begin
        if (!rst_n || flush_b) begin wcnt_q <= 32'd0; wcnt_qn <= 32'hFFFF_FFFF; wtok_q <= 8'h00; wbusy_q <= 1'b0; end
        else begin
            wbusy_q <= v_busy;
            if (blk_done) begin
                wcnt_q <= wcnt_q + 32'd1; wcnt_qn <= wcnt_qn - 32'd1;
                if (wcnt_q + 32'd1 == 32'(ROOT_BLOCKS)) wtok_q <= WIT_DONE;
            end
        end
    end
    wire adm_b = wtok_q == WIT_DONE && wcnt_q == 32'(ROOT_BLOCKS) && wcnt_qn == ~32'(ROOT_BLOCKS) &&
                 v_load_ready && !v_busy && !v_error;
    assign adm_t = adm_a;
    assign adm_f = !adm_b;

    // ---- keyed, side B: a token written by the delivery ----
    (* keep = "true", dont_touch = "true" *) logic [7:0] ktok_q;
    always_ff @(posedge clk)
        if (!rst_n || !session_n || flush_b) ktok_q <= 8'h00;
        else if (key_delivered) ktok_q <= KEYED;
    wire keyed_b = ktok_q == KEYED;
    (* keep *) wire ktok_bad = ktok_q != 8'h00 && ktok_q != KEYED;

    // ---- rate limiter (M15) ----
    localparam int RW = TOKEN_MIN_CLOCKS > 0 ? $clog2(TOKEN_MIN_CLOCKS + 1) : 1;
    localparam logic [RW-1:0] RMIN = RW'(TOKEN_MIN_CLOCKS);
    (* keep = "true", dont_touch = "true" *) logic [RW-1:0] rrem_q, rel_q;   // clocks left; clocks since the last token
    (* keep *) wire rl_bad = ({1'b0, rrem_q} + {1'b0, rel_q}) != {1'b0, RMIN};
    always_ff @(posedge clk) begin
        if (!rst_n || rl_bad || token_taken) begin rrem_q <= RMIN; rel_q <= '0; end
        else if (rrem_q != '0) begin rrem_q <= rrem_q - 1'b1; rel_q <= rel_q + 1'b1; end
    end

    // ---- the same limit on the on-die time reference ----
    // Two counters as above, stepped by the reference's ticks: a board clock faster than rated does not shorten it.
    localparam int TTW = TOKEN_MIN_TICKS > 0 ? $clog2(TOKEN_MIN_TICKS + 1) : 1;
    localparam logic [TTW-1:0] TMINT = TTW'(TOKEN_MIN_TICKS);
    (* keep = "true", dont_touch = "true" *) logic [TTW-1:0] trem_q, tel_q;  // ticks left; ticks since the last token
    (* keep *) wire tl_bad = ({1'b0, trem_q} + {1'b0, tel_q}) != {1'b0, TMINT};
    always_ff @(posedge clk) begin
        if (!rst_n || tl_bad || token_taken) begin trem_q <= TMINT; tel_q <= '0; end
        else if (trem_q != '0 && ro_tick) begin trem_q <= trem_q - 1'b1; tel_q <= tel_q + 1'b1; end
    end

    // ---- the clock monitor: board clocks per reference tick must stay in [RO_CPT_MIN, RO_CPT_MAX] ----
    // cmon_q counts board clocks since the last tick (saturating at RO_CPT_MAX), with a complemented copy. A tick
    // that comes after fewer than RO_CPT_MIN clocks (the board clock is slow, or the reference is too fast or
    // glitched), or no tick for RO_CPT_MAX clocks (the board clock is fast, or the reference stopped; the ASIC
    // placeholder never ticks), sets clk_bad until reset. The first interval after reset is checked only for length.
    localparam int MW = $clog2(RO_CPT_MAX + 1);
    (* keep = "true", dont_touch = "true" *) logic [MW-1:0] cmon_q, cmon_qn;
    (* keep = "true", dont_touch = "true" *) logic cseen_q, cseen_qn, cbad_q, cbad_qn;
    (* keep *) wire cm_code_bad = cmon_q != ~cmon_qn || cseen_q == cseen_qn || cbad_q == cbad_qn;
    (* keep *) wire cm_short = ro_tick && cseen_q && int'(cmon_q) + 1 < RO_CPT_MIN;
    (* keep *) wire cm_long = int'(cmon_q) >= RO_CPT_MAX;
    always_ff @(posedge clk) begin
        if (!rst_n) begin cmon_q <= '0; cmon_qn <= '1; cseen_q <= 1'b0; cseen_qn <= 1'b1; cbad_q <= 1'b0; cbad_qn <= 1'b1; end
        else begin
            if (ro_tick) begin cmon_q <= '0; cmon_qn <= '1; cseen_q <= 1'b1; cseen_qn <= 1'b0; end
            else if (!cm_long) begin cmon_q <= cmon_q + 1'b1; cmon_qn <= cmon_qn - 1'b1; end
            if (cm_short || cm_long || cm_code_bad) begin cbad_q <= 1'b1; cbad_qn <= 1'b0; end
        end
    end
    assign clk_bad = cbad_q || !cbad_qn;
    wire rl_a = rrem_q == '0 && trem_q == '0;
    wire rl_b = rel_q == RMIN && tel_q == TMINT;

    // ---- the rails ----
    (* keep *) wire run_true  = pin && live_a && !fault_a && !flush_a && adm_a && keyed_a && linked_a && lease_a;
    (* keep *) wire run_false = !(pin && live_b && !fault_b && !flush_b && adm_b && keyed_b && linked_b && lease_b);
    (* keep *) wire dp_true   = pin && live_a && !flush_a && adm_a && keyed_a && linked_a && lease_a;
    (* keep *) wire dp_false  = !(pin && live_b && !flush_b && adm_b && keyed_b && linked_b && lease_b);
    assign run_t = run_true;
    assign run_f = run_false;
    assign dp_t = dp_true;
    assign dp_f = dp_false;
    (* keep *) wire eg_t = run_t && rl_a;
    (* keep *) wire eg_f = run_f || !rl_b;

    // ---- token egress: every bit is masked by both rails ----
    assign token_valid = eg_t && !eg_f && tok_in_valid;
    assign token_out = tok_in & {18{eg_t}} & {18{!eg_f}} & {18{tok_in_valid}};
    assign tok_in_ready = eg_t && !eg_f && token_ready;
    assign token_taken = token_valid && token_ready;

    // ---- the pair check ----
    assign pair_bad = run_t == run_f || dp_t == dp_f || eg_t == eg_f || adm_t == adm_f || wit_bad || ktok_bad ||
                      rl_bad || tl_bad || twin_bad;
    (* keep = "true", dont_touch = "true" *) logic [3:0] pbad_q, pbad_b_q;
    always_ff @(posedge clk) begin
        if (!rst_n || !live_a) pbad_q <= 4'h0; else if (pair_bad) pbad_q <= 4'hf;
        if (!rst_n || !live_b) pbad_b_q <= 4'h0; else if (pair_bad) pbad_b_q <= 4'hf;
    end
    assign pair_fault_a = |pbad_q;
    assign pair_fault_b = |pbad_b_q;
endmodule

// ergo_live_authority_key: the public key of the authority that grants leases (X25519, 256-bit integer as lka_x25519
// takes it).
//   EMULATION = 1 (simulation): a test key whose private half is published in sim/ergo_live_authority_sim.sv.
//     Anyone can grant leases to such a build: it shows the protocol, not its secrecy.
//   EMULATION = 0 (ASIC): a build constant in mask ROM or a one-time-programmable field. Placeholder: zero, and
//     X25519 with a zero public key gives zero, which ergo_live_permit refuses, so an ASIC build without the
//     authority's key never runs.
module ergo_live_authority_key #(parameter bit EMULATION = 1) (output logic [255:0] auth_pk);
    if (EMULATION) begin: emulation
        assign auth_pk = 256'h6bc32f6c1f0de00c1b5a268eca082e9e58f42f28ca8cd5ec865e5e965b3af3b9;
    end else begin: rom
        assign auth_pk = '0;
    end
endmodule

// ergo_live_permit: the on-die check of permission to run. The live pin can still deny (low ends the session),
// but high permits nothing by itself: the run, datapath and egress pairs also need a lease, and a lease is opened only by a
// tag that the holder of the authority's private key can compute for this session.
//
// PROTOCOL ERGO-LIVE-v1 (only primitives the die already has: lka_x25519, lka_hmac, link_entropy_die; all 256-bit
// values are integers as those modules take them; an HMAC word is 32 big-endian bytes)
//   per session (from the end of each flush):
//     e   <- entropy draw (non-zero)                       E = X25519(e, 9)          shown to the board: chal
//     S   =  X25519(e, AUTH_PK); e is zeroed; S = 0 is refused
//     once admission is done and admit_digest is valid (both rails of `admitted`):
//     Kp  =  HMAC-SHA256(S, "ERGO-LIVE-v1" || 0^20 || E || AUTH_PK || MODEL || LAYOUT || MODEL_TAG || admit_digest)
//            (seven words); S is zeroed
//   per lease n = 0, 1, 2, ... (lease_no shows n):
//     T_n =  HMAC-SHA256(Kp, "ERGO-LEASE-v1" || 0^15 || [n]_4 || E)              (two words)
//     the board presents tag when tag_ready; the die compares it with T_n twice (true and complemented operands).
//     Equal: token A and token B are written, each by its own compare, and each budget grows by one lease
//     (LEASE_TOKENS released tokens, LEASE_CLOCKS clocks), up to two leases. Not equal: a class D fault.
//     The compares disagreeing: a class L fault.
//   The authority computes S = X25519(a, E) with its private key a, then Kp and T_n. With a real random source
//   and a private authority key, only it can: E is fresh per session, so a tag recorded in another session, on another
//   die or for another lease number does not verify. Neither holds in a simulation build.
//   A lease can be renewed (the next n) whenever one budget is at or below one lease. When a budget reaches zero
//   the lease pair closes and expired_a / expired_b end the session as a DENY does (flush, zeroize, new challenge).
//
// SINGLE-FAULT RULES
//   V1 state: extended Hamming [8,4,4] codes; another value is a class L fault.
//   V2 the lease is a token pair: ltok_q (A5) and ltok_b_q (5A), written by separate compares; any other value, or
//      one without the other, is a class L fault.
//   V3 both budgets and the lease number have complemented copies with their own arithmetic; side A of the pair
//      reads the true copies, side B the complemented ones; a disagreement is a class L fault.
//   V4 a fault zeroes every secret (e, S, Kp, the expected tag) and both tokens.
// The X25519 and HMAC units are the hardened copies, unchanged. The entropy unit is the hardened copy too, but
// it is the die's one link_entropy_die, shared with the link through ergo_entropy_share in
// ergo_controls; this module drives it through its ent_* ports. These rules don't catch every single fault in the
// lease check. See LIMITS.md, Resistance to deliberate faults.
module ergo_live_permit #(
    parameter bit EMULATION = 1,
    parameter logic [255:0] MODEL = '0, LAYOUT = '0, MODEL_TAG = '0,
    parameter longint LEASE_TOKENS = 64'd1048576,
    parameter longint LEASE_CLOCKS = 64'd1099511627776,
    parameter int RO_CPT_NOM = 64                // LEASE_CLOCKS is counted in ticks of the on-die reference
)(
    input  logic clk, rst_n, clear,
    input  logic ro_tick,
    input  logic start_ok,                     // the session may begin (live, no flush)
    input  logic adm_ok, input logic [255:0] admit_digest,
    // the entropy unit, shared with the link in ergo_controls: a command, its done, word and fault
    output logic ent_valid, ent_gen, input logic ent_ready, ent_done, ent_fault, input logic [255:0] ent_word,
    output logic chal_valid, output logic [255:0] chal, output logic [31:0] lease_no, output logic tag_ready,
    input  logic tag_valid, input logic [255:0] tag,
    input  logic token_taken,
    output logic lease_a, lease_b, expired_a, expired_b,
    output logic fault_l, fault_d
);
    localparam int TW = 33, CW = 49;
    if (LEASE_TOKENS < 1 || LEASE_TOKENS > 64'd2147483648 || LEASE_CLOCKS < 1 || LEASE_CLOCKS > 64'd140737488355328)
        begin: bad_lease $fatal(1, "ergo_live_permit: LEASE_TOKENS 1..2^31, LEASE_CLOCKS 1..2^47"); end
    localparam logic [TW-1:0] LT = TW'(LEASE_TOKENS);
    // the clock budget in reference ticks: LEASE_CLOCKS at the rated board clock
    localparam logic [CW-1:0] LC = CW'((LEASE_CLOCKS + longint'(RO_CPT_NOM) - 1) / longint'(RO_CPT_NOM));
    localparam logic [7:0] P_IDLE = 8'h00, P_SEED = 8'h1E, P_DRAW = 8'h2D, P_PUB = 8'h33, P_DH = 8'h4B, P_WADM = 8'h55,
                           P_KDF = 8'h66, P_MAC = 8'h78, P_READY = 8'h87, P_FAIL = 8'hFF;
    localparam logic [7:0] TOK_A = 8'hA5, TOK_B = 8'h5A;

    logic [255:0] auth_pk;
    ergo_live_authority_key #(.EMULATION(EMULATION)) authority(.auth_pk);

    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state_q;
    (* keep = "true", dont_touch = "true" *) logic [7:0] ltok_q, ltok_b_q;
    (* keep = "true", dont_touch = "true" *) logic [TW-1:0] btok_q, btok_qn;
    (* keep = "true", dont_touch = "true" *) logic [CW-1:0] bclk_q, bclk_qn;
    (* keep = "true", dont_touch = "true" *) logic [31:0] ln_q, ln_qn;
    logic [255:0] e_q, chal_q, s_q, kp_q, exp_q;
    // The second compare reads its own complemented copy of the expected tag, so one
    // upset of the expected tag makes the two compares disagree (class L) instead of moving both
    (* keep = "true", dont_touch = "true" *) logic [255:0] exp_qn;
    logic job_q, cv_q, x_start_q, x_sel_q, hm_start_q, hm_sel_q, fl_q, fd_q;

    // X25519, HMAC: hardened copies, unchanged; the entropy unit is ergo_controls' (shared with the link)
    logic x_done, hm_done;
    logic [255:0] x_res, hm_mac, hm_word;
    logic [3:0] hm_idx;
    /* verilator lint_off UNUSEDSIGNAL */
    logic x_busy, hm_busy;
    /* verilator lint_on UNUSEDSIGNAL */
    wire dead = clear || state_q == P_FAIL;
    assign ent_valid = (state_q == P_SEED || state_q == P_DRAW) && !job_q;
    assign ent_gen = state_q == P_DRAW;
    lka_x25519 dh(.clk, .rst_n, .clear(dead), .start(x_start_q), .scalar(e_q), .u(x_sel_q ? auth_pk : 256'd9),
        .busy(x_busy), .done(x_done), .result(x_res));
    lka_hmac hmac_u(.clk, .rst_n, .clear(dead), .start(hm_start_q), .key(hm_sel_q ? kp_q : s_q),
        .nwords(hm_sel_q ? 4'd2 : 4'd7), .word_index(hm_idx), .word(hm_word), .busy(hm_busy), .done(hm_done), .mac(hm_mac));
    always_comb
        if (!hm_sel_q) case (hm_idx)
            4'd0: hm_word = {96'h4552474f2d4c4956452d7631, 160'd0};                    // "ERGO-LIVE-v1" || 0^20
            4'd1: hm_word = chal_q;
            4'd2: hm_word = auth_pk;
            4'd3: hm_word = MODEL;
            4'd4: hm_word = LAYOUT;
            4'd5: hm_word = MODEL_TAG;
            default: hm_word = admit_digest;
        endcase else case (hm_idx)
            4'd0: hm_word = {104'h4552474f2d4c454153452d7631, 120'd0, ln_q};           // "ERGO-LEASE-v1" || 0^15 || [n]_4
            default: hm_word = chal_q;
        endcase

    // V1-V3 checks
    wire state_ok = state_q == P_IDLE || state_q == P_SEED || state_q == P_DRAW || state_q == P_PUB || state_q == P_DH ||
                    state_q == P_WADM || state_q == P_KDF || state_q == P_MAC || state_q == P_READY || state_q == P_FAIL;
    (* keep *) wire tok_bad = (ltok_q != 8'h00 && ltok_q != TOK_A) || (ltok_b_q != 8'h00 && ltok_b_q != TOK_B) ||
                              ((ltok_q == TOK_A) != (ltok_b_q == TOK_B));
    (* keep *) wire bud_bad = btok_q != ~btok_qn || bclk_q != ~bclk_qn || ln_q != ~ln_qn;
    wire logic_bad = !state_ok || tok_bad || bud_bad;

    // the tag check: two decisions (V2)
    wire first = ltok_q != TOK_A;
    assign tag_ready = state_q == P_READY && !logic_bad && (first || btok_q <= LT || bclk_q <= LC);
    wire take = tag_valid && tag_ready;
    (* keep *) wire ok_1 = tag == exp_q && exp_q != '0;
    (* keep *) wire ok_2 = (~tag) == exp_qn && exp_qn != '1;
    // the zero checks on the entropy word, the X25519 results and the HMAC results, as named verdicts (one bit each,
    // once per session or lease; declared as exits in the flow checker's policy)
    (* keep *) wire ent_zero = ent_word == '0;
    (* keep *) wire x_zero = x_res == '0;
    (* keep *) wire mac_zero = hm_mac == '0;

    // budgets: side A on the true copies, side B on the complemented copies (V3)
    wire leased_a = ltok_q == TOK_A, leased_b = ltok_b_q == TOK_B;
    wire [TW-1:0] btok_b = ~btok_qn;
    wire [CW-1:0] bclk_b = ~bclk_qn;
    function automatic logic [TW-1:0] tok_next(input logic [TW-1:0] cur, input logic grant, dec);
        logic [TW:0] v;
        v = {1'b0, cur} - (TW+1)'(dec && cur != '0) + (grant ? {1'b0, LT} : '0);
        return v > (TW+1)'(LT) * 2 ? TW'(LT * 2) : TW'(v);
    endfunction
    function automatic logic [CW-1:0] clk_next(input logic [CW-1:0] cur, input logic grant, dec);
        logic [CW:0] v;
        v = {1'b0, cur} - (CW+1)'(dec && cur != '0) + (grant ? {1'b0, LC} : '0);
        return v > (CW+1)'(LC) * 2 ? CW'(LC * 2) : CW'(v);
    endfunction

    assign lease_a = leased_a && btok_q != '0 && bclk_q != '0;
    assign lease_b = leased_b && btok_b != '0 && bclk_b != '0;
    assign expired_a = leased_a && (btok_q == '0 || bclk_q == '0);
    assign expired_b = leased_b && (btok_b == '0 || bclk_b == '0);
    assign chal_valid = cv_q && state_q != P_FAIL;
    assign chal = chal_valid ? chal_q : '0;
    assign lease_no = ln_q;
    assign fault_l = fl_q || (rst_n && !clear && logic_bad);
    assign fault_d = fd_q;

    always_ff @(posedge clk) begin
        x_start_q <= 1'b0; hm_start_q <= 1'b0;
        if (!rst_n || clear) begin
            state_q <= P_IDLE; ltok_q <= 8'h00; ltok_b_q <= 8'h00; btok_q <= '0; btok_qn <= '1; bclk_q <= '0; bclk_qn <= '1;
            ln_q <= 32'd0; ln_qn <= 32'hFFFF_FFFF; e_q <= '0; chal_q <= '0; s_q <= '0; kp_q <= '0; exp_q <= '0; exp_qn <= '1;
            job_q <= 1'b0; cv_q <= 1'b0; x_sel_q <= 1'b0; hm_sel_q <= 1'b0; fl_q <= 1'b0; fd_q <= 1'b0;
        end else if (logic_bad || state_q == P_FAIL) begin                             // V4
            state_q <= P_FAIL; ltok_q <= 8'h00; ltok_b_q <= 8'h00; e_q <= '0; s_q <= '0; kp_q <= '0; exp_q <= '0; exp_qn <= '1;
            btok_q <= '0; btok_qn <= '1; bclk_q <= '0; bclk_qn <= '1; job_q <= 1'b0;
            if (logic_bad && state_q != P_FAIL) fl_q <= 1'b1;
        end else begin
            // budgets (each side from its own token and copy)
            btok_q  <= tok_next(btok_q, take && ok_1, leased_a && token_taken);
            btok_qn <= ~tok_next(btok_b, take && ok_2, leased_b && token_taken);
            bclk_q  <= clk_next(bclk_q, take && ok_1, leased_a && ro_tick);
            bclk_qn <= ~clk_next(bclk_b, take && ok_2, leased_b && ro_tick);
            case (state_q)
                P_IDLE: if (start_ok) state_q <= P_SEED;
                P_SEED: if (ent_fault) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                        else if (!job_q) begin if (ent_ready) job_q <= 1'b1; end
                        else if (ent_done) begin job_q <= 1'b0; state_q <= P_DRAW; end
                P_DRAW: if (ent_fault) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                        else if (!job_q) begin if (ent_ready) job_q <= 1'b1; end
                        else if (ent_done) begin
                            job_q <= 1'b0;
                            if (ent_zero) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                            else begin e_q <= ent_word; x_sel_q <= 1'b0; x_start_q <= 1'b1; state_q <= P_PUB; end
                        end
                P_PUB: if (x_done) begin
                    if (x_zero) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                    else begin chal_q <= x_res; cv_q <= 1'b1; x_sel_q <= 1'b1; x_start_q <= 1'b1; state_q <= P_DH; end
                end
                P_DH: if (x_done) begin
                    e_q <= '0;
                    if (x_zero) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                    else begin s_q <= x_res; state_q <= P_WADM; end
                end
                P_WADM: if (adm_ok) begin hm_sel_q <= 1'b0; hm_start_q <= 1'b1; state_q <= P_KDF; end
                P_KDF: begin
                    if (!hm_start_q) s_q <= '0;                                         // lka_hmac took its copy on start
                    if (hm_done) begin
                        if (mac_zero) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                        else begin kp_q <= hm_mac; hm_sel_q <= 1'b1; hm_start_q <= 1'b1; state_q <= P_MAC; end
                    end
                end
                P_MAC: if (hm_done) begin
                    if (mac_zero) begin fd_q <= 1'b1; state_q <= P_FAIL; end
                    else begin exp_q <= hm_mac; exp_qn <= ~hm_mac; state_q <= P_READY; end
                end
                P_READY: if (take) begin
                    if (ok_1) ltok_q <= TOK_A;                                          // V2: each token by its own compare
                    if (ok_2) ltok_b_q <= TOK_B;
                    if (ok_1 && ok_2) begin
                        ln_q <= ln_q + 32'd1; ln_qn <= ln_qn - 32'd1; exp_q <= '0; exp_qn <= '1;
                        hm_sel_q <= 1'b1; hm_start_q <= 1'b1; state_q <= P_MAC;
                    end else begin
                        if (ok_1 != ok_2) fl_q <= 1'b1; else fd_q <= 1'b1;
                        state_q <= P_FAIL;
                    end
                end
                default: ;
            endcase
        end
    end
endmodule

// ---- the on-die time reference ----
// ASIC: a free-running ring oscillator on the die (`ergo_ro_cell`, a hard macro), divided down in its own clock domain
// to about one tick per RO_CPT_NOM board clocks at the rated board clock, brought into the clock domain by a
// two-flop synchronizer and an edge detector. Its frequency does not depend on the board's clock pin. PHYSICAL
// ASSUMPTION: after trim at test, the oscillator's frequency stays within the monitor's window over the die's rated
// voltage and temperature (a trimmed ring oscillator holds roughly +-10%); a board that raises the supply or cools
// the die can still speed it up, which the window bounds only as far as the board clock follows, so supply and
// temperature monitors are needed for a bound that holds against those (not included).
// The divider, synchronizer and edge detector are real RTL; only the oscillator cell is a model (below).
module ergo_ring_osc_macro #(parameter int DIV_BITS = 5, parameter int MODEL_HALF = 1) (
    input logic clk, rst_n, output logic tick
);
    logic osc;
    ergo_ro_cell #(.MODEL_HALF(MODEL_HALF)) ro_cell(.model_clk(clk), .osc);
    logic [DIV_BITS-1:0] div_q;                 // the oscillator's own clock domain
    always_ff @(posedge osc or negedge rst_n)
        if (!rst_n) div_q <= '0;
        else div_q <= div_q + 1'b1;
    (* keep = "true", dont_touch = "true" *) logic [2:0] sync_q;   // two synchronizer flops and the edge register
    always_ff @(posedge clk)
        if (!rst_n) sync_q <= '0;
        else sync_q <= {sync_q[1:0], div_q[DIV_BITS-1]};
    assign tick = rst_n && sync_q[1] && !sync_q[2];
endmodule

// The ring-oscillator cell. In silicon: a hard macro (an odd ring of inverters with a trim), free-running, no
// input but power. SIMULATION MODEL: a square wave of 2 x MODEL_HALF board clocks, timed from model_clk only
// because a cycle simulator has no other time base (the real cell does not see the board clock); with
// DIV_BITS = 5 and MODEL_HALF = 1 the macro ticks once per 64 board clocks, the nominal ratio.
module ergo_ro_cell #(parameter int MODEL_HALF = 1) (input logic model_clk, output logic osc);
    logic [15:0] h_q = '0;
    logic o_q = 1'b0;
    always_ff @(posedge model_clk)
        if (h_q + 16'd1 >= 16'(MODEL_HALF)) begin h_q <= '0; o_q <= !o_q; end
        else h_q <= h_q + 16'd1;
    assign osc = o_q;
endmodule

// FPGA/SIMULATION EMULATION ONLY (LABELLED EMULATION): the oscillator modelled as a divider of the board clock with
// a period register the bench may write (per_q) to model a board clock that runs faster or slower than the
// oscillator. Its ticks track the board clock, so on an FPGA it bounds nothing; it is here to exercise the monitor,
// the limiter and the lease on the reference.
module ergo_ring_osc_emu #(parameter int PERIOD = 64) (input logic clk, rst_n, output logic tick);
    logic [31:0] per_q = 32'(PERIOD);          // written only by the bench (VPI)
    logic [31:0] cnt_q;
    always_ff @(posedge clk)
        if (!rst_n) cnt_q <= '0;
        else if (cnt_q + 32'd1 >= per_q) cnt_q <= '0;
        else cnt_q <= cnt_q + 32'd1;
    assign tick = rst_n && cnt_q + 32'd1 >= per_q;
endmodule

// ---- one entropy unit for two users ----
// The hardened link_entropy_die, unchanged, behind an arbiter. When no command is in progress the unit listens to
// the user that requests; if both do, to the one that did not own the last command (no user waits
// for more than one command of the other); the owner is held from the accepted command until its done,
// a clear that reaches it, or a fault. Only the owner sees ready, done and the word (every word goes to exactly one
// user, once); both see the fault. In emulation the seed material and label are the listened-to user's.
// Clears: each user keeps its own clear, as when each had its own unit.
//   clear_a (the link's, flush) clears the unit and both users' commands.
//   clear_b (the lease's, wipe_any) aborts only B's command: if B owns the unit, the command runs to its done in the
//   unit and its done and word go to nobody (drop_q); A's command and the unit's seed are untouched. (The unit's
//   DRBG state is kept until clear_a. Its
//   update after every output means a kept state does not give back earlier outputs.)
// No done or word reaches a user in a clock where that user's clear is high (the unit
// can raise done in its clear clock, with the word zeroed).
// The DRBG state is shared: in emulation each user's outputs depend on the other user's earlier commands.
// busy_q, own_q and drop_q are single registers: an upset in them can stall a user (the link's timeout then faults
// it; the lease waits until the board drops live) or drop a word. An upset in own_q during a command puts that
// command's done and word on the other user's port for one clock; that user has no command accepted then and does
// not take it (both users act on a done only while waiting for one), so the word is lost, not used twice.
module ergo_entropy_share #(parameter bit EMULATION = 1) (
    input  logic clk, rst_n, clear_a, clear_b,
    input  logic a_valid, a_gen, output logic a_ready, a_done, output logic [255:0] a_word,
    input  logic [255:0] a_material, a_label,
    input  logic b_valid, b_gen, output logic b_ready, b_done, output logic [255:0] b_word,
    input  logic [255:0] b_material, b_label,
    output logic seeded, fault
);
    logic s_ready, s_done;
    logic [255:0] s_word;
    (* keep = "true", dont_touch = "true" *) logic busy_q, own_q, drop_q;  // a command in progress; its owner (1 = B); B's aborted
    wire clr_b = clear_a || clear_b;
    // when both request, the one that did not own the last command (own_q is kept after its done): neither waits for
    // more than one command of the other
    wire sel = busy_q ? own_q : (a_valid && b_valid && !clr_b) ? !own_q : !a_valid;
    wire s_valid = !busy_q && !clear_a && (sel ? b_valid && !clr_b : a_valid);
    always_ff @(posedge clk)
        if (!rst_n || clear_a || fault) begin busy_q <= 1'b0; own_q <= 1'b0; drop_q <= 1'b0; end
        else if (s_valid && s_ready) begin busy_q <= 1'b1; own_q <= sel; drop_q <= 1'b0; end
        else if (s_done) begin busy_q <= 1'b0; drop_q <= 1'b0; end
        else if (clear_b && busy_q && own_q) drop_q <= 1'b1;
    link_entropy_die #(.EMULATION(EMULATION)) unit(.clk, .rst_n, .clear(clear_a), .cmd_valid(s_valid), .cmd_gen(sel ? b_gen : a_gen),
        .cmd_ready(s_ready), .emu_material(sel ? b_material : a_material), .emu_label(sel ? b_label : a_label),
        .done(s_done), .out_word(s_word), .seeded, .fault);
    assign a_ready = !busy_q && !sel && s_ready && !clear_a;
    assign b_ready = !busy_q && sel && s_ready && !clr_b;
    assign a_done = s_done && busy_q && !own_q && !clear_a;
    assign b_done = s_done && busy_q && own_q && !drop_q && !clr_b;
    assign a_word = a_done ? s_word : '0;
    assign b_word = b_done ? s_word : '0;
endmodule
