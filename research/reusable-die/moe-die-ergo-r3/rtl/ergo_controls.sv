// ergo_controls: the inference-only controls of the Ergo MoE die, revision 2 (revision 2).
//
// Every control here is a module of the single-fault-hardened tree k3-lka1-z2s-fh (r4), instantiated UNCHANGED from
// the byte-identical copies in ../copied/hardened/ (hardened-SHA256SUMS). The glue between them repeats, line for
// line where it can, what qwen_compute_die.sv and card_rank_shape.sv (k3-lka1-z2s-fh) do around the same modules;
// CONTROLS.md lists each place where it differs (deltas C1-C14) and why the streaming die forces it.
//
//   hardened module                     role here
//   qwen_rank_revocation (BANKS=N_LANES) operating permission: live pin, lane (port) faults, die fault -> permit,
//                                        revoked, port_session_end (as card_rank_shape.sv)
//   qwen_zeroize_hold x2                 the flush and its two erase-complete lines (qwen_compute_die D1-D3)
//   awic_root_block_verifier             admission: each root block of this die's pages is hashed (SHA-256) and
//   + awic_root_digest_rom                compared with the build-time digest ROM before the die counts as
//   + qwen_sha256_pipeline                admitted (as raw_bank.sv wires the verifier and its SHA service)
//   qwen_rank_weight_key_gate            the weight key reaches the lanes' openers once per session, only after
//                                        the erase and (here) admission (card_rank_shape.sv)
//   kv_record_kdf (kv_record_key.sv)     the K/V record key: KDF(entropy) at reset and at every revocation cause
//   + kv_entropy_source                   (rank_authenticated_attention.sv wiring)
//   link_identity, link_entropy_die,     LKA1: per-handshake link keys with both ring neighbours, the linked token
//   link_key_agreement (+ lka_*)          pair (qwen_compute_die D5)
//   gather_rank (gather_lane,            the die-link frames: AES-256-GCM sealed all-gather, session keys derived
//   qwen_peer_gcm_frame)                  from the LKA1 masters, nonces from the schedule (die_exchange.sv wiring)
//
// The token egress gate and run_enable are qwen_compute_die's `allowed` expression (live && !fault), plus the
// admission, weight-key and link conditions that qwen_compute_die enforces through its state machine (bind ->
// LINKING -> READY; pages authenticated against admitted roots), plus !flush.
//
// PORTS (driver in brackets; "die" = the die top, "board" = the board / card controller):
//   clk, rst_n                 [board]  clock; synchronous reset (asynchronous where the hardened module has one)
//   live                       [board]  operating permission pin (card_rank: rank_live). Low = DENY, lease loss or
//                                       CLEAR. Drives qwen_rank_revocation.session_n and the die's clear.
//   die_fault                  [die]    any datapath fault (attention out_error, consumer faults); -> revocation
//                                       arithmetic_error through `fault`
//   lane_fault[N_LANES]        [die]    each lane's fault (opener, queue, K/V record check, D6) -> revocation
//                                       port_error
//   erase_done_in[1:0]         [die]    the die's sweeps complete (AND of every lane's erase_done and the die's
//                                       SRAM sweeps), two independent lines (qwen_compute_die D4)
//   run_enable                 [here]   the die may stream and compute: live, no fault, no flush, admitted, keyed,
//                                       linked. AND it into the die top's `go`.
//   dp_permit                  [here]   the datapath's permit (ergo_kv_path): run_enable without this clock's
//                                       fault term; a fault drops it one clock later (failed_sticky -> flush).
//                                       The K/V context's fault depends on its permit in the same clock, so
//                                       run_enable there would be a combinational loop that oscillates on any
//                                       K/V fault while the die is otherwise enabled (found by the go_ungated
//                                       die-top control, revision 3)
//   zeroize                    [qwen_zeroize_hold] the flush: clear rings, staging, activation SRAM; hold the
//                                       datapath in clear. At least ZEROIZE_CLOCKS+1 clocks per episode.
//   erased, erased_b           [qwen_zeroize_hold + erase_done_in] erasure complete (two lines)
//   permit, revoked, die_error [qwen_rank_revocation] permit; latched revocation; sticky error (board errors[r])
//   fault                      [here]   this die's fault (qwen_compute_die `fault` terms that exist here)
//   adm_data_*                 [die->awic_root_block_verifier] the root blocks of this die's pages, in block
//                                       order, ROOTS_PER_BLOCK/2 beats each (data_last on the last beat)
//   admitted                   [here, from awic_root_block_verifier.verified] every root block verified this session
//   adm_busy, adm_error        [awic_root_block_verifier] hashing; digest mismatch or protocol error (-> fault)
//   adm_read_*, adm_root_*     [awic_root_block_verifier] read port of the last verified block's roots
//   wkey_valid, wkey, wkey_ready [board <-> qwen_rank_weight_key_gate] weight key provisioning (fresh-valid rule)
//   keyed                      [qwen_rank_weight_key_gate] the key was taken this session
//   lane_session_n             [qwen_rank_revocation] each opener's session_n (rst_n && !port_session_end)
//   lane_key_valid, lane_key   [qwen_rank_weight_key_gate] the key take, broadcast to every opener
//   lane_key_ready[N_LANES]    [lanes]  each opener's key_ready (ANDed: all_banks_ready)
//   tok_in_valid, tok_in       [die]    the head's argmax token for this step
//   tok_in_ready               [here]   the board took it (token_ready while the gate is open)
//   token_valid, token_out     [here]   released token to the board: only while run_enable
//   token_ready                [board]
//   kv_emulation_seed          [board]  FPGA/SIMULATION EMULATION ONLY (kv_entropy_source); the ASIC uses its TRNG
//   kv_key_valid, kv_record_key [kv_record_kdf] the K/V record key for the K/V record unit; zero unless valid
//                                       and not flushing. Rotated at reset and at every revocation cause.
//   link_bind_valid/ready, link_bind_rank [board] bind this die to its ring rank; starts LKA1
//   link_emu_material          [board]  FPGA/SIMULATION EMULATION ONLY (bind_peer_key in qwen_compute_die)
//   linked, link_busy          [link_key_agreement] linked = the D5 token pair says linked
//   link_rank                  [here]   the rank taken at bind; the die top derives page_base from it (C3, C14)
//   link_tx_*, link_rx_*       [link_key_agreement while linking, then gather_rank] the two die-link lanes
//                                       (lane 0 to rank+1, lane 1 to rank-1), 256 bits per flit
//   gx_*                       [die <-> gather_rank] the all-gather endpoint (ports of gather_rank.sv; the
//                                       masters stay inside this module)
module ergo_controls import qwen_card_shape::*; #(
    parameter int N_LANES        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int LINK_EMULATION = -1,           // 1 FPGA/simulation (published identity), 0 ASIC (OTP, TRNG)
    parameter int LINK_POSITION  = -1,           // physical ring position (emulation identity)
    // admission: this die's page roots, in blocks of ROOTS_PER_BLOCK, checked against DIGEST_FILE (an immutable
    // ROM in the ASIC) under MODEL_TAG. Placeholders: the Ergo values come from the sealing tool (CONTROLS.md).
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    parameter int LINK_MAX_WORDS   = 64,         // 32 B words per origin and direction, over all link units
    // Link units (revision 3, the die link's rate): LINK_UNITS hardened gather_rank endpoints side by side, each with
    // MAX_WORDS = LINK_MAX_WORDS / LINK_UNITS, on one physical link per direction (see "LINK UNITS" below).
    // 1 = revision 2's single endpoint, cycle for cycle (the default, so every earlier test builds unchanged).
    parameter int LINK_UNITS       = 1,
    parameter int LINK_UB          = LINK_UNITS > 1 ? $clog2(LINK_UNITS) : 1   // derived: width of a unit tag
)(
    input  logic clk, rst_n,
    // operating permission and faults
    input  logic live,
    input  logic die_fault,
    input  logic [N_LANES-1:0] lane_fault,
    input  logic [1:0] erase_done_in,
    output logic run_enable, zeroize, erased, erased_b,
    output logic dp_permit,
    output logic permit, revoked, die_error, fault,
    // admission
    input  logic adm_data_valid, output logic adm_data_ready,
    input  logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_busy, adm_error,
    input  logic adm_read_valid, output logic adm_read_ready, input logic [31:0] adm_read_index,
    output logic adm_root_valid, output logic [255:0] adm_root_data, output logic [31:0] adm_root_block,
    // weight key
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey,
    output logic keyed,
    output logic lane_session_n, lane_key_valid, output logic [255:0] lane_key,
    input  logic [N_LANES-1:0] lane_key_ready,
    // token egress
    input  logic tok_in_valid, input logic [17:0] tok_in, output logic tok_in_ready,
    output logic token_valid, input logic token_ready, output logic [17:0] token_out,
    // K/V record key
    input  logic [255:0] kv_emulation_seed,
    output logic kv_key_valid, output logic [255:0] kv_record_key,
    // die link: bind, LKA1, lanes
    input  logic link_bind_valid, output logic link_bind_ready, input logic [RANK_BITS-1:0] link_bind_rank,
    input  logic [255:0] link_emu_material,
    output logic linked, link_busy,
    output logic [RANK_BITS-1:0] link_rank,
    output logic [1:0] link_tx_valid, input logic [1:0] link_tx_ready, output logic [1:0][255:0] link_tx_data,
    input  logic [1:0] link_rx_valid, output logic [1:0] link_rx_ready, input logic [1:0][255:0] link_rx_data,
    // die link: the unit tag of each flit (a sideband beside the 256 bits; 0 and ignored with LINK_UNITS = 1)
    output logic [1:0][LINK_UB-1:0] link_tx_unit, input logic [1:0][LINK_UB-1:0] link_rx_unit,
    // die link: all-gather endpoints (gather_rank), one set of per-unit ports for each link unit
    input  logic gx_clear, gx_loading,
    input  logic [LINK_UNITS-1:0] gx_phase_start, gx_output_enable,   // per unit: a collective may use fewer units
    input  logic [RANK_BITS-1:0] gx_phase,
    input  logic [15:0] gx_generation, gx_generation_high, gx_position,
    input  logic [31:0] gx_link_sequence,
    input  logic [7:0] gx_layer_id, gx_stage_id,
    input  logic [6:0] gx_half_words,
    input  logic [LINK_UNITS-1:0][1:0] gx_local_valid, output logic [LINK_UNITS-1:0][1:0] gx_local_ready, gx_filled,
    input  logic [LINK_UNITS-1:0][1:0][255:0] gx_local_data,
    output logic [LINK_UNITS-1:0][1:0] gx_phase_done, gx_fault,
    input  logic [RANK_BITS-1:0] gx_read_origin, input logic [5:0] gx_read_index,
    output logic [LINK_UNITS-1:0][1:0][255:0] gx_result_data
);
    if (LINK_UNITS < 1 || LINK_UNITS > 16 || (LINK_UNITS & (LINK_UNITS - 1)) != 0 || LINK_MAX_WORDS % LINK_UNITS != 0 ||
        LINK_UB != (LINK_UNITS > 1 ? $clog2(LINK_UNITS) : 1))
        begin: bad_units $fatal(1, "ergo_controls: LINK_UNITS 1, 2, 4, 8 or 16, dividing LINK_MAX_WORDS; leave LINK_UB alone"); end
    if (LINK_EMULATION!=0 && LINK_EMULATION!=1) begin: bad_mode $fatal(1,"ergo_controls: set LINK_EMULATION (1 FPGA emulation, 0 ASIC)"); end
    if (LINK_EMULATION==1 && (LINK_POSITION<0 || LINK_POSITION>=CARD_RANKS)) begin: bad_position $fatal(1,"ergo_controls: set LINK_POSITION"); end
    localparam int ROOT_BLOCKS = (ROOT_PAGES + ROOTS_PER_BLOCK - 1) / ROOTS_PER_BLOCK;

    // ---------------- operating permission (card_rank_shape.sv) ----------------
    logic port_session_end;
    /* verilator lint_off UNUSEDSIGNAL */
    logic halted, group_fence, ent_seeded;   // observed by the card in the hardened tree; not used on this die
    /* verilator lint_on UNUSEDSIGNAL */
    qwen_rank_revocation #(.BANKS(N_LANES)) revocation(.clk, .rst_n, .session_n(live),
        .arithmetic_error(fault), .port_error(lane_fault), .halted, .revoked, .port_session_end, .group_fence,
        .permit, .error(die_error));
    // qwen_compute_die: live = rst_n && !clear && permit, with clear = !rank_live (card_rank_shape.sv)
    wire live_q = rst_n && live && permit;

    // ---------------- flush and erase lines (qwen_compute_die D1-D4) ----------------
    (* keep = "true", dont_touch = "true" *) logic [3:0] failed_sticky;
    always_ff @(posedge clk)
        if (!live_q) failed_sticky <= 4'h0;
        else if (fault) failed_sticky <= 4'hf;
    wire flush_request = !live || !permit || (|failed_sticky);
    logic zeroizing, zeroizing_b;
    qwen_zeroize_hold #(.CLOCKS(ZEROIZE_CLOCKS)) zeroize_hold(.clk, .rst_n, .trigger(flush_request), .hold(zeroizing));
    wire flush = flush_request || zeroizing;
    assign zeroize = flush;
    assign erased = !flush && erase_done_in[0];
    // The second line decides for itself (die-top review M-T4): its own sticky register, set by the same fault and
    // cleared by the same loss of `live`, kept apart from the first in synthesis. A register of one line that fails
    // to set leaves the other line's flush and erase report standing.
    (* keep = "true", dont_touch = "true" *) logic [3:0] failed_sticky_b;
    always_ff @(posedge clk)
        if (!live_q) failed_sticky_b <= 4'h0;
        else if (fault) failed_sticky_b <= 4'hf;
    wire flush_request_b = !live || !permit || (|failed_sticky_b);
    (* keep_hierarchy = "yes", dont_touch = "true" *) qwen_zeroize_hold #(.CLOCKS(ZEROIZE_CLOCKS)) zeroize_hold_b(
        .clk, .rst_n, .trigger(flush_request_b), .hold(zeroizing_b));
    assign erased_b = !(flush_request_b || zeroizing_b) && erase_done_in[1];

    // ---------------- admission (awic_root_block_verifier, as raw_bank.sv wires it) ----------------
    typedef enum logic [2:0] {A_IDLE, A_ROM, A_LOAD, A_WAIT, A_DONE, A_FAIL} adm_t;
    adm_t adm;
    logic [31:0] adm_idx;
    logic [255:0] rom_digest;
    logic v_load_ready, v_verified, v_error;
    logic sha_req_valid, sha_req_ready, sha_rsp_valid, sha_rsp_ready;
    logic [511:0] sha_block;
    logic [255:0] sha_initial, sha_digest;
    logic [15:0] sha_tag, sha_rsp_tag;
    awic_root_digest_rom #(.ENTRIES(ROOT_BLOCKS), .FILE(DIGEST_FILE)) digests(.clk, .index(adm_idx), .digest(rom_digest));
    awic_root_block_verifier #(.PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .MODEL_TAG(MODEL_TAG)) roots(
        .clk, .rst_n, .clear(flush),
        .load_valid(adm == A_LOAD), .load_ready(v_load_ready), .load_block(adm_idx), .expected_digest(rom_digest),
        .data_valid(adm_data_valid), .data_ready(adm_data_ready), .data(adm_data), .data_last(adm_data_last),
        .verified(v_verified), .busy(adm_busy), .error(v_error),
        .read_valid(adm == A_DONE && adm_read_valid), .read_ready(adm_read_ready), .read_index(adm_read_index),
        .root_valid(adm_root_valid), .root_data(adm_root_data), .root_block(adm_root_block),
        .sha_request_valid(sha_req_valid), .sha_request_ready(sha_req_ready), .sha_block, .sha_initial, .sha_tag,
        .sha_response_valid(sha_rsp_valid), .sha_response_ready(sha_rsp_ready), .sha_digest,
        .sha_response_tag(sha_rsp_tag));
    qwen_sha256_pipeline root_sha(.clk, .rst_n, .clear(flush), .in_valid(sha_req_valid), .in_ready(sha_req_ready),
        .block_data(sha_block), .initial_state(sha_initial), .in_tag(sha_tag), .out_valid(sha_rsp_valid),
        .out_ready(sha_rsp_ready), .final_state(sha_digest), .out_tag(sha_rsp_tag),
        /* verilator lint_off PINCONNECTEMPTY */ .busy() /* verilator lint_on PINCONNECTEMPTY */);
    assign adm_error = v_error || adm == A_FAIL;
    assign admitted = adm == A_DONE && v_verified;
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

    // ---------------- weight key (card_rank_shape.sv) ----------------
    qwen_rank_weight_key_gate key_gate(.clk, .session_n(rst_n && !port_session_end),
        .erased(erased && admitted), .erased_b(erased_b && admitted),
        .all_banks_ready(&lane_key_ready), .provision_valid(wkey_valid), .provision_ready(wkey_ready), .keyed);
    assign lane_session_n = rst_n && !port_session_end;
    assign lane_key_valid = wkey_valid && wkey_ready;
    assign lane_key = lane_key_valid ? wkey : '0;

    // ---------------- bind and LKA1 (qwen_compute_die) ----------------
    logic bound;
    logic [RANK_BITS-1:0] bound_rank;
    logic [255:0] peer_key;
    assign link_rank = bound_rank;
    assign link_bind_ready = live_q && !flush && !bound && !fault;
    always_ff @(posedge clk) begin
        if (!live_q || fault) begin bound <= 0; peer_key <= '0; end
        else if (link_bind_valid && link_bind_ready) begin bound <= 1; bound_rank <= link_bind_rank; peer_key <= link_emu_material; end
    end
    logic [7:0] lka_linked_token, lka_linked_token_n;
    logic lka_linked, lka_fault, ent_valid, ent_gen, ent_ready, ent_done, ent_fault;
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
    link_entropy_die #(.EMULATION(LINK_EMULATION==1)) link_entropy(.clk, .rst_n, .clear(flush), .cmd_valid(ent_valid),
        .cmd_gen(ent_gen), .cmd_ready(ent_ready), .emu_material(peer_key), .emu_label(link_entropy_label), .done(ent_done),
        .out_word(ent_word), .seeded(ent_seeded), .fault(ent_fault));
    wire linking = bound && !(lka_linked_token == 8'h3C && lka_linked_token_n == 8'hC3);
    link_key_agreement #(.CARD_RANKS(CARD_RANKS)) link_keys(.clk, .rst_n, .clear(flush),
        .start(link_bind_valid && link_bind_ready), .my_rank(bound_rank),
        .die_id(link_die_id), .static_sk(link_static_sk), .static_pk(link_static_pk),
        .peer_id(link_peer_id), .peer_pk(link_peer_pk), .psk(link_psk),
        .ent_valid, .ent_gen, .ent_ready, .ent_done, .ent_fault, .ent_word,
        .tx_valid(lka_tx_valid), .tx_ready(link_tx_ready), .tx_data(lka_tx_data),
        .rx_valid(linking ? link_rx_valid : 2'b00), .rx_ready(lka_rx_ready), .rx_data(link_rx_data),
        .linked(lka_linked), .linked_token(lka_linked_token), .linked_token_n(lka_linked_token_n), .busy(link_busy),
        .fault(lka_fault), .tx_master(link_tx_master), .rx_master(link_rx_master));
    // D5
    (* keep *) wire lka_token_linked = lka_linked_token == 8'h3C && lka_linked_token_n == 8'hC3;
    (* keep *) wire lka_token_idle = lka_linked_token == 8'h00 && lka_linked_token_n == 8'hFF;
    wire lka_token_bad = !lka_token_linked && !lka_token_idle;
    assign linked = lka_linked && lka_token_linked;

    // ---------------- K/V record key (rank_authenticated_attention.sv) ----------------
    logic kdf_key_valid, kv_entropy_fault;
    logic [255:0] kdf_key;
    kv_record_kdf #(.RANK_BITS(RANK_BITS)) record_key_source(.clk, .rst_n, .rotate(!live_q || (|failed_sticky)),
        .rank(bound_rank), .emulation_seed(kv_emulation_seed), .key_valid(kdf_key_valid), .record_key(kdf_key),
        .entropy_fault(kv_entropy_fault));
    assign kv_key_valid = kdf_key_valid && live_q && !flush;
    assign kv_record_key = kv_key_valid ? kdf_key : '0;

    // ---------------- fault, run enable, token egress (qwen_compute_die `fault`, `allowed`, token_valid) ----------------
    logic [1:0] g_fault;
    assign fault = live_q && ((|failed_sticky) || (|failed_sticky_b) || lka_fault || lka_token_bad || adm_error || kv_entropy_fault ||
                              die_fault || (|g_fault));
    wire allowed = live_q && !fault;
    assign run_enable = allowed && !flush && admitted && keyed && linked;
    wire run_enable_nf = live_q && !flush && admitted && keyed && linked;   // run_enable without the fault term
    assign dp_permit = run_enable_nf;
    assign token_valid = run_enable && tok_in_valid;
    assign token_out = token_valid ? tok_in : '0;
    assign tok_in_ready = run_enable && token_ready;

    // ---------------- die-link frames (gather_rank, as die_exchange.sv instantiates it) ----------------
    // The frames' clear follows run_enable one clock late (gx_en_q): gather_rank's fault is part of `fault`, so a
    // clear taken from run_enable directly would be a combinational loop. Its lane outputs are masked by `allowed`
    // in the same clock (below), and gather_lane clears itself on its own fault.
    logic gx_en_q;
    always_ff @(posedge clk) gx_en_q <= rst_n && run_enable;
    //
    // LINK UNITS (revision 3, the die link's rate). Unit u is a hardened gather_rank, unchanged, with
    // link_sequence = gx_link_sequence with its low LINK_UB bits replaced by u. gather_lane puts link_sequence
    // first in every frame nonce ({link_sequence, position, layer, stage, phase, origin, offset}), so the units'
    // nonces are disjoint under the traffic keys they share (each unit derives the same two traffic keys from the
    // same masters with the same KDF nonce: the same one-word seal, the same output, as every collective already
    // re-derives them). The sequencer gives every unit the same half_words and starts and ends every phase of
    // every unit it uses together; each unit carries its own interleaved slice of the payload. A collective with
    // fewer words per lane than there are units uses only that many units (the others are loaded with nothing,
    // never started and never read; their own half_words check is not reached).
    // Transmit, per direction: a round-robin multiplexer with a REGISTERED selection `sel_q` (review of the design review, M4:
    // no path from one unit's registers through the selection to another unit's tx_ready and its sealer's release).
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
    localparam int UB = LINK_UB;
    logic [LINK_UNITS-1:0][1:0] u_tx_valid, u_tx_ready, u_rx_valid, u_rx_ready, u_fault;
    logic [LINK_UNITS-1:0][1:0][255:0] u_tx_data;
    for (genvar u = 0; u < LINK_UNITS; u++) begin: units
        // the unit's number goes below the sequencer's link_sequence, which is shifted up (review of the design review, L1: a
        // future field in gx_link_sequence is never overwritten; its top UB bits are dropped, and they are 0)
        wire [31:0] lseq = LINK_UNITS == 1 ? gx_link_sequence : {gx_link_sequence[31-UB:0], UB'(u)};
        gather_rank #(.SESSION_KEYS(1), .BOUND_RANK(1), .MAX_WORDS(LINK_MAX_WORDS / LINK_UNITS)) frames(
            .clk, .rst_n, .clear(!gx_en_q || !run_enable_nf || gx_clear),
            .bound_rank, .tx_master(link_tx_master), .rx_master(link_rx_master), .generation(gx_generation),
            .generation_high(gx_generation_high), .position(gx_position), .link_sequence(lseq),
            .layer_id(gx_layer_id), .stage_id(gx_stage_id), .phase(gx_phase), .phase_start(gx_phase_start[u]),
            .loading(gx_loading), .output_enable(gx_output_enable[u]), .half_words(gx_half_words),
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
        wire [UB-1:0] sel = LINK_UNITS == 1 ? '0 : sel_q[d];
        always_comb begin
            sel_nx[d] = sel_q[d];
            if (!(g_tx_valid[d] && !link_tx_ready[d]))      // the offered flit is not left waiting: look further
                for (int k = LINK_UNITS - 1; k >= 1; k--)
                    if (u_tx_valid[UB'(int'(sel_q[d]) + k)][d]) sel_nx[d] = UB'(int'(sel_q[d]) + k);
        end
        always_comb begin
            g_fault[d] = 1'b0;
            for (int u = 0; u < LINK_UNITS; u++) begin
                g_fault[d] = g_fault[d] | u_fault[u][d];
                u_tx_ready[u][d] = link_tx_ready[d] && (LINK_UNITS == 1 || (sel == UB'(u) && u_tx_valid[u][d]));
                u_rx_valid[u][d] = !linking && link_rx_valid[d] && (LINK_UNITS == 1 || link_rx_unit[d] == UB'(u));
            end
        end
        assign g_tx_valid[d] = u_tx_valid[sel][d];
        assign g_tx_data[d] = u_tx_data[sel][d];
        assign g_rx_ready[d] = u_rx_ready[LINK_UNITS == 1 ? 0 : link_rx_unit[d]][d];
        always_ff @(posedge clk)
            if (!rst_n || LINK_UNITS == 1) sel_q[d] <= '0;
            else sel_q[d] <= sel_nx[d];
        assign link_tx_unit[d] = !allowed || linking || !g_tx_valid[d] || LINK_UNITS == 1 ? '0 : sel;
    end
    // While linking, the handshake owns both lanes; afterwards the frames do (qwen_compute_die).
    assign link_tx_valid = !allowed ? '0 : linking ? lka_tx_valid : g_tx_valid;
    assign link_tx_data  = !allowed ? '0 : linking ? lka_tx_data : g_tx_data;
    assign link_rx_ready = !allowed ? '0 : linking ? lka_rx_ready : g_rx_ready;
endmodule
