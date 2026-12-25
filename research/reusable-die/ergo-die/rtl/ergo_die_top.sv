// Ergo MoE die top: the whole die in one module.
//
//   ergo_controls    the controls (CONTROLS.md):
//                    operating permission and revocation, zeroize, AWIC root admission, weight-key gate, link key
//                    agreement and the die-link frames (gather_rank), token egress gate
//   ergo_gather_seq  the die-link collective sequencer: every all-gather of the step (norm partials, vectors,
//                    router scores, head candidates), each under its own (layer, stage) nonce
//   ergo_die_dp      the datapath: streaming core with every lane behind the AES-256-GCM page opener, the K/V
//                    path with its writer and the attention unit, the vector path
//
// Wiring, as CONTROLS.md section 2 says:
//   go            = board go && the run token pair (run_enable && !run_enable_n: live, no fault, no flush, admitted,
//                   keyed, linked, leased). Each consumer of a pair has its own AND of the two rails.
//   permit        = the dp_permit pair: run_enable without the same clock's fault term, which drops one clock after a
//                   fault. The K/V context's fault is gated by its permit, so run_enable here
//                   would be a combinational loop (run_enable -> permit -> K/V fault -> die_fault -> run_enable);
//                   like the link frames' clear (gx_en_q), it follows one clock late
//   wipe          = zeroize: lanes sweep their rings; sequencer, consumer, K/V path, attention and the vector
//                   path are held in reset
//   lane keys     = lane_session_n, lane_key_valid, lane_key from the weight-key gate; key_ready of every lane back
//   page_base     = {link_rank, lane} << 22: the rank bound at link bring-up, never a separate strap
//   lane_fault    = each lane's fault -> revocation port_error
//   die_fault     = the datapath's fault (attention, K/V record or fence, token id out of range, a numeric unit
//                   out of range, a non-finite weight) or a refused die-link request
//   erase_done_in = the AND of every sweep, two lines
//   tok_in        = the token reduced from the eight dies' head candidates; token_valid / token_out leave only
//                   through ergo_controls' gate
//   schedule      = a ROM (SCHED_FILE; a mask ROM in the ASIC). No pin reaches cfg_we.
//   tok_id        = the next step's token id from the board (prompt or the released token)
//   ses_generation = not read. The die counts its own session generation (link_session_gen.sv); the sequencer
//                   refuses a (generation, position, layer, stage) that does not advance, so no nonce is used twice
//   ctx_full      = the session has reached min(loaded limit, CTX_MAX, the layout's global K/V capacity): no token
//                   is taken at that position, nothing of it is started, no fault is raised and no key is dropped
//   kv_ctx_full   = the K/V path refused a region or newest record at a position >= its CTX_MAX (the user's history
//                   is full); it falls when the user is dropped or bound again. Not a fault.
//
// The memory: the lanes' read requests, and one write bus (kv_wr_*) that is fenced to [KV_LO, KV_HI) at build
// time. There is no other signal from this module to the memory.
//
// Permission, pins, rate limit and fault count (CONTROLS.md section 4):
//   run_enable, zeroize (pins) = registers that change at most once per session each way. run_enable rises at
//                   the fixed clock PIN_RUN_AT + 2 after rst_n and live rose, unless the session has ended (the die
//                   must be admitted, keyed, linked and leased at clock PIN_RUN_AT, else the session ends); zeroize
//                   falls at PIN_ERASE_AT + 2, unless the session has ended (the wipe must have ended on both sides
//                   at clock PIN_ERASE_AT, else the session ends); both return to off when the session ends. A DENY
//                   (permit) pauses the die without changing them. The die's own pairs and wipe are internal
//                   (run_en_i, wipe_i).
//   fault_out     = the ONE fault line of the die: "the session has ended" (a fault, stop,
//                   back-off, a lease that ran out, not ready at PIN_RUN_AT or not erased at PIN_ERASE_AT; the board
//                   cannot tell which). The per-lane fault lines (lane_faults, open_faults, lane_fault_rx),
//                   the datapath's fault breakdown (kv_fault, attn_err, num_err, core_fault, link_fault) and the
//                   controls' permit, revoked, die_error, fault and adm_error are internal signals;
//                   benches read them by hierarchical name, the board can't.
//   lp_*          = the lease port (ergo_live_permit, protocol ERGO-LIVE-v1): the challenge and lease number out,
//                   the authority's tag in. `live` can only deny.
//   TOKEN_MIN_CLOCKS = the token rate limiter's interval, fixed at build time; 71,000 +
//                   24,500 clocks per layer in the simulation build. No token leaves sooner after the one before.
module ergo_die_top import qwen_card_shape::*; #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 68,               // 68 beats = 4,352 B
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 48,
    parameter int BF_FORM    = 2,              // BF16 lane rounding (ergo_lane_mac): 2 = two-stage half up
    parameter int DW         = 8,
    parameter int AP         = 16,
    parameter int ACH        = 8,
    parameter int MAXCTX     = 131072,         // the attention store's depth in positions (a power of two, >= CTX_MAX)
    parameter int WIN        = 512,
    parameter int LAYERS     = 64,
    parameter int CTX_MAX    = 131072,         // the build's context limit, at most 1,048,576
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter int VW         = 16,
    parameter     LUT        = "sigmoid_q32.hex",
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int VOCAB      = 262144,
    // Unbound until the build supplies the Ergo model and layout commitments.
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    parameter int LINK_EMULATION = -1,
    parameter int LINK_POSITION  = -1,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = MODEL,
    parameter int LINK_MAX_WORDS   = 64,
    // die-link units (ergo_controls LINK_UNITS; DESIGN.md): the Ergo die is built with 16, the default here. Every die on a ring must have the same count;
    // sim/die_top_ring3.sv passes its own LINK_UNITS to this top and to its peer stubs.
    parameter int LINK_UNITS       = 16,
    // the share binding (rtl/link_share_bind.sv): one more link unit, the commit unit, and every
    // collective verified against its origins' commitments before `done`. 1 on the die; 0 is the link without it.
    parameter bit LINK_BIND        = 1'b1,
    // the binding's check during the exchange (rtl/link_share_bind_ov.sv; ergo_gather_seq OVERLAP), 1 on the
    // die; 0 is the serial check after the seventh phase (rtl/link_share_bind.sv), the same check at a higher cost.
    parameter bit LINK_OVERLAP     = 1'b1,
    parameter int LINK_NU          = LINK_UNITS + (LINK_BIND ? 1 : 0),          // derived: endpoint units
    parameter int LINK_UB          = LINK_NU > 1 ? $clog2(LINK_NU) : 1,         // derived: unit tag bits (5 for 16 + 1)
    parameter     SCHED_FILE       = "sched.hex",
    parameter int SCHED_WORDS      = 159,
    // the page check (ergo_die_dp's parameters of the same names; the defaults are the protective settings): every weight
    // page against the admitted roots, LAYOUT bound to the loaded schedule and to these switches. EXPERT_HIDE = 0:
    // the fixed expert fetch pattern (EXPERT_HIDE = 2) is not protective as built (ergo_die.sv's header). Binding: with LAYOUT_BIND = 1 every switch below is in LAYOUT's header
    // (ergo_layout_bind.sv), so a die built with other values needs another LAYOUT and so derives another lane key;
    // BUILD_WORD (bit 0 = ROOT_CHECK off, bit 1 = LAYOUT_BIND off, bit 2 = LINK_EMULATION = 1) is in the key
    // derivation itself, so a die built with either check off derives another key whatever LAYOUT it is given.
    // Either way it fails every tag of an image sealed for the protective build. VERIFY_BUFFER (0 = the openers'
    // quarantine arm without G2/G4) is in LAYOUT's header. Bit 2: a build
    // with the published emulation identity and the constant OTP floor of the die link (simulation) derives
    // another lane key, so it cannot open an image sealed for an ASIC build (LINK_EMULATION = 0); test images are
    // sealed with build word 4 (sim/build_top3.sh).
    parameter bit ROOT_CHECK       = 1,
    parameter int ROOT_SPLIT       = -1,
    parameter int ROOT_HI_BASE     = 0,
    parameter int HASH_SHARE       = 1,
    parameter int EXPERT_HIDE      = 0,
    parameter int HIDE_GAP         = 12288,
    parameter bit LAYOUT_BIND      = 1,
    // the rate limiter's interval (never 0 here) and what one lease covers
    parameter longint TOKEN_MIN_CLOCKS = 64'd71000 + 64'd24500 * LAYERS,
    parameter longint LEASE_TOKENS     = 64'd1048576,
    parameter longint LEASE_CLOCKS     = 64'd1099511627776,
    // the clocks of the live session at which the wipe must have ended and the die must be up (the
    // board's zeroize and run_enable pins change only after them); ergo_controls explains the defaults
    parameter longint PIN_ERASE_AT     = 64'd16384,
    parameter longint PIN_RUN_AT       = 64'd4194304
)(
    input  logic clk, rst_n,
    // board: permission, bring-up, token
    input  logic live, go,
    output logic run_enable, zeroize, erased, erased_b,
    output logic fault_out,                      // the one fault line
    output logic lp_chal_valid, output logic [255:0] lp_chal, output logic [31:0] lp_lease_no, output logic lp_ready,
    input  logic lp_valid, input logic [255:0] lp_tag,
    input  logic adm_data_valid, output logic adm_data_ready,
    input  logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_busy,
    input  logic adm_read_valid, output logic adm_read_ready, input logic [31:0] adm_read_index,
    output logic adm_root_valid, output logic [255:0] adm_root_data, output logic [31:0] adm_root_block,
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey,
    input  logic [255:0] wkey_salt,             // the image's salt, offered with wkey
    output logic keyed,
    output logic token_valid, input logic token_ready, output logic [17:0] token_out,
    input  logic [255:0] kv_emulation_seed,
    input  logic [31:0] ses_generation,
    // die link
    input  logic link_bind_valid, output logic link_bind_ready, input logic [RANK_BITS-1:0] link_bind_rank,
    input  logic [255:0] link_emu_material,
    output logic linked, link_busy,
    output logic [RANK_BITS-1:0] link_rank,
    output logic [1:0] link_tx_valid, input logic [1:0] link_tx_ready, output logic [1:0][255:0] link_tx_data,
    input  logic [1:0] link_rx_valid, output logic [1:0] link_rx_ready, input logic [1:0][255:0] link_rx_data,
    output logic [1:0][LINK_UB-1:0] link_tx_unit, input logic [1:0][LINK_UB-1:0] link_rx_unit,   // flit unit tags
    output logic col_prepared, input logic col_commit,          // optional commit barrier (tie col_commit high without one)
    output logic        sched_done,
    // the next step's token id
    input  logic        tok_we,
    input  logic [31:0] tok_id,
    // HBM read ports: requests out, sealed beats in
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // the one write bus: K/V records, inside [KV_LO, KV_HI)
    output logic kv_wr_valid, input logic kv_wr_ready,
    output logic [6:0] kv_wr_lane, output logic [31:0] kv_wr_addr, output logic [511:0] kv_wr_data, output logic kv_wr_last,
    input  logic kv_wr_ack_valid, kv_wr_ack_error, output logic kv_wr_ack_ready,
    // observation
    output logic        desc_done, run_done, starved, ctx_full, kv_ctx_full,
    output logic [31:0] done_idx,
    output logic [4:0]  done_role,
    output logic [5:0]  vec_pc,
    output logic [7:0]  vec_layer
);
    // the page check, observation only, not a port (there is one fault line): {layout_bad,
    // layout_ok, hide_fault, hide_cause[4:0], root_table_ok, root_fault, root_cause[5:0]}. The fault bits reach the
    // board through dp_fault_d (dp_fault, which also has the numeric errors, goes to an unused wire here: those reach
    // ergo_controls as num_fault); benches read this by hierarchical name (sim/die_top_ring3.sv).
    /* verilator lint_off UNUSEDSIGNAL */
    logic [15:0] prot_status;
    /* verilator lint_on UNUSEDSIGNAL */
    localparam logic [31:0] BUILD_WORD = {29'd0, LINK_EMULATION == 1, !LAYOUT_BIND, !ROOT_CHECK};   // 0 on the protective ASIC build
    logic adm_block_ok;
    if (TOKEN_MIN_CLOCKS < 1) begin: bad_rate $fatal(1, "ergo_die_top: TOKEN_MIN_CLOCKS must be at least 1"); end
    // fault detail that doesn't leave the die
    /* verilator lint_off UNUSEDSIGNAL */
    logic permit, revoked, die_error, fault, adm_error;
    logic [N_LANES-1:0] lane_faults, open_faults, lane_fault_rx;
    logic kv_fault, attn_err, num_err, core_fault, link_fault, kv_logic_fault;
    // classify a simultaneous datapath/link event exactly once.
    wire fault_l = attn_err || num_err || kv_logic_fault;
    logic fc_stopped, fc_backoff;
    logic [7:0] fc_l_count, fc_d_count;
    /* verilator lint_on UNUSEDSIGNAL */
    logic run_enable_n, dp_permit_n;         // the false rails of the two pairs
    // the board's run_enable and zeroize pins come from session-sticky registers only
    // (ergo_controls run_enable_q, zeroize_q); the pairs and the wipe the die uses inside are run_en_i and wipe_i.
    // (those pins and fault_out read one session-ended register and the public session clock.)
    logic run_en_i, wipe_i;
    logic lane_session_n, lane_key_valid;
    logic [255:0] lane_key;
    logic [N_LANES-1:0] lane_key_ready;
    logic [1:0] erase_done;
    logic dp_fault_d, tok_in_valid, tok_in_ready;
    /* verilator lint_off UNUSEDSIGNAL */
    logic dp_fault_all;                      // ergo_die_dp's dp_fault (with the numeric errors): not used here
    /* verilator lint_on UNUSEDSIGNAL */
    logic dp_permit;                         // ergo_controls -> the datapath's permit (header)
    logic [17:0] tok_in;
    // die link
    logic gx_clear, gx_loading;
    logic [LINK_NU-1:0] gx_phase_start, gx_output_enable, gx_tx_hold;
    logic [RANK_BITS-1:0] gx_phase, gx_read_origin;
    logic [15:0] gx_generation, gx_generation_high, gx_position;
    logic [31:0] gx_link_sequence;
    logic [7:0] gx_layer_id, gx_stage_id;
    logic [6:0] gx_half_words;
    logic [LINK_NU-1:0][1:0] gx_local_valid, gx_local_ready, gx_filled, gx_phase_done, gx_fault;
    logic [LINK_NU-1:0][1:0][255:0] gx_local_data, gx_result_data;
    logic [5:0] gx_read_index;
    logic g_req_valid, g_req_ready, g_done, g_busy;
    logic [7:0] g_req_layer, g_req_stage, g_req_words;
    logic [19:0] g_req_position;
    // The position is 20 bits; the link's descriptor has a 15-bit position (its bit 15 selects the frame kind) and
    // a 32-bit generation. The position's upper five bits ride in the generation's low five, under 27 bits of the
    // die's session generation: {generation, position, layer} still only ever advances inside a session, which
    // is what the sequencer's refusal needs, and every (session, position) has its own traffic nonce.
    // the session generation has a source on the die (link_session_gen.sv): 0 with new link masters,
    // one higher whenever the die's own requests go back to an earlier {position, layer}. Nothing reads the
    // board's ses_generation port.
    logic [26:0] die_generation;
    link_session_gen #(.GW(27), .OW(28)) sgen (.clk, .rst_n, .linked, .take(g_req_valid && g_req_ready),
                                               .order({g_req_position, g_req_layer}), .generation(die_generation));
    wire [31:0] link_generation = {die_generation, g_req_position[19:15]};
    wire [15:0] link_position = {1'b0, g_req_position[14:0]};
    wire unused_gen = ^ses_generation;
    // the token the datapath's embedding lookup reads, for the share binding
    logic dp_tok_use, dp_tok_use_last;
    logic [31:0] dp_tok_use_id;
    /* verilator lint_off UNUSEDSIGNAL */
    logic [255:0] link_chain;                // observation: the die's link transcript
    /* verilator lint_on UNUSEDSIGNAL */
    logic [6:0] g_ld_idx, g_rd_idx, g_rd_half;
    logic [255:0] g_ld_data, g_rd_data, g_rd_data_b;
    logic [2:0] g_rd_origin;
    logic kv_key_valid;
    logic [255:0] kv_record_key;
    // An address leaves the die only with its request: an idle lane shows zero, not the table entry
    // of an earlier region, a token's embedding page or a routed expert.
    logic [N_LANES*32-1:0] req_addr_raw;
    for (genvar l = 0; l < N_LANES; l++) begin : addr_mask
        assign req_addr[32*l +: 32] = req_valid[l] ? req_addr_raw[32*l +: 32] : 32'd0;
    end
    logic [3:0] attn_phase;
    logic kv_idle, q_valid_o;
    logic [4:0] q_role_o;

    ergo_controls #(.N_LANES(N_LANES), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .LINK_EMULATION(LINK_EMULATION),
                    .LINK_POSITION(LINK_POSITION), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
                    .DIGEST_FILE(DIGEST_FILE), .MODEL_TAG(MODEL_TAG), .LINK_MAX_WORDS(LINK_MAX_WORDS),
                    .LINK_UNITS(LINK_UNITS), .LINK_BIND(LINK_BIND), .MODEL(MODEL), .LAYOUT(LAYOUT), .BUILD_WORD(BUILD_WORD), .TOKEN_MIN_CLOCKS(TOKEN_MIN_CLOCKS),
                    .LEASE_TOKENS(LEASE_TOKENS), .LEASE_CLOCKS(LEASE_CLOCKS), .PIN_ERASE_AT(PIN_ERASE_AT), .PIN_RUN_AT(PIN_RUN_AT)) ctl (
        .clk, .rst_n, .live, .die_fault((dp_fault_d || link_fault) && !fault_l), .num_fault(fault_l), .lane_fault(lane_faults), .erase_done_in(erase_done),
        .run_enable(run_en_i), .dp_permit, .zeroize(wipe_i), .erased, .erased_b, .permit, .revoked, .die_error, .fault,
        .run_enable_n, .dp_permit_n, .fault_out, .run_enable_q(run_enable), .zeroize_q(zeroize), .lp_chal_valid, .lp_chal, .lp_lease_no, .lp_ready, .lp_valid, .lp_tag,
        .fc_stopped, .fc_backoff, .fc_l_count, .fc_d_count,
        .adm_data_valid, .adm_data_ready, .adm_data, .adm_data_last, .admitted, .adm_busy, .adm_error, .adm_block_ok,
        .adm_read_valid, .adm_read_ready, .adm_read_index, .adm_root_valid, .adm_root_data, .adm_root_block,
        .wkey_valid, .wkey_ready, .wkey, .wkey_salt, .keyed, .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready,
        .tok_in_valid, .tok_in, .tok_in_ready, .token_valid, .token_ready, .token_out,
        .kv_emulation_seed, .kv_key_valid, .kv_record_key,
        .link_bind_valid, .link_bind_ready, .link_bind_rank, .link_emu_material, .linked, .link_busy, .link_rank,
        .link_tx_valid, .link_tx_ready, .link_tx_data, .link_rx_valid, .link_rx_ready, .link_rx_data,
        .link_tx_unit, .link_rx_unit, .gx_tx_hold,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);

    ergo_gather_seq #(.MAX_WORDS(LINK_MAX_WORDS), .STAGES(32), .UNITS(LINK_UNITS), .BIND(LINK_BIND), .OVERLAP(LINK_OVERLAP)) gseq (
        // the run pair, with two rails: run_en_i (side A) and run_enable_n
        .clk, .rst_n, .run_enable(run_en_i), .run_enable_n(run_enable_n), .linked, .ses_generation(link_generation),
        // the share binding clears its token record on the datapath's wipe (wipe_i, the dp's .wipe; the
        // zeroize pin is a session-sticky copy for the board)
        .link_rank, .bind_tok_valid(dp_tok_use), .bind_tok_data(dp_tok_use_id), .bind_tok_last(dp_tok_use_last),
        .bind_tok_clear(wipe_i), .bind_chain(link_chain), .gx_tx_hold,
        .req_valid(g_req_valid), .req_ready(g_req_ready), .req_layer(g_req_layer), .req_stage(g_req_stage),
        .req_words(g_req_words), .req_position(link_position), .ld_idx(g_ld_idx), .ld_data(g_ld_data),
        .busy(g_busy), .done(g_done), .rd_release(1'b0), .rd_origin(RANK_BITS'(g_rd_origin)), .rd_idx(g_rd_idx),
        .rd_data(g_rd_data), .rd_data_b(g_rd_data_b), .rd_half(g_rd_half), .fault(link_fault),
        .col_prepared, .col_commit,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);

    ergo_die_dp #(.N_LANES(N_LANES), .BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
                  .ACC_BITS(ACC_BITS), .BF_FORM(BF_FORM), .DW(DW), .OPENER(1'b1), .VERIFY_BUFFER(VERIFY_BUFFER), .RXQ(RXQ),
                  .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .MODEL(MODEL), .LAYOUT(LAYOUT), .AP(AP), .ACH(ACH), .MAXCTX(MAXCTX),
                  .WIN(WIN), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX), .KV_LO(KV_LO), .KV_HI(KV_HI),
                  .EXP_ROM_FILE(EXP_ROM_FILE), .VW(VW), .LUT(LUT), .VOCAB(VOCAB), .SCHED_FILE(SCHED_FILE),
                  .SCHED_WORDS(SCHED_WORDS), .EXPERT_HIDE(EXPERT_HIDE), .HIDE_GAP(HIDE_GAP), .ROOT_CHECK(ROOT_CHECK),
                  .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_SPLIT(ROOT_SPLIT),
                  .ROOT_HI_BASE(ROOT_HI_BASE), .HASH_SHARE(HASH_SHARE),
                  .LAYOUT_BIND(LAYOUT_BIND)) dp (
        .clk, .rst_n,
        // The go and permit pairs carried as two rails to their points of use (ergo_rail_pair in
        // ergo_die.sv), with own false rails: run_en_i / run_enable_n and dp_permit / dp_permit_n.
        .go(go && run_en_i), .go_n(!go || run_enable_n), .permit(dp_permit), .permit_n(dp_permit_n), .wipe(wipe_i),
        .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready, .link_rank(3'(link_rank)),
        .kv_emulation_seed, .erase_done, .lane_faults, .open_faults, .lane_fault_rx, .dp_fault(dp_fault_all), .dp_fault_d, .kv_logic_fault, .sched_done,
        .tok_we, .tok_id, .req_valid, .req_tag, .req_addr(req_addr_raw), .rsp_valid, .rsp_tag, .rsp_data,
        .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last,
        .kv_wr_ack_valid, .kv_wr_ack_error, .kv_wr_ack_ready,
        .g_req_valid, .g_req_ready, .g_req_layer, .g_req_stage, .g_req_words, .g_req_position,
        .g_ld_idx, .g_ld_data, .g_done, .g_rd_origin, .g_rd_idx, .g_rd_data, .g_rd_data_b,
        .tok_valid(tok_in_valid), .tok_ready(tok_in_ready), .tok(tok_in),
        .tok_use(dp_tok_use), .tok_use_last(dp_tok_use_last), .tok_use_id(dp_tok_use_id),
        .desc_done, .run_done, .starved, .ctx_full, .kv_ctx_full_o(kv_ctx_full), .done_idx, .done_role, .q_valid_o, .q_role_o, .vec_pc, .vec_layer, .attn_phase,
        .kv_fault, .attn_err, .num_err, .core_fault, .kv_idle,
        // The page check takes the beats the verifier accepted (its handshake) but counts a block only on the
        // verifier's verdict for it (adm_block_ok, the verifier's `verified`): a block
        // without a verdict is never used. A bad block is also an adm_error (a die fault) and admission stops.
        // If the verifier is ever changed to retry a bad block, ergo_page_check's per-block beat count turns the
        // retry into a fault (a denial of service), not a bypass, unless the check is changed with it.
        .root_load_valid(adm_data_valid && adm_data_ready), .root_load_data(adm_data), .root_block_ok(adm_block_ok),
        .root_admitted(admitted),
        .root_table_ok(prot_status[7]), .root_fault(prot_status[6]), .root_cause(prot_status[5:0]),
        .hide_fault(prot_status[13]), .hide_cause(prot_status[12:8]), .layout_ok(prot_status[14]), .layout_bad(prot_status[15]));
    // The K/V record key of ergo_controls is not used: ergo_kv_path derives its own inside ergo_kv_ctx and the key
    // never leaves that module.
    wire unused_top = ^{kv_key_valid, kv_record_key, g_busy, g_rd_half, attn_phase, kv_idle, q_valid_o, q_role_o};
endmodule
