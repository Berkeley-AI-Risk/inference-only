// ergo_die_dp: the datapath of the Ergo MoE die.
//
// The parts between the inference-only controls and the memory, wired together:
//   ergo_die       the streaming core: token sequencer, region table, consumer, the lanes (page openers and MACs)
//   ergo_kv_path   K/V records: opening, the newest-record bypass, the writer behind its address fence, and the
//                  attention unit
//   ergo_vec       the vector path: norms, gates, Q/K preparation, router, combine, quantizer, code stores, head
// and the build-time schedule ROM, replayed into the core and the vector path after reset and after every zeroize.
// The die top (ergo_die_top.sv) adds ergo_controls and the die-link sequencer; a simulation top can add a test
// link instead. There is no seam port here: activations, queries, routes, row sums and attention outputs stay
// inside. Every dependency between regions is a ready signal (vec_ok, kv_ok); nothing is timed.
//
// The memory sees the lanes' read requests and ONE write bus (kv_wr_*), which ergo_kv_path drives only inside
// [KV_LO, KV_HI): the layout puts every weight region below KV_LO (sim/token_shapes.py).
module ergo_die_dp #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 68,               // 68 beats = 4,352 B
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 48,
    parameter int BF_FORM    = 2,              // BF16 lane rounding (ergo_lane_mac): 2 = two-stage half up
    parameter int DW         = 8,
    parameter logic [31:0] IDX0 = 0,
    parameter bit OPENER     = 1,
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    // Unbound until the build supplies the Ergo model and layout commitments.
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    parameter int AP         = 16,
    parameter int ACH        = 8,
    parameter int MAXCTX     = 131072,          // the attention store's depth in positions (a power of two, >= CTX_MAX)
    parameter int WIN        = 512,
    parameter int LAYERS     = 64,
    parameter int CTX_MAX    = 131072,          // the build's context limit: a session ends cleanly here
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter int VW         = 16,              // channels per clock in the vector path's elementwise engine
    parameter     LUT        = "sigmoid_q32.hex",
    parameter int VOCAB      = 262144,
    parameter     SCHED_FILE = "sched.hex",     // {2'b0, field[4:0], role[4:0], data[31:0]} per line (sim/sched_rom.py)
    parameter int SCHED_WORDS = 159,
    // EXPERT_HIDE, HIDE_GAP: ergo_die's fixed expert fetch pattern (2 = every expert's regions, whatever the
    // route). ROOT_CHECK, ROOT_PAGES, ROOTS_PER_BLOCK, HASH_SHARE: ergo_die's page check against the admitted roots.
    // LAYOUT_BIND = 1: LAYOUT must be the digest of the loaded schedule registers, [KV_LO, KV_HI), CTX_MAX,
    // PAGE_BEATS, N_LANES and the protective switches of this list (rtl/ergo_layout_bind.sv, sim/layout_id.py); `go`
    // is held until the die has recomputed it, the die repeats it while it runs, and a mismatch is a dp_fault. With OPENER = 1 and ROOT_CHECK = 1 the build also stops unless every page index the table
    // covers (two runs: ROOT_SPLIT, ROOT_HI_BASE) lies below the K/V window: no admitted weight page can be in the
    // window the die writes.
    parameter int EXPERT_HIDE     = 0,       // 2 is not protective as built (ergo_die.sv's header)
    parameter int HIDE_GAP        = 12288,
    parameter bit ROOT_CHECK      = 1,
    parameter int ROOT_PAGES      = 134705,
    parameter int ROOTS_PER_BLOCK = 1024,
    parameter int ROOT_SPLIT      = -1,
    parameter int ROOT_HI_BASE    = 0,
    parameter int HASH_SHARE      = 1,
    parameter bit LAYOUT_BIND     = OPENER
)(
    input  logic clk, rst_n,
    input  logic go,                            // board go && run_enable (the true rail)
    input  logic go_n,                          // its false rail: !board go || run_enable_n (pair)
    input  logic permit,                        // ergo_controls dp_permit (the true rail)
    input  logic permit_n,                      // its false rail, dp_permit_n (pair)
    input  logic wipe,                          // ergo_controls zeroize
    input  logic lane_session_n, lane_key_valid,
    input  logic [255:0] lane_key,
    output logic [N_LANES-1:0] lane_key_ready,
    input  logic [2:0] link_rank,
    input  logic [255:0] kv_emulation_seed,
    output logic [1:0] erase_done,
    output logic [N_LANES-1:0] lane_faults, open_faults, lane_fault_rx,
    output logic dp_fault,
    output logic dp_fault_d,                    // external and protocol faults, class D
    output logic kv_logic_fault,                // K/V and response integrity, class L
    output logic sched_done,
    // the next step's token id from the board
    input  logic        tok_we,
    input  logic [31:0] tok_id,
    // HBM read ports
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // the one write bus: K/V records
    output logic kv_wr_valid, input logic kv_wr_ready,
    output logic [6:0] kv_wr_lane, output logic [31:0] kv_wr_addr, output logic [511:0] kv_wr_data, output logic kv_wr_last,
    input  logic kv_wr_ack_valid, kv_wr_ack_error, output logic kv_wr_ack_ready,
    // die link client (ergo_gather_seq)
    output logic        g_req_valid,
    input  logic        g_req_ready,
    output logic [7:0]  g_req_layer, g_req_stage, g_req_words,
    output logic [19:0] g_req_position,
    input  logic [6:0]  g_ld_idx,
    output logic [255:0] g_ld_data,
    input  logic        g_done,
    output logic [2:0]  g_rd_origin,
    output logic [6:0]  g_rd_idx,
    input  logic [255:0] g_rd_data, g_rd_data_b,
    // the token (to ergo_controls' egress gate)
    output logic        tok_valid,
    input  logic        tok_ready,
    output logic [17:0] tok,
    // the token id the token sequencer's embedding lookup reads (ergo_token_seq), for the die link's
    // share binding
    output logic        tok_use, tok_use_last,
    output logic [31:0] tok_use_id,
    // observation
    output logic        desc_done, run_done, starved, ctx_full, kv_ctx_full_o,
    output logic [31:0] done_idx,
    output logic [4:0]  done_role,
    output logic        q_valid_o,
    output logic [4:0]  q_role_o,
    output logic [5:0]  vec_pc,
    output logic [7:0]  vec_layer,
    output logic [3:0]  attn_phase,
    output logic        kv_fault, attn_err, num_err, core_fault, kv_idle,
    // the admission beats for ergo_die's page check, and observation of the page check
    input  logic        root_load_valid,
    input  logic [511:0] root_load_data,
    input  logic        root_block_ok,             // the verifier's verdict on the block being loaded (ergo_controls)
    input  logic        root_admitted,
    output logic        root_table_ok, root_fault,
    output logic [5:0]  root_cause,
    output logic        hide_fault,
    output logic [4:0]  hide_cause,
    output logic        layout_ok, layout_bad
);
    // build-time schedule
    logic [43:0] sched [0:SCHED_WORDS-1];
    initial $readmemh(SCHED_FILE, sched);
    logic [$clog2(SCHED_WORDS+1)-1:0] sp;
    wire srst_n = rst_n && !wipe;
    wire [43:0] sw = sched[sp[$clog2(SCHED_WORDS)-1:0]];
    wire cfg_we = srst_n && !sched_done;
    always_ff @(posedge clk) begin
        if (!srst_n) begin sp <= '0; sched_done <= 0; end
        else if (!sched_done) begin
            sp <= sp + 1'b1;
            if (32'(sp) == SCHED_WORDS - 1) sched_done <= 1;
        end
    end
    wire unused_sw = ^sw[43:42];
    // the loaded schedule registers, the K/V window, the context limit and the switches against LAYOUT
    // (ergo_layout_bind reads field and role of each word from the ROM and its data back from the register it loaded,
    // through ergo_token_seq's rb port, and compares ergo_vec's copies of fields 12, 20, 22)
    logic [4:0]  rb_field, rb_role;
    logic [31:0] rb_data;
    logic [7:0]  vec_n_layers, vec_dense_layers;
    logic        vec_glob_all;
    if (LAYOUT_BIND) begin : lbind
        logic [$clog2(SCHED_WORDS)-1:0] lb_idx;
        ergo_layout_bind #(.SCHED_WORDS(SCHED_WORDS), .KV_LO(KV_LO), .KV_HI(KV_HI), .CTX_MAX(CTX_MAX), .PAGE_BEATS(PAGE_BEATS),
                           .N_LANES(N_LANES), .ROOT_CHECK(ROOT_CHECK), .EXPERT_HIDE(EXPERT_HIDE), .HASH_SHARE(HASH_SHARE),
                           .ROOT_PAGES(ROOT_PAGES), .ROOT_SPLIT(ROOT_SPLIT), .ROOT_HI_BASE(ROOT_HI_BASE), .HIDE_GAP(HIDE_GAP),
                           .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .VERIFY_BUFFER(VERIFY_BUFFER), .LAYOUT(LAYOUT)) lbi (.clk, .rst_n(srst_n), .loaded(sched_done),
                           .rd_idx(lb_idx), .rom_word(sched[lb_idx]), .rb_field, .rb_role, .rb_data,
                           .vec_n_layers, .vec_dense_layers, .vec_glob_all, .ok(layout_ok), .bad(layout_bad));
    end else begin : nolbind
        assign rb_field = 5'd0; assign rb_role = 5'd0;
        assign layout_ok = 1'b1; assign layout_bad = 1'b0;
        wire unused_nlb = ^{rb_data, vec_n_layers, vec_dense_layers, vec_glob_all};
    end
    localparam longint RSPLIT = ROOT_SPLIT < 0 ? longint'(ROOT_PAGES) : longint'(ROOT_SPLIT);
    localparam longint RTOP = RSPLIT == longint'(ROOT_PAGES) ? longint'(ROOT_PAGES) : longint'(ROOT_HI_BASE) + longint'(ROOT_PAGES) - RSPLIT;   // one past the highest page index covered
    if (OPENER && ROOT_CHECK && RTOP * PAGE_BEATS > longint'(KV_LO)) begin : bad_fence
        $fatal(1, "ergo_die_dp: an admitted page index reaches the K/V window (top page index x PAGE_BEATS > KV_LO)");
    end
    // token ids outside the vocabulary never reach the sequencer (an embedding lookup may read only embedding rows)
    logic tok_bad;
    wire tok_ok = tok_id < 32'(VOCAB);
    always_ff @(posedge clk) begin
        if (!srst_n) tok_bad <= 0;
        else if (tok_we && !tok_ok) tok_bad <= 1;
    end

    // core <-> vector path
    logic q_valid, vec_ok, kv_ok, reg_start;
    logic [4:0] q_role, act_role, data_role, row_role;
    logic [2:0] q_kind, act_kind, row_kind;
    logic [7:0] q_layer, q_user, data_layer, data_sel, data_user, row_layer;
    logic [3:0] q_slot, act_slot, data_slot, row_slot;
    logic [19:0] q_pos;
    logic [15:0] act_beat_next, data_beat, row_index;
    logic [2047:0] act;
    logic [31:0] act_xe;
    logic [7:0] act_xetok;
    logic signed [10:0] bf_lsb;
    logic [N_LANES*512-1:0] beats;
    logic data_valid, kv_beat_valid, kv_beat_ready, row_valid, row_last;
    logic [N_LANES*ACC_BITS-1:0] row_sums;
    logic [N_LANES*10-1:0] row_lsb8s;
    logic route_we, route_last;
    logic [7:0] route_expert, route_tok;
    // core <-> K/V path
    logic reg_valid, reg_ready, reg_kind, reg_glob, wq_kind, kv_wr_idle;
    logic [7:0] reg_layer, reg_user, wq_layer, wq_user;
    logic [19:0] reg_pos;
    logic [20:0] reg_len, ctx_max;
    logic [31:0] reg_base, wq_base, wq_beats;
    // vector path <-> K/V path
    logic qk_valid, qk_glob, qk_last, ao_valid, ao_valid_n;
    logic [31:0] qk_seq, ao_seq;
    logic [8*128-1:0] ao_parity;
    logic kv_internal, ao_logic_fault, ao_protocol_fault;
    logic [7:0] qk_layer, ao_layer, ao_user;
    logic [19:0] qk_pos;
    logic [2047:0] k_row, v_row;
    logic [8*2048-1:0] attn_q, ao;
    logic [1:0] erase_core, erase_kv, erase_vec;
    logic sess_bind_ready, sess_bound, kv_ctx_full;
    assign erase_done = erase_core & erase_kv & erase_vec;
    // The permit pair at its point of use: the K/V path and the session
    // bind take permit_on = permit && !permit_n; permit == permit_n after reset is permit_rail_bad (sticky, a term of
    // dp_fault). The go pair goes on to ergo_die as two rails (its go_pair), each gated by the same local terms.
    logic permit_on, permit_rail_bad;
    // Kept as its own hierarchy, as ergo_die's go_pair (a flattening synthesis merged it).
    (* keep_hierarchy = "yes", dont_touch = "true" *) ergo_rail_pair permit_pair (.clk, .rst_n, .t(permit), .f(permit_n), .on(permit_on), .bad(permit_rail_bad));
    assign kv_logic_fault = kv_internal || ao_logic_fault;
    assign dp_fault_d = !kv_logic_fault && (ao_protocol_fault || kv_fault || tok_bad || core_fault ||
                                             hide_fault || layout_bad || permit_rail_bad);
    assign dp_fault = attn_err || num_err || kv_logic_fault || dp_fault_d;

    /* verilator lint_off PINCONNECTEMPTY */
    ergo_die #(.N_LANES(N_LANES), .BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
               .ACC_BITS(ACC_BITS), .BF_FORM(BF_FORM), .DW(DW), .IDX0(IDX0), .OPENER(OPENER), .VERIFY_BUFFER(VERIFY_BUFFER), .RXQ(RXQ),
               .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .MAX_CTX(CTX_MAX), .MODEL(MODEL), .LAYOUT(LAYOUT),
               .EXPERT_HIDE(EXPERT_HIDE), .HIDE_GAP(HIDE_GAP), .ROOT_CHECK(ROOT_CHECK), .ROOT_PAGES(ROOT_PAGES),
               .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .ROOT_SPLIT(ROOT_SPLIT), .ROOT_HI_BASE(ROOT_HI_BASE),
               .HASH_SHARE(HASH_SHARE)) die (
        .clk, .rst_n, .go(go && sched_done && layout_ok && !layout_bad), .go_n(go_n || !sched_done || !layout_ok || layout_bad),
        .hide_fault, .hide_cause, .root_load_valid, .root_load_data, .root_block_ok, .root_admitted,
        .root_table_ok, .root_fault, .root_cause,
        .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready,
        .link_rank, .wipe, .erase_done(erase_core), .lane_faults, .open_faults,
        .cfg_we, .cfg_field(sw[41:37]), .cfg_role(sw[36:32]), .cfg_data(sw[31:0]), .rb_field, .rb_role, .rb_data,
        .route_we, .route_expert, .route_tok, .route_last, .tok_we(tok_we && tok_ok), .tok_id,
        .qk_last(qk_valid && qk_last), .kv_wr_idle,
        .req_valid, .req_tag, .req_addr, .rsp_valid, .rsp_tag, .rsp_data,
        .q_valid, .q_role, .q_kind, .q_layer, .q_user, .q_slot, .q_pos, .vec_ok, .kv_ok, .reg_start,
        .act_role, .act_slot, .act_kind, .act_beat_next, .act, .act_xe, .act_xetok, .bf_lsb,
        .beats, .data_valid, .data_role, .data_layer, .data_sel, .data_user, .data_slot, .data_beat,
        .kv_beat_valid, .kv_beat_ready,
        .reg_valid, .reg_ready, .reg_layer, .reg_user, .reg_kind, .reg_glob, .reg_pos, .reg_len, .reg_base,
        .wq_layer, .wq_user, .wq_kind, .wq_base, .wq_beats, .ctx_max, .ctx_full, .tok_use, .tok_use_last, .tok_use_id,
        .row_valid, .row_sums, .row_lsb8s, .row_role, .row_kind, .row_slot, .row_layer, .row_index, .row_last,
        .desc_done, .done_idx, .done_role, .run_done, .phase(), .consuming(), .starved, .occupancy(),
        .fault(core_fault), .lane_fault_rx);
    /* verilator lint_on PINCONNECTEMPTY */

    ergo_kv_path #(.N_LANES(N_LANES), .AP(AP), .ACH(ACH), .WIN(WIN), .SLOTS(1), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX),
                   .MAXCTX(MAXCTX), .KV_LO(KV_LO), .KV_HI(KV_HI), .EXP_ROM_FILE(EXP_ROM_FILE)) kv (
        .clk, .rst_n, .wipe, .permit(permit_on), .rank(link_rank), .kv_entropy_seed_emulation(kv_emulation_seed),
        .kv_fault, .kv_logic_fault(kv_internal), .attn_err, .erase_done(erase_kv),
        .sess_bind_valid(!sess_bound && permit_on), .sess_bind_ready, .sess_bind_user(8'd0), .sess_end(1'b0),
        .sess_bound, .kv_ctx_full,
        .reg_valid, .reg_ready, .reg_layer, .reg_user, .reg_kind, .reg_glob, .reg_pos, .reg_len, .reg_base,
        .q_role, .q_layer, .q_user, .q_pos, .kv_ok,
        .kv_beat_valid, .kv_beat_ready, .beats,
        .wq_layer, .wq_user, .wq_kind, .wq_base, .wq_beats, .kv_wr_idle,
        .qk_valid, .qk_layer, .qk_user(8'd0), .qk_pos, .qk_glob, .k_row, .v_row, .attn_q,
        .qk_seq, .ao_seq, .ao_valid, .ao_valid_n, .ao, .ao_parity, .ao_layer, .ao_user,
        .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last,
        .kv_wr_ack_valid, .kv_wr_ack_error, .kv_wr_ack_ready,
        .attn_phase, .kv_idle);

    ergo_vec #(.N(N_LANES), .VW(VW), .ACC_BITS(ACC_BITS), .LUT(LUT), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS)) vec (
        .clk, .rst_n(srst_n), .wipe, .erase_done(erase_vec), .cfg_we, .cfg_field(sw[41:37]), .cfg_data(sw[31:0]),
        .cfg_n_layers(vec_n_layers), .cfg_dense_layers(vec_dense_layers), .cfg_glob_all(vec_glob_all),
        .q_role, .q_slot, .q_pos, .vec_ok, .reg_start,
        .act_role, .act_kind, .act_slot, .act_beat_next, .act, .act_xe, .act_xetok, .bf_lsb,
        .beats, .data_valid, .data_role, .data_sel, .data_slot, .data_beat,
        .row_valid, .row_sums, .row_lsb8s, .row_role, .row_kind, .row_slot, .row_index, .row_last,
        .route_we, .route_expert, .route_tok, .route_last,
        .req_valid(g_req_valid), .req_ready(g_req_ready), .req_layer(g_req_layer), .req_stage(g_req_stage),
        .req_words(g_req_words), .req_position(g_req_position), .ld_idx(g_ld_idx), .ld_data(g_ld_data), .g_done,
        .rd_origin(g_rd_origin), .rd_idx(g_rd_idx), .rd_data(g_rd_data), .rd_data_b(g_rd_data_b),
        .qk_valid, .qk_layer, .qk_pos, .qk_glob, .qk_last, .k_row, .v_row, .attn_q,
        .qk_seq, .ao_seq, .ao_valid, .ao_valid_n, .ao, .ao_parity, .ao_layer, .ao_user,
        .ao_logic_fault, .ao_protocol_fault,
        .tok_valid, .tok_ready, .tok, .pc_o(vec_pc), .layer_o(vec_layer), .num_err);
    assign q_valid_o = q_valid;
    assign q_role_o = q_role;
    assign kv_ctx_full_o = kv_ctx_full;
    wire unused_dp = ^{q_kind, data_layer, data_user, row_layer, ctx_max, sess_bind_ready};
endmodule
