// layout_bind_top: ergo_layout_bind on the sequencer's real registers (sim/run_layout_bind.sh). The schedule
// ROM is replayed into ergo_token_seq (copied out of rtl/ergo_die.sv by the run script) and into three registers that
// stand in for ergo_vec's copies of fields 12, 20 and 22, as ergo_die_dp does; then ergo_layout_bind hashes the
// loaded registers through the sequencer's read-back port. Test inputs: `poke` rewrites the register of ROM word
// POKE_IDX with its data XOR 1 (a register changed after loading: a fault or an edit); `vpoke` flips bit 0 of the
// vector path's copy of field 12 (a split load).
module layout_bind_top #(
    parameter     SCHED_FILE = "sched.hex",
    parameter int SCHED_WORDS = 159,
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter int CTX_MAX = 4096,
    parameter bit ROOT_CHECK      = 1,
    parameter int EXPERT_HIDE     = 0,
    parameter int HASH_SHARE      = 1,
    parameter int ROOT_PAGES      = 134705,
    parameter int ROOT_SPLIT      = -1,
    parameter int ROOT_HI_BASE    = 0,
    parameter int HIDE_GAP        = 12288,
    parameter int ROOTS_PER_BLOCK = 1024,
    parameter bit VERIFY_BUFFER   = 1,
    parameter int POKE_IDX        = 0,
    parameter logic [255:0] LAYOUT = '0
)(input logic clk, rst_n, poke, vpoke, output logic ok, bad);
    logic [43:0] sched [0:SCHED_WORDS-1];
    initial $readmemh(SCHED_FILE, sched);
    logic [$clog2(SCHED_WORDS+1)-1:0] sp;
    logic loaded;
    always_ff @(posedge clk)
        if (!rst_n) begin sp <= '0; loaded <= 1'b0; end
        else if (!loaded) begin sp <= sp + 1'b1; if (32'(sp) == SCHED_WORDS - 1) loaded <= 1'b1; end
    wire [43:0] sw = sched[sp[$clog2(SCHED_WORDS)-1:0]];
    wire [43:0] pw = sched[POKE_IDX];
    wire        we = (rst_n && !loaded) || poke;
    wire [43:0] w  = poke ? {pw[43:32], pw[31:0] ^ 32'd1} : sw;
    logic [7:0] v_nl, v_dl; logic v_ga;
    always_ff @(posedge clk) if (we && !poke) begin
        if (w[41:37] == 5'd12) v_nl <= w[7:0];
        if (w[41:37] == 5'd20) v_dl <= w[7:0];
        if (w[41:37] == 5'd22) v_ga <= w[0];
    end else if (vpoke) v_nl <= v_nl ^ 8'd1;
    logic [4:0] rbf, rbr; logic [31:0] rbd;
    /* verilator lint_off PINCONNECTEMPTY */
    ergo_token_seq #(.MAX_CTX(CTX_MAX)) seq (.clk, .rst_n, .go(1'b0), .go_n(1'b1), .cfg_we(we), .cfg_field(w[41:37]), .cfg_role(w[36:32]),
        .cfg_data(w[31:0]), .rb_field(rbf), .rb_role(rbr), .rb_data(rbd), .route_we(1'b0), .route_expert(8'd0), .route_tok(8'd0),
        .route_last(1'b0), .tok_we(1'b0), .tok_id(32'd0), .qk_last(1'b0), .kv_wr_idle(1'b1), .wz_we(1'b0), .wz_addr(8'd0),
        .cons_idx(32'd0), .d_we(), .d_idx(), .d_base(), .d_beats(), .d_rows(), .d_row_beats(), .d_rep(), .d_scale_beats(),
        .d_kind(), .d_cmw(), .d_role(), .d_layer(), .d_expert(), .d_user(), .d_slot(), .d_sel(), .d_len(), .d_pos(),
        .reg_valid(), .reg_ready(1'b0), .reg_glob(), .wq_layer(8'd0), .wq_user(8'd0), .wq_kind(1'b0), .wq_base(), .wq_beats(),
        .ctx_max_o(), .ctx_full(), .seq_done(), .hide_bad());
    /* verilator lint_on PINCONNECTEMPTY */
    logic [$clog2(SCHED_WORDS)-1:0] idx;
    ergo_layout_bind #(.SCHED_WORDS(SCHED_WORDS), .KV_LO(KV_LO), .KV_HI(KV_HI), .CTX_MAX(CTX_MAX), .ROOT_CHECK(ROOT_CHECK),
                       .EXPERT_HIDE(EXPERT_HIDE), .HASH_SHARE(HASH_SHARE), .ROOT_PAGES(ROOT_PAGES), .ROOT_SPLIT(ROOT_SPLIT),
                       .ROOT_HI_BASE(ROOT_HI_BASE), .HIDE_GAP(HIDE_GAP), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .VERIFY_BUFFER(VERIFY_BUFFER), .LAYOUT(LAYOUT)) lbi (
        .clk, .rst_n, .loaded, .rd_idx(idx), .rom_word(sched[idx]), .rb_field(rbf), .rb_role(rbr), .rb_data(rbd),
        .vec_n_layers(v_nl), .vec_dense_layers(v_dl), .vec_glob_all(v_ga), .ok, .bad);
endmodule
