// S8 simulation wrapper around the unmodified synthesizable `ergo_card` ( the card integration, the design team).
// SIMULATION ONLY.
//
// Instantiates `ergo_card` (eight unmodified `ergo_die_top`s on the board ring) with LINK_EMULATION = 1 and the
// test admission roots of sim/gen_controls_vectors.py (8 pages, 4 roots per block, 2 blocks). Adds ONLY read-only
// cross-module observation outputs so sim/tb_card_s8.cpp can check on every clock, for every die r = 0..7:
//   * E1..E4 controls properties (lane_key_valid, lane_key, tok_in_valid, tok_in, dp_permit)
//   * Every die's collective requests and completions (obs_req, obs_done, obs_busy, layer/stage/words/position)
//   * Every die's local collective payload words loaded into its link units (obs_ld_valid, obs_ld_idx, obs_ld_data)
//   * Every die's authenticated received collective words read back by ergo_die_dp (obs_rd_valid_a/b, origin, idx, data)
//   * Ring link activity (obs_rx_fire) for progress monitoring.
// Zero internal signals are driven by this wrapper; the card RTL and die RTL are untouched.
module ergo_card_s8_tb import qwen_card_shape::*; #(
    parameter bit BARRIER          = 1,
    parameter int N_LANES          = 128,
    parameter int AP               = 2,
    parameter int LAYERS           = 2,
    parameter int CTX_MAX          = 4096,
    parameter int MAXCTX           = 4096,
    parameter logic [31:0] KV_LO   = 32'h1000_0000,
    parameter logic [31:0] KV_HI   = 32'h1000_0000,
    parameter     EXP_ROM_FILE     = "softmax-exp2.hex",
    parameter     LUT              = "sigmoid_q32.hex",
    parameter     SCHED_FILE       = "sched.hex",
    parameter int SCHED_WORDS      = 159,
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int ZEROIZE_CLOCKS   = 8194,
    parameter int LINK_MAX_WORDS   = 64,
    parameter     DIGEST_FILE      = "src/test-root-digests.hex",
    parameter int LINK_UNITS       = 16,
    parameter int LINK_UB          = LINK_UNITS > 1 ? $clog2(LINK_UNITS) : 1
)(
    input  logic clk, rst_n,
    // board controls & bring-up (bit or slice r = die r)
    input  logic [7:0]               live, go,
    output logic [7:0]               run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    input  logic [7:0]               adm_data_valid, adm_data_last,
    output logic [7:0]               adm_data_ready,
    input  logic [8*512-1:0]         adm_data,
    output logic [7:0]               admitted, adm_busy, adm_error,
    input  logic [7:0]               wkey_valid,
    output logic [7:0]               wkey_ready, keyed,
    input  logic [255:0]             wkey,
    input  logic [31:0]              ses_generation,
    input  logic [255:0]             kv_emulation_seed,
    input  logic [31:0]              emu_salt,
    input  logic [7:0]               link_bind_valid,
    output logic [7:0]               link_bind_ready, linked, link_busy,
    output logic [8*RANK_BITS-1:0]   link_rank,
    output logic [7:0]               col_prepared,
    output logic [7:0]               sched_done,
    // token input (broadcast) and per-die egress-gated token outputs
    input  logic                     tok_we,
    input  logic [31:0]              tok_id,
    output logic [7:0]               token_valid,
    input  logic [7:0]               token_ready,
    output logic [8*18-1:0]          token_out,
    // per-die HBM read ports
    output logic [8*N_LANES-1:0]     req_valid,
    output logic [8*N_LANES-1:0]     req_tag,
    output logic [8*N_LANES*32-1:0]  req_addr,
    input  logic [8*N_LANES-1:0]     rsp_valid,
    input  logic [8*N_LANES-1:0]     rsp_tag,
    input  logic [8*N_LANES*512-1:0] rsp_data,
    // per-die fenced K/V write bus
    output logic [7:0]               kv_wr_valid,
    input  logic [7:0]               kv_wr_ready,
    output logic [8*7-1:0]           kv_wr_lane,
    output logic [8*32-1:0]          kv_wr_addr,
    output logic [8*512-1:0]         kv_wr_data,
    output logic [7:0]               kv_wr_last,
    input  logic [7:0]               kv_wr_ack_valid, kv_wr_ack_error,
    output logic [7:0]               kv_wr_ack_ready,
    // per-die card status and fault breakdown
    output logic [7:0]               desc_done, run_done, starved, ctx_full, kv_ctx_full,
    output logic [8*32-1:0]          done_idx,
    output logic [8*5-1:0]           done_role,
    output logic [8*6-1:0]           vec_pc,
    output logic [8*8-1:0]           vec_layer,
    output logic [8*N_LANES-1:0]     lane_faults, open_faults, lane_fault_rx,
    output logic [7:0]               kv_fault, attn_err, num_err, core_fault, link_fault,
    // read-only cross-module observers (controls E1/E3/P1-P3)
    output logic [7:0]               obs_lane_key_valid,
    output logic [8*256-1:0]         obs_lane_key,
    output logic [7:0]               obs_dp_permit,
    output logic [7:0]               obs_tok_in_valid,
    output logic [8*18-1:0]          obs_tok_in,
    // read-only cross-module observers (collectives: requests, transmitted local words, received readbacks)
    output logic [7:0]               obs_req, obs_done, obs_busy,
    output logic [8*8-1:0]           obs_layer, obs_stage, obs_words,
    output logic [8*20-1:0]          obs_position,
    output logic [7:0]               obs_ld_valid,
    output logic [8*8-1:0]           obs_ld_idx,
    output logic [8*256-1:0]         obs_ld_data,
    output logic [7:0]               obs_rd_valid_a, obs_rd_valid_b,
    output logic [8*3-1:0]           obs_rd_origin,
    output logic [8*8-1:0]           obs_rd_idx_a, obs_rd_idx_b,
    output logic [8*256-1:0]         obs_rd_data_a, obs_rd_data_b,
    output logic [15:0]              obs_rx_fire
);
    localparam logic [255:0] TEST_TAG = 256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7;

    logic [8*256-1:0] wkey_all, kv_seed_all, emu_mat_all;
    for (genvar r = 0; r < 8; r++) begin : drv
        assign wkey_all[256*r +: 256]    = wkey;
        assign kv_seed_all[256*r +: 256] = kv_emulation_seed ^ 256'(r);
        assign emu_mat_all[256*r +: 256] =
            (256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)) ^
            {160'd0, emu_salt, 64'd0};
    end

    /* verilator lint_off UNUSEDSIGNAL */
    logic [7:0]        adm_read_ready_nc, adm_root_valid_nc;
    logic [8*256-1:0]  adm_root_data_nc;
    logic [8*32-1:0]   adm_root_block_nc;
    /* verilator lint_on UNUSEDSIGNAL */

    ergo_card #(
        .BARRIER        (BARRIER),
        .N_LANES        (N_LANES),
        .AP             (AP),
        .LAYERS         (LAYERS),
        .CTX_MAX        (CTX_MAX),
        .MAXCTX         (MAXCTX),
        .KV_LO          (KV_LO),
        .KV_HI          (KV_HI),
        .EXP_ROM_FILE   (EXP_ROM_FILE),
        .LUT            (LUT),
        .SCHED_FILE     (SCHED_FILE),
        .SCHED_WORDS    (SCHED_WORDS),
        .MODEL          (MODEL),
        .LAYOUT         (LAYOUT),
        .ZEROIZE_CLOCKS (ZEROIZE_CLOCKS),
        .LINK_MAX_WORDS (LINK_MAX_WORDS),
        .LINK_UNITS     (LINK_UNITS),
        .LINK_UB        (LINK_UB),
        .LINK_EMULATION (1),
        .ROOT_PAGES     (8),
        .ROOTS_PER_BLOCK(4),
        .DIGEST_FILE    (DIGEST_FILE),
        .MODEL_TAG      (TEST_TAG)
    ) card (
        .clk               (clk),
        .rst_n             (rst_n),
        .live              (live),
        .go                (go),
        .run_enable        (run_enable),
        .zeroize           (zeroize),
        .erased            (erased),
        .erased_b          (erased_b),
        .permit            (permit),
        .revoked           (revoked),
        .die_error         (die_error),
        .fault             (fault),
        .adm_data_valid    (adm_data_valid),
        .adm_data_last     (adm_data_last),
        .adm_data_ready    (adm_data_ready),
        .adm_data          (adm_data),
        .admitted          (admitted),
        .adm_busy          (adm_busy),
        .adm_error         (adm_error),
        .adm_read_valid    (8'd0),
        .adm_read_ready    (adm_read_ready_nc),
        .adm_read_index    ('0),
        .adm_root_valid    (adm_root_valid_nc),
        .adm_root_data     (adm_root_data_nc),
        .adm_root_block    (adm_root_block_nc),
        .wkey_valid        (wkey_valid),
        .wkey_ready        (wkey_ready),
        .keyed             (keyed),
        .wkey              (wkey_all),
        .ses_generation    (ses_generation),
        .kv_emulation_seed (kv_seed_all),
        .link_emu_material (emu_mat_all),
        .link_bind_valid   (link_bind_valid),
        .link_bind_ready   (link_bind_ready),
        .linked            (linked),
        .link_busy         (link_busy),
        .link_rank         (link_rank),
        .col_prepared      (col_prepared),
        .sched_done        (sched_done),
        .tok_we            (tok_we),
        .tok_id            (tok_id),
        .token_valid       (token_valid),
        .token_ready       (token_ready),
        .token_out         (token_out),
        .req_valid         (req_valid),
        .req_tag           (req_tag),
        .req_addr          (req_addr),
        .rsp_valid         (rsp_valid),
        .rsp_tag           (rsp_tag),
        .rsp_data          (rsp_data),
        .kv_wr_valid       (kv_wr_valid),
        .kv_wr_ready       (kv_wr_ready),
        .kv_wr_lane        (kv_wr_lane),
        .kv_wr_addr        (kv_wr_addr),
        .kv_wr_data        (kv_wr_data),
        .kv_wr_last        (kv_wr_last),
        .kv_wr_ack_valid   (kv_wr_ack_valid),
        .kv_wr_ack_error   (kv_wr_ack_error),
        .kv_wr_ack_ready   (kv_wr_ack_ready),
        .desc_done         (desc_done),
        .run_done          (run_done),
        .starved           (starved),
        .ctx_full          (ctx_full),
        .kv_ctx_full       (kv_ctx_full),
        .done_idx          (done_idx),
        .done_role         (done_role),
        .vec_pc            (vec_pc),
        .vec_layer         (vec_layer),
        .lane_faults       (lane_faults),
        .open_faults       (open_faults),
        .lane_fault_rx     (lane_fault_rx),
        .kv_fault          (kv_fault),
        .attn_err          (attn_err),
        .num_err           (num_err),
        .core_fault        (core_fault),
        .link_fault        (link_fault)
    );

    // Read-only cross-module observers for all eight dies (no RTL edits).
    for (genvar r = 0; r < 8; r++) begin : obs
        assign obs_lane_key_valid[r]          = card.dies[r].dt.lane_key_valid;
        assign obs_lane_key[256*r +: 256]     = card.dies[r].dt.lane_key;
        assign obs_dp_permit[r]               = card.dies[r].dt.dp_permit;
        assign obs_tok_in_valid[r]            = card.dies[r].dt.tok_in_valid;
        assign obs_tok_in[18*r +: 18]         = card.dies[r].dt.tok_in;

        assign obs_req[r]                     = card.dies[r].dt.g_req_valid && card.dies[r].dt.g_req_ready;
        assign obs_done[r]                    = card.dies[r].dt.g_done;
        assign obs_busy[r]                    = card.dies[r].dt.g_busy;
        assign obs_layer[8*r +: 8]            = card.dies[r].dt.g_req_layer;
        assign obs_stage[8*r +: 8]            = card.dies[r].dt.g_req_stage;
        assign obs_words[8*r +: 8]            = card.dies[r].dt.g_req_words;
        assign obs_position[20*r +: 20]       = card.dies[r].dt.g_req_position;

        assign obs_ld_valid[r]                = card.dies[r].dt.gseq.gx_loading &&
                                                card.dies[r].dt.gseq.ld_v &&
                                                card.dies[r].dt.gseq.c_in &&
                                                (card.dies[r].dt.gseq.c_wi < card.dies[r].dt.gseq.words_q);
        assign obs_ld_idx[8*r +: 8]           = card.dies[r].dt.gseq.c_wi;
        assign obs_ld_data[256*r +: 256]      = card.dies[r].dt.gseq.ld_word;

        // Track ergo_gather_seq's 2-cycle read pipeline to verify every authenticated word read from the ring.
        // Cycle t:   g_rd_origin, g_rd_idx presented by ergo_die_dp
        // Cycle t+1: gseq registers rd_origin_q, rd_v, rd_v_b (gated on state == S_HOLD && !rd_end)
        // Cycle t+2: gseq registers rd_data, rd_data_b (gated on state == S_HOLD && !rd_end && rd_v/rd_v_b)
        logic       rd_va_q1, rd_vb_q1, rd_va_q2, rd_vb_q2;
        logic [2:0] rd_org_q1, rd_org_q2;
        logic [7:0] rd_ia_q1, rd_ib_q1, rd_ia_q2, rd_ib_q2;
        wire        g_ok     = card.dies[r].dt.gseq.ok;
        wire        g_hold   = card.dies[r].dt.gseq.gx_output_enable[0] && !card.dies[r].dt.gseq.rd_end;
        wire [6:0]  g_ridx   = card.dies[r].dt.g_rd_idx;
        wire [6:0]  g_half   = card.dies[r].dt.gseq.half_q;
        wire [7:0]  g_words  = card.dies[r].dt.gseq.words_q;
        wire        g_rd_hi  = g_ridx >= g_half;
        always_ff @(posedge clk) begin
            if (!rst_n || !g_ok) begin
                rd_va_q1 <= 1'b0; rd_vb_q1 <= 1'b0;
                rd_va_q2 <= 1'b0; rd_vb_q2 <= 1'b0;
                rd_org_q1 <= '0;  rd_org_q2 <= '0;
                rd_ia_q1 <= '0;   rd_ib_q1 <= '0;
                rd_ia_q2 <= '0;   rd_ib_q2 <= '0;
            end else begin
                rd_va_q1  <= g_hold && ({1'b0, g_ridx} < g_words);
                rd_vb_q1  <= g_hold && !g_rd_hi && ((8'(g_ridx) + 8'(g_half)) < g_words);
                rd_org_q1 <= card.dies[r].dt.g_rd_origin;
                rd_ia_q1  <= {1'b0, g_ridx};
                rd_ib_q1  <= 8'(g_ridx) + 8'(g_half);

                rd_va_q2  <= g_hold && rd_va_q1;
                rd_vb_q2  <= g_hold && rd_vb_q1;
                rd_org_q2 <= rd_org_q1;
                rd_ia_q2  <= rd_ia_q1;
                rd_ib_q2  <= rd_ib_q1;
            end
        end
        assign obs_rd_valid_a[r]          = rd_va_q2;
        assign obs_rd_valid_b[r]          = rd_vb_q2;
        assign obs_rd_origin[3*r +: 3]    = rd_org_q2;
        assign obs_rd_idx_a[8*r +: 8]     = rd_ia_q2;
        assign obs_rd_idx_b[8*r +: 8]     = rd_ib_q2;
        assign obs_rd_data_a[256*r +: 256] = card.dies[r].dt.g_rd_data;
        assign obs_rd_data_b[256*r +: 256] = card.dies[r].dt.g_rd_data_b;

        assign obs_rx_fire[2*r + 0]       = card.rx_valid[r][0] && card.rx_ready[r][0];
        assign obs_rx_fire[2*r + 1]       = card.rx_valid[r][1] && card.rx_ready[r][1];
    end
endmodule
