// Synthesizable 8-die Ergo MoE card top.
//
// Instantiates eight unmodified `ergo_die_top` instances (the design review, research/reusable-die/moe-die-ergo-r3/, pinned at
// earlier RTL), one per physical ring position and rank r = 0..7:
//   * Board ring (matching sim/die_top_ring3.sv and sim/controls_ring.sv):
//       - die r's link lane 0 transmits to rank (r + 1) mod 8 (received on its lane 0);
//       - die r's link lane 1 transmits to rank (r + 7) mod 8 (received on its lane 1);
//       - per-flit unit tags (link_tx_unit / link_rx_unit) travel alongside data on each lane.
//   * Optional commit barrier (CONTROLS.md C15):
//       - BARRIER = 1: every die's col_commit is the AND of all eight col_prepared lines;
//       - BARRIER = 0: every die's col_commit is tied high.
//   * Card boundary:
//       - Admission and root-readback ports, weight-key provisioning, operating permission (live, go), link bind,
//         shared session generation, broadcast token input (tok_we, tok_id), per-die token outputs, per-die
//         HBM read ports (req_*, rsp_*), per-die fenced K/V write buses (kv_wr_*), and per-die status/fault lines
//         are brought out as card ports.
//       - HBM controllers/PHYs, link SerDes, PCIe/host controller, clocking and power are out of scope.
//       - Each die is bound to its fixed physical ring slot: LINK_POSITION = r and link_bind_rank = RANK_BITS'(r).
module ergo_card import qwen_card_shape::*; #(
    parameter bit BARRIER          = 1,
    parameter int N_LANES          = 128,
    parameter int BUF_BEATS        = 2048,
    parameter int PAGE_BEATS       = 68,
    parameter int VERIFY_LAT       = 40,
    parameter int ACC_BITS         = 48,
    parameter int BF_FORM          = 2,
    parameter int DW               = 8,
    parameter int AP               = 16,
    parameter int ACH              = 8,
    parameter int MAXCTX           = 131072,
    parameter int WIN              = 512,
    parameter int LAYERS           = 64,
    parameter int CTX_MAX          = 131072,
    parameter logic [31:0] KV_LO   = 32'h1000_0000,
    parameter logic [31:0] KV_HI   = 32'h1000_0000,
    parameter     EXP_ROM_FILE     = "softmax-exp2.hex",
    parameter int VW               = 16,
    parameter     LUT              = "sigmoid_q32.hex",
    parameter bit VERIFY_BUFFER    = 1,
    parameter int RXQ              = 128,
    parameter int ZEROIZE_CLOCKS   = 8194,
    parameter int VOCAB            = 262144,
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int LINK_EMULATION   = -1,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    parameter int LINK_MAX_WORDS   = 64,
    parameter int LINK_UNITS       = 16,
    parameter int LINK_UB          = LINK_UNITS > 1 ? $clog2(LINK_UNITS) : 1,
    parameter     SCHED_FILE       = "sched.hex",
    parameter int SCHED_WORDS      = 159
)(
    input  logic clk, rst_n,
    // board: operating permission, bring-up and session state (bit or slice r = die r, r = 0..7)
    input  logic [7:0]               live, go,
    output logic [7:0]               run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    // admission and root-block readback
    input  logic [7:0]               adm_data_valid, adm_data_last,
    output logic [7:0]               adm_data_ready,
    input  logic [8*512-1:0]         adm_data,
    output logic [7:0]               admitted, adm_busy, adm_error,
    input  logic [7:0]               adm_read_valid,
    output logic [7:0]               adm_read_ready,
    input  logic [8*32-1:0]          adm_read_index,
    output logic [7:0]               adm_root_valid,
    output logic [8*256-1:0]         adm_root_data,
    output logic [8*32-1:0]          adm_root_block,
    // weight key provisioning
    input  logic [7:0]               wkey_valid,
    output logic [7:0]               wkey_ready, keyed,
    input  logic [8*256-1:0]         wkey,
    // session generation (shared across all eight dies, CONTROLS.md C17) and emulation entropy inputs
    input  logic [31:0]              ses_generation,
    input  logic [8*256-1:0]         kv_emulation_seed,
    input  logic [8*256-1:0]         link_emu_material,
    // die-link bind, status and optional commit barrier status
    input  logic [7:0]               link_bind_valid,
    output logic [7:0]               link_bind_ready, linked, link_busy,
    output logic [8*RANK_BITS-1:0]   link_rank,
    output logic [7:0]               col_prepared,
    // token input (broadcast to all eight dies) and per-die egress-gated token outputs
    output logic [7:0]               sched_done,
    input  logic                     tok_we,
    input  logic [31:0]              tok_id,
    output logic [7:0]               token_valid,
    input  logic [7:0]               token_ready,
    output logic [8*18-1:0]          token_out,
    // per-die HBM read ports: die r owns lanes [r*N_LANES +: N_LANES]
    output logic [8*N_LANES-1:0]     req_valid,
    output logic [8*N_LANES-1:0]     req_tag,
    output logic [8*N_LANES*32-1:0]  req_addr,
    input  logic [8*N_LANES-1:0]     rsp_valid,
    input  logic [8*N_LANES-1:0]     rsp_tag,
    input  logic [8*N_LANES*512-1:0] rsp_data,
    // per-die fenced K/V write bus: inside [KV_LO, KV_HI)
    output logic [7:0]               kv_wr_valid,
    input  logic [7:0]               kv_wr_ready,
    output logic [8*7-1:0]           kv_wr_lane,
    output logic [8*32-1:0]          kv_wr_addr,
    output logic [8*512-1:0]         kv_wr_data,
    output logic [7:0]               kv_wr_last,
    input  logic [7:0]               kv_wr_ack_valid, kv_wr_ack_error,
    output logic [7:0]               kv_wr_ack_ready,
    // per-die observation and fault breakdown
    output logic [7:0]               desc_done, run_done, starved, ctx_full, kv_ctx_full,
    output logic [8*32-1:0]          done_idx,
    output logic [8*5-1:0]           done_role,
    output logic [8*6-1:0]           vec_pc,
    output logic [8*8-1:0]           vec_layer,
    output logic [8*N_LANES-1:0]     lane_faults, open_faults, lane_fault_rx,
    output logic [7:0]               kv_fault, attn_err, num_err, core_fault, link_fault
);
    if (CARD_RANKS != 8) begin : bad_ranks
        initial $fatal(1, "ergo_card: CARD_RANKS must be 8");
    end

    // Board ring wires: die r sends lane 0 -> (r + 1) mod 8 lane 0, lane 1 -> (r + 7) mod 8 lane 1.
    logic [7:0][1:0]              tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0]       tx_data, rx_data;
    logic [7:0][1:0][LINK_UB-1:0] tx_unit, rx_unit;

    // Optional card-level commit barrier (CONTROLS.md C15).
    wire col_commit_all = !BARRIER || (&col_prepared);

    for (genvar r = 0; r < 8; r++) begin : dies
        localparam int UP = (r + 1) % 8;
        localparam int DN = (r + 7) % 8;

        assign rx_valid[r][0] = tx_valid[DN][0];
        assign rx_data[r][0]  = tx_data[DN][0];
        assign rx_unit[r][0]  = tx_unit[DN][0];
        assign tx_ready[DN][0] = rx_ready[r][0];

        assign rx_valid[r][1] = tx_valid[UP][1];
        assign rx_data[r][1]  = tx_data[UP][1];
        assign rx_unit[r][1]  = tx_unit[UP][1];
        assign tx_ready[UP][1] = rx_ready[r][1];

        ergo_die_top #(
            .N_LANES        (N_LANES),
            .BUF_BEATS      (BUF_BEATS),
            .PAGE_BEATS     (PAGE_BEATS),
            .VERIFY_LAT     (VERIFY_LAT),
            .ACC_BITS       (ACC_BITS),
            .BF_FORM        (BF_FORM),
            .DW             (DW),
            .AP             (AP),
            .ACH            (ACH),
            .MAXCTX         (MAXCTX),
            .WIN            (WIN),
            .LAYERS         (LAYERS),
            .CTX_MAX        (CTX_MAX),
            .KV_LO          (KV_LO),
            .KV_HI          (KV_HI),
            .EXP_ROM_FILE   (EXP_ROM_FILE),
            .VW             (VW),
            .LUT            (LUT),
            .VERIFY_BUFFER  (VERIFY_BUFFER),
            .RXQ            (RXQ),
            .ZEROIZE_CLOCKS (ZEROIZE_CLOCKS),
            .VOCAB          (VOCAB),
            .MODEL          (MODEL),
            .LAYOUT         (LAYOUT),
            .LINK_EMULATION (LINK_EMULATION),
            .LINK_POSITION  (r),
            .ROOT_PAGES     (ROOT_PAGES),
            .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
            .DIGEST_FILE    (DIGEST_FILE),
            .MODEL_TAG      (MODEL_TAG),
            .LINK_MAX_WORDS (LINK_MAX_WORDS),
            .LINK_UNITS     (LINK_UNITS),
            .LINK_UB        (LINK_UB),
            .SCHED_FILE     (SCHED_FILE),
            .SCHED_WORDS    (SCHED_WORDS)
        ) dt (
            .clk               (clk),
            .rst_n             (rst_n),
            .live              (live[r]),
            .go                (go[r]),
            .run_enable        (run_enable[r]),
            .zeroize           (zeroize[r]),
            .erased            (erased[r]),
            .erased_b          (erased_b[r]),
            .permit            (permit[r]),
            .revoked           (revoked[r]),
            .die_error         (die_error[r]),
            .fault             (fault[r]),
            .adm_data_valid    (adm_data_valid[r]),
            .adm_data_ready    (adm_data_ready[r]),
            .adm_data          (adm_data[512*r +: 512]),
            .adm_data_last     (adm_data_last[r]),
            .admitted          (admitted[r]),
            .adm_busy          (adm_busy[r]),
            .adm_error         (adm_error[r]),
            .adm_read_valid    (adm_read_valid[r]),
            .adm_read_ready    (adm_read_ready[r]),
            .adm_read_index    (adm_read_index[32*r +: 32]),
            .adm_root_valid    (adm_root_valid[r]),
            .adm_root_data     (adm_root_data[256*r +: 256]),
            .adm_root_block    (adm_root_block[32*r +: 32]),
            .wkey_valid        (wkey_valid[r]),
            .wkey_ready        (wkey_ready[r]),
            .wkey              (wkey[256*r +: 256]),
            .keyed             (keyed[r]),
            .token_valid       (token_valid[r]),
            .token_ready       (token_ready[r]),
            .token_out         (token_out[18*r +: 18]),
            .kv_emulation_seed (kv_emulation_seed[256*r +: 256]),
            .ses_generation    (ses_generation),
            .link_bind_valid   (link_bind_valid[r]),
            .link_bind_ready   (link_bind_ready[r]),
            .link_bind_rank    (RANK_BITS'(r)),
            .link_emu_material (link_emu_material[256*r +: 256]),
            .linked            (linked[r]),
            .link_busy         (link_busy[r]),
            .link_rank         (link_rank[RANK_BITS*r +: RANK_BITS]),
            .link_tx_valid     (tx_valid[r]),
            .link_tx_ready     (tx_ready[r]),
            .link_tx_data      (tx_data[r]),
            .link_rx_valid     (rx_valid[r]),
            .link_rx_ready     (rx_ready[r]),
            .link_rx_data      (rx_data[r]),
            .link_tx_unit      (tx_unit[r]),
            .link_rx_unit      (rx_unit[r]),
            .col_prepared      (col_prepared[r]),
            .col_commit        (col_commit_all),
            .sched_done        (sched_done[r]),
            .tok_we            (tok_we),
            .tok_id            (tok_id),
            .req_valid         (req_valid[N_LANES*r +: N_LANES]),
            .req_tag           (req_tag[N_LANES*r +: N_LANES]),
            .req_addr          (req_addr[N_LANES*32*r +: N_LANES*32]),
            .rsp_valid         (rsp_valid[N_LANES*r +: N_LANES]),
            .rsp_tag           (rsp_tag[N_LANES*r +: N_LANES]),
            .rsp_data          (rsp_data[N_LANES*512*r +: N_LANES*512]),
            .kv_wr_valid       (kv_wr_valid[r]),
            .kv_wr_ready       (kv_wr_ready[r]),
            .kv_wr_lane        (kv_wr_lane[7*r +: 7]),
            .kv_wr_addr        (kv_wr_addr[32*r +: 32]),
            .kv_wr_data        (kv_wr_data[512*r +: 512]),
            .kv_wr_last        (kv_wr_last[r]),
            .kv_wr_ack_valid   (kv_wr_ack_valid[r]),
            .kv_wr_ack_error   (kv_wr_ack_error[r]),
            .kv_wr_ack_ready   (kv_wr_ack_ready[r]),
            .desc_done         (desc_done[r]),
            .run_done          (run_done[r]),
            .starved           (starved[r]),
            .ctx_full          (ctx_full[r]),
            .kv_ctx_full       (kv_ctx_full[r]),
            .done_idx          (done_idx[32*r +: 32]),
            .done_role         (done_role[5*r +: 5]),
            .vec_pc            (vec_pc[6*r +: 6]),
            .vec_layer         (vec_layer[8*r +: 8]),
            .lane_faults       (lane_faults[N_LANES*r +: N_LANES]),
            .open_faults       (open_faults[N_LANES*r +: N_LANES]),
            .lane_fault_rx     (lane_fault_rx[N_LANES*r +: N_LANES]),
            .kv_fault          (kv_fault[r]),
            .attn_err          (attn_err[r]),
            .num_err           (num_err[r]),
            .core_fault        (core_fault[r]),
            .link_fault        (link_fault[r])
        );
    end
endmodule
