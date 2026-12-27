// Synthesizable 8-die Ergo MoE card top.
//
// Eight unmodified ergo_die_top instances, one per physical ring position.
//   * This tree supports emulation. LINK_EMULATION = 1 uses published link identities
//     and a published lease key. LINK_EMULATION = 0 cannot run here because the identity,
//     authority key, random source and fault-count cell are placeholders. In both modes,
//     whoever drives kv_emulation_seed knows the K/V key.
//   * Board start and stop
//       - Wait for run_enable on all eight dies before the first token. Drop live on all eight
//         when any fault_out rises.
//       - With a wrong neighbor, that die and its two neighbors never link, and dies next
//         to them may not link either. A die that does link can raise run_enable. If the board
//         then sends a token, that die reads pages until the exchange timeout stops it.
//   * Board ring (matching the die tests in ../ergo-die/sim):
//       - die r's link lane 0 transmits to rank (r + 1) mod 8 (received on its lane 0);
//       - die r's link lane 1 transmits to rank (r + 7) mod 8 (received on its lane 1);
//       - per-flit unit tags (link_tx_unit / link_rx_unit) travel alongside data on each lane.
//   * The optional commit barrier synchronizes dies. It provides no security guarantee.
//       - BARRIER = 1: every die's col_commit is the AND of all eight col_prepared lines;
//       - BARRIER = 0: every die's col_commit is tied high.
//   * Card boundary:
//       - Admission and root-readback ports, weight-key provisioning, operating permission (live, go), link bind,
//         lease exchange, broadcast token input (tok_we, tok_id), per-die token outputs, per-die
//         HBM read ports (req_*, rsp_*), per-die fenced K/V write buses (kv_wr_*), and per-die status and session-end pins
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
    // For release, set ROOT_PAGES, MODEL, MODEL_TAG, LAYOUT, ROOT_SPLIT, ROOT_HI_BASE, KV_LO,
    // KV_HI, SCHED_FILE and SCHED_WORDS together with each rank's DIGEST_FILE_0 to DIGEST_FILE_7.
    // The default 134,705 entries cannot admit the full 64-layer image (141,312 per rank).
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    parameter int LINK_EMULATION   = -1,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter string DIGEST_FILE_0 = "rank-0/root-block-digests.hex",
    parameter string DIGEST_FILE_1 = "rank-1/root-block-digests.hex",
    parameter string DIGEST_FILE_2 = "rank-2/root-block-digests.hex",
    parameter string DIGEST_FILE_3 = "rank-3/root-block-digests.hex",
    parameter string DIGEST_FILE_4 = "rank-4/root-block-digests.hex",
    parameter string DIGEST_FILE_5 = "rank-5/root-block-digests.hex",
    parameter string DIGEST_FILE_6 = "rank-6/root-block-digests.hex",
    parameter string DIGEST_FILE_7 = "rank-7/root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = MODEL,
    parameter int LINK_MAX_WORDS   = 64,
    parameter int LINK_UNITS       = 16,
    parameter bit LINK_BIND        = 1'b1,
    parameter bit LINK_OVERLAP     = 1'b1,
    parameter int LINK_NU          = LINK_UNITS + (LINK_BIND ? 1 : 0),
    parameter int LINK_UB          = LINK_NU > 1 ? $clog2(LINK_NU) : 1,
    parameter     SCHED_FILE       = "sched.hex",
    parameter int SCHED_WORDS      = 159,
    parameter bit ROOT_CHECK       = 1,
    parameter int ROOT_SPLIT       = -1,
    parameter int ROOT_HI_BASE     = 0,
    parameter int HASH_SHARE       = 1,
    parameter int EXPERT_HIDE      = 0,
    parameter int HIDE_GAP         = 12288,
    parameter bit LAYOUT_BIND      = 1,
    parameter longint TOKEN_MIN_CLOCKS = 64'd71000 + 64'd24500 * LAYERS,
    parameter longint LEASE_TOKENS     = 64'd1048576,
    parameter longint LEASE_CLOCKS     = 64'd1099511627776,
    parameter longint PIN_ERASE_AT     = 64'd16384,
    // Small benches may override this deadline if it covers their own table and link.
    parameter longint PIN_RUN_AT       = 64'd4194304
)(
    input  logic clk, rst_n,
    // board: operating permission, bring-up and session state (bit or slice r = die r, r = 0..7)
    input  logic [7:0]               live, go,
    // fault_out[r] means the session ended because of a fault, an expired lease, a late start
    // or a stop. It does not say which. Other status pins also change then.
    output logic [7:0]               run_enable, zeroize, erased, erased_b, fault_out,
    // One lease exchange per die.
    output logic [7:0]               lp_chal_valid, lp_ready,
    output logic [8*256-1:0]         lp_chal,
    output logic [8*32-1:0]          lp_lease_no,
    input  logic [7:0]               lp_valid,
    input  logic [8*256-1:0]         lp_tag,
    // admission and root-block readback
    input  logic [7:0]               adm_data_valid, adm_data_last,
    output logic [7:0]               adm_data_ready,
    input  logic [8*512-1:0]         adm_data,
    output logic [7:0]               admitted, adm_busy,
    input  logic [7:0]               adm_read_valid,
    output logic [7:0]               adm_read_ready,
    input  logic [8*32-1:0]          adm_read_index,
    output logic [7:0]               adm_root_valid,
    output logic [8*256-1:0]         adm_root_data,
    output logic [8*32-1:0]          adm_root_block,
    // weight key provisioning
    input  logic [7:0]               wkey_valid,
    output logic [7:0]               wkey_ready, keyed,
    input  logic [8*256-1:0]         wkey, wkey_salt,
    // Legacy shared generation pin (unused by this die)
    input  logic [31:0]              ses_generation,
    // This input sets the K/V key even with LINK_EMULATION = 0. Its driver knows the key.
    input  logic [8*256-1:0]         kv_emulation_seed,
    // Seeds the link keys and the lease challenge when LINK_EMULATION = 1.
    // Whoever drives this input can work them out.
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
    // per-die observation
    output logic [7:0]               desc_done, run_done, starved, ctx_full, kv_ctx_full,
    output logic [8*32-1:0]          done_idx,
    output logic [8*5-1:0]           done_role,
    output logic [8*6-1:0]           vec_pc,
    output logic [8*8-1:0]           vec_layer
);
    if (CARD_RANKS != 8) begin : bad_ranks
        initial $fatal(1, "ergo_card: CARD_RANKS must be 8");
    end

    // A missing module stops the build even with -Wno-fatal. Yosys needs hierarchy -check
    // (synth includes it). Never waive MODMISSING in Verilator.
    if (!ROOT_CHECK || !LAYOUT_BIND || !LINK_BIND || !VERIFY_BUFFER || EXPERT_HIDE != 0 ||
        MODEL == '0 || LAYOUT == '0 || MODEL_TAG == '0 || TOKEN_MIN_CLOCKS < 1) begin : bad_protection
        ergo_card_refused_protection_off_or_identity_unset stop ();
    end

    // Board ring wires: die r sends lane 0 -> (r + 1) mod 8 lane 0, lane 1 -> (r + 7) mod 8 lane 1.
    logic [7:0][1:0]              tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0]       tx_data, rx_data;
    logic [7:0][1:0][LINK_UB-1:0] tx_unit, rx_unit;

    // Optional card-level commit barrier.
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

        localparam string RANK_DIGEST_FILE =
            r == 0 ? DIGEST_FILE_0 : r == 1 ? DIGEST_FILE_1 :
            r == 2 ? DIGEST_FILE_2 : r == 3 ? DIGEST_FILE_3 :
            r == 4 ? DIGEST_FILE_4 : r == 5 ? DIGEST_FILE_5 :
            r == 6 ? DIGEST_FILE_6 : DIGEST_FILE_7;

        ergo_die_top #(
            .N_LANES          (N_LANES),
            .BUF_BEATS        (BUF_BEATS),
            .PAGE_BEATS       (PAGE_BEATS),
            .VERIFY_LAT       (VERIFY_LAT),
            .ACC_BITS         (ACC_BITS),
            .BF_FORM          (BF_FORM),
            .DW               (DW),
            .AP               (AP),
            .ACH              (ACH),
            .MAXCTX           (MAXCTX),
            .WIN              (WIN),
            .LAYERS           (LAYERS),
            .CTX_MAX          (CTX_MAX),
            .KV_LO            (KV_LO),
            .KV_HI            (KV_HI),
            .EXP_ROM_FILE     (EXP_ROM_FILE),
            .VW               (VW),
            .LUT              (LUT),
            .VERIFY_BUFFER    (VERIFY_BUFFER),
            .RXQ              (RXQ),
            .ZEROIZE_CLOCKS   (ZEROIZE_CLOCKS),
            .VOCAB            (VOCAB),
            .MODEL            (MODEL),
            .LAYOUT           (LAYOUT),
            .LINK_EMULATION   (LINK_EMULATION),
            .LINK_POSITION    (r),
            .ROOT_PAGES       (ROOT_PAGES),
            .ROOTS_PER_BLOCK  (ROOTS_PER_BLOCK),
            .DIGEST_FILE      (RANK_DIGEST_FILE),
            .MODEL_TAG        (MODEL_TAG),
            .LINK_MAX_WORDS   (LINK_MAX_WORDS),
            .LINK_UNITS       (LINK_UNITS),
            .LINK_BIND        (LINK_BIND),
            .LINK_OVERLAP     (LINK_OVERLAP),
            .LINK_NU          (LINK_NU),
            .LINK_UB          (LINK_UB),
            .SCHED_FILE       (SCHED_FILE),
            .SCHED_WORDS      (SCHED_WORDS),
            .ROOT_CHECK       (ROOT_CHECK),
            .ROOT_SPLIT       (ROOT_SPLIT),
            .ROOT_HI_BASE     (ROOT_HI_BASE),
            .HASH_SHARE       (HASH_SHARE),
            .EXPERT_HIDE      (EXPERT_HIDE),
            .HIDE_GAP         (HIDE_GAP),
            .LAYOUT_BIND      (LAYOUT_BIND),
            .TOKEN_MIN_CLOCKS (TOKEN_MIN_CLOCKS),
            .LEASE_TOKENS     (LEASE_TOKENS),
            .LEASE_CLOCKS     (LEASE_CLOCKS),
            .PIN_ERASE_AT     (PIN_ERASE_AT),
            .PIN_RUN_AT       (PIN_RUN_AT)
        ) dt (
            .clk               (clk),
            .rst_n             (rst_n),
            .live              (live[r]),
            .go                (go[r]),
            .run_enable        (run_enable[r]),
            .zeroize           (zeroize[r]),
            .erased            (erased[r]),
            .erased_b          (erased_b[r]),
            .fault_out         (fault_out[r]),
            .lp_chal_valid     (lp_chal_valid[r]),
            .lp_chal           (lp_chal[256*r +: 256]),
            .lp_lease_no       (lp_lease_no[32*r +: 32]),
            .lp_ready          (lp_ready[r]),
            .lp_valid          (lp_valid[r]),
            .lp_tag            (lp_tag[256*r +: 256]),
            .adm_data_valid    (adm_data_valid[r]),
            .adm_data_ready    (adm_data_ready[r]),
            .adm_data          (adm_data[512*r +: 512]),
            .adm_data_last     (adm_data_last[r]),
            .admitted          (admitted[r]),
            .adm_busy          (adm_busy[r]),
            .adm_read_valid    (adm_read_valid[r]),
            .adm_read_ready    (adm_read_ready[r]),
            .adm_read_index    (adm_read_index[32*r +: 32]),
            .adm_root_valid    (adm_root_valid[r]),
            .adm_root_data     (adm_root_data[256*r +: 256]),
            .adm_root_block    (adm_root_block[32*r +: 32]),
            .wkey_valid        (wkey_valid[r]),
            .wkey_ready        (wkey_ready[r]),
            .wkey              (wkey[256*r +: 256]),
            .wkey_salt         (wkey_salt[256*r +: 256]),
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
            .vec_layer         (vec_layer[8*r +: 8])
        );
    end
endmodule
