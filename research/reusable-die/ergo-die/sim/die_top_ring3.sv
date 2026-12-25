// die_top_ring3: one real die and seven link stubs on one board ring,
// for sim/tb_top3.cpp. SIMULATION ONLY.
//   rank REAL   ergo_die_top (controls + collective sequencer + the whole datapath, real GCM page openers). The
//               golden image is die REAL's (sim/build_image.py --die REAL), so the real die sits at ring position
//               and rank REAL (default 0; the die-top controls use 3, where a page_base without the rank differs).
//   the others  ergo_peer_stub (ergo_controls + ergo_gather_seq, the payload from the testbench).
// Ring: die r's link lane 0 goes to rank r+1, lane 1 to rank r-1, wired directly (as sim/link_ring.sv); every die
// is bound to rank r. Admission uses the test root set of sim/gen_controls_vectors.py (8 pages, 4 roots per block,
// MODEL_TAG below) on all eight dies. LINK_EMULATION = 1: the published emulation identities (protocol and traces
// only; no secrecy). emu_salt is mixed into every die's emulation entropy material (change it at every bring-up).
//
// Commit barrier: with BARRIER = 1 (default) every col_commit is the AND of the eight col_prepared (the board's
// optional AND); with BARRIER = 0 every col_commit is tied high.
// Session generation: ses_generation goes to the real die. ergo_die_top maps (ses_generation, its 20-bit position)
// onto the link's 32-bit generation and 15-bit position before its sequencer; this ring does not repeat that
// mapping. It shows what the real die's sequencer was given (obs_link_generation, obs_link_position) and the bench
// hands exactly those to the seven stubs with each collective (st_generation, st_position), so all eight
// sequencers get the same link fields whatever the mapping is. obs_position is the die's own (token) position.
//
// The real die's memory ports (req_*, rsp_*, kv_wr_*), token ports and observation outputs are this module's
// ports under ergo_die_top's names. The stubs' testbench side is gathered into vectors indexed by rank; index REAL
// of every stub vector is unused (zero). real_rank shows REAL to the bench. All stubs take the same collective fields (st_generation, st_position,
// st_layer, st_stage, st_words) and the same read address (st_rd_origin, st_rd_idx); st_go and st_use_tb are per stub.
// Payload: st_ld_idx[7r +: 7] names the word stub r wants; drive st_ld_data[256r +: 256] in the same clock.
//
// Observation of the real die's sequencer (cross-module reads, no RTL change): obs_req is high in the clock the
// die's request is accepted, with obs_layer, obs_stage, obs_words, obs_position; obs_done is the sequencer's done;
// obs_busy its busy. These read dt.g_req_*, dt.g_done, dt.g_busy and the ports of dt.gseq by name.
// Link tamper, for later control scenarios (the test's adversary on the board): while flip[2r+d] is high, bit
// flip_bit of the flit offered to die r on receive lane d is inverted. rx_fire shows each lane's accepted flits.
//
// Parameters (Verilator's -G reaches only the top module): only those sim/build_top3.sh sets are repeated here and
// passed down; build_top3.sh always sets LAYERS, CTX_MAX, MAXCTX, KV_LO, KV_HI, SCHED_WORDS, the three files, AP,
// MODEL and LAYOUT, so their defaults below are never used by it. Every other parameter of ergo_die_top (DW, ACH,
// WIN, BUF_BEATS, VW, RXQ, VOCAB, ...) keeps ergo_die_top's own default, so a change of a default there is followed
// here; to override one of them from the command line, add it to this list and to the instance. The admission set is
// fixed to the test roots. LINK_UNITS: the die link's units on all eight dies (the real die and the stubs); the
// unit tags are wired round the ring with the flits. build_top3.sh builds with 1 unless -GLINK_UNITS is given.
module die_top_ring3 import qwen_card_shape::*; #(
    parameter bit BARRIER    = 1,
    parameter int N_LANES    = 128,
    parameter int AP         = 4,
    parameter int LAYERS     = 2,
    parameter int CTX_MAX    = 4096,
    parameter int MAXCTX     = 4096,
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter     LUT        = "sigmoid_q32.hex",
    parameter     SCHED_FILE = "sched.hex",
    parameter int SCHED_WORDS = 159,
    // Unbound until the build supplies the Ergo model and layout commitments.
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int LINK_MAX_WORDS = 64,
    parameter     DIGEST_FILE      = "src/test-root-digests.hex",
    parameter int STUB_LANES       = 4,
    parameter int LINK_UNITS       = 1,
    parameter int REAL             = 0,
    // the share binding on all eight dies (ergo_die_top LINK_BIND, the stubs' LINK_BIND). Each stub is
    // given the token of a position in the clock the real die's datapath reads it (dt.dp_tok_use), so the eight
    // transcripts agree; a board that gives dies different tokens is the ring test's `token` scenario (tb_link_ring.cpp).
    parameter bit LINK_BIND        = 1'b1,
    parameter bit LINK_OVERLAP     = 1'b1,     // the binding's check during the exchange, on all eight dies
    parameter int LINK_NU          = LINK_UNITS + (LINK_BIND ? 1 : 0),
    parameter int LINK_UB          = LINK_NU > 1 ? $clog2(LINK_NU) : 1,
    // the real die's admitted root table (the stubs keep the 8-page test table of DIGEST_FILE) and the page check,
    // layout check and fetch-pattern settings of ergo_die_top, at its defaults. build_top3.sh sets them (PPROT=0: all off, a test build).
    parameter int REAL_ROOT_PAGES      = 8,
    parameter int REAL_ROOTS_PER_BLOCK = 4,
    parameter     REAL_DIGEST_FILE     = "src/test-root-digests.hex",
    parameter int ROOT_SPLIT       = -1,
    parameter int ROOT_HI_BASE     = 0,
    parameter bit ROOT_CHECK       = 1,
    parameter int HASH_SHARE       = 1,
    parameter int EXPERT_HIDE      = 0,
    parameter int HIDE_GAP         = 12288,
    parameter bit LAYOUT_BIND      = 1,
    // the real die's pin clocks (ergo_die_top PIN_ERASE_AT, PIN_RUN_AT). This bench's bring-up (reset
    // to linked) measured 642,918 clocks; PIN_RUN_AT = 655,360 (640 x 1024) is just above it. The bench reads the
    // die's own run pair and wipe (below) for its checks; it also gives the real die's
    // three board pins and these two clocks to tb_top3, which checks the pins (P1-P3).
    // 655,360 is enough for a two-layer root table only. build_top3.sh's PIN_RUN_AT sets the die's and the stubs'
    // deadline together, for a die with a larger table (4,194,304 for 64 layers). PEER_PIN_RUN_AT is the stubs'.
    parameter longint PIN_ERASE_AT = 64'd16384,
    parameter longint PIN_RUN_AT   = 64'd655360,
    parameter longint PEER_PIN_RUN_AT = 64'd2097152
)(
    input  logic clk, rst_n,
    // bring-up, all eight dies (bit or slice r = die r)
    input  logic [7:0] live,
    input  logic [15:0] erase_done_in,                 // stubs only (the real die's comes from its own sweeps)
    input  logic [7:0] adm_data_valid, adm_data_last,
    input  logic [8*512-1:0] adm_data,
    output logic [7:0] adm_data_ready, admitted, adm_error,
    input  logic [7:0] wkey_valid, input logic [255:0] wkey, output logic [7:0] wkey_ready, keyed,
    input  logic [255:0] wkey_salt,              // the image's salt (all dies)
    input  logic [255:0] kv_emulation_seed,
    input  logic [31:0] emu_salt,
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked,
    output logic [7:0] run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    input  logic [31:0] ses_generation,
    output logic [2:0] real_rank,
    // the real die (rank REAL)
    input  logic go,
    output logic sched_done,
    input  logic tok_we, input logic [31:0] tok_id,
    output logic token_valid, input logic token_ready, output logic [17:0] token_out,
    output logic [N_LANES-1:0]     req_valid, req_tag,
    output logic [N_LANES*32-1:0]  req_addr,
    input  logic [N_LANES-1:0]     rsp_valid, rsp_tag,
    input  logic [N_LANES*512-1:0] rsp_data,
    output logic kv_wr_valid, input logic kv_wr_ready,
    output logic [6:0] kv_wr_lane, output logic [31:0] kv_wr_addr, output logic [511:0] kv_wr_data, output logic kv_wr_last,
    input  logic kv_wr_ack_valid, kv_wr_ack_error, output logic kv_wr_ack_ready,
    output logic desc_done, run_done, starved, ctx_full,
    output logic [31:0] done_idx, output logic [4:0] done_role,
    output logic [5:0] vec_pc, output logic [7:0] vec_layer,
    output logic [N_LANES-1:0] lane_faults, open_faults, lane_fault_rx,
    output logic kv_fault, attn_err, num_err, core_fault, link_fault,
    output logic obs_req, obs_done, obs_busy,
    output logic [7:0] obs_layer, obs_stage, obs_words, output logic [31:0] obs_position,
    output logic [31:0] obs_link_generation, output logic [15:0] obs_link_position,
    // the stubs (every rank but REAL; index REAL unused)
    input  logic [7:0] st_go, st_use_tb,
    input  logic [7:0] st_layer, st_stage, st_words, input logic [15:0] st_position, input logic [31:0] st_generation,
    output logic [7:0] st_taken, st_busy, st_done, st_seq_fault, st_need,
    output logic [8*8-1:0] st_n_layer, st_n_stage, output logic [8*16-1:0] st_n_position, output logic [8*32-1:0] st_n_generation,
    output logic [8*7-1:0] st_ld_idx, input logic [8*256-1:0] st_ld_data,
    input  logic [2:0] st_rd_origin, input logic [6:0] st_rd_idx,
    output logic [8*256-1:0] st_rd_data, st_rd_data_b, output logic [8*7-1:0] st_rd_half,
    // board
    output logic [7:0] col_prepared,
    input  logic [15:0] flip, input logic [7:0] flip_bit,
    output logic [15:0] rx_fire,
    output logic [15:0] prot_status,         // the real die's ergo_die_top prot_status
    // the real die's board pins, and the pin clocks it was built with
    output logic real_pin_run, real_pin_wipe, real_pin_fault,
    output logic [63:0] pin_run_at_o, pin_erase_at_o
);
    assign pin_run_at_o = 64'(PIN_RUN_AT); assign pin_erase_at_o = 64'(PIN_ERASE_AT);
    logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0] tx_data, rx_data, rx_wire;
    logic [7:0][1:0][LINK_UB-1:0] tx_unit, rx_unit;
    localparam logic [255:0] TAG = MODEL;
    wire commit = !BARRIER || (&col_prepared);
    logic real_tok_use; logic [31:0] real_tok_id;
    if (REAL < 0 || REAL > 7) begin: bad_real $fatal(1, "die_top_ring3: REAL must be 0 to 7"); end
    assign real_rank = 3'(REAL);
    for (genvar r = 0; r < 8; r++) begin: dies
        localparam int UP = (r + 1) % 8, DN = (r + 7) % 8;
        assign rx_valid[r][0] = tx_valid[DN][0]; assign rx_wire[r][0] = tx_data[DN][0]; assign tx_ready[DN][0] = rx_ready[r][0];
        assign rx_valid[r][1] = tx_valid[UP][1]; assign rx_wire[r][1] = tx_data[UP][1]; assign tx_ready[UP][1] = rx_ready[r][1];
        assign rx_unit[r][0] = tx_unit[DN][0]; assign rx_unit[r][1] = tx_unit[UP][1];
        for (genvar d = 0; d < 2; d++) begin: lanes
            assign rx_data[r][d] = rx_wire[r][d] ^ (flip[2*r+d] ? 256'd1 << flip_bit : 256'd0);
            assign rx_fire[2*r+d] = rx_valid[r][d] && rx_ready[r][d];
        end
        wire [255:0] emu = (256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)) ^ {160'd0, emu_salt, 64'd0};
        /* verilator lint_off UNUSEDSIGNAL */
        logic [RANK_BITS-1:0] lr;
        /* verilator lint_on UNUSEDSIGNAL */
        if (r == REAL) begin: g
            /* verilator lint_off UNUSEDSIGNAL */
            logic abusy, arr, arv, lbusy; logic [255:0] ard; logic [31:0] arb;
            /* verilator lint_on UNUSEDSIGNAL */
            // the emulation lease authority grants the real die every lease it asks for
            logic lp_chal_valid, lp_ready, lp_valid; logic [255:0] lp_chal, lp_tag; logic [31:0] lp_lease_no;
            /* verilator lint_off UNUSEDSIGNAL */
            logic dt_fault_out, dt_run_pin, dt_wipe_pin;
            /* verilator lint_on UNUSEDSIGNAL */
            // the die's run_enable and zeroize pins are session-sticky registers
            // for the board. This bench's checks (I2, I3, the DENY and wipe scenarios) are about the die's own run
            // pair and wipe, so it reads those by hierarchical name.
            assign run_enable[r] = dt.run_en_i && !dt.run_enable_n;
            assign real_pin_run = dt_run_pin; assign real_pin_wipe = dt_wipe_pin; assign real_pin_fault = dt_fault_out;
            assign zeroize[r] = dt.wipe_i;
            ergo_live_authority_sim #(.MODEL(MODEL), .LAYOUT(LAYOUT), .MODEL_TAG(TAG),
                // the real die's root table, from which it computes admit_digest
                .ROOT_PAGES(REAL_ROOT_PAGES), .ROOTS_PER_BLOCK(REAL_ROOTS_PER_BLOCK),
                .DIGEST_FILE(REAL_DIGEST_FILE)) lease_authority(.clk, .rst_n, .hold(1'b0), .chal_valid(lp_chal_valid),
                .chal(lp_chal), .lease_no(lp_lease_no), .ready(lp_ready), .valid(lp_valid), .tag(lp_tag));
            ergo_die_top #(.N_LANES(N_LANES), .AP(AP), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX), .MAXCTX(MAXCTX), .KV_LO(KV_LO),
                           .KV_HI(KV_HI), .EXP_ROM_FILE(EXP_ROM_FILE), .LUT(LUT), .SCHED_FILE(SCHED_FILE),
                           .SCHED_WORDS(SCHED_WORDS), .MODEL(MODEL), .LAYOUT(LAYOUT), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS),
                           .LINK_MAX_WORDS(LINK_MAX_WORDS), .LINK_UNITS(LINK_UNITS), .LINK_BIND(LINK_BIND), .LINK_OVERLAP(LINK_OVERLAP), .LINK_EMULATION(1), .LINK_POSITION(r),
                           .ROOT_PAGES(REAL_ROOT_PAGES), .ROOTS_PER_BLOCK(REAL_ROOTS_PER_BLOCK), .DIGEST_FILE(REAL_DIGEST_FILE),
                           .MODEL_TAG(TAG), .ROOT_SPLIT(ROOT_SPLIT), .ROOT_HI_BASE(ROOT_HI_BASE), .ROOT_CHECK(ROOT_CHECK),
                           .HASH_SHARE(HASH_SHARE), .EXPERT_HIDE(EXPERT_HIDE), .HIDE_GAP(HIDE_GAP), .LAYOUT_BIND(LAYOUT_BIND),
                           .PIN_ERASE_AT(PIN_ERASE_AT), .PIN_RUN_AT(PIN_RUN_AT)) dt (
                .clk, .rst_n, .live(live[r]), .go,
                .run_enable(dt_run_pin), .zeroize(dt_wipe_pin), .erased(erased[r]), .erased_b(erased_b[r]),
                .fault_out(dt_fault_out), .lp_chal_valid, .lp_chal, .lp_lease_no, .lp_ready, .lp_valid, .lp_tag,
                .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
                .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_busy(abusy),
                .adm_read_valid(1'b0), .adm_read_ready(arr), .adm_read_index(32'd0), .adm_root_valid(arv),
                .adm_root_data(ard), .adm_root_block(arb),
                .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .wkey_salt, .keyed(keyed[r]),
                .token_valid, .token_ready, .token_out,
                .kv_emulation_seed(kv_emulation_seed ^ 256'(r)), .ses_generation,
                .link_bind_valid(link_bind_valid[r]), .link_bind_ready(link_bind_ready[r]), .link_bind_rank(RANK_BITS'(r)),
                .link_emu_material(emu), .linked(linked[r]), .link_busy(lbusy), .link_rank(lr),
                .link_tx_valid(tx_valid[r]), .link_tx_ready(tx_ready[r]), .link_tx_data(tx_data[r]),
                .link_rx_valid(rx_valid[r]), .link_rx_ready(rx_ready[r]), .link_rx_data(rx_data[r]),
                .link_tx_unit(tx_unit[r]), .link_rx_unit(rx_unit[r]),
                .col_prepared(col_prepared[r]), .col_commit(commit),
                .sched_done, .tok_we, .tok_id,
                .req_valid, .req_tag, .req_addr, .rsp_valid, .rsp_tag, .rsp_data,
                .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last,
                .kv_wr_ack_valid, .kv_wr_ack_error, .kv_wr_ack_ready,
                .desc_done, .run_done, .starved, .ctx_full, .done_idx, .done_role, .vec_pc, .vec_layer);
            // the die has one fault line. The bench still reads the detail, by hierarchical name.
            assign permit[r] = dt.permit; assign revoked[r] = dt.revoked; assign die_error[r] = dt.die_error;
            assign fault[r] = dt.fault; assign adm_error[r] = dt.adm_error;
            assign lane_faults = dt.lane_faults; assign open_faults = dt.open_faults; assign lane_fault_rx = dt.lane_fault_rx;
            assign kv_fault = dt.kv_fault; assign attn_err = dt.attn_err; assign num_err = dt.num_err;
            assign core_fault = dt.core_fault; assign link_fault = dt.link_fault;
            assign prot_status = dt.prot_status;      // an internal signal of the die top, read by name
            assign obs_req = dt.g_req_valid && dt.g_req_ready;
            assign obs_done = dt.g_done;
            assign obs_busy = dt.g_busy;
            assign obs_layer = dt.g_req_layer;
            assign obs_stage = dt.g_req_stage;
            assign obs_words = dt.g_req_words;
            assign obs_position = 32'(dt.g_req_position);
            assign obs_link_generation = dt.gseq.ses_generation;
            assign real_tok_use = dt.dp_tok_use;
            assign real_tok_id = dt.dp_tok_use_id;
            assign obs_link_position = dt.gseq.req_position;
            assign st_taken[r] = 1'b0; assign st_busy[r] = 1'b0; assign st_done[r] = 1'b0; assign st_seq_fault[r] = 1'b0;
            assign st_need[r] = 1'b0;
            assign st_n_layer[8*r +: 8] = '0; assign st_n_stage[8*r +: 8] = '0; assign st_n_position[16*r +: 16] = '0;
            assign st_n_generation[32*r +: 32] = '0;
            assign st_ld_idx[7*r +: 7] = '0; assign st_rd_data[256*r +: 256] = '0; assign st_rd_data_b[256*r +: 256] = '0;
            assign st_rd_half[7*r +: 7] = '0;
        end else begin: g
            ergo_peer_stub #(.N_LANES(STUB_LANES), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .LINK_POSITION(r), .ROOT_PAGES(8),
                             .ROOTS_PER_BLOCK(4), .DIGEST_FILE(DIGEST_FILE), .MODEL_TAG(TAG),
                             .LINK_MAX_WORDS(LINK_MAX_WORDS), .LINK_UNITS(LINK_UNITS), .LINK_BIND(LINK_BIND), .LINK_OVERLAP(LINK_OVERLAP),
                             .PIN_RUN_AT(PEER_PIN_RUN_AT)) s (
                .clk, .rst_n, .live(live[r]), .ext_die_fault(1'b0), .erase_done_in(erase_done_in[2*r +: 2]),
                .run_enable(run_enable[r]), .zeroize(zeroize[r]), .erased(erased[r]), .erased_b(erased_b[r]),
                .permit(permit[r]), .revoked(revoked[r]), .die_error(die_error[r]), .fault(fault[r]),
                .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
                .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_error(adm_error[r]),
                .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .wkey_salt, .keyed(keyed[r]),
                .kv_emulation_seed(kv_emulation_seed ^ 256'(r)),
                .link_bind_valid(link_bind_valid[r]), .link_bind_ready(link_bind_ready[r]), .link_bind_rank(RANK_BITS'(r)),
                .link_emu_material(emu), .linked(linked[r]), .link_rank(lr),
                .link_tx_valid(tx_valid[r]), .link_tx_ready(tx_ready[r]), .link_tx_data(tx_data[r]),
                .link_rx_valid(rx_valid[r]), .link_rx_ready(rx_ready[r]), .link_rx_data(rx_data[r]),
                .link_tx_unit(tx_unit[r]), .link_rx_unit(rx_unit[r]),
                .tb_need(st_need[r]), .tb_layer(st_n_layer[8*r +: 8]), .tb_stage(st_n_stage[8*r +: 8]),
                .tb_position(st_n_position[16*r +: 16]), .tb_generation(st_n_generation[32*r +: 32]),
                .tb_go(st_go[r]), .tb_words(st_words), .tb_use_tb(st_use_tb[r]),
                .tbi_layer(st_layer), .tbi_stage(st_stage), .tbi_position(st_position), .tbi_generation(st_generation),
                .tb_taken(st_taken[r]),
                .tb_ld_idx(st_ld_idx[7*r +: 7]), .tb_ld_data(st_ld_data[256*r +: 256]),
                .tb_busy(st_busy[r]), .tb_done(st_done[r]), .tb_seq_fault(st_seq_fault[r]),
                .tb_rd_origin(RANK_BITS'(st_rd_origin)), .tb_rd_idx(st_rd_idx),
                .tb_rd_data(st_rd_data[256*r +: 256]), .tb_rd_data_b(st_rd_data_b[256*r +: 256]),
                .tb_rd_half(st_rd_half[7*r +: 7]),
                .col_prepared(col_prepared[r]), .col_commit(commit),
                /* verilator lint_off PINCONNECTEMPTY */
                .tb_tok_valid(real_tok_use), .tb_tok_data(real_tok_id), .tb_chain());
                /* verilator lint_on PINCONNECTEMPTY */
        end
    end
endmodule
