// Revision-3 Ergo MoE die top (revision 3): the whole die in one module.
//
//   ergo_controls    the hardened inference-only controls, unchanged modules of k3-lka1-z2s-fh (CONTROLS.md):
//                    operating permission and revocation, zeroize, AWIC root admission, weight-key gate, LKA1 and
//                    the die-link frames (gather_rank), token egress gate
//   ergo_gather_seq  the die-link collective sequencer: every all-gather of the step (norm partials, vectors,
//                    router scores, head candidates), each under its own (layer, stage) nonce (C8)
//   ergo_die_dp      the datapath: streaming core with every lane behind the AES-256-GCM page opener, the K/V
//                    path with its writer and the attention unit, the vector path
//
// Wiring, as CONTROLS.md section 5 says:
//   go            = board go && run_enable (live, no fault, no flush, admitted, keyed, linked)
//   permit        = dp_permit: run_enable without the same clock's fault term, which drops one clock after a
//                   fault. The K/V context's fault is gated by its permit, so run_enable here was a
//                   combinational loop (run_enable -> permit -> K/V fault -> die_fault -> run_enable) that
//                   oscillates on a K/V fault; like the link frames' clear (gx_en_q), it now follows one clock late
//   wipe          = zeroize: lanes sweep their rings; sequencer, consumer, K/V path, attention and the vector
//                   path are held in reset
//   lane keys     = lane_session_n, lane_key_valid, lane_key from the weight-key gate; key_ready of every lane back
//   page_base     = {link_rank, lane} << 22: the rank bound at LKA1, never a separate strap (C3, C14)
//   lane_fault    = each lane's fault -> revocation port_error
//   die_fault     = the datapath's fault (attention, K/V record or fence, token id out of range, a numeric unit
//                   out of range, a non-finite weight) or a refused die-link request
//   erase_done_in = the AND of every sweep, two lines
//   tok_in        = the token reduced from the eight dies' head candidates; token_valid / token_out leave only
//                   through ergo_controls' gate
//   schedule      = a ROM (SCHED_FILE; a mask ROM in the ASIC). No pin reaches cfg_we.
//   tok_id        = the next step's token id from the board (prompt or the released token)
//   ses_generation = the session generation from the board, equal on the eight dies; the sequencer refuses a
//                   (generation, position, layer, stage) that does not advance, so a stale value cannot reuse a nonce.
//                   27 bits are used (the position's upper five bits take the link generation's low five)
//   ctx_full      = the session has reached min(loaded limit, CTX_MAX, the layout's global K/V capacity): no token
//                   is taken at that position, nothing of it is started, no fault is raised and no key is dropped
//   kv_ctx_full   = the K/V path refused a region or newest record at a position >= its CTX_MAX (the user's history
//                   is full); it falls when the user is dropped or bound again. Not a fault.
//
// The memory: the lanes' read requests, and one write bus (kv_wr_*) that is fenced to [KV_LO, KV_HI) at build
// time. There is no other signal from this module to the memory.
module ergo_die_top import qwen_card_shape::*; #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 68,               // 68 beats = 4,352 B (revision 3, CONTROLS.md C1: the opener keeps up with 27% margin; 34 beats had 1.5%)
    parameter int VERIFY_LAT = 40,
    parameter int ACC_BITS   = 48,
    parameter int BF_FORM    = 2,              // BF16 lane rounding (ergo_lane_mac): 2 = two-stage half up
    parameter int DW         = 8,
    parameter int AP         = 16,
    parameter int ACH        = 8,
    parameter int MAXCTX     = 131072,         // the attention store's depth in positions (a power of two, >= CTX_MAX)
    parameter int WIN        = 512,
    parameter int LAYERS     = 64,
    parameter int CTX_MAX    = 131072,         // MAX_CTX of revision 3: the build's context limit, at most 1,048,576
    parameter logic [31:0] KV_LO = 32'h1000_0000,
    parameter logic [31:0] KV_HI = 32'h1000_0000,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter int VW         = 16,
    parameter     LUT        = "sigmoid_q32.hex",
    parameter bit VERIFY_BUFFER = 1,
    parameter int RXQ        = 128,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int VOCAB      = 262144,
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int LINK_EMULATION = -1,
    parameter int LINK_POSITION  = -1,
    parameter int ROOT_PAGES       = 134705,
    parameter int ROOTS_PER_BLOCK  = 1024,
    parameter     DIGEST_FILE      = "root-block-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f,
    parameter int LINK_MAX_WORDS   = 64,
    // die-link units (ergo_controls LINK_UNITS; DESIGN.md section 6): the Ergo die is built with 16 (measured in
    // results/20261206-r3-link-units/), the default here. Every die on a ring must have the same count;
    // sim/die_top_ring3.sv passes its own LINK_UNITS to this top and to its peer stubs.
    parameter int LINK_UNITS       = 16,
    parameter int LINK_UB          = LINK_UNITS > 1 ? $clog2(LINK_UNITS) : 1,   // derived
    parameter     SCHED_FILE       = "sched.hex",
    parameter int SCHED_WORDS      = 159
)(
    input  logic clk, rst_n,
    // board: permission, bring-up, token
    input  logic live, go,
    output logic run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    input  logic adm_data_valid, output logic adm_data_ready,
    input  logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_busy, adm_error,
    input  logic adm_read_valid, output logic adm_read_ready, input logic [31:0] adm_read_index,
    output logic adm_root_valid, output logic [255:0] adm_root_data, output logic [31:0] adm_root_block,
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey,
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
    output logic [7:0]  vec_layer,
    output logic [N_LANES-1:0] lane_faults, open_faults, lane_fault_rx,
    output logic        kv_fault, attn_err, num_err, core_fault, link_fault
);
    logic lane_session_n, lane_key_valid;
    logic [255:0] lane_key;
    logic [N_LANES-1:0] lane_key_ready;
    logic [1:0] erase_done;
    logic dp_fault, tok_in_valid, tok_in_ready;
    logic dp_permit;                         // ergo_controls -> the datapath's permit (header)
    logic [17:0] tok_in;
    // die link
    logic gx_clear, gx_loading;
    logic [LINK_UNITS-1:0] gx_phase_start, gx_output_enable;
    logic [RANK_BITS-1:0] gx_phase, gx_read_origin;
    logic [15:0] gx_generation, gx_generation_high, gx_position;
    logic [31:0] gx_link_sequence;
    logic [7:0] gx_layer_id, gx_stage_id;
    logic [6:0] gx_half_words;
    logic [LINK_UNITS-1:0][1:0] gx_local_valid, gx_local_ready, gx_filled, gx_phase_done, gx_fault;
    logic [LINK_UNITS-1:0][1:0][255:0] gx_local_data, gx_result_data;
    logic [5:0] gx_read_index;
    logic g_req_valid, g_req_ready, g_done, g_busy;
    logic [7:0] g_req_layer, g_req_stage, g_req_words;
    logic [19:0] g_req_position;
    // The position is 20 bits; the link's descriptor has a 15-bit position (its bit 15 selects the frame kind) and
    // a 32-bit generation. The position's upper five bits ride in the generation's low five, under 27 bits of the
    // board's session generation: {generation, position, layer} still only ever advances inside a session, which
    // is what the sequencer's refusal needs, and every (session, position) has its own traffic nonce.
    wire [31:0] link_generation = {ses_generation[26:0], g_req_position[19:15]};
    wire [15:0] link_position = {1'b0, g_req_position[14:0]};
    wire unused_gen = ^ses_generation[31:27];
    logic [6:0] g_ld_idx, g_rd_idx, g_rd_half;
    logic [255:0] g_ld_data, g_rd_data, g_rd_data_b;
    logic [2:0] g_rd_origin;
    logic kv_key_valid;
    logic [255:0] kv_record_key;
    // An address leaves the die only with its request (review M-T3): an idle lane shows zero, not the table entry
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
                    .LINK_UNITS(LINK_UNITS)) ctl (
        .clk, .rst_n, .live, .die_fault(dp_fault || link_fault), .lane_fault(lane_faults), .erase_done_in(erase_done),
        .run_enable, .dp_permit, .zeroize, .erased, .erased_b, .permit, .revoked, .die_error, .fault,
        .adm_data_valid, .adm_data_ready, .adm_data, .adm_data_last, .admitted, .adm_busy, .adm_error,
        .adm_read_valid, .adm_read_ready, .adm_read_index, .adm_root_valid, .adm_root_data, .adm_root_block,
        .wkey_valid, .wkey_ready, .wkey, .keyed, .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready,
        .tok_in_valid, .tok_in, .tok_in_ready, .token_valid, .token_ready, .token_out,
        .kv_emulation_seed, .kv_key_valid, .kv_record_key,
        .link_bind_valid, .link_bind_ready, .link_bind_rank, .link_emu_material, .linked, .link_busy, .link_rank,
        .link_tx_valid, .link_tx_ready, .link_tx_data, .link_rx_valid, .link_rx_ready, .link_rx_data,
        .link_tx_unit, .link_rx_unit,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);

    ergo_gather_seq #(.MAX_WORDS(LINK_MAX_WORDS), .STAGES(32), .UNITS(LINK_UNITS)) gseq (
        .clk, .rst_n, .run_enable, .linked, .ses_generation(link_generation),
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
                  .SCHED_WORDS(SCHED_WORDS)) dp (
        .clk, .rst_n, .go(go && run_enable), .permit(dp_permit), .wipe(zeroize),
        .lane_session_n, .lane_key_valid, .lane_key, .lane_key_ready, .link_rank(3'(link_rank)),
        .kv_emulation_seed, .erase_done, .lane_faults, .open_faults, .lane_fault_rx, .dp_fault, .sched_done,
        .tok_we, .tok_id, .req_valid, .req_tag, .req_addr(req_addr_raw), .rsp_valid, .rsp_tag, .rsp_data,
        .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last,
        .kv_wr_ack_valid, .kv_wr_ack_error, .kv_wr_ack_ready,
        .g_req_valid, .g_req_ready, .g_req_layer, .g_req_stage, .g_req_words, .g_req_position,
        .g_ld_idx, .g_ld_data, .g_done, .g_rd_origin, .g_rd_idx, .g_rd_data, .g_rd_data_b,
        .tok_valid(tok_in_valid), .tok_ready(tok_in_ready), .tok(tok_in),
        .desc_done, .run_done, .starved, .ctx_full, .kv_ctx_full_o(kv_ctx_full), .done_idx, .done_role, .q_valid_o, .q_role_o, .vec_pc, .vec_layer, .attn_phase,
        .kv_fault, .attn_err, .num_err, .core_fault, .kv_idle);
    // The K/V record key of ergo_controls is not used: ergo_kv_path derives its own inside ergo_kv_ctx and the key
    // never leaves that module.
    wire unused_top = ^{kv_key_valid, kv_record_key, g_busy, g_rd_half, attn_phase, kv_idle, q_valid_o, q_role_o};
endmodule
