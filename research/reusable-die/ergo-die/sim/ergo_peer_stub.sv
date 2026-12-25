// ergo_peer_stub: a ring neighbour for the end-to-end test of one real die. SIMULATION ONLY.
// It is a complete link endpoint: one ergo_controls (bring-up, handshake, the
// hardened gather_rank) and one ergo_gather_seq, exactly as in a die; only the vector path is missing. The local
// payload of each collective comes from the testbench.
//
// HOW THE STUB JOINS A COLLECTIVE. Two ways; the testbench chooses per collective with tb_use_tb:
//   from the frames (tb_use_tb = 0): while its sequencer is free and the die is linked, the stub looks at the two
//       link receive lanes without taking anything. The first flit a neighbour offers for a new collective is a
//       gather_lane header whose upper 128 bits are the descriptor in clear. If it is a phase-0 header from that
//       neighbour to this rank, the stub reads generation, position, layer and stage from it and shows them
//       (tb_need high). The word count is NOT in the frames (a frame carries at most 32 words of a half, and an
//       odd count is padded), so the testbench gives it: tb_words with tb_go.
//   from the testbench (tb_use_tb = 1): the testbench gives generation, position, layer, stage and words itself
//       (tbi_*), with tb_go, without waiting for a neighbour. Use this to have the stubs ready before the real die.
//   In both, tb_taken is high in the clock the stub's sequencer accepts the request; the testbench must lower
//   tb_go (or show the next collective) from the next clock. A stub that follows the frames starts after its
//   neighbour has sealed its first frame, so stubs further round the ring start later: the collective is correct
//   but slower than between eight real dies.
//   The request goes through ergo_gather_seq as it is in a die: a repeated (generation, position, layer, stage) is
//   refused there and faults the stub, as it would a die.
//
// PAYLOAD. tb_ld_idx (a register) names the word the sequencer wants; the testbench must drive tb_ld_data with
// word tb_ld_idx of this stub's payload IN THE SAME CLOCK (the stub registers it). Indices >= tb_words are not used.
// RESULT. tb_done one clock, then tb_rd_origin, tb_rd_idx -> tb_rd_data (and tb_rd_data_b, the word tb_rd_half
// further on) two clocks later, until the next collective.
//
// Bring-up ports are ergo_controls' (same names); lane_key_ready is tied high and the token gate is unused.
// LINK_UNITS: the die link's units, as in a die (ergo_controls LINK_UNITS, ergo_gather_seq UNITS); link_tx_unit and
// link_rx_unit are the flits' unit tags, wired as the die top's.
// LINK_BIND: the share binding, as in a die (ergo_controls LINK_BIND, ergo_gather_seq BIND). The stub
// has no datapath, so the token of each position comes from the testbench: tb_tok_valid / tb_tok_data, one per
// position, before the position's first collective (pending ones are dropped by the stub's zeroize). tb_chain is
// the stub's transcript.
module ergo_peer_stub import qwen_card_shape::*; #(
    parameter int N_LANES        = 4,
    parameter int ZEROIZE_CLOCKS = 8194,
    parameter int LINK_POSITION  = -1,
    parameter int ROOT_PAGES       = 8,
    parameter int ROOTS_PER_BLOCK  = 4,
    parameter     DIGEST_FILE      = "src/test-root-digests.hex",
    parameter logic [255:0] MODEL_TAG = 256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7,
    parameter int LINK_MAX_WORDS   = 64,
    parameter int LINK_UNITS       = 1,
    parameter bit LINK_BIND        = 1'b0,
    parameter bit LINK_OVERLAP     = 1'b1,     // with LINK_BIND: ergo_gather_seq OVERLAP (the check during the exchange)
    parameter int FC_FREE_FAULTS   = 3,        // ergo_controls' fault counter: faults before a back-off (the die's 3)
    parameter longint PIN_RUN_AT   = 64'd2097152,   // ergo_controls' start deadline; a ring with a longer bring-up sets it
    parameter int LINK_NU          = LINK_UNITS + (LINK_BIND ? 1 : 0),
    parameter int LINK_UB          = LINK_NU > 1 ? $clog2(LINK_NU) : 1
)(
    input  logic clk, rst_n,
    // bring-up (ergo_controls)
    input  logic live, ext_die_fault,
    input  logic [1:0] erase_done_in,
    output logic run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    input  logic adm_data_valid, output logic adm_data_ready, input logic [511:0] adm_data, input logic adm_data_last,
    output logic admitted, adm_error,
    input  logic wkey_valid, output logic wkey_ready, input logic [255:0] wkey, output logic keyed,
    input  logic [255:0] wkey_salt,
    input  logic [255:0] kv_emulation_seed,
    input  logic link_bind_valid, output logic link_bind_ready, input logic [RANK_BITS-1:0] link_bind_rank,
    input  logic [255:0] link_emu_material,
    output logic linked,
    output logic [RANK_BITS-1:0] link_rank,
    output logic [1:0] link_tx_valid, input logic [1:0] link_tx_ready, output logic [1:0][255:0] link_tx_data,
    input  logic [1:0] link_rx_valid, output logic [1:0] link_rx_ready, input logic [1:0][255:0] link_rx_data,
    output logic [1:0][LINK_UB-1:0] link_tx_unit, input logic [1:0][LINK_UB-1:0] link_rx_unit,
    // the testbench's side
    output logic tb_need,                                   // a neighbour's frame asks for the collective shown
    output logic [7:0] tb_layer, tb_stage, output logic [15:0] tb_position, output logic [31:0] tb_generation,
    input  logic tb_go, input logic [7:0] tb_words,
    input  logic tb_use_tb,
    input  logic [7:0] tbi_layer, tbi_stage, input logic [15:0] tbi_position, input logic [31:0] tbi_generation,
    output logic tb_taken,
    output logic [6:0] tb_ld_idx, input logic [255:0] tb_ld_data,
    output logic tb_busy, tb_done, tb_seq_fault,
    input  logic [RANK_BITS-1:0] tb_rd_origin, input logic [6:0] tb_rd_idx,
    output logic [255:0] tb_rd_data, tb_rd_data_b, output logic [6:0] tb_rd_half,
    output logic col_prepared, input logic col_commit,
    input  logic tb_tok_valid, input logic [31:0] tb_tok_data,
    output logic [255:0] tb_chain
);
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
    logic seq_fault, req_ready;
    /* verilator lint_off UNUSEDSIGNAL */
    logic adm_busy, adm_read_ready, adm_root_valid, lane_session_n, lane_key_valid, tok_in_ready, token_valid, kv_key_valid, link_busy;
    logic [255:0] adm_root_data, lane_key, kv_record_key; logic [31:0] adm_root_block; logic [17:0] token_out;
    /* verilator lint_on UNUSEDSIGNAL */
    // the emulation lease authority grants this stub every lease it asks for (ergo_live_authority_sim.sv)
    logic lp_chal_valid, lp_ready, lp_valid; logic [255:0] lp_chal, lp_tag; logic [31:0] lp_lease_no;
    ergo_live_authority_sim #(.MODEL_TAG(MODEL_TAG), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
        .DIGEST_FILE(DIGEST_FILE)) lease_authority(.clk, .rst_n, .hold(1'b0), .chal_valid(lp_chal_valid), .chal(lp_chal),
        .lease_no(lp_lease_no), .ready(lp_ready), .valid(lp_valid), .tag(lp_tag));
    ergo_controls #(.N_LANES(N_LANES), .ZEROIZE_CLOCKS(ZEROIZE_CLOCKS), .LINK_EMULATION(1), .LINK_POSITION(LINK_POSITION),
                    .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .DIGEST_FILE(DIGEST_FILE),
                    .MODEL_TAG(MODEL_TAG), .LINK_MAX_WORDS(LINK_MAX_WORDS), .LINK_UNITS(LINK_UNITS),
                    .LINK_BIND(LINK_BIND), .FC_FREE_FAULTS(FC_FREE_FAULTS), .PIN_RUN_AT(PIN_RUN_AT)) c (
        .clk, .rst_n, .live, .die_fault(ext_die_fault || seq_fault), .num_fault(1'b0), .lane_fault('0), .erase_done_in,
        .lp_chal_valid, .lp_chal, .lp_lease_no, .lp_ready, .lp_valid, .lp_tag,          // the lease port
        .run_enable, .zeroize, .erased, .erased_b, .permit, .revoked, .die_error, .fault,
        .adm_data_valid, .adm_data_ready, .adm_data, .adm_data_last, .admitted, .adm_busy, .adm_error,
        .adm_read_valid(1'b0), .adm_read_ready, .adm_read_index(32'd0), .adm_root_valid, .adm_root_data, .adm_root_block,
        .wkey_valid, .wkey_ready, .wkey, .wkey_salt, .keyed, .lane_session_n, .lane_key_valid, .lane_key,
        .lane_key_ready({N_LANES{1'b1}}),
        .tok_in_valid(1'b0), .tok_in(18'd0), .tok_in_ready, .token_valid, .token_ready(1'b0), .token_out,
        .kv_emulation_seed, .kv_key_valid, .kv_record_key,
        .link_bind_valid, .link_bind_ready, .link_bind_rank, .link_emu_material, .linked, .link_busy, .link_rank,
        .link_tx_valid, .link_tx_ready, .link_tx_data, .link_rx_valid, .link_rx_ready, .link_rx_data,
        .link_tx_unit, .link_rx_unit, .gx_tx_hold,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);

    // ---- what the neighbours' frames ask for (observation of the receive lanes; nothing is taken) ----
    // gather_lane's header flit: {descriptor[127:0], tag[127:0]}; descriptor bytes, first byte highest:
    // generation lo, hi; position lo, hi; layer; stage; phase; sender; receiver; origin; offset lo, hi; size lo, hi;
    // generation_high lo, hi. Lane 0 receives from rank-1, lane 1 from rank+1.
    logic [1:0] hdr_ok;
    logic [1:0][127:0] desc;
    for (genvar d = 0; d < 2; d++) begin: peek
        wire [RANK_BITS-1:0] from = d == 0 ? link_rank - RANK_BITS'(1) : link_rank + RANK_BITS'(1);
        assign desc[d] = link_rx_data[d][255:128];
        assign hdr_ok[d] = link_rx_valid[d] && desc[d][79:72] == 8'd0 && desc[d][71:64] == 8'(from) &&
                           desc[d][63:56] == 8'(link_rank) && desc[d][55:48] == 8'(from) && desc[d][47:32] == 16'd0;
    end
    wire pick = !hdr_ok[0];
    /* verilator lint_off UNUSEDSIGNAL */
    wire [127:0] hd = desc[pick];
    /* verilator lint_on UNUSEDSIGNAL */
    wire free = run_enable && linked && req_ready;          // the sequencer is idle or holds a finished result
    assign tb_need = free && (|hdr_ok);
    assign tb_generation = tb_need ? {hd[7:0], hd[15:8], hd[119:112], hd[127:120]} : '0;
    assign tb_position   = tb_need ? {hd[103:96], hd[111:104]} : '0;
    assign tb_layer      = tb_need ? hd[95:88] : '0;
    assign tb_stage      = tb_need ? hd[87:80] : '0;

    wire req_valid = tb_go && (tb_use_tb || tb_need);
    assign tb_taken = req_valid && req_ready;
    logic [255:0] ld_data_q;
    always_ff @(posedge clk) ld_data_q <= tb_ld_data;
    assign tb_seq_fault = seq_fault;
    ergo_gather_seq #(.MAX_WORDS(LINK_MAX_WORDS), .UNITS(LINK_UNITS), .BIND(LINK_BIND), .OVERLAP(LINK_OVERLAP)) seq (
        .clk, .rst_n, .run_enable, .run_enable_n(!run_enable), .linked,   // the stub's own controls have one run line: its complement (the die top gives ergo_controls' run_enable_n)
        .link_rank, .bind_tok_valid(tb_tok_valid), .bind_tok_data(tb_tok_data), .bind_tok_last(1'b1),
        .bind_tok_clear(zeroize), .bind_chain(tb_chain), .gx_tx_hold,
        .ses_generation(tb_use_tb ? tbi_generation : tb_generation),
        .req_valid, .req_ready,
        .req_layer(tb_use_tb ? tbi_layer : tb_layer), .req_stage(tb_use_tb ? tbi_stage : tb_stage), .req_words(tb_words),
        .req_position(tb_use_tb ? tbi_position : tb_position),
        .ld_idx(tb_ld_idx), .ld_data(ld_data_q),
        .busy(tb_busy), .done(tb_done), .rd_release(1'b0),
        .rd_origin(tb_rd_origin), .rd_idx(tb_rd_idx), .rd_data(tb_rd_data), .rd_data_b(tb_rd_data_b), .rd_half(tb_rd_half),
        .fault(seq_fault), .col_prepared, .col_commit,
        .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
        .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid, .gx_local_ready,
        .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index, .gx_result_data);
endmodule
