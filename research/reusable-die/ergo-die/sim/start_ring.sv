// start_ring: eight ergo_controls at their DEFAULT settings on one board ring, with root tables of a chosen size.
// SIMULATION ONLY, for sim/tb_start_ring.cpp and sim/run_start.sh.
//
// The question: does a die whose table has the size of a real 64-layer image start before its deadline PIN_RUN_AT?
// Only these parameters of ergo_controls are set: the emulation identity (LINK_EMULATION, LINK_POSITION), the table
// (ROOT_PAGES, DIGEST_FILE, MODEL_TAG) and, only when the build defines START_PIN_RUN_AT, the deadline. Everything
// else keeps ergo_controls' default: 128 lanes, 1,024 roots per block, the share binding, PIN_ERASE_AT, PIN_RUN_AT.
//   PAGES0   entries of die 0's table        PAGESN   entries of the tables of dies 1 to 7
// The entries are synthetic (sim/gen_start_table.py). Each die has the emulation lease authority beside it; auth_hold
// withholds its answer. The all-gather endpoints are held in clear. Wiring: die r's lane 0 goes to rank r+1, lane 1
// to rank r-1, as in sim/controls_ring.sv. pin_run_at and pin_erase_at show the values the dies were built with.
module start_ring import qwen_card_shape::*; #(
    parameter int PAGES0 = 141312,
    parameter int PAGESN = 141312,
    parameter     DIGEST0 = "digests0.hex",
    parameter     DIGESTN = "digestsN.hex"
)(
    input  logic clk, rst_n,
    input  logic [7:0] live, auth_hold,
    input  logic [15:0] erase_done_in,
    input  logic [7:0] adm_data_valid, adm_data_last,
    input  logic [8*512-1:0] adm_data,
    output logic [7:0] adm_data_ready, admitted, adm_error,
    input  logic [7:0] wkey_valid, input logic [255:0] wkey, wkey_salt, output logic [7:0] wkey_ready, keyed,
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked, cast_pass,
    output logic [7:0] chal_valid, tag_ready, leased,
    output logic [7:0] run_enable, zeroize, die_error, fault, fault_out, run_enable_q, zeroize_q,
    output logic [8*8-1:0] fc_l_count, fc_d_count,
    output logic [8*32-1:0] adm_block,                    // the root block each die is hashing
    output logic [63:0] pin_run_at, pin_erase_at
);
    localparam logic [255:0] TAG = 256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7;
    logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0] tx_data, rx_data;
    logic [7:0][1:0][0:0] tx_unit, rx_unit;
    for (genvar r = 0; r < 8; r++) begin: dies
        localparam int UP = (r + 1) % 8, DN = (r + 7) % 8;
        localparam int PAGES = r == 0 ? PAGES0 : PAGESN;
        assign rx_valid[r][0] = tx_valid[DN][0]; assign rx_data[r][0] = tx_data[DN][0]; assign tx_ready[DN][0] = rx_ready[r][0];
        assign rx_valid[r][1] = tx_valid[UP][1]; assign rx_data[r][1] = tx_data[UP][1]; assign tx_ready[UP][1] = rx_ready[r][1];
        assign rx_unit[r][0] = tx_unit[DN][0]; assign rx_unit[r][1] = tx_unit[UP][1];
        logic lp_valid; logic [255:0] lp_chal, lp_tag; logic [31:0] lp_lease_no;
        ergo_live_authority_sim #(.MODEL_TAG(TAG), .ROOT_PAGES(PAGES), .DIGEST_FILE(r == 0 ? DIGEST0 : DIGESTN)) lease_authority(
            .clk, .rst_n, .hold(auth_hold[r]), .chal_valid(chal_valid[r]), .chal(lp_chal), .lease_no(lp_lease_no),
            .ready(tag_ready[r]), .valid(lp_valid), .tag(lp_tag));
        ergo_controls #(.LINK_EMULATION(1), .LINK_POSITION(r), .ROOT_PAGES(PAGES), .MODEL_TAG(TAG),
`ifdef START_PIN_RUN_AT
                        .PIN_RUN_AT(`START_PIN_RUN_AT),
`endif
                        .DIGEST_FILE(r == 0 ? DIGEST0 : DIGESTN)) c (
            .clk, .rst_n, .live(live[r]), .die_fault(1'b0), .num_fault(1'b0), .lane_fault('0),
            .erase_done_in(erase_done_in[2*r +: 2]), .run_enable(run_enable[r]), .zeroize(zeroize[r]), .erased(), .erased_b(),
            .dp_permit(), .permit(), .revoked(), .die_error(die_error[r]), .fault(fault[r]), .run_enable_n(), .dp_permit_n(),
            .fault_out(fault_out[r]), .run_enable_q(run_enable_q[r]), .zeroize_q(zeroize_q[r]),
            .lp_chal_valid(chal_valid[r]), .lp_chal, .lp_lease_no, .lp_ready(tag_ready[r]), .lp_valid, .lp_tag,
            .fc_stopped(), .fc_backoff(), .fc_l_count(fc_l_count[8*r +: 8]), .fc_d_count(fc_d_count[8*r +: 8]),
            .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
            .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_busy(), .adm_error(adm_error[r]), .adm_block_ok(),
            .adm_read_valid(1'b0), .adm_read_ready(), .adm_read_index(32'd0), .adm_root_valid(), .adm_root_data(), .adm_root_block(),
            .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .wkey_salt, .keyed(keyed[r]),
            .lane_session_n(), .lane_key_valid(), .lane_key(), .lane_key_ready('1),
            .tok_in_valid(1'b0), .tok_in(18'd0), .tok_in_ready(), .token_valid(), .token_ready(1'b0), .token_out(),
            .kv_emulation_seed(256'(r + 1)), .kv_key_valid(), .kv_record_key(),
            .link_bind_valid(link_bind_valid[r]), .link_bind_ready(link_bind_ready[r]), .link_bind_rank(RANK_BITS'(r)),
            .link_emu_material(256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)),
            .linked(linked[r]), .link_busy(), .link_rank(), .link_selftest_pass(cast_pass[r]), .link_selftest_fail(),
            .link_tx_valid(tx_valid[r]), .link_tx_ready(tx_ready[r]), .link_tx_data(tx_data[r]),
            .link_rx_valid(rx_valid[r]), .link_rx_ready(rx_ready[r]), .link_rx_data(rx_data[r]),
            .link_tx_unit(tx_unit[r]), .link_rx_unit(rx_unit[r]),
            .gx_clear(1'b1), .gx_loading(1'b0), .gx_tx_hold('0), .gx_phase_start('0), .gx_output_enable('0), .gx_phase('0),
            .gx_generation(16'd0), .gx_generation_high(16'd0), .gx_position(16'd0), .gx_link_sequence(32'd0),
            .gx_layer_id(8'd0), .gx_stage_id(8'd0), .gx_half_words(7'd0), .gx_local_valid('0), .gx_local_ready(),
            .gx_filled(), .gx_local_data('0), .gx_phase_done(), .gx_fault(), .gx_read_origin('0), .gx_read_index(6'd0),
            .gx_result_data());
        assign leased[r] = c.lp_lease_a && c.lp_lease_b;       // observation (cross-module reads, no RTL change)
        assign adm_block[32*r +: 32] = c.adm_idx;
    end
    assign pin_run_at = 64'(dies[0].c.PIN_RUN_AT);
    assign pin_erase_at = 64'(dies[0].c.PIN_ERASE_AT);
endmodule
