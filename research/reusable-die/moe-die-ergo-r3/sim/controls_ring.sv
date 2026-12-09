// controls_ring: eight ergo_controls on one board ring (revision 2), for test (b).
// Die r: link lane 0 goes to rank r+1, lane 1 to rank r-1 (link_key_agreement's port convention), wired directly.
// Admission uses a test root set (gen_controls_vectors.py): 8 pages, 4 roots per block, 2 blocks. Four lanes per die.
// LINK_EMULATION=1: the published emulation identities of positions 0-7 (no secrecy; protocol and traces only).
// The all-gather endpoints are held in clear (gx_clear) in this test.
module controls_ring import qwen_card_shape::*; #(parameter int NL = 4) (
    input  logic clk, rst_n,
    input  logic [7:0] live, die_fault,
    input  logic [8*NL-1:0] lane_fault,
    input  logic [15:0] erase_done_in,
    input  logic [7:0] adm_data_valid, adm_data_last,
    input  logic [8*512-1:0] adm_data,
    output logic [7:0] adm_data_ready, admitted, adm_error,
    input  logic [7:0] wkey_valid, input logic [255:0] wkey, output logic [7:0] wkey_ready, keyed,
    output logic [7:0] lane_key_valid, lane_session_n, output logic [8*256-1:0] lane_key,
    input  logic tok_in_valid, input logic [17:0] tok_in, input logic token_ready,
    output logic [7:0] token_valid, tok_in_ready, output logic [8*18-1:0] token_out,
    input  logic [255:0] kv_emulation_seed,
    output logic [7:0] kv_key_valid, output logic [8*256-1:0] kv_record_key,
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked, link_busy,
    output logic [7:0] run_enable, dp_permit, zeroize, erased, erased_b, permit, revoked, die_error, fault
);
    logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0] tx_data, rx_data;
    for (genvar r = 0; r < 8; r++) begin: dies
        localparam int UP = (r + 1) % 8, DN = (r + 7) % 8;
        assign rx_valid[r][0] = tx_valid[DN][0]; assign rx_data[r][0] = tx_data[DN][0]; assign tx_ready[DN][0] = rx_ready[r][0];
        assign rx_valid[r][1] = tx_valid[UP][1]; assign rx_data[r][1] = tx_data[UP][1]; assign tx_ready[UP][1] = rx_ready[r][1];
        logic [1:0] gpd, gf, glr, gfl;
        logic [1:0][255:0] grd;
        logic arr, rv; logic [255:0] rd; logic [31:0] rb; logic busy;
        ergo_controls #(.N_LANES(NL), .LINK_EMULATION(1), .LINK_POSITION(r), .ROOT_PAGES(8), .ROOTS_PER_BLOCK(4),
                        .DIGEST_FILE("src/test-root-digests.hex"),
                        .MODEL_TAG(256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7)) c (
            .clk, .rst_n, .live(live[r]), .die_fault(die_fault[r]), .lane_fault(lane_fault[NL*r +: NL]),
            .erase_done_in(erase_done_in[2*r +: 2]), .run_enable(run_enable[r]), .dp_permit(dp_permit[r]), .zeroize(zeroize[r]), .erased(erased[r]),
            .erased_b(erased_b[r]), .permit(permit[r]), .revoked(revoked[r]), .die_error(die_error[r]), .fault(fault[r]),
            .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
            .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_busy(busy), .adm_error(adm_error[r]),
            .adm_read_valid(1'b0), .adm_read_ready(arr), .adm_read_index(32'd0), .adm_root_valid(rv), .adm_root_data(rd),
            .adm_root_block(rb),
            .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .keyed(keyed[r]),
            .lane_session_n(lane_session_n[r]), .lane_key_valid(lane_key_valid[r]), .lane_key(lane_key[256*r +: 256]),
            .lane_key_ready({NL{1'b1}}),
            .tok_in_valid, .tok_in, .tok_in_ready(tok_in_ready[r]), .token_valid(token_valid[r]), .token_ready,
            .token_out(token_out[18*r +: 18]),
            .kv_emulation_seed, .kv_key_valid(kv_key_valid[r]), .kv_record_key(kv_record_key[256*r +: 256]),
            .link_bind_valid(link_bind_valid[r]), .link_bind_ready(link_bind_ready[r]), .link_bind_rank(RANK_BITS'(r)),
            .link_emu_material(256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)),
            .linked(linked[r]), .link_busy(link_busy[r]), .link_rank(),
            .link_tx_valid(tx_valid[r]), .link_tx_ready(tx_ready[r]), .link_tx_data(tx_data[r]),
            .link_rx_valid(rx_valid[r]), .link_rx_ready(rx_ready[r]), .link_rx_data(rx_data[r]),
            .gx_clear(1'b1), .gx_phase_start(1'b0), .gx_loading(1'b0), .gx_output_enable(1'b0), .gx_phase('0),
            .gx_generation(16'd0), .gx_generation_high(16'd0), .gx_position(16'd0), .gx_link_sequence(32'd0),
            .gx_layer_id(8'd0), .gx_stage_id(8'd0), .gx_half_words(7'd0), .gx_local_valid(2'b00), .gx_local_ready(glr),
            .gx_filled(gfl), .gx_local_data('0), .gx_phase_done(gpd), .gx_fault(gf), .gx_read_origin('0),
            .gx_read_index(6'd0), .gx_result_data(grd));
    end
endmodule
