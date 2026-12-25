// controls_ring: eight ergo_controls on one board ring, for test (b).
// Die r: link lane 0 goes to rank r+1, lane 1 to rank r-1 (ergo_controls' port convention), wired directly.
// Admission uses a test root set (gen_controls_vectors.py): 8 pages, 4 roots per block, 2 blocks. Four lanes per die.
// LINK_EMULATION=1: the published emulation identities of positions 0-7 (no secrecy; protocol and traces only).
// The all-gather endpoints are held in clear (gx_clear) in this test.
// each die has the emulation lease authority (ergo_live_authority_sim) beside it. auth_hold[r] = 1
// withholds die r's leases. With ext0 = 1 the bench itself is die 0's authority (x_lp_valid, x_lp_tag), for the
// lease tests with wrong, replayed and out-of-order tags. TMIN, LT, LC and the FC_* parameters go to every die.
// PIN_ERASE_AT and PIN_RUN_AT go to every die (build_controls.sh sets them per bench). The o_*
// outputs are observation only (cross-module reads, no RTL change): the inputs of each die's session-ended register
// end_q that are not already ports here, and its public session clock sc_q, so the benches can keep their own model
// of the three status pins (sim/pin_model.h).
module controls_ring import qwen_card_shape::*; #(
    parameter int NL = 4,
    parameter longint TMIN = 0,
    parameter longint LT = 64'd1048576,
    parameter longint LC = 64'd1099511627776,
    parameter int FC_L_LIMIT = 16, FC_D_LIMIT = 255, FC_FREE_FAULTS = 3, FC_BACKOFF_BASE_LOG2 = 20, FC_BACKOFF_MAX_SHIFT = 16,
    parameter longint FC_FORGIVE_TOKENS = 64'd4194304,
    parameter int FC_NV_WRITE_CLOCKS = 16,
    // the on-die time reference and the class of an unclean end
    parameter int RO_CPT_NOM = 64,
    parameter longint TOKEN_MIN_TICKS = -1,
    parameter bit FC_UNCLEAN_L = 1,
    parameter int RO_SEL = -1,             // -1 emulation here (LINK_EMULATION 1); 0 the ASIC macro's model
    parameter longint PIN_ERASE_AT = 64'd16384,
    parameter longint PIN_RUN_AT = 64'd720896
) (
    input  logic clk, rst_n,
    input  logic [7:0] live, die_fault,
    input  logic [7:0] num_fault,          // Numeric range errors, class L in the fault counter
    input  logic [8*NL-1:0] lane_fault,
    input  logic [15:0] erase_done_in,
    input  logic [7:0] adm_data_valid, adm_data_last,
    input  logic [8*512-1:0] adm_data,
    output logic [7:0] adm_data_ready, admitted, adm_error,
    input  logic [7:0] wkey_valid, input logic [255:0] wkey, output logic [7:0] wkey_ready, keyed,
    input  logic [255:0] wkey_salt,              // the image's salt (all dies)
    output logic [7:0] lane_key_valid, lane_session_n, output logic [8*256-1:0] lane_key,
    input  logic tok_in_valid, input logic [17:0] tok_in, input logic token_ready,
    output logic [7:0] token_valid, tok_in_ready, output logic [8*18-1:0] token_out,
    input  logic [255:0] kv_emulation_seed,
    output logic [7:0] kv_key_valid, output logic [8*256-1:0] kv_record_key,
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked, link_busy,
    output logic [7:0] run_enable, dp_permit, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    output logic [7:0] run_enable_n, dp_permit_n, fault_out, fc_stopped, fc_backoff,
    output logic [8*8-1:0] fc_l_count, fc_d_count,
    output logic [7:0] run_enable_q, zeroize_q,  // the board's status pins (session-sticky)
    output logic [7:0] link_tx_any,              // any link lane of the die shows tx_valid
    input  logic [7:0] auth_hold,
    input  logic ext0, input logic x_lp_valid, input logic [255:0] x_lp_tag,
    output logic x_chal_valid, x_ready, output logic [255:0] x_chal, output logic [31:0] x_lease_no,
    // observation: die_error_b, the counter's self_fault and back_soon, the expiry holds, the
    // admitted pair, the lease pair, the registered end of the wipe, and the session clock (32 bits per die)
    output logic [7:0] o_deb, o_sf, o_soon, o_xa, o_xb, o_admt, o_admf, o_lla, o_llb, o_ers,
    output logic [8*32-1:0] o_sc
);
    logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0] tx_data, rx_data;
    for (genvar r = 0; r < 8; r++) begin: dies
        localparam int UP = (r + 1) % 8, DN = (r + 7) % 8;
        assign rx_valid[r][0] = tx_valid[DN][0]; assign rx_data[r][0] = tx_data[DN][0]; assign tx_ready[DN][0] = rx_ready[r][0];
        assign rx_valid[r][1] = tx_valid[UP][1]; assign rx_data[r][1] = tx_data[UP][1]; assign tx_ready[UP][1] = rx_ready[r][1];
        logic [1:0] gpd, gf, glr, gfl;
        assign link_tx_any[r] = |tx_valid[r];
        logic [1:0][255:0] grd;
        logic arr, rv; logic [255:0] rd; logic [31:0] rb; logic busy;
        logic lp_chal_valid, lp_ready, lp_valid, a_valid; logic [255:0] lp_chal, lp_tag, a_tag; logic [31:0] lp_lease_no;
        ergo_live_authority_sim #(.MODEL_TAG(256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7),
            .ROOT_PAGES(8), .ROOTS_PER_BLOCK(4), .DIGEST_FILE("src/test-root-digests.hex")) lease_authority(.clk, .rst_n,
            .hold(auth_hold[r]), .chal_valid(lp_chal_valid), .chal(lp_chal), .lease_no(lp_lease_no), .ready(lp_ready),
            .valid(a_valid), .tag(a_tag));
        if (r == 0) begin: die0
            assign lp_valid = ext0 ? x_lp_valid : a_valid;
            assign lp_tag = ext0 ? x_lp_tag : a_tag;
            assign x_chal_valid = lp_chal_valid; assign x_chal = lp_chal; assign x_lease_no = lp_lease_no; assign x_ready = lp_ready;
        end else begin: dien
            assign lp_valid = a_valid;
            assign lp_tag = a_tag;
        end
        ergo_controls #(.N_LANES(NL), .LINK_EMULATION(1), .LINK_POSITION(r), .ROOT_PAGES(8), .ROOTS_PER_BLOCK(4), .LINK_BIND(1'b0),
                        .DIGEST_FILE("src/test-root-digests.hex"),
                        .TOKEN_MIN_CLOCKS(TMIN), .LEASE_TOKENS(LT), .LEASE_CLOCKS(LC), .FC_L_LIMIT(FC_L_LIMIT),
                        .FC_D_LIMIT(FC_D_LIMIT), .FC_FREE_FAULTS(FC_FREE_FAULTS), .FC_BACKOFF_BASE_LOG2(FC_BACKOFF_BASE_LOG2),
                        .FC_BACKOFF_MAX_SHIFT(FC_BACKOFF_MAX_SHIFT), .FC_FORGIVE_TOKENS(FC_FORGIVE_TOKENS),
                        .FC_NV_WRITE_CLOCKS(FC_NV_WRITE_CLOCKS), .RO_CPT_NOM(RO_CPT_NOM),
                        .TOKEN_MIN_TICKS(TOKEN_MIN_TICKS), .FC_UNCLEAN_L(FC_UNCLEAN_L), .RO_SEL(RO_SEL),
                        .PIN_ERASE_AT(PIN_ERASE_AT), .PIN_RUN_AT(PIN_RUN_AT),
                        .MODEL_TAG(256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7)) c (
            .run_enable_n(run_enable_n[r]), .dp_permit_n(dp_permit_n[r]), .fault_out(fault_out[r]),
            .run_enable_q(run_enable_q[r]), .zeroize_q(zeroize_q[r]),
            .lp_chal_valid, .lp_chal, .lp_lease_no, .lp_ready, .lp_valid, .lp_tag,
            .fc_stopped(fc_stopped[r]), .fc_backoff(fc_backoff[r]), .fc_l_count(fc_l_count[8*r +: 8]),
            .fc_d_count(fc_d_count[8*r +: 8]),
            .clk, .rst_n, .live(live[r]), .die_fault(die_fault[r]), .num_fault(num_fault[r]), .lane_fault(lane_fault[NL*r +: NL]),
            .erase_done_in(erase_done_in[2*r +: 2]), .run_enable(run_enable[r]), .dp_permit(dp_permit[r]), .zeroize(zeroize[r]), .erased(erased[r]),
            .erased_b(erased_b[r]), .permit(permit[r]), .revoked(revoked[r]), .die_error(die_error[r]), .fault(fault[r]),
            .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
            .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_busy(busy), .adm_error(adm_error[r]),
            .adm_read_valid(1'b0), .adm_read_ready(arr), .adm_read_index(32'd0), .adm_root_valid(rv), .adm_root_data(rd),
            .adm_root_block(rb),
            .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .wkey_salt, .keyed(keyed[r]),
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
            .gx_clear(1'b1), .gx_tx_hold(1'b0), .gx_phase_start(1'b0), .gx_loading(1'b0), .gx_output_enable(1'b0), .gx_phase('0),
            .gx_generation(16'd0), .gx_generation_high(16'd0), .gx_position(16'd0), .gx_link_sequence(32'd0),
            .gx_layer_id(8'd0), .gx_stage_id(8'd0), .gx_half_words(7'd0), .gx_local_valid(2'b00), .gx_local_ready(glr),
            .gx_filled(gfl), .gx_local_data('0), .gx_phase_done(gpd), .gx_fault(gf), .gx_read_origin('0),
            .gx_read_index(6'd0), .gx_result_data(grd));
        assign o_deb[r] = c.die_error_b; assign o_sf[r] = c.fc_self_fault; assign o_soon[r] = c.fc_back_soon;
        assign o_xa[r] = c.xh_a_q; assign o_xb[r] = c.xh_b_q; assign o_admt[r] = c.admp_t; assign o_admf[r] = c.admp_f;
        assign o_lla[r] = c.lp_lease_a; assign o_llb[r] = c.lp_lease_b; assign o_ers[r] = c.ers_set_q;
        assign o_sc[32*r +: 32] = 32'(c.sc_q);
    end
endmodule
