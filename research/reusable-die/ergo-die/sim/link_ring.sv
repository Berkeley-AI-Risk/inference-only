// link_ring: eight die-link endpoints on one board ring, for
// tb_link_ring.cpp. Die r is either a full endpoint (ergo_controls + ergo_gather_seq, requests from the testbench
// as from a vector path) or, where STUB_MASK[r] is set, an ergo_peer_stub. Die r: link lane 0 goes to rank r+1,
// lane 1 to rank r-1, wired directly; every die is bound to rank r. Admission uses the test root set of
// gen_controls_vectors.py. LINK_EMULATION=1: the published emulation identities (protocol and traces only).
//
// Payload: pl_idx[r] names the word die r's sequencer wants; the testbench drives pl_data[r] in the same clock and
// this harness registers it (so the sequencer sees it one clock later, as from a synchronous memory).
// For a stub die: req_valid = tb_go, req_ready = tb_taken, req_words = tb_words, use_tb selects the testbench's
// (ses_generation, req_position, req_layer, req_stage) over the frames'; need/n_* show what the frames ask for.
// Barrier: with `barrier` high every col_commit is the AND of the eight col_prepared (the board's optional commit
// barrier); low: col_commit tied high.
// Entropy: LINK_EMULATION has no TRNG; a die's link masters follow from link_emu_material. The testbench changes
// emu_salt at every bring-up so that a re-link gives new masters, as the ASIC's TRNG would (obs_master shows it).
// Link tamper (the test's adversary on the board): while flip[2*r+d] is high, bit flip_bit of the flit offered to
// die r on receive lane d is inverted. rx_fire shows each lane's accepted flits.
// Link cut and flit insertion: while cut[2*r+d] is high the link into die r's receive lane d
// carries nothing (the receiver sees no flit, the sender no ready). While inj[2*r+d] is high the receiver is
// offered inj_data instead of the link's flit (the sender is held); the testbench lowers it when rx_fire shows the
// flit was taken. obs_flit is the flit on the link into lane obs_sel (= 2*r+d), for recording one to replay.
// Link units (LU > 1, the die link's rate): every die is built with LINK_UNITS = LU; each link also carries the
// flit's unit tag, wired like the flit. While uflip[2*r+d] is high, bit 0 of the unit tag offered to die r on
// receive lane d is inverted (a misrouted flit: the receiving unit must fault, never accept a word).
// Share binding: BIND = 1 builds every die with LINK_BIND = 1 (one more unit, the commit unit; the
// unit tag is clog2(LU + 1) bits). tok_valid[r] / tok_data: the token of die r's next position (as the die top's
// datapath gives it), before the position's first collective. chain: each die's transcript. wire_unit: the unit tag
// of the flit offered on each link (8 bits at index 2*r+d = the link INTO die r's receive lane d), so the bench can
// tell a commitment flit (tag LU) from a data flit.
// The detection tests of the share binding alter words INSIDE one die (the compromised die): the bench writes that die's
// lane scratch through Verilator's VPI (sim/link_tamper.vlt makes gather_lane's scratch writable from the bench; no
// source is changed). The die then relays the altered word in a correctly sealed frame, which is what a holder of
// that die's link keys can put on the wire.
module link_ring import qwen_card_shape::*; #(
    parameter int NL = 4,
    parameter logic [7:0] STUB_MASK = 8'h00,
    parameter int ZC = 8194,
    parameter int LU = 1,
    parameter bit BIND = 1'b0,
    parameter bit OVL = 1'b1,             // with BIND: the check overlapped with the exchange (ergo_gather_seq OVERLAP)
    // the fault counter backs a die off for 2^20 clocks after its FC_FREE-th fault; the detection tests fault the
    // same dies case after case, so build_link.sh sets 255 (no back-off within a test). The counter has its own test.
    parameter int FC_FREE = 3,
    parameter int NU = LU + (BIND ? 1 : 0),
    parameter int LUB = NU > 1 ? $clog2(NU) : 1
)(
    input  logic clk, rst_n,
    input  logic [7:0] live, die_fault,
    input  logic [15:0] erase_done_in,
    input  logic [7:0] adm_data_valid, adm_data_last,
    input  logic [8*512-1:0] adm_data,
    output logic [7:0] adm_data_ready, admitted, adm_error,
    input  logic [7:0] wkey_valid, input logic [255:0] wkey, output logic [7:0] wkey_ready, keyed,
    input  logic [255:0] wkey_salt,              // the image's salt (all dies)
    input  logic [255:0] kv_emulation_seed,
    input  logic [31:0] emu_salt,                      // mixed into every die's emulation entropy material
    output logic [255:0] obs_master,                   // observation: die 0's link master of lane 0 (transmit)
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked,
    output logic [7:0] run_enable, zeroize, erased, erased_b, permit, revoked, die_error, fault,
    // collectives
    input  logic barrier,
    input  logic [8*32-1:0] ses_generation,
    input  logic [7:0] req_valid, output logic [7:0] req_ready,
    input  logic [8*8-1:0] req_layer, req_stage, req_words,
    input  logic [8*16-1:0] req_position,
    output logic [8*7-1:0] pl_idx, input logic [8*256-1:0] pl_data,
    output logic [7:0] busy, done, seq_fault, col_prepared,
    input  logic [7:0] rd_release,
    input  logic [8*3-1:0] rd_origin, input logic [8*7-1:0] rd_idx,
    output logic [8*256-1:0] rd_data, rd_data_b, output logic [8*7-1:0] rd_half,
    // stubs
    input  logic [7:0] use_tb,
    output logic [7:0] need, output logic [8*8-1:0] n_layer, n_stage, output logic [8*16-1:0] n_position,
    output logic [8*32-1:0] n_generation,
    // link tamper and observation
    input  logic [15:0] flip, input logic [7:0] flip_bit,
    output logic [15:0] rx_fire, tx_offer,
    input  logic [15:0] cut, inj, input logic [255:0] inj_data,
    input  logic [3:0] obs_sel, output logic [255:0] obs_flit,
    input  logic [15:0] uflip,
    input  logic [7:0] tok_valid, input logic [8*32-1:0] tok_data,
    output logic [8*256-1:0] chain,
    output logic [16*8-1:0] wire_unit
);
    logic [7:0][1:0][LUB-1:0] tx_unit, rx_unit;
    logic [7:0][1:0] tx_valid, tx_ready, rx_valid, rx_ready;
    logic [7:0][1:0][255:0] tx_data, rx_data, rx_wire;
    localparam logic [255:0] TAG = 256'h2b6e1f1f9a0fd1a3b3f84b8a2e5f0c6d9c4e7a1b2c3d4e5f60718293a4b5c6d7;
    wire commit = !barrier || (&col_prepared);
    assign obs_flit = rx_wire[obs_sel[3:1]][obs_sel[0]];
    for (genvar r = 0; r < 8; r++) begin: dies
        localparam int UP = (r + 1) % 8, DN = (r + 7) % 8;
        for (genvar d = 0; d < 2; d++) begin: wire_d
            localparam int FROM = d == 0 ? DN : UP;
            localparam int K = 2 * r + d;
            assign wire_unit[8*K +: 8] = 8'(tx_unit[FROM][d]);
            assign rx_unit[r][d] = tx_unit[FROM][d] ^ LUB'(uflip[K]);
            assign rx_valid[r][d] = inj[K] || (!cut[K] && tx_valid[FROM][d]);
            assign rx_wire[r][d]  = inj[K] ? inj_data : tx_data[FROM][d];
            assign tx_ready[FROM][d] = !inj[K] && !cut[K] && rx_ready[r][d];
        end
        for (genvar d = 0; d < 2; d++) begin: lanes
            assign rx_data[r][d] = rx_wire[r][d] ^ (flip[2*r+d] ? 256'd1 << flip_bit : 256'd0);
            assign rx_fire[2*r+d] = rx_valid[r][d] && rx_ready[r][d];
            assign tx_offer[2*r+d] = tx_valid[r][d];
        end
        wire [255:0] emu = (256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)) ^ {160'd0, emu_salt, 64'd0};
        if (STUB_MASK[r]) begin: g
            /* verilator lint_off UNUSEDSIGNAL */
            logic [RANK_BITS-1:0] lr;
            /* verilator lint_on UNUSEDSIGNAL */
            ergo_peer_stub #(.N_LANES(NL), .ZEROIZE_CLOCKS(ZC), .LINK_POSITION(r), .ROOT_PAGES(8), .ROOTS_PER_BLOCK(4),
                             .DIGEST_FILE("src/test-root-digests.hex"), .MODEL_TAG(TAG), .LINK_UNITS(LU), .LINK_BIND(BIND), .LINK_OVERLAP(OVL),
                             .FC_FREE_FAULTS(FC_FREE)) s (
                .clk, .rst_n, .live(live[r]), .ext_die_fault(die_fault[r]), .erase_done_in(erase_done_in[2*r +: 2]),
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
                .tb_need(need[r]), .tb_layer(n_layer[8*r +: 8]), .tb_stage(n_stage[8*r +: 8]),
                .tb_position(n_position[16*r +: 16]), .tb_generation(n_generation[32*r +: 32]),
                .tb_go(req_valid[r]), .tb_words(req_words[8*r +: 8]), .tb_use_tb(use_tb[r]),
                .tbi_layer(req_layer[8*r +: 8]), .tbi_stage(req_stage[8*r +: 8]), .tbi_position(req_position[16*r +: 16]),
                .tbi_generation(ses_generation[32*r +: 32]), .tb_taken(req_ready[r]),
                .tb_ld_idx(pl_idx[7*r +: 7]), .tb_ld_data(pl_data[256*r +: 256]),
                .tb_busy(busy[r]), .tb_done(done[r]), .tb_seq_fault(seq_fault[r]),
                .tb_rd_origin(rd_origin[3*r +: 3]), .tb_rd_idx(rd_idx[7*r +: 7]),
                .tb_rd_data(rd_data[256*r +: 256]), .tb_rd_data_b(rd_data_b[256*r +: 256]), .tb_rd_half(rd_half[7*r +: 7]),
                .col_prepared(col_prepared[r]), .col_commit(commit),
                .tb_tok_valid(tok_valid[r]), .tb_tok_data(tok_data[32*r +: 32]), .tb_chain(chain[256*r +: 256]));
            if (r == 0) begin: om assign obs_master = s.c.link_tx_master[0]; end
        end else begin: g
            logic gx_clear, gx_loading;
            logic [NU-1:0] gx_phase_start, gx_output_enable, gx_tx_hold;
            logic [RANK_BITS-1:0] gx_phase, gx_read_origin;
            logic [15:0] gx_generation, gx_generation_high, gx_position;
            logic [31:0] gx_link_sequence;
            logic [7:0] gx_layer_id, gx_stage_id;
            logic [6:0] gx_half_words;
            logic [NU-1:0][1:0] gx_local_valid, gx_local_ready, gx_filled, gx_phase_done, gx_fault;
            logic [NU-1:0][1:0][255:0] gx_local_data, gx_result_data;
            logic [5:0] gx_read_index;
            logic [255:0] ld_q;
            /* verilator lint_off UNUSEDSIGNAL */
            logic arr, rv, abusy, lbusy, lsn, lkv, tir, tv, kvv; logic [255:0] rd, lk, kvk; logic [31:0] rb; logic [17:0] tout;
            logic [RANK_BITS-1:0] lr;
            /* verilator lint_on UNUSEDSIGNAL */
            assign need[r] = 1'b0; assign n_layer[8*r +: 8] = '0; assign n_stage[8*r +: 8] = '0;
            assign n_position[16*r +: 16] = '0; assign n_generation[32*r +: 32] = '0;
            always_ff @(posedge clk) ld_q <= pl_data[256*r +: 256];
            // the emulation lease authority grants this die every lease it asks for
            logic lp_chal_valid, lp_ready, lp_valid; logic [255:0] lp_chal, lp_tag; logic [31:0] lp_lease_no;
            ergo_live_authority_sim #(.MODEL_TAG(TAG), .ROOT_PAGES(8), .ROOTS_PER_BLOCK(4),
                .DIGEST_FILE("src/test-root-digests.hex")) lease_authority(.clk, .rst_n, .hold(1'b0),
                .chal_valid(lp_chal_valid), .chal(lp_chal), .lease_no(lp_lease_no), .ready(lp_ready), .valid(lp_valid), .tag(lp_tag));
            ergo_controls #(.N_LANES(NL), .ZEROIZE_CLOCKS(ZC), .LINK_EMULATION(1), .LINK_POSITION(r), .ROOT_PAGES(8),
                            .ROOTS_PER_BLOCK(4), .DIGEST_FILE("src/test-root-digests.hex"), .MODEL_TAG(TAG), .LINK_UNITS(LU),
                            .LINK_BIND(BIND), .FC_FREE_FAULTS(FC_FREE)) c (
                .clk, .rst_n, .live(live[r]), .die_fault(die_fault[r] || seq_fault[r]), .num_fault(1'b0), .lane_fault('0),
                .lp_chal_valid, .lp_chal, .lp_lease_no, .lp_ready, .lp_valid, .lp_tag,   // the lease port
                .erase_done_in(erase_done_in[2*r +: 2]), .run_enable(run_enable[r]), .zeroize(zeroize[r]), .erased(erased[r]),
                .erased_b(erased_b[r]), .permit(permit[r]), .revoked(revoked[r]), .die_error(die_error[r]), .fault(fault[r]),
                .adm_data_valid(adm_data_valid[r]), .adm_data_ready(adm_data_ready[r]), .adm_data(adm_data[512*r +: 512]),
                .adm_data_last(adm_data_last[r]), .admitted(admitted[r]), .adm_busy(abusy), .adm_error(adm_error[r]),
                .adm_read_valid(1'b0), .adm_read_ready(arr), .adm_read_index(32'd0), .adm_root_valid(rv), .adm_root_data(rd),
                .adm_root_block(rb),
                .wkey_valid(wkey_valid[r]), .wkey_ready(wkey_ready[r]), .wkey, .wkey_salt, .keyed(keyed[r]),
                .lane_session_n(lsn), .lane_key_valid(lkv), .lane_key(lk), .lane_key_ready({NL{1'b1}}),
                .tok_in_valid(1'b0), .tok_in(18'd0), .tok_in_ready(tir), .token_valid(tv), .token_ready(1'b0), .token_out(tout),
                .kv_emulation_seed(kv_emulation_seed ^ 256'(r)), .kv_key_valid(kvv), .kv_record_key(kvk),
                .link_bind_valid(link_bind_valid[r]), .link_bind_ready(link_bind_ready[r]), .link_bind_rank(RANK_BITS'(r)),
                .link_emu_material(emu), .linked(linked[r]), .link_busy(lbusy), .link_rank(lr),
                .link_tx_valid(tx_valid[r]), .link_tx_ready(tx_ready[r]), .link_tx_data(tx_data[r]),
                .link_rx_valid(rx_valid[r]), .link_rx_ready(rx_ready[r]), .link_rx_data(rx_data[r]),
                .link_tx_unit(tx_unit[r]), .link_rx_unit(rx_unit[r]), .gx_tx_hold,
                .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
                .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid,
                .gx_local_ready, .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index,
                .gx_result_data);
            if (r == 0) begin: om assign obs_master = c.link_tx_master[0]; end
            ergo_gather_seq #(.UNITS(LU), .BIND(BIND), .OVERLAP(OVL)) seq (
                .clk, .rst_n, .run_enable(run_enable[r]), .run_enable_n(!run_enable[r]), .linked(linked[r]),
                .link_rank(lr), .bind_tok_valid(tok_valid[r]), .bind_tok_data(tok_data[32*r +: 32]), .bind_tok_last(1'b1),
                .bind_tok_clear(zeroize[r]), .bind_chain(chain[256*r +: 256]), .gx_tx_hold,
                .ses_generation(ses_generation[32*r +: 32]),
                .req_valid(req_valid[r]), .req_ready(req_ready[r]),
                .req_layer(req_layer[8*r +: 8]), .req_stage(req_stage[8*r +: 8]), .req_words(req_words[8*r +: 8]),
                .req_position(req_position[16*r +: 16]),
                .ld_idx(pl_idx[7*r +: 7]), .ld_data(ld_q),
                .busy(busy[r]), .done(done[r]), .rd_release(rd_release[r]),
                .rd_origin(rd_origin[3*r +: 3]), .rd_idx(rd_idx[7*r +: 7]),
                .rd_data(rd_data[256*r +: 256]), .rd_data_b(rd_data_b[256*r +: 256]), .rd_half(rd_half[7*r +: 7]),
                .fault(seq_fault[r]), .col_prepared(col_prepared[r]), .col_commit(commit),
                .gx_clear, .gx_phase_start, .gx_loading, .gx_output_enable, .gx_phase, .gx_generation, .gx_generation_high,
                .gx_position, .gx_link_sequence, .gx_layer_id, .gx_stage_id, .gx_half_words, .gx_local_valid,
                .gx_local_ready, .gx_filled, .gx_local_data, .gx_phase_done, .gx_fault, .gx_read_origin, .gx_read_index,
                .gx_result_data);
        end
    end
endmodule
