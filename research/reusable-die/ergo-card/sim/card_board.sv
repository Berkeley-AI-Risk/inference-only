// TEST ONLY: the board around the real ergo_card.sv: one lease authority per die, and either
//   default  the dies are sockets (socket_ergo_die_top.sv); si/so go to eight instances of one separately compiled die model
//   FLAT     the real ergo_die_top inside the card, observed by the same names (reference for the split model)
module card_board import qwen_card_shape::*; #(
`include "cb_board_params.svh"
    parameter int UNUSED_LAST = 0
)(
    input  logic clk, rst_n,
    input  logic [7:0] live, go,
    output logic [7:0] run_enable, zeroize, erased, erased_b, fault_out,
    input  logic [7:0] adm_data_valid, adm_data_last, output logic [7:0] adm_data_ready,
    input  logic [8*512-1:0] adm_data, output logic [7:0] admitted, adm_busy,
    input  logic [7:0] wkey_valid, output logic [7:0] wkey_ready, keyed,
    input  logic [255:0] wkey, wkey_salt, kv_seed,
    input  logic [7:0] link_bind_valid, output logic [7:0] link_bind_ready, linked, link_busy, col_prepared, sched_done,
    input  logic tok_we, input logic [31:0] tok_id,
    output logic [7:0] token_valid, input logic [7:0] token_ready, output logic [8*18-1:0] token_out,
    output logic [8*N_LANES-1:0] req_valid, req_tag, output logic [8*N_LANES*32-1:0] req_addr,
    input  logic [8*N_LANES-1:0] rsp_valid, rsp_tag, input logic [8*N_LANES*512-1:0] rsp_data,
    output logic [7:0] kv_wr_valid, input logic [7:0] kv_wr_ready, output logic [8*7-1:0] kv_wr_lane,
    output logic [8*32-1:0] kv_wr_addr, output logic [8*512-1:0] kv_wr_data, output logic [7:0] kv_wr_last,
    input  logic [7:0] kv_wr_ack_valid, output logic [7:0] kv_wr_ack_ready,
    output logic [7:0] desc_done, run_done, starved, ctx_full, kv_ctx_full,
    output logic [8*32-1:0] done_idx, output logic [8*5-1:0] done_role, output logic [8*6-1:0] vec_pc,
    output logic [8*8-1:0] vec_layer,
`ifdef FLAT
    output logic [8*OBSW-1:0] obs,
`else
    output logic [8*`SI_BITS-1:0] si, input logic [8*`SO_BITS-1:0] so,
`endif
    output logic [63:0] pin_run_at_o, pin_erase_at_o
);
    assign pin_run_at_o = PIN_RUN_AT; assign pin_erase_at_o = PIN_ERASE_AT;
    logic [7:0] lp_chal_valid, lp_ready, lp_valid;
    logic [8*256-1:0] lp_chal, lp_tag, kv_seeds, emu;
    logic [8*32-1:0] lp_lease_no;
    /* verilator lint_off UNUSEDSIGNAL */
    logic [7:0] arr, arv; logic [8*256-1:0] ard; logic [8*32-1:0] arb; logic [8*RANK_BITS-1:0] lr;
    /* verilator lint_on UNUSEDSIGNAL */
    `define AUTH(r, F) \
        ergo_live_authority_sim #(.MODEL(MODEL), .LAYOUT(LAYOUT), .MODEL_TAG(MODEL), .ROOT_PAGES(ROOT_PAGES), \
            .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK), .DIGEST_FILE(F)) auth``r (.clk, .rst_n, .hold(1'b0), \
            .chal_valid(lp_chal_valid[r]), .chal(lp_chal[256*r +: 256]), .lease_no(lp_lease_no[32*r +: 32]), \
            .ready(lp_ready[r]), .valid(lp_valid[r]), .tag(lp_tag[256*r +: 256]));
    `AUTH(0, "rank0/root-block-digests.hex") `AUTH(1, "rank1/root-block-digests.hex")
    `AUTH(2, "rank2/root-block-digests.hex") `AUTH(3, "rank3/root-block-digests.hex")
    `AUTH(4, "rank4/root-block-digests.hex") `AUTH(5, "rank5/root-block-digests.hex")
    `AUTH(6, "rank6/root-block-digests.hex") `AUTH(7, "rank7/root-block-digests.hex")
    for (genvar r = 0; r < 8; r++) begin : per
        assign kv_seeds[256*r +: 256] = kv_seed ^ 256'(r);
        // the single-die bench's emulation entropy, with its emu_salt 0x3000
        assign emu[256*r +: 256] = (256'h6c696e6b2d656d756c6174696f6e2d6d6174657269616c2d0000000000000000 | 256'(r + 1)) ^
                                   {160'd0, 32'h3000, 64'd0};
`ifdef FLAT
        `include "cb_obs_flat.svh"
`else
        assign si[`SI_BITS*r +: `SI_BITS] = card.dies[r].dt.si;
        assign card.dies[r].dt.so = so[`SO_BITS*r +: `SO_BITS];
`endif
    end
    ergo_card #(
`include "cb_card_params.svh"
        ) card (
        .clk, .rst_n, .live, .go, .run_enable, .zeroize, .erased, .erased_b, .fault_out,
        .lp_chal_valid, .lp_ready, .lp_chal, .lp_lease_no, .lp_valid, .lp_tag,
        .adm_data_valid, .adm_data_last, .adm_data_ready, .adm_data, .admitted, .adm_busy,
        .adm_read_valid(8'd0), .adm_read_ready(arr), .adm_read_index('0), .adm_root_valid(arv), .adm_root_data(ard), .adm_root_block(arb),
        .wkey_valid, .wkey_ready, .keyed, .wkey({8{wkey}}), .wkey_salt({8{wkey_salt}}),
        .ses_generation(32'd1), .kv_emulation_seed(kv_seeds), .link_emu_material(emu),
        .link_bind_valid, .link_bind_ready, .linked, .link_busy, .link_rank(lr), .col_prepared,
        .sched_done, .tok_we, .tok_id, .token_valid, .token_ready, .token_out,
        .req_valid, .req_tag, .req_addr, .rsp_valid, .rsp_tag, .rsp_data,
        .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last, .kv_wr_ack_valid, .kv_wr_ack_error(8'd0), .kv_wr_ack_ready,
        .desc_done, .run_done, .starved, .ctx_full, .kv_ctx_full, .done_idx, .done_role, .vec_pc, .vec_layer);
endmodule
