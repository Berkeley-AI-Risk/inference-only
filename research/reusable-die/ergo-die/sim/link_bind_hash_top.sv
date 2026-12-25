// link_bind_hash_top: test top for rtl/link_bind_hash.sv: one packer feeding one sponge.
module link_bind_hash_top #(parameter int RPC = 3) (
    input  logic clk, rst_n, clear,
    input  logic w_valid, w_last, input logic [255:0] w_data, input logic [7:0] kind,
    output logic done, ovf, busy, output logic [255:0] digest
);
    logic bv, br, bl; logic [3:0][255:0] bd; logic [7:0] bk;
    link_bind_pack p (.clk, .rst_n, .clear, .w_valid, .w_last, .w_data, .w_kind(kind), .w_ready(), .blk_valid(bv), .blk_ready(br), .blk_data(bd), .blk_last(bl),
                      .blk_kind(bk), .ovf);
    link_bind_sponge #(.RPC(RPC)) s (.clk, .rst_n, .clear, .blk_valid(bv), .blk_ready(br), .blk_data(bd), .blk_last(bl), .blk_kind(bk),
                                     .busy, .done, .digest);
endmodule
