// ergo_vec_blk: the activation quantizer of the Ergo die, revision 2, with per-32-block scales
// (revision 2).
//
// Derived from revision 1's act_quant128 (research/reusable-die/moe-die-ergo/rtl/moe_vec.sv, the first revision):
// it reuses that file's act_quant_elem unchanged. What changed: each 32-element block also gets its
// own reference exponent eb[b] (the BF16 exponent field of the block's largest |x|), and with
// per_block = 1 each element is quantized under its block's eb instead of the vector's emax. Codes are
// then rint(x / 2^(eb - 141)), the fixed-point form of the numerical reference's q16blk (golden/blk_fx.py). The running
// maximum etok (revision 1's emax) is still kept: the lane top-aligns its accumulator to it.
// eb is a packed vector (no unpacked ports: sv2v flattens them, see ergo_lane_mac.sv item 5).
//
//   per_block = 0: revision 1 exactly. Pass 1 (acc) folds every chunk into etok; pass 2 reads q.
//   per_block = 1: q and eb are valid in the same clock as xin (one pass); acc folds etok alongside.
module act_quant_blk128 (
    input  logic clk, rst_n,
    input  logic clear,                 // start a new vector
    input  logic acc,                   // fold xin's exponents into etok
    input  logic per_block,
    input  logic [2047:0] xin,          // 128 bf16, element i in xin[16i +: 16]
    output logic [7:0] etok,
    output logic [31:0] eb,             // block maxima of this chunk (exponent fields), block b in eb[8b +: 8]
    output logic [2047:0] q
);
    // Block maxima as a balanced tree, five compare levels for 32 exponents (revision 3: the same values as the
    // chain it replaces, which was 32 compares deep), then two levels for the chunk's maximum.
    function automatic logic [7:0] max2(input logic [7:0] a, input logic [7:0] b);
        return a > b ? a : b;
    endfunction
    for (genvar b = 0; b < 4; b++) begin : blk
        logic [7:0] l0 [0:31];
        logic [7:0] l1 [0:15];
        logic [7:0] l2 [0:7];
        logic [7:0] l3 [0:3];
        logic [7:0] l4 [0:1];
        for (genvar j = 0; j < 32; j++) assign l0[j] = xin[16*(32*b + j) + 7 +: 8];
        for (genvar j = 0; j < 16; j++) assign l1[j] = max2(l0[2*j], l0[2*j + 1]);
        for (genvar j = 0; j < 8; j++)  assign l2[j] = max2(l1[2*j], l1[2*j + 1]);
        for (genvar j = 0; j < 4; j++)  assign l3[j] = max2(l2[2*j], l2[2*j + 1]);
        for (genvar j = 0; j < 2; j++)  assign l4[j] = max2(l3[2*j], l3[2*j + 1]);
        assign eb[8*b +: 8] = max2(l4[0], l4[1]);
    end
    wire [7:0] m = max2(max2(eb[7:0], eb[15:8]), max2(eb[23:16], eb[31:24]));
    always_ff @(posedge clk)
        if (!rst_n || clear) etok <= 0;
        else if (acc && m > etok) etok <= m;
    for (genvar i = 0; i < 128; i++) begin : el
        logic signed [15:0] qi;
        act_quant_elem u (.x(xin[16*i +: 16]), .emax(per_block ? eb[8*(i / 32) +: 8] : etok), .q(qi));
        assign q[16*i +: 16] = qi;
    end
endmodule

// act_quant_blk128_p: the same function as act_quant_blk128 with per_block = 1, one clock later (revision 3, issue
// revision 3). The block maxima and the input are registered between the max tree and the 128
// element quantizers: in one clock the path was 1,631 ps (flow 2, results/20261205-r3-vec-timing); the tree is about
// 900 ps and act_quant_elem 674 ps. q and eb belong to the xin of the clock before; etok folds the registered chunk
// maximum when acc was high in that clock, and clear acts one clock later too: every output is the one-clock
// form's output of the clock before. act_quant_blk128 is kept unchanged for revision 2's lane tests.
// Zeroize: rst_n low clears every register.
module act_quant_blk128_p (
    input  logic clk, rst_n,
    input  logic clear,                 // start a new vector (etok reads 0 two clocks later, as acc)
    input  logic acc,                   // fold this xin's exponents into etok (seen one clock later)
    input  logic [2047:0] xin,          // 128 bf16, element i in xin[16i +: 16]
    output logic [7:0] etok,
    output logic [31:0] eb,             // block maxima of the previous clock's chunk
    output logic [2047:0] q             // its codes
);
    function automatic logic [7:0] max2(input logic [7:0] a, input logic [7:0] b);
        return a > b ? a : b;
    endfunction
    logic [31:0] eb_c;
    for (genvar b = 0; b < 4; b++) begin : blk
        logic [7:0] l1 [0:15];
        logic [7:0] l2 [0:7];
        logic [7:0] l3 [0:3];
        logic [7:0] l4 [0:1];
        for (genvar j = 0; j < 16; j++) assign l1[j] = max2(xin[16*(32*b + 2*j) + 7 +: 8], xin[16*(32*b + 2*j + 1) + 7 +: 8]);
        for (genvar j = 0; j < 8; j++)  assign l2[j] = max2(l1[2*j], l1[2*j + 1]);
        for (genvar j = 0; j < 4; j++)  assign l3[j] = max2(l2[2*j], l2[2*j + 1]);
        for (genvar j = 0; j < 2; j++)  assign l4[j] = max2(l3[2*j], l3[2*j + 1]);
        assign eb_c[8*b +: 8] = max2(l4[0], l4[1]);
    end
    logic [2047:0] x_q;
    logic acc_q, clear_q;
    always_ff @(posedge clk) begin
        x_q <= xin; eb <= eb_c; acc_q <= acc; clear_q <= clear;
        if (!rst_n) begin x_q <= '0; eb <= '0; acc_q <= 1'b0; clear_q <= 1'b0; end
    end
    wire [7:0] m = max2(max2(eb[7:0], eb[15:8]), max2(eb[23:16], eb[31:24]));
    always_ff @(posedge clk)
        if (!rst_n || clear_q) etok <= 0;
        else if (acc_q && m > etok) etok <= m;
    for (genvar i = 0; i < 128; i++) begin : el
        logic signed [15:0] qi;
        act_quant_elem u (.x(x_q[16*i +: 16]), .emax(eb[8*(i / 32) +: 8]), .q(qi));
        assign q[16*i +: 16] = qi;
    end
endmodule
