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
    always_comb
        for (int b = 0; b < 4; b++) begin
            eb[8*b +: 8] = 8'd0;
            for (int j = 0; j < 32; j++) if (xin[16*(32*b + j) + 7 +: 8] > eb[8*b +: 8]) eb[8*b +: 8] = xin[16*(32*b + j) + 7 +: 8];
        end
    logic [7:0] m;
    always_comb begin
        m = eb[7:0];
        for (int b = 1; b < 4; b++) if (eb[8*b +: 8] > m) m = eb[8*b +: 8];
    end
    always_ff @(posedge clk)
        if (!rst_n || clear) etok <= 0;
        else if (acc && m > etok) etok <= m;
    for (genvar i = 0; i < 128; i++) begin : el
        logic signed [15:0] qi;
        act_quant_elem u (.x(xin[16*i +: 16]), .emax(per_block ? eb[8*(i / 32) +: 8] : etok), .q(qi));
        assign q[16*i +: 16] = qi;
    end
endmodule
