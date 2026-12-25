// moe_vec: elementwise pieces of the Ergo MoE die that are bit-exact to the fixed-point golden
// model. "stream64" is the project's float32 model of Ergo; it isn't part of this release.
//
//   act_quant_elem  bf16 activation -> int16 code, given the vector's largest exponent. stream64:
//                   ex = ceil(log2(amax / 32767)), xq = rint(x / 2^ex). For a bf16 amax with biased
//                   exponent Emax this is ex = Emax - 127 - 14, so xq = M * 2^(Ex - Emax + 7) with M the
//                   8-bit significand: a shift, rounded half to even when it is a right shift.
//                   |xq| <= 255 * 128 = 32,640, so the clip at 32,767 never acts.
//   row_round       row accumulator A (LSB 2^k) -> float32 (round to nearest even) -> bf16 (round to
//                   nearest even from the float32), the double rounding of (y * 2^ex).astype(float32)
//                   then bf16() in stream64.
//   relu2_bf16      bf16(max(u, 0) ** 2) for a bf16 u: the square of an 8-bit significand is exact in
//                   float32, so this is one rounding of a 15-16 bit product to 8 bits.
//
// Underflow: a result whose rounded exponent is below the smallest normal (2^-126) is flushed to zero
// with the result's sign (relu2_bf16: +0); range_err is raised only for overflow (exponent field 255 or more,
// in any of row_round's three roundings: F32, BF16 once, and F32 then BF16).
// So an ordinary input can't fault the die by underflow. The rule is elem_fx's (results below the smallest normal flush
// to signed zero); golden/elem_fx.py row_round_f32, row_round, row_round_once and relu2 model it bit for bit.

module act_quant_elem (
    input  logic [15:0] x,          // bf16
    input  logic [7:0]  emax,       // biased exponent of the vector's largest |x| (0: all zero)
    output logic signed [15:0] q
);
    always_comb begin
        logic [7:0] ex;
        logic [7:0] m;
        logic [8:0] d;
        logic [15:0] mag;
        logic [4:0] r;
        logic [15:0] t;
        logic g, s;
        r = 0; t = 0; g = 0; s = 0;
        ex = x[14:7];
        m = {1'b1, x[6:0]};
        d = {1'b0, emax} - {1'b0, ex};            // >= 0 for every element of the vector
        if (ex == 0 || emax == 0) mag = 0;          // zero (bf16 subnormals are flushed: none in Ergo's activations)
        else if (d <= 7) mag = 16'(m) << (7 - d);
        else if (d > 15) mag = 0;                   // below half an LSB (d = 15 can round up to 1)
        else begin
            r = 5'(d - 7);                          // 1..8
            t = 16'(m) >> r;
            g = m[r - 1];
            s = (r >= 2) ? |(m & ((8'd1 << (r - 1)) - 8'd1)) : 1'b0;
            mag = t + 16'(g && (s || t[0]));
        end
        q = x[15] ? -$signed(mag) : $signed(mag);
    end
endmodule

package moe_vec_pkg;
    localparam int LAT_ROW_ROUND = 3;          // row_round: a, k -> f32, bf16, range_err
    localparam int LAT_RELU2 = 2;              // relu2_bf16: u -> y, range_err
endpackage

// Three registered stages (magnitude and leading one | normalize and round to f32 |
// round to bf16). Needs moe_msb from moe_elem.sv.
module row_round #(parameter int AW = 48) (
    input  logic clk,
    input  logic signed [AW-1:0] a,
    input  logic signed [11:0]   k,          // value = a * 2^k
    output logic [31:0] f32,                 // a * 2^k rounded to float32 (nearest even)
    output logic [15:0] bf16,                // the float32 rounded to bf16: two roundings, stream64's FP4 expert rows
    output logic [15:0] bf16_once,           // a * 2^k rounded ONCE to bf16 (nearest even): bf16_round_exact of golden/fx_bf16.py, the BF16 lane rows
    output logic        range_err            // overflow: a result at or above 2^128 (the outputs are then not meaningful); underflow flushes
);
    wire [AW-1:0] mag_c = a[AW-1] ? AW'(-a) : AW'(a);
    wire [7:0] n_c;
    wire nz_c;
    moe_msb #(.W(AW)) lead (.x(mag_c), .n(n_c), .nz(nz_c));
    logic [AW-1:0] mag_q;
    logic [7:0] n_q;
    logic nz_q, sg_q;
    logic signed [11:0] k_q;
    wire [AW-1:0] nrm = mag_q << (8'(AW - 1) - n_q);            // leading one at bit AW-1
    wire [24:0] sig = {1'b0, nrm[AW-1 -: 24]} + 25'(nrm[AW-25] && ((|nrm[AW-26:0]) || nrm[AW-24]));
    wire signed [12:0] e = $signed({k_q[11], k_q}) + $signed({5'b0, n_q}) + $signed({12'b0, sig[24]});
    wire signed [12:0] eb = e + 13'sd127;
    // one rounding to 8 significant bits
    wire [8:0] t1 = {1'b0, nrm[AW-1 -: 8]} + 9'(nrm[AW-9] && ((|nrm[AW-10:0]) || nrm[AW-8]));
    wire signed [12:0] eb1 = $signed({k_q[11], k_q}) + $signed({5'b0, n_q}) + $signed({12'b0, t1[8]}) + 13'sd127;
    logic [31:0] f_q;
    logic [15:0] o_q;
    logic re_q;
    wire [15:0] bd = 16'((f_q + 32'h7FFF + {31'd0, f_q[16]}) >> 16);
    always_ff @(posedge clk) begin
        mag_q <= mag_c; n_q <= n_c; nz_q <= nz_c; sg_q <= a[AW-1]; k_q <= k;
        // a rounded result below 2^-126 (biased exponent <= 0) is the signed zero, not a range error
        f_q <= !nz_q ? 32'd0 : eb <= 0 ? {sg_q, 31'd0} : {sg_q, eb[7:0], sig[24] ? sig[23:1] : sig[22:0]};
        o_q <= !nz_q ? 16'd0 : eb1 <= 0 ? {sg_q, 15'd0} : {sg_q, eb1[7:0], t1[8] ? t1[7:1] : t1[6:0]};
        re_q <= nz_q && (eb >= 13'sd255 || eb1 >= 13'sd255);
        f32 <= f_q; bf16_once <= o_q;
        // bf16(): round the float32 bit pattern to its top 16 bits, ties to even (carries into the exponent)
        bf16 <= bd;
        // the F32-then-BF16 rounding (FP4 rows) can carry an F32 just below 2^128 into +-Inf; that is
        // an overflow too. range_err is the union over the three roundings, whichever one the row uses.
        range_err <= re_q || bd[14:7] == 8'hFF;
    end
endmodule

// Two registered stages (square | normalize, round, pack), LAT_RELU2 = 2, same results.
module relu2_bf16 (
    input  logic clk,
    input  logic [15:0] u,
    output logic [15:0] y,
    output logic        range_err
);
    logic [15:0] p_q;                           // {1, mantissa}^2 in [2^14, 2^16)
    logic [7:0]  e_q;
    logic        pos_q;                         // u > 0 and normal
    logic [15:0] y_c;
    logic re_c;
    always_comb begin
        logic [15:0] sig;
        logic signed [10:0] e;
        logic [8:0] t;
        sig = 0; e = 0; t = 0;
        re_c = 0;
        y_c = 16'd0;
        if (pos_q) begin
            e = 2 * ($signed({3'b0, e_q}) - 11'sd127);
            if (p_q[15]) begin sig = p_q; e = e + 1; end else sig = p_q << 1;
            // keep 8 significant bits of sig[15:8], round on sig[7:0] (ties to even)
            t = {1'b0, sig[15:8]} + 9'(sig[7] && ((|sig[6:0]) || sig[8]));
            if (t[8]) begin t = t >> 1; e = e + 1; end
            if (e + 127 >= 255) re_c = 1;
            // a square below 2^-126 is +0, not a range error
            y_c = (e + 127 <= 0) ? 16'd0 : {1'b0, 8'(e + 127), t[6:0]};
        end
    end
    always_ff @(posedge clk) begin
        p_q <= {8'd1, u[6:0]} * {8'd1, u[6:0]}; e_q <= u[14:7]; pos_q <= !u[15] && u[14:7] != 0;
        y <= y_c; range_err <= re_c;
    end
endmodule

// The quantizer is rtl/ergo_vec_blk.sv's act_quant_blk128.

