// moe_vec: elementwise pieces of the Ergo MoE die that are bit-exact to the numerical reference's fixed-point golden
// model (analysis/trillion-scale/e2c/stream64.py, fx_matmul and moe()). the first revision, the design team.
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

module row_round #(parameter int AW = 48) (
    input  logic signed [AW-1:0] a,
    input  logic signed [11:0]   k,          // value = a * 2^k
    output logic [31:0] f32,
    output logic [15:0] bf16,
    output logic        range_err            // float32 result outside the normal range (not expected)
);
    always_comb begin
        logic [AW-1:0] mag;
        int n;
        logic [24:0] sig;                        // 24-bit significand plus carry
        logic signed [12:0] e;
        logic [31:0] f;
        logic g, s;
        int r;
        g = 0; s = 0; r = 0; sig = 0; e = 0; f = 0;
        mag = a[AW-1] ? AW'(-a) : AW'(a);
        n = 0;
        for (int i = 0; i < AW; i++) if (mag[i]) n = i + 1;
        range_err = 0;
        if (n == 0) begin
            f = 32'd0;
        end else begin
            if (n <= 24) begin
                sig = 25'(mag << (24 - n));
            end else begin
                r = n - 24;
                sig = 25'(mag >> r);
                g = mag[r - 1];
                s = 1'b0;
                for (int i = 0; i < AW; i++) if (i < r - 1 && mag[i]) s = 1'b1;
                sig = sig + 25'(g && (s || sig[0]));
            end
            e = 13'(k) + 13'(n) - 13'd1;
            if (sig[24]) begin sig = sig >> 1; e = e + 1; end
            if (e + 127 <= 0 || e + 127 >= 255) range_err = 1;
            f = {a[AW-1], 8'(e + 127), sig[22:0]};
        end
        f32 = f;
        // bf16(): round the float32 bit pattern to its top 16 bits, ties to even (carries into the exponent)
        bf16 = 16'((f + 32'h7FFF + {31'd0, f[16]}) >> 16);
    end
endmodule

module relu2_bf16 (
    input  logic [15:0] u,
    output logic [15:0] y,
    output logic        range_err
);
    always_comb begin
        logic [15:0] p;
        logic [15:0] sig;
        logic signed [10:0] e;
        logic [8:0] t;
        p = 0; sig = 0; e = 0; t = 0;
        range_err = 0;
        y = 16'd0;
        if (!u[15] && u[14:7] != 0) begin
            p = {8'd1, u[6:0]} * {8'd1, u[6:0]};    // [2^14, 2^16)
            e = 2 * ($signed({3'b0, u[14:7]}) - 11'sd127);
            if (p[15]) begin sig = p; e = e + 1; end else sig = p << 1;
            // keep 8 significant bits of sig[15:8], round on sig[7:0] (ties to even)
            t = {1'b0, sig[15:8]} + 9'(sig[7] && ((|sig[6:0]) || sig[8]));
            if (t[8]) begin t = t >> 1; e = e + 1; end
            if (e + 127 <= 0 || e + 127 >= 255) range_err = 1;
            y = {1'b0, 8'(e + 127), t[6:0]};
        end
    end
endmodule

// 128 activations per clock: pass 1 (acc) takes the running maximum exponent of a vector, pass 2
// turns each element into its int16 code with the finished maximum. ex = emax - 127 - 14.
module act_quant128 (
    input  logic clk, rst_n,
    input  logic clear,                 // start a new vector
    input  logic acc,                   // pass 1: fold xin's exponents into emax
    input  logic [2047:0] xin,          // 128 bf16, element i in xin[16i +: 16]
    output logic [7:0] emax,
    output logic [2047:0] q             // pass 2: 128 int16 codes for xin under emax
);
    logic [7:0] m;
    always_comb begin
        m = 0;
        for (int i = 0; i < 128; i++) if (xin[16*i + 7 +: 8] > m) m = xin[16*i + 7 +: 8];
    end
    always_ff @(posedge clk)
        if (!rst_n || clear) emax <= 0;
        else if (acc && m > emax) emax <= m;
    for (genvar i = 0; i < 128; i++) begin : el
        logic signed [15:0] qi;
        act_quant_elem u (.x(xin[16*i +: 16]), .emax, .q(qi));
        assign q[16*i +: 16] = qi;
    end
endmodule
