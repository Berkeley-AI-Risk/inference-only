// moe_elem: Ergo's elementwise units after the expert matmuls (the first revision). New RTL.
//
// What Ergo computes per token (stream64.moe, the golden model):
//   on_e   = bf16(rmsnorm(o_e, expert_output_norm[e]))            per selected expert e (8 per token)
//   sn     = bf16(rmsnorm(sd, shared_expert_output_norm))         shared expert
//   routed = bf16(sum_e on_e * w_e),  y = bf16(routed + sn)        combine
//   h'     = bg * rmsnorm(y, post_ffn_norm) + rg * h               residual gate (f32 residual stream)
// with bg = sigmoid(s), rg = sqrt(1 + bg) / sqrt(1 + e^s) per channel (s = post_ffn_residual.scale),
// constants computed offline like the weights. rmsnorm(x, w) = x / sqrt(mean(x^2) + eps) * w.
//
// How the die computes it. Each unit rounds ONCE where the golden model's float32 arithmetic rounds
// two to four times, so the two can differ in the last bit; the test reports every difference.
//   moe_ssq        sum of squares of V bf16 values per clock, exact within a 48-bit window below the
//                  largest square (a square more than 2^-48 below the largest is truncated). A die
//                  holds 1,024 of a token's 8,192 channels (row-sharded); its partial (sum, max
//                  exponent) goes to the other dies, and moe_ssq_merge aligns and adds the 8 partials.
//                  Integer partials make the cross-die sum independent of order.
//   moe_rsqrt      1/sqrt(sum * 2^se + eps): normalize, add eps, restoring square root, restoring
//                  division; 2 x RX + 102 clocks (132 at RX = 15), result R * 2^er with R of RW =
//                  33 + RX bits, truncated (relative error below 2^-(30 + RX)). The die has NU of
//                  these [design: 16].
//   moe_norm_mul   per element: x * R * w exactly (8 x RW x 24 bits), rounded once to bf16 or f32.
//   moe_combine    per element: the 8 products on_e * w_e summed exactly (window 100 bits below the
//                  largest), rounded to bf16; plus sn exactly, rounded to bf16.
//   moe_resgate    per element: bg * (y * R * n_pf) + rg * h exactly (window), rounded once to f32.
// Not modelled: bf16/f32 subnormals (flushed to zero; none occur in the test data), infinities, NaN.

`ifndef MOE_RX
`define MOE_RX 15
`endif
package moe_fp_pkg;
    localparam int RX = `MOE_RX;               // extra bits of 1/sqrt beyond the first 33
    localparam int RW = 33 + RX;               // width of R
    // Round (-1)^s * m * 2^e, plus a sticky bit for nonzero bits below m, to bf16 (f32 = 0, returned in
    // bits 15:0) or f32 (f32 = 1), nearest even. Results below the smallest normal flush to zero.
    function automatic logic [31:0] fp_round(input logic s, input logic [255:0] m, input int e,
                                             input logic st, input logic f32);
        int n, F, sh, ex;
        logic [25:0] q;
        logic g, sticky;
        F = f32 ? 23 : 7;
        n = -1;
        for (int b = 0; b < 256; b++) if (m[b]) n = b;
        if (n < 0) return f32 ? {s, 31'b0} : {16'b0, s, 15'b0};
        sh = n - F;
        g = 0; sticky = st;
        if (sh > 0) begin
            q = 26'(m >> sh);
            g = m[sh - 1];
            for (int b = 0; b < 256; b++) if (b < sh - 1 && m[b]) sticky = 1;
        end else q = 26'(m << (-sh));
        q = q + 26'(g && (sticky || q[0]));
        ex = e + n;
        if (q[F + 1]) begin q = q >> 1; ex = ex + 1; end
        if (ex + 127 <= 0) return f32 ? {s, 31'b0} : {16'b0, s, 15'b0};
        if (f32) return {s, 8'(ex + 127), q[22:0]};
        return {16'b0, s, 8'(ex + 127), q[6:0]};
    endfunction

    // Exact signed sum of N terms (-1)^s_i * m_i * 2^e_i (m_i < 2^MW), aligned to a common LSB at most
    // WIN bits below the largest term's top; bits of a term below that LSB are dropped (*inexact).
    // Returns sign, magnitude (256 bits) and the LSB exponent.
    function automatic void align_sum(input int N, input logic s [0:8], input logic [127:0] m [0:8],
                                      input int e [0:8], input int MW, input int WIN,
                                      output logic rs, output logic [255:0] rm, output int re, output logic inexact);
        int top, lsb, d;
        logic signed [257:0] acc;
        logic [255:0] t;
        logic any;
        top = -100000; any = 0; inexact = 0;
        for (int i = 0; i < 9; i++) if (i < N && m[i] != 0) begin any = 1; if (e[i] + MW > top) top = e[i] + MW; end
        lsb = top - WIN;
        acc = '0;
        for (int i = 0; i < 9; i++) if (i < N && m[i] != 0) begin
            d = e[i] - lsb;
            if (d >= 0) t = 256'(m[i]) << d;
            else begin
                t = (-d >= 128) ? '0 : 256'(m[i] >> (-d));
                if ((-d >= 128) || ((m[i] & ((128'(1) << (-d)) - 1)) != 0)) inexact = 1;
            end
            acc = s[i] ? acc - $signed({2'b0, t}) : acc + $signed({2'b0, t});
        end
        rs = acc[257];
        rm = rs ? 256'(-acc) : 256'(acc);
        re = any ? lsb : 0;
    endfunction
endpackage

// Largest biased exponent of V bf16 values per clock (the first pass over a buffered vector).
module moe_vmax #(parameter int V = 16) (
    input  logic clk, rst_n, clear, en,
    input  logic [16*V-1:0] x,
    output logic [7:0] emax
);
    logic [7:0] m;
    always_comb begin
        m = emax;
        for (int i = 0; i < V; i++) if (x[16*i + 7 +: 8] > m) m = x[16*i + 7 +: 8];
    end
    always_ff @(posedge clk)
        if (!rst_n || clear) emax <= '0;
        else if (en) emax <= m;
endmodule

// Sum of squares of V bf16 values per clock; window WIN bits below the largest possible square 2^(2*emax - 254 + 2).
module moe_ssq #(
    parameter int V = 16,
    parameter int WIN = 48,
    parameter int SW = 16 + 14 + WIN            // up to 16,384 values
)(
    input  logic clk, rst_n,
    input  logic clear,
    input  logic en,
    input  logic [7:0] emax,                    // the largest biased exponent among the values summed
    input  logic [16*V-1:0] x,
    output logic [SW-1:0] sum                   // sum of squares = sum * 2^(2*(emax - 134) - WIN)
);
    logic [SW-1:0] add;
    always_comb begin
        add = '0;
        for (int i = 0; i < V; i++) begin
            logic [7:0] ex;
            logic [15:0] sq;
            int sh;
            ex = x[16*i + 7 +: 8];
            sq = {8'd1, x[16*i +: 7]} * {8'd1, x[16*i +: 7]};
            sh = 2 * (int'(ex) - int'(emax)) + WIN;
            if (ex != 0 && sh > -16) add = add + ((sh >= 0) ? (SW'(sq) << sh) : SW'(sq >> (-sh)));
        end
    end
    always_ff @(posedge clk)
        if (!rst_n || clear) sum <= '0;
        else if (en) sum <= sum + add;
endmodule

// Merge the 8 dies' partials: align each to the largest emax (truncating), add.
module moe_ssq_merge #(
    parameter int P = 8,
    parameter int SW = 78
)(
    input  logic [SW-1:0] psum [0:P-1],
    input  logic [7:0]    pemax [0:P-1],
    output logic [SW+2:0] sum,                  // * 2^(2*(emax - 134) - WIN)
    output logic [7:0]    emax
);
    always_comb begin
        emax = 0;
        for (int i = 0; i < P; i++) if (pemax[i] > emax) emax = pemax[i];
        sum = '0;
        for (int i = 0; i < P; i++) begin
            int d;
            d = 2 * (int'(emax) - int'(pemax[i]));
            if (d < SW) sum = sum + (SW+3)'(psum[i] >> d);
        end
    end
endmodule

// R * 2^er ~ 1/sqrt(S * 2^se + eps), R < 2^(32 + RX), truncated.
module moe_rsqrt
    import moe_fp_pkg::*;
#(
    parameter int SW = 81
)(
    input  logic clk, rst_n,
    input  logic start,
    input  logic [SW-1:0] S,
    input  logic signed [15:0] se,               // exponent of S's LSB, including the division by n
    input  logic [31:0] eps,                     // f32
    output logic busy, done,
    output logic [RW-1:0] R,
    output logic signed [15:0] er
);
    localparam int VW = 70 + 2 * RX;           // radicand bits
    localparam int K = 64 + 2 * RX;            // R = floor(2^K / root)
    localparam int TW = 36 + RX, MW = 40 + RX, DW = 36 + RX;
    typedef enum logic [1:0] {IDLE, SQRT, DIV} st_t;
    st_t st;
    logic [VW-1:0] v;        // radicand (even exponent ev2), consumed two bits per step
    logic signed [15:0] ev2;
    logic [TW-1:0] root;
    logic [MW-1:0] rem;
    logic [7:0]  i;
    logic [DW-1:0] drem;
    // normalize and add eps (combinational on start)
    logic [71:0] v0;
    logic signed [15:0] e0;
    always_comb begin
        int n, top, lsb;
        logic [63:0] m;
        int em, ee;
        logic [23:0] me;
        logic [71:0] a, b;
        n = -1;
        for (int k = 0; k < SW; k++) if (S[k]) n = k;
        m = '0; em = 0;
        if (n >= 63) m = 64'(S >> (n - 63)); else if (n >= 0) m = 64'(S << (63 - n));
        em = int'(se) + n - 63;
        me = {1'b1, eps[22:0]};
        ee = int'(eps[30:23]) - 150;
        top = (n >= 0 && em + 64 > ee + 24) ? em + 64 : ee + 24;
        lsb = top - 66;
        a = '0; b = '0;
        if (n >= 0) a = (em >= lsb) ? 72'(m) << (em - lsb) : 72'(m >> (lsb - em));
        if (eps[30:23] != 0) b = (ee >= lsb) ? 72'(me) << (ee - lsb) : 72'(me >> (lsb - ee));
        v0 = a + b;                                 // < 2^67
        e0 = 16'(lsb);
        if (e0[0]) begin v0 = v0 << 1; e0 = e0 - 1; end
    end
    always_ff @(posedge clk) begin
        if (!rst_n) begin st <= IDLE; busy <= 0; done <= 0; end
        else case (st)
            IDLE: begin
                done <= 0;
                if (start) begin
                    v <= VW'(v0) << (2 * RX); ev2 <= e0 - 16'(2 * RX);
                    root <= '0; rem <= '0; i <= 0; st <= SQRT; busy <= 1;
                end
            end
            SQRT: begin                               // VW/2 steps: root = floor(sqrt(v)) < 2^(35 + RX)
                logic [MW-1:0] r2, trial;
                r2 = {rem[MW-3:0], v[VW-1:VW-2]};
                trial = MW'({root, 2'b01});
                if (r2 >= trial) begin rem <= r2 - trial; root <= {root[TW-2:0], 1'b1}; end
                else begin rem <= r2; root <= {root[TW-2:0], 1'b0}; end
                v <= v << 2;
                i <= i + 1;
                if (i == 8'(VW / 2 - 1)) begin i <= 0; drem <= '0; R <= '0; st <= DIV; end
            end
            DIV: begin                                // K + 1 steps: R = floor(2^K / root)
                logic [DW:0] d2;
                d2 = {drem, (i == 0) ? 1'b1 : 1'b0};
                if (d2 >= (DW+1)'(root)) begin drem <= DW'(d2 - (DW+1)'(root)); R <= {R[RW-2:0], 1'b1}; end
                else begin drem <= DW'(d2); R <= {R[RW-2:0], 1'b0}; end
                i <= i + 1;
                if (i == 8'(K)) begin
                    st <= IDLE; busy <= 0; done <= 1;
                    er <= -16'(K) - (ev2 >>> 1);
                end
            end
            default: st <= IDLE;
        endcase
    end
endmodule

// x * R * 2^er * w, rounded once (bf16 or f32 out).
module moe_norm_mul
    import moe_fp_pkg::*;
(
    input  logic [15:0] x,                       // bf16
    input  logic [RW-1:0] R,
    input  logic signed [15:0] er,
    input  logic [31:0] w,                       // f32
    input  logic out_f32,
    output logic [31:0] y                        // bf16 in 15:0, or f32
);
    localparam int PW = 8 + RW + 24;
    always_comb begin
        logic [PW-1:0] p;
        int e;
        p = PW'({1'b1, x[6:0]}) * PW'(R) * PW'({1'b1, w[22:0]});
        e = (int'(x[14:7]) - 134) + int'(er) + (int'(w[30:23]) - 150);
        if (x[14:7] == 0 || w[30:23] == 0 || R == 0) y = out_f32 ? {x[15] ^ w[31], 31'b0} : {16'b0, x[15] ^ w[31], 15'b0};
        else y = fp_round(x[15] ^ w[31], 256'(p), e, 1'b0, out_f32);
    end
endmodule

// routed = bf16(sum of the K weighted expert outputs), y = bf16(routed + shared).
module moe_combine #(parameter int K = 8) (
    input  logic [15:0] on [0:K-1],              // normalized expert outputs, bf16
    input  logic [15:0] wt [0:K-1],              // routing weights, bf16
    input  logic [15:0] sn,                      // normalized shared-expert output, bf16
    output logic [15:0] routed, y,
    output logic inexact
);
    import moe_fp_pkg::*;
    always_comb begin
        logic s [0:8];
        logic [127:0] m [0:8];
        int e [0:8];
        logic rs, ix1, ix2;
        logic [255:0] rm;
        int re;
        logic [31:0] r32;
        for (int i = 0; i < 9; i++) begin s[i] = 0; m[i] = '0; e[i] = 0; end
        for (int i = 0; i < K; i++) begin
            s[i] = on[i][15] ^ wt[i][15];
            m[i] = (on[i][14:7] == 0 || wt[i][14:7] == 0) ? '0 : 128'({1'b1, on[i][6:0]} * {1'b1, wt[i][6:0]});
            e[i] = int'(on[i][14:7]) - 134 + int'(wt[i][14:7]) - 134;
        end
        align_sum(K, s, m, e, 16, 100, rs, rm, re, ix1);
        r32 = fp_round(rs, rm, re, 1'b0, 1'b0);
        routed = r32[15:0];
        for (int i = 0; i < 9; i++) begin s[i] = 0; m[i] = '0; e[i] = 0; end
        s[0] = routed[15]; m[0] = (routed[14:7] == 0) ? '0 : 128'({1'b1, routed[6:0]}); e[0] = int'(routed[14:7]) - 134;
        s[1] = sn[15];     m[1] = (sn[14:7] == 0) ? '0 : 128'({1'b1, sn[6:0]});         e[1] = int'(sn[14:7]) - 134;
        align_sum(2, s, m, e, 8, 100, rs, rm, re, ix2);
        r32 = fp_round(rs, rm, re, 1'b0, 1'b0);
        y = r32[15:0];
        inexact = ix1 || ix2;
    end
endmodule

// h' = bg * (y * R * 2^er * npf) + rg * h, rounded once to f32.
module moe_resgate
    import moe_fp_pkg::*;
(
    input  logic [15:0] y,                       // bf16
    input  logic [RW-1:0] R,
    input  logic signed [15:0] er,
    input  logic [31:0] npf, bg, rg, h,          // f32
    output logic [31:0] hn,
    output logic inexact
);
    always_comb begin
        logic s [0:8];
        logic [127:0] m [0:8];
        int e [0:8];
        logic rs;
        logic [255:0] rm;
        int re;
        logic [RW+7:0] p1;
        logic [RW+31:0] p2;
        logic [RW+55:0] p3;
        for (int i = 0; i < 9; i++) begin s[i] = 0; m[i] = '0; e[i] = 0; end
        s[0] = y[15] ^ npf[31] ^ bg[31];
        // exact product of significands, at its own widths: 8 x RW -> RW+8, x 24 -> RW+32, x 24 -> RW+56 bits
        p1 = (RW+8)'({1'b1, y[6:0]}) * (RW+8)'(R);
        p2 = (RW+32)'(p1) * (RW+32)'({1'b1, npf[22:0]});
        p3 = (RW+56)'(p2) * (RW+56)'({1'b1, bg[22:0]});
        m[0] = (y[14:7] == 0 || npf[30:23] == 0 || bg[30:23] == 0 || R == 0) ? '0 : 128'(p3);
        e[0] = int'(y[14:7]) - 134 + int'(er) + int'(npf[30:23]) - 150 + int'(bg[30:23]) - 150;
        s[1] = rg[31] ^ h[31];
        m[1] = (rg[30:23] == 0 || h[30:23] == 0) ? '0 : 128'(48'({1'b1, rg[22:0]}) * 48'({1'b1, h[22:0]}));
        e[1] = int'(rg[30:23]) - 150 + int'(h[30:23]) - 150;
        align_sum(2, s, m, e, 56 + RW, 200, rs, rm, re, inexact);
        hn = fp_round(rs, rm, re, 1'b0, 1'b1);
    end
endmodule
