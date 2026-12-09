// Revision-2 Q/K preparation (revision 2).
//
// One head (128 BF16 values of the QKV projection) -> the head the attention unit reads:
//   n = bf16(rmsnorm(x, w))                      w = q_norm.weight or k_norm.weight (128 f32)
//   y = bf16(bf16(n * cos) + bf16(r * sin))      sliding layers; r[2j] = -n[2j+1], r[2j+1] = n[2j],
//                                                (cos, sin)[j] from ergo_rope_angle for this position
//   y = n                                        global layers (rope = 0)
// as stream64.attention computes them. The RMSNorm is revision 1's arithmetic (moe_ssq and moe_rsqrt
// from moe_elem.sv unchanged; moe_vmax and moe_norm_mul as the pipelined ergo_vmax and ergo_norm_mul6
// below, same results): exact sum of squares in a 48-bit window, 1/sqrt to 48 bits, one rounding per element. It is therefore not bit-identical to
// float32 numpy (which rounds three times); the test reports every difference. The rotation is
// the hardened FP32 stages (qwen_fp32_mul_stage, qwen_fp32_add_stage) with a BF16 rounding after
// each, which is what numpy does: products of two BF16 values are exact in FP32.
//
// 16 elements per clock. Clocks per head: 8 (max) + 1 + 8 (sum of squares) + 1 + 146 (1/sqrt) + 8 + 12.
// Pipelined for 1 GHz where revision 1's units missed it at synthesis level (results/20261205-timing):
// the maximum is a tree and a register before the running maximum (moe_vmax: 2.5 ns in one clock), the
// norm multiply is six stages (moe_norm_mul: 3.3 ns), and a register follows each BF16 rounding.
// The die has 9 of these per user pass (8 query heads and the K head) [design choice].
// Running maximum of the BF16 exponents, V per clock: tree, register, then the running maximum.
// emax is complete two clocks after the last en.
module ergo_vmax #(parameter int V = 16) (
    input  logic clk, rst_n, clear, en,
    input  logic [16*V-1:0] x,
    output logic [7:0] emax
);
    logic [7:0] t [0:2*V-2];
    logic [7:0] m_q;
    logic v_q;
    always_comb begin
        for (int i = 0; i < V; i++) t[V - 1 + i] = x[16*i + 7 +: 8];
        for (int i = V - 2; i >= 0; i--) t[i] = (t[2*i+1] > t[2*i+2]) ? t[2*i+1] : t[2*i+2];
    end
    always_ff @(posedge clk) begin
        v_q <= en && !clear; m_q <= t[0];
        if (!rst_n || clear) emax <= '0;
        else if (v_q && m_q > emax) emax <= m_q;
    end
endmodule

// moe_norm_mul (x * R * w, one rounding to BF16) in six stages: mx * mw; the product times each third of R;
// the sum of the three; the position of the leading one; the normalizing shift; the rounding. Integer products
// are associative and the rounding is fp_round's on the normalized value, so the result is moe_norm_mul's.
module ergo_norm_mul6
    import moe_fp_pkg::*;
(
    input  logic clk,
    input  logic [15:0] x,                       // bf16
    input  logic [RW-1:0] R,
    input  logic signed [15:0] er,
    input  logic [31:0] w,                       // f32
    output logic [15:0] y                        // bf16, 6 clocks after x and w
);
    localparam int T = (RW + 2) / 3;             // bits of R per partial product
    localparam int PW = 8 + RW + 24;
    logic [31:0] a;
    logic [32+T-1:0] p0, p1, p2;
    logic [PW-1:0] pr, pn, pq;
    logic [4:0] sg, zr;
    int e1, e2, e3, e4, e5;
    logic [7:0] n4;
    logic       nz4, nz5;
    wire [3*T-1:0] Rz = (3*T)'(R);
    logic [7:0] n_c;
    logic       nz_c;
    always_comb begin
        n_c = '0; nz_c = 0;
        for (int b = 0; b < PW; b++) if (pr[b]) begin n_c = 8'(b); nz_c = 1; end
    end
    logic [7:0] q;
    logic g, st;
    int ex;
    always_comb begin
        // fp_round on the normalized product: the leading one is at bit PW-1
        q = pq[PW-1 -: 8]; g = pq[PW-9]; st = |pq[PW-10:0];
        ex = e5;
    end
    wire [8:0] qr = 9'(q) + 9'(g && (st || q[0]));
    wire [7:0] qf = qr[8] ? qr[8:1] : qr[7:0];
    wire signed [31:0] exf = ex + (qr[8] ? 1 : 0);
    always_ff @(posedge clk) begin
        a <= 32'({1'b1, x[6:0]}) * 32'({1'b1, w[22:0]});
        e1 <= (int'(x[14:7]) - 134) + int'(er) + (int'(w[30:23]) - 150);
        sg <= {sg[3:0], x[15] ^ w[31]};
        zr <= {zr[3:0], x[14:7] == 0 || w[30:23] == 0 || R == 0};
        p0 <= (32+T)'(a) * (32+T)'(Rz[T-1:0]);
        p1 <= (32+T)'(a) * (32+T)'(Rz[2*T-1:T]);
        p2 <= (32+T)'(a) * (32+T)'(Rz[3*T-1:2*T]);
        e2 <= e1;
        pr <= PW'(p0) + (PW'(p1) << T) + (PW'(p2) << (2*T));
        e3 <= e2;
        n4 <= n_c; nz4 <= nz_c; pn <= pr; e4 <= e3;
        pq <= pn << (8'(PW - 1) - n4); nz5 <= nz4; e5 <= e4 + int'(n4);
        if (zr[4] || !nz5 || exf + 127 <= 0) y <= {sg[4], 15'b0};
        else y <= {sg[4], 8'(exf + 127), qf[6:0]};
    end
endmodule

module ergo_qk_head
    import moe_fp_pkg::*;
(
    input  logic clk, rst_n,
    input  logic start,
    input  logic rope,
    input  logic [128*16-1:0] x,
    input  logic [128*32-1:0] w,
    input  logic [31:0] eps,
    input  logic [64*16-1:0] cs, sn,
    output logic busy, done,
    output logic [128*16-1:0] y,
    output logic err
);
    localparam int V = 16, WIN = 48, SW = 16 + 14 + WIN, NC = 128 / V;
    typedef enum logic [2:0] {S_IDLE, S_MAX, S_MX2, S_SSQ, S_RS, S_WAIT, S_EL, S_FL} st_t;
    st_t st;
    logic [128*16-1:0] xr;
    logic rope_r;
    logic [3:0] c;
    logic [3:0] fl;
    wire [16*V-1:0] xc = xr[16*V*c[2:0] +: 16*V];
    wire [7:0] emax;
    wire [SW-1:0] ssum;
    wire rs_busy, rs_done;
    wire [RW-1:0] R;
    wire signed [15:0] er;
    ergo_vmax #(.V(V)) vmax (.clk, .rst_n, .clear(st == S_IDLE), .en(st == S_MAX), .x(xc), .emax);
    moe_ssq #(.V(V), .WIN(WIN), .SW(SW)) ssq (.clk, .rst_n, .clear(st == S_IDLE), .en(st == S_SSQ), .emax, .x(xc), .sum(ssum));
    // mean over 128 = 2^7: S's LSB is 2^(2*(emax - 134) - WIN - 7)
    wire signed [15:0] se = 16'(2 * (int'(emax) - 134) - WIN - 7);
    moe_rsqrt #(.SW(81)) rsq (.clk, .rst_n, .start(st == S_RS), .S(81'(ssum)), .se, .eps, .busy(rs_busy), .done(rs_done), .R, .er);

    // element pipeline: norm (6 registers), products (2), BF16 rounding (1), sum (2), output register
    logic [15:0] n_q [0:V-1];
    logic [11:0][3:0] cq;                             // chunk index down the pipeline
    logic [11:0] vq;
    logic [15:0] n_d [0:4][0:V-1];                   // n delayed to the output (rope = 0 path)
    wire [V-1:0] perr;
    wire [15:0] yo [0:V-1];
    for (genvar i = 0; i < V; i++) begin : el
        ergo_norm_mul6 nmul (.clk, .x(xc[16*i +: 16]), .R, .er, .w(w[32*(V*c[2:0] + i) +: 32]), .y(n_q[i]));
        // partner and pair index for the rotation
        wire [15:0] part = n_q[i ^ 1];
        wire [15:0] rv = (i % 2 == 0) ? {!part[15], part[14:0]} : part;
        wire [5:0]  j = 6'(V / 2 * cq[5][2:0] + i / 2);
        wire [32:0] a_rec, c_rec, r_rec, s_rec, p1, p2, p1b, p2b, sm;
        wire [16:0] p1n, p2n, smn;
        wire [4:0] f1, f2, f3;
        wire e1, e2, e3;
        fNToRecFN #(8, 24) da (.in({n_q[i], 16'b0}), .out(a_rec));
        fNToRecFN #(8, 24) dc (.in({cs[16*j +: 16], 16'b0}), .out(c_rec));
        fNToRecFN #(8, 24) dr (.in({rv, 16'b0}), .out(r_rec));
        fNToRecFN #(8, 24) ds (.in({sn[16*j +: 16], 16'b0}), .out(s_rec));
        qwen_fp32_mul_stage m1 (.clk, .advance(1'b1), .zero(!rst_n), .a(a_rec), .b(c_rec), .in_error(1'b0), .result(p1), .out_error(e1));
        qwen_fp32_mul_stage m2 (.clk, .advance(1'b1), .zero(!rst_n), .a(r_rec), .b(s_rec), .in_error(1'b0), .result(p2), .out_error(e2));
        recFNToRecFN #(8, 24, 8, 8) n1 (.control(1'b1), .in(p1), .roundingMode(3'b000), .out(p1n), .exceptionFlags(f1));
        recFNToRecFN #(8, 24, 8, 8) n2 (.control(1'b1), .in(p2), .roundingMode(3'b000), .out(p2n), .exceptionFlags(f2));
        wire [4:0] fw1, fw2;
        logic [16:0] p1r, p2r;
        logic pe;
        always_ff @(posedge clk) begin p1r <= p1n; p2r <= p2n; pe <= e1 || e2 || |f1[4:2] || |f2[4:2]; end
        recFNToRecFN #(8, 8, 8, 24) w1 (.control(1'b1), .in(p1r), .roundingMode(3'b000), .out(p1b), .exceptionFlags(fw1));
        recFNToRecFN #(8, 8, 8, 24) w2 (.control(1'b1), .in(p2r), .roundingMode(3'b000), .out(p2b), .exceptionFlags(fw2));
        qwen_fp32_add_stage ad (.clk, .advance(1'b1), .zero(!rst_n), .a(p1b), .b(p2b), .in_error(pe),
                                .result(sm), .out_error(e3));
        recFNToRecFN #(8, 24, 8, 8) n3 (.control(1'b1), .in(sm), .roundingMode(3'b000), .out(smn), .exceptionFlags(f3));
        wire [15:0] rot;
        recFNToFN #(8, 8) enc (.in(smn), .out(rot));
        always_ff @(posedge clk) begin
            n_d[0][i] <= n_q[i];
            for (int k = 1; k < 5; k++) n_d[k][i] <= n_d[k-1][i];
        end
        assign yo[i] = rope_r ? rot : n_d[4][i];
        assign perr[i] = rope_r && (e3 || |f3[4:2]);
        wire unused = ^{fw1, fw2, f1[1:0], f2[1:0], f3[1:0]};
    end

    always_ff @(posedge clk) begin
        done <= 0;
        cq <= {cq[10:0], c};
        vq <= {vq[10:0], st == S_EL};
        if (vq[10]) begin
            y[16*V*cq[10][2:0] +: 16*V] <= {yo[15], yo[14], yo[13], yo[12], yo[11], yo[10], yo[9], yo[8],
                                           yo[7], yo[6], yo[5], yo[4], yo[3], yo[2], yo[1], yo[0]};
            if (|perr) err <= 1;
        end
        if (!rst_n) begin st <= S_IDLE; busy <= 0; vq <= '0; err <= 0; end
        else case (st)
            S_IDLE: if (start) begin xr <= x; rope_r <= rope; c <= 0; busy <= 1; err <= 0; st <= S_MAX; end
            S_MAX:  begin c <= c + 1; if (c == 4'(NC - 1)) begin c <= 0; st <= S_MX2; end end
            S_MX2:  st <= S_SSQ;                     // the last chunk's maximum reaches emax
            S_SSQ:  begin c <= c + 1; if (c == 4'(NC - 1)) begin c <= 0; st <= S_RS; end end
            S_RS:   st <= S_WAIT;
            S_WAIT: if (rs_done) begin c <= 0; st <= S_EL; end
            S_EL:   begin c <= c + 1; if (c == 4'(NC - 1)) begin fl <= 0; st <= S_FL; end end
            S_FL:   begin fl <= fl + 1; if (fl == 4'd12) begin st <= S_IDLE; busy <= 0; done <= 1; end end
            default: st <= S_IDLE;
        endcase
    end
    wire unused_top = ^{rs_busy, c[3]};
endmodule
