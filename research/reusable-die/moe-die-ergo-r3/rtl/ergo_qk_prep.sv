// Q/K preparation (revision 2; revision 3, revision 3, the design team:
// built on revision 3's pipelined moe_elem.sv units, same port list and same results).
//
// One head (128 BF16 values of the QKV projection) -> the head the attention unit reads:
//   n = bf16(rmsnorm(x, w))                      w = q_norm.weight or k_norm.weight (128 f32)
//   y = bf16(f32(n * cos) + f32(r * sin))        sliding layers; r[2j] = -n[2j+1], r[2j+1] = n[2j],
//                                                (cos, sin)[j] FLOAT32 from ergo_rope_angle for this position;
//                                                float32 products, float32 sum, one rounding to BF16
//   y = n                                        global layers (rope = 0)
// the rotation as the RELEASED code computes it (revision 3, parent's comments of 2026-12-05 19:25Z and
// 19:45Z; analysis/trillion-scale/e2d/attn_released.py rule "released"; model golden/rope_fx.py rotate()),
// not E2b's rule with a BF16 rounding after each product, which revision 2 and this file's first
// revision-3 form built. The RMSNorm is the die's (golden/elem_fx.py at n = 128: moe_vmax,
// moe_ssq, moe_rsqrt, moe_norm_mul of moe_elem.sv): exact sum of squares in its window, 1/sqrt to 48
// bits, one rounding per element. It is therefore not bit-identical to float32 numpy (which rounds
// three times); the test reports every difference. The rotation is the hardened FP32 stages
// (qwen_fp32_mul_stage, qwen_fp32_add_stage), each rounding to float32 as numpy's float32 operations do,
// and one conversion of the sum to BF16 (ties to even).
//
// The hardened stages are not single-clock at 1 GHz (ASAP7 synthesis, results/*-r3-vec-timing: the raw
// multiply 971 ps and the raw add 1,004 ps before the converters in front of them), so the rotation
// runs on TWO-CLOCK paths: the element chunk changes every second clock, and the stages' registers
// and the bypass registers are enabled every second clock (`adv`),
// two full clocks after their inputs changed. A timing run must declare these registers'
// D paths as two-cycle (set_multicycle_path 2 from the norm outputs / stage registers to registers
// enabled by adv). The norm multiply in front is single-clock and free-running.
//
// 16 elements per clock. Clocks per head: 8 (max) + LAT_VMAX - 1 + 8 (sum of squares) + LAT_SSQ_BF16
// + 1 (chunk register) + 103 (1/sqrt) + 16 + 1 (chunk register) + LAT_NORM_MUL + 10: 162 from start to done.
// Zeroize (review C9 / M-T6): on !rst_n this module's registers clear (xr, xs_q, ws_q, y, n_d, the
// counters), the hardened stages clear through their `zero` input, moe_rsqrt clears, moe_vmax / moe_ssq
// clear their sums and flush, and the 16 norm multipliers flush in LAT_NORM_MUL clocks from the cleared
// xr, xs_q, R and er: nothing derived from an earlier head is left after LAT_SSQ_BF16 + 1 + LAT_NORM_MUL
// = 13 clocks of rst_n low with constant inputs (use 16). Test: sim/tb_zeroize.cpp.
// The die has 9 of these per user pass (8 query heads and the K head) [design choice].
module ergo_qk_head
    import moe_fp_pkg::*;
(
    input  logic clk, rst_n,
    input  logic start,
    input  logic rope,
    input  logic [128*16-1:0] x,
    input  logic [128*32-1:0] w,
    input  logic [31:0] eps,
    input  logic [64*32-1:0] cs, sn,                  // float32 cos and sin of the 64 pairs
    output logic busy, done,
    output logic [128*16-1:0] y,
    output logic err
);
    localparam int V = 16, NC = 128 / V;
    localparam int LN = LAT_NORM_MUL + 1;             // the chunk register, then the norm multiply's registers
    localparam int LP = LN + 8;                       // input chunk -> output write: norm, then two clocks each for products (2 registers) and sum (2)
    typedef enum logic [3:0] {S_IDLE, S_MAX, S_MX2, S_SSQ, S_SW, S_RS, S_WAIT, S_EL, S_FL} st_t;
    st_t st;
    logic [128*16-1:0] xr;
    logic rope_r;
    logic [3:0] c;
    logic [4:0] fl;
    logic ph;                                         // 0 in a chunk's first clock, 1 in its second
    wire adv = (ph == 1'((LN + 1) % 2));              // the second clock of a norm output: the two-clock registers load
    wire [16*V-1:0] xc = xr[16*V*c[2:0] +: 16*V];
    wire [7:0] emax;
    wire [77:0] ssum;
    wire rs_busy, rs_done;
    wire [RW-1:0] R;
    wire signed [15:0] er;
    // The chunk the counter selects is registered (xs_q, ws_q) before every unit that reads it: the counter
    // drives 16 x 48 eight-way multiplexers (a buffer tree), and with a unit's first stage behind them the
    // path was 995 ps (norm multiply) and 925 ps (maximum) in synthesis (results/20261205-r3-vec-timing).
    // The pass enables are delayed with it (mx_q, sq_q).
    logic [16*V-1:0] xs_q;
    logic [32*V-1:0] ws_q;
    logic mx_q, sq_q;
    moe_vmax #(.V(V), .F32(0)) vmax (.clk, .rst_n, .clear(st == S_IDLE), .en(mx_q), .x(xs_q), .emax);
    moe_ssq #(.V(V), .F32(0)) ssq (.clk, .rst_n, .clear(st == S_IDLE), .en(sq_q), .emax, .x(xs_q), .sum(ssum));
    // mean over 128 = 2^7: S's LSB is 2^(2*emax - 316 - 7)
    wire signed [15:0] se = 16'(2 * int'(emax) - 316 - 7);
    moe_rsqrt rsq (.clk, .rst_n, .start(st == S_RS), .S(81'(ssum)), .se, .eps, .busy(rs_busy), .done(rs_done), .R, .er);

    // element pipeline: norm (LN registers), products (2), sum (2), output register
    logic [16*V-1:0] n_q;
    logic [4*(LP+1)-1:0] cq;                          // chunk index down the pipeline: stage s at cq[4*s +: 4]
    logic [LP:0] vq;
    logic [4*16*V-1:0] n_d;                           // n delayed to the output (rope = 0 path): stage k at n_d[16*V*k +: 16*V]
    wire [V-1:0] perr;
    wire [16*V-1:0] yo;
    for (genvar i = 0; i < V; i++) begin : el
        wire [31:0] n32;
        moe_norm_mul #(.F32(0), .OUT_F32(0)) nmul (.clk, .x({16'b0, xs_q[16*i +: 16]}), .R, .er, .w(ws_q[32*i +: 32]), .y(n32));
        assign n_q[16*i +: 16] = n32[15:0];
        // partner and pair index for the rotation
        wire [15:0] part = n_q[16*(i ^ 1) +: 16];
        wire [15:0] rv = (i % 2 == 0) ? {!part[15], part[14:0]} : part;
        wire [5:0]  j = 6'(V / 2 * cq[4*(LN-1) +: 3] + i / 2);
        wire unused_n = ^n32[31:16];
        wire [32:0] a_rec, c_rec, r_rec, s_rec, p1, p2, sm;
        wire [16:0] smn;
        wire [4:0] f3;
        wire e1, e2, e3;
        fNToRecFN #(8, 24) da (.in({n_q[16*i +: 16], 16'b0}), .out(a_rec));
        fNToRecFN #(8, 24) dc (.in(cs[32*j +: 32]), .out(c_rec));
        fNToRecFN #(8, 24) dr (.in({rv, 16'b0}), .out(r_rec));
        fNToRecFN #(8, 24) ds (.in(sn[32*j +: 32]), .out(s_rec));
        qwen_fp32_mul_stage m1 (.clk, .advance(adv), .zero(!rst_n), .a(a_rec), .b(c_rec), .in_error(1'b0), .result(p1), .out_error(e1));
        qwen_fp32_mul_stage m2 (.clk, .advance(adv), .zero(!rst_n), .a(r_rec), .b(s_rec), .in_error(1'b0), .result(p2), .out_error(e2));
        // the float32 products go straight into the float32 add (no BF16 rounding between: released rule)
        qwen_fp32_add_stage ad (.clk, .advance(adv), .zero(!rst_n), .a(p1), .b(p2), .in_error(e1 || e2),
                                .result(sm), .out_error(e3));
        recFNToRecFN #(8, 24, 8, 8) n3 (.control(1'b1), .in(sm), .roundingMode(3'b000), .out(smn), .exceptionFlags(f3));
        wire [15:0] rot;
        recFNToFN #(8, 8) enc (.in(smn), .out(rot));
        assign yo[16*i +: 16] = rope_r ? rot : n_d[16*V*3 + 16*i +: 16];
        assign perr[i] = rope_r && (e3 || |f3[4:2]);
        wire unused = ^f3[1:0];
    end

    always_ff @(posedge clk) begin
        done <= 0;
        cq <= {cq[4*LP-1:0], c};
        xs_q <= xc;
        mx_q <= (st == S_MAX); sq_q <= (st == S_SSQ);
        ws_q <= w[32*V*c[2:0] +: 32*V];
        vq <= {vq[LP-1:0], st == S_EL};
        if (adv) n_d <= {n_d[16*V*3-1:0], n_q};
        ph <= !ph;
        if (vq[LP-1]) begin
            y[16*V*cq[4*(LP-1) +: 3] +: 16*V] <= yo;
            if (|perr) err <= 1;
        end
        if (!rst_n) begin                       // zeroize: every register of this module (the units below clear or flush)
            st <= S_IDLE; busy <= 0; vq <= '0; err <= 0;
            xr <= '0; rope_r <= 1'b0; c <= '0; fl <= '0; ph <= 1'b0; cq <= '0; n_d <= '0; y <= '0;
            xs_q <= '0; ws_q <= '0; mx_q <= 1'b0; sq_q <= 1'b0;
        end else case (st)
            S_IDLE: if (start) begin xr <= x; rope_r <= rope; c <= 0; busy <= 1; err <= 0; st <= S_MAX; end
            S_MAX:  begin c <= c + 1; if (c == 4'(NC - 1)) begin c <= 0; fl <= 0; st <= S_MX2; end end
            S_MX2:  begin fl <= fl + 1; if (fl == 5'(LAT_VMAX - 2)) st <= S_SSQ; end   // the last chunk's maximum reaches emax before the first (delayed) sq_q
            S_SSQ:  begin c <= c + 1; if (c == 4'(NC - 1)) begin c <= 0; fl <= 0; st <= S_SW; end end
            S_SW:   begin fl <= fl + 1; if (fl == 5'(LAT_SSQ_BF16 - 1)) st <= S_RS; end   // the sum is complete in S_RS (enables one clock late)
            S_RS:   st <= S_WAIT;
            S_WAIT: if (rs_done) begin c <= 0; ph <= 1'b0; st <= S_EL; end
            S_EL:   if (ph) begin c <= c + 1; if (c == 4'(NC - 1)) begin fl <= 0; st <= S_FL; end end   // two clocks per chunk
            S_FL:   begin fl <= fl + 1; if (fl == 5'(LP + 1)) begin st <= S_IDLE; busy <= 0; done <= 1; end end
            default: st <= S_IDLE;
        endcase
    end
    wire unused_top = ^{rs_busy, c[3]};
endmodule
