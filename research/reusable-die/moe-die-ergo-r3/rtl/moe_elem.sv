// moe_elem: Ergo's elementwise vector units (issues the first revision, revision 3). Revision 3 of the file, worker
// the design team: the same arithmetic as revision 1's units (../moe-die-ergo/rtl/moe_elem.sv),
// now (a) with f32 inputs for the sum of squares and the norm multiply (the residual stream h is
// f32), (b) pipelined, and (c) written so that sv2v's output computes the same function: no unpacked
// arrays, no signed values in arrays or through function ports (review M5: revision 1's align_sum
// took `input int e [0:8]`, which sv2v flattens to unsigned part-selects).
//
// The definition of every unit is the integer model golden/elem_fx.py; sim/tb_elemfx.cpp compares
// this file (the SystemVerilog source and the sv2v output) with it value for value.
//
// What Ergo computes per token (stream64.py, the golden float model):
//   xn     = bf16(rmsnorm(h, n))                  h f32 -> bf16      moe_vmax/moe_ssq (F32 = 1), moe_norm_mul (F32 = 1)
//   on_e   = bf16(rmsnorm(o_e, norm_w[e]))        bf16 -> bf16       moe_vmax/moe_ssq, moe_norm_mul
//   routed = bf16(sum_e on_e * w_e),  y = bf16(routed + sn)          moe_combine
//   h'     = bg * rmsnorm(y, n) + rg * h          f32 once           moe_resgate (y: ao, dn or the MoE's y, bf16)
// rmsnorm(x, w) = x / sqrt(mean(x^2) + eps) * w. Each unit rounds ONCE where float32 rounds two to
// four times, so results can differ from stream64 in the last bit; the tests report every difference.
//
//   moe_vmax       running maximum of the biased exponents of V values per clock (pass 1 over a share).
//   moe_ssq        sum of squares of V values per clock (pass 2), exact inside a window 64 bits below
//                  2^(2*emax - 254 + 2): a square's bits below 2^(2*emax - 316) are dropped. The partial
//                  is (sum, emax): value sum * 2^(2*emax - 316), the same meaning for bf16 and f32 input.
//   moe_ssq_merge  the 8 dies' partials aligned to the largest emax (floor) and added.
//   moe_rsqrt      R * 2^er ~ 1/sqrt(S * 2^se + eps), R of RW = 33 + RX bits, truncated; about 102 clocks.
//   moe_norm_mul   x * R * w, exact product, rounded once to bf16 or f32. 7 clocks.
//   moe_combine    the K products on_k * w_k added exactly inside a window 100 bits below the top of
//                  the largest, rounded once to bf16; plus sn, rounded once to bf16. 7 and 13 clocks.
//   moe_resgate    bg * (y * R * n) + rg * h exactly inside a 200-bit window, rounded once to f32. 10 clocks.
// The per-element units are free-running pipelines (no enable, no reset): a result leaves LAT clocks
// after its inputs entered; the sequencer delays its own valid bit. Latencies are in moe_fp_pkg.
// Zeroize (review C9 / M-T6): with rst_n low and constant inputs, no register holds a value derived from
// an earlier input after N clocks: moe_vmax 3, moe_ssq LAT_SSQ_* + 1, moe_ssq_merge 3, moe_rsqrt 1 (all
// its registers clear on !rst_n), and the free-running pipelines after their LAT clocks (moe_nrm_round 3,
// moe_norm_mul 7, moe_asr 6, moe_combine 13, moe_resgate 10). Test: sim/tb_zeroize.cpp.
// Not modelled: subnormals (inputs count as zero, results flush to signed zero), infinities, NaN.
//
// Pipeline structure is sized for about 1 ns per stage in ASAP7 cells at synthesis level with a
// mapper that keeps adder structure (see results/*-r3-vec-timing): multipliers are AND rows into a
// carry-save tree (moe_csa) with the carry-propagate add in the next stage; wide sums are one add
// per stage; leading-one detection is a tree (moe_msb).

`ifndef MOE_RX
`define MOE_RX 15
`endif
package moe_fp_pkg;
    localparam int RX = `MOE_RX;               // extra bits of 1/sqrt beyond the first 33
    localparam int RW = 33 + RX;               // width of R
    localparam int SSQ_SW = 78;                // one die's sum of squares
    // latencies in clocks (input registered at clock 0 -> output register valid after LAT edges)
    localparam int LAT_VMAX = 3;               // emax complete LAT_VMAX clocks after the last en
    localparam int LAT_SSQ_BF16 = 5;           // sum complete this many clocks after the last en
    localparam int LAT_SSQ_F32 = 6;
    localparam int LAT_MERGE = 3;              // start -> done
    localparam int LAT_NRM = 3;                // moe_nrm_round
    localparam int LAT_NORM_MUL = 4 + LAT_NRM; // 7
    localparam int LAT_ASR = 3 + LAT_NRM;      // 6 (moe_asr)
    localparam int LAT_COMBINE_ROUTED = 1 + LAT_ASR;                 // 7
    localparam int LAT_COMBINE = LAT_COMBINE_ROUTED + LAT_ASR;       // 13
    localparam int LAT_RESGATE = 4 + LAT_ASR;  // 10
endpackage

// Carry-save reduction of N rows of W bits to two rows: sum of rows = s + c (mod 2^W).
module moe_csa #(parameter int N = 4, parameter int W = 32) (
    input  logic [N*W-1:0] x,
    output logic [W-1:0] s, c
);
    // One level of 3:2 compressors over the rows, then the same module on the rows that remain (each level
    // has its own signal: a single vector for all levels reads as a combinational loop to a simulator).
    if (N <= 2) begin : leaf
        assign s = x[W-1:0];
        if (N == 2) begin : two assign c = x[2*W-1:W]; end
        else begin : one assign c = '0; end
    end else begin : red
        localparam int NO = (N / 3) * 2 + (N % 3);
        logic [NO*W-1:0] r;
        for (genvar j = 0; j < N / 3; j++) begin : fa
            wire [W-1:0] a = x[(3*j) * W +: W];
            wire [W-1:0] b = x[(3*j + 1) * W +: W];
            wire [W-1:0] d = x[(3*j + 2) * W +: W];
            wire [W:0] mj = {(a & b) | (a & d) | (b & d), 1'b0};
            assign r[(2*j) * W +: W] = a ^ b ^ d;
            assign r[(2*j + 1) * W +: W] = mj[W-1:0];
        end
        for (genvar j = 0; j < N % 3; j++) begin : ps
            assign r[(2*(N/3) + j) * W +: W] = x[(3*(N/3) + j) * W +: W];
        end
        moe_csa #(.N(NO), .W(W)) nxt (.x(r), .s, .c);
    end
endmodule

// a * b in carry-save form: a * b = s + c (mod 2^(AW+BW)); BW rows, so give b the narrower operand.
module moe_mulcs #(parameter int AW = 24, parameter int BW = 24) (
    input  logic [AW-1:0] a,
    input  logic [BW-1:0] b,
    output logic [AW+BW-1:0] s, c
);
    localparam int W = AW + BW;
    logic [BW*W-1:0] rows;
    for (genvar i = 0; i < BW; i++) begin : row
        assign rows[W*i +: W] = b[i] ? (W'(a) << i) : '0;
    end
    moe_csa #(.N(BW), .W(W)) tree (.x(rows), .s, .c);
endmodule

// Index of the leading one of x (0 when x is zero) and whether x is non-zero; a tree, log depth.
module moe_msb #(parameter int W = 64) (
    input  logic [W-1:0] x,
    output logic [7:0] n,
    output logic nz
);
    localparam int L = (W <= 2) ? 1 : $clog2(W);
    localparam int NN = 1 << L;
    always_comb begin
        logic [NN-1:0] v, v2;
        logic [NN*8-1:0] c, c2;
        v = NN'(x); c = '0;
        for (int l = 1; l <= L; l++) begin
            v2 = '0; c2 = '0;
            for (int i = 0; i < (NN >> l); i++) begin
                v2[i] = v[2*i+1] | v[2*i];
                c2[8*i +: 8] = v[2*i+1] ? (c[8*(2*i+1) +: 8] | 8'(1 << (l-1))) : c[8*(2*i) +: 8];
            end
            v = v2; c = c2;
        end
        n = c[7:0]; nz = v[0];
    end
endmodule

// Running maximum of the biased exponents of V values per clock (bf16, or f32 with F32 = 1): maxima of
// groups of 8 and a register, then the maximum of the groups and the running value.
// emax is complete LAT_VMAX = 3 clocks after the last en. clear (one clock, not together with en) starts
// a new vector and drops what is in the first register.
module moe_vmax #(parameter int V = 16, parameter bit F32 = 0) (
    input  logic clk, rst_n, clear, en,
    input  logic [(F32 ? 32 : 16)*V-1:0] x,
    output logic [7:0] emax
);
    // three stages of at most three compare levels each: groups of 8 elements | groups of 8 groups | the
    // (at most two) group maxima and the running maximum. V <= 128.
    localparam int XW = F32 ? 32 : 16, EO = F32 ? 23 : 7;
    localparam int NG = (V + 7) / 8;
    localparam int NH = (NG + 7) / 8;
    logic [8*NG-1:0] gm, gm_q;
    logic [8*NH-1:0] hm, hm_q;
    logic v1, v2;
    for (genvar g = 0; g < NG; g++) begin : grp
        always_comb begin
            logic [63:0] t;
            t = '0;
            for (int i = 0; i < 8; i++) if (8*g + i < V) t[8*i +: 8] = x[XW*(8*g + i) + EO +: 8];
            for (int i = 0; i < 4; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
            for (int i = 0; i < 2; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
            gm[8*g +: 8] = (t[7:0] > t[15:8]) ? t[7:0] : t[15:8];
        end
    end
    for (genvar h = 0; h < NH; h++) begin : hgr
        always_comb begin
            logic [63:0] t;
            t = '0;
            for (int i = 0; i < 8; i++) if (8*h + i < NG) t[8*i +: 8] = gm_q[8*(8*h + i) +: 8];
            for (int i = 0; i < 4; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
            for (int i = 0; i < 2; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
            hm[8*h +: 8] = (t[7:0] > t[15:8]) ? t[7:0] : t[15:8];
        end
    end
    logic [7:0] m3;
    always_comb begin
        m3 = hm_q[7:0];
        for (int i = 1; i < NH; i++) if (hm_q[8*i +: 8] > m3) m3 = hm_q[8*i +: 8];      // NH <= 2: one level
    end
    always_ff @(posedge clk) begin
        v1 <= en && !clear; gm_q <= gm;
        v2 <= v1 && !clear; hm_q <= hm;
        if (!rst_n || clear) begin emax <= '0; if (!rst_n) begin v1 <= 1'b0; v2 <= 1'b0; end end
        else if (v2 && m3 > emax) emax <= m3;
    end
endmodule

// Sum of squares of V values per clock (bf16, or f32 with F32 = 1). emax: the largest biased exponent
// of the whole share (from moe_vmax), sampled with each x. sum is complete LAT_SSQ_* clocks after the
// last en: value sum * 2^(2*emax - 316). clear (one clock) empties the pipeline and the sum.
// Stages: square (f32: carry-save rows, then the add) | align into the 64-bit window | carry-save
// accumulate | final add.
module moe_ssq #(
    parameter int V = 16,
    parameter bit F32 = 0
)(
    input  logic clk, rst_n,
    input  logic clear,
    input  logic en,
    input  logic [7:0] emax,
    input  logic [(F32 ? 32 : 16)*V-1:0] x,
    output logic [77:0] sum
);
    localparam int XW = F32 ? 32 : 16, EO = F32 ? 23 : 7, MW = F32 ? 24 : 8;
    localparam int SW = 78;
    logic [V*2*MW-1:0] sq_q;                     // squares
    logic [V*9-1:0]    d_q;                      // 2 * (emax - ex)
    logic [V-1:0]      z_q;                      // value is zero
    logic              v1;
    for (genvar i = 0; i < V; i++) begin : sqr
        wire [7:0] ex = x[XW*i + EO +: 8];
        wire [MW-1:0] m = {1'b1, x[XW*i +: MW-1]};
        wire [8:0] d = {(emax - ex), 1'b0};
        if (F32) begin : f
            wire [47:0] ps, pc;
            logic [47:0] ps_q, pc_q;
            logic [8:0] d0;
            logic z0;
            moe_mulcs #(.AW(24), .BW(24)) mul (.a(m), .b(m), .s(ps), .c(pc));
            always_ff @(posedge clk) begin
                ps_q <= ps; pc_q <= pc; d0 <= d; z0 <= (ex == 0);
                sq_q[48*i +: 48] <= ps_q + pc_q; d_q[9*i +: 9] <= d0; z_q[i] <= z0;
            end
        end else begin : b
            always_ff @(posedge clk) begin
                sq_q[16*i +: 16] <= m * m; d_q[9*i +: 9] <= d; z_q[i] <= (ex == 0);
            end
        end
    end
    logic v0;
    if (F32) begin : fv
        always_ff @(posedge clk) begin v0 <= en && !clear && rst_n; v1 <= v0 && !clear && rst_n; end
    end else begin : bv
        assign v0 = 1'b0;
        always_ff @(posedge clk) v1 <= en && !clear && rst_n;
    end
    // align: the square with its LSB at bit 64 - 2*MW, shifted right by d (floor)
    logic [V*64-1:0] t_q;
    logic v2;
    for (genvar i = 0; i < V; i++) begin : aln
        wire [63:0] full = {sq_q[2*MW*i +: 2*MW], {(64 - 2*MW){1'b0}}};
        wire [8:0] d = d_q[9*i +: 9];
        always_ff @(posedge clk) t_q[64*i +: 64] <= (z_q[i] || d[8:6] != 0) ? 64'd0 : (full >> d[5:0]);
    end
    // carry-save: the clock's V terms in groups of 16 (six levels) | the groups' rows and the running sum
    // (at most six levels at V = 128) | the final add
    localparam int GS = 16, NGR = (V + GS - 1) / GS, GW = 68;       // 16 terms of 64 bits: 68 bits
    logic [2*NGR*GW-1:0] g_c, g_q;
    logic v3;
    for (genvar g = 0; g < NGR; g++) begin : grp
        logic [GS*GW-1:0] rows;
        for (genvar i = 0; i < GS; i++) begin : r
            if (GS*g + i < V) begin : on assign rows[GW*i +: GW] = GW'(t_q[64*(GS*g + i) +: 64]); end
            else begin : off assign rows[GW*i +: GW] = '0; end
        end
        moe_csa #(.N(GS), .W(GW)) tree (.x(rows), .s(g_c[GW*(2*g) +: GW]), .c(g_c[GW*(2*g + 1) +: GW]));
    end
    logic [SW-1:0] as, ac;
    logic [(2*NGR+2)*SW-1:0] rows2;
    wire  [SW-1:0] ns, nc;
    for (genvar i = 0; i < 2*NGR; i++) begin : rw assign rows2[SW*i +: SW] = SW'(g_q[GW*i +: GW]); end
    assign rows2[SW*(2*NGR) +: SW] = as;
    assign rows2[SW*(2*NGR+1) +: SW] = ac;
    moe_csa #(.N(2*NGR + 2), .W(SW)) acc (.x(rows2), .s(ns), .c(nc));
    always_ff @(posedge clk) begin
        v2 <= v1 && !clear && rst_n;
        g_q <= g_c; v3 <= v2 && !clear && rst_n;
        if (!rst_n || clear) begin as <= '0; ac <= '0; end
        else if (v3) begin as <= ns; ac <= nc; end
        sum <= as + ac;
    end
endmodule

// Merge the P dies' partials: align each to the largest emax (floor), add. start with the partials on
// the inputs; done LAT_MERGE = 3 clocks later, sum and emax held until the next start.
// Partial i: psum[78*i +: 78], pemax[8*i +: 8]. sum * 2^(2*emax - 316).
module moe_ssq_merge #(parameter int P = 8) (
    input  logic clk, rst_n,
    input  logic start,
    input  logic [P*78-1:0] psum,
    input  logic [P*8-1:0]  pemax,
    output logic done,
    output logic [80:0] sum,
    output logic [7:0]  emax
);
    logic [P*78-1:0] ps_q, sh_q;
    logic [P*8-1:0]  pe_q;
    logic [7:0] m1, em_q;
    logic [2:0] vq;
    always_comb begin
        logic [8*8-1:0] t;                       // P <= 8
        t = '0;
        for (int i = 0; i < P; i++) t[8*i +: 8] = pemax[8*i +: 8];
        for (int i = 0; i < 4; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
        for (int i = 0; i < 2; i++) t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
        m1 = (t[7:0] > t[15:8]) ? t[7:0] : t[15:8];
    end
    logic [P*81-1:0] rows;
    wire [80:0] cs, cc;
    for (genvar i = 0; i < P; i++) begin : al
        wire [8:0] d = {(em_q - pe_q[8*i +: 8]), 1'b0};
        always_ff @(posedge clk) sh_q[78*i +: 78] <= (d[8:7] != 0) ? 78'd0 : (ps_q[78*i +: 78] >> d[6:0]);
        assign rows[81*i +: 81] = 81'(sh_q[78*i +: 78]);
    end
    moe_csa #(.N(P), .W(81)) tree (.x(rows), .s(cs), .c(cc));
    always_ff @(posedge clk) begin
        vq <= {vq[1:0], start};
        done <= vq[1];
        if (start) begin ps_q <= psum; pe_q <= pemax; em_q <= m1; end
        // zeroize: the captured partials clear on !rst_n; sh_q follows one clock later and the sum (loaded
        // while rst_n is low, so that no clear sits behind the adder) one clock after that
        if (vq[1] || !rst_n) begin sum <= cs + cc; emax <= em_q; end
        if (!rst_n) begin vq <= '0; done <= 1'b0; ps_q <= '0; pe_q <= '0; em_q <= '0; end
    end
endmodule

// R * 2^er ~ 1/sqrt(S * 2^se + eps): R = floor(2^K / floor(sqrt(v))), K = 64 + 2*RX, v the sum
// normalized to 64 bits plus eps, aligned in a 66-bit window (golden/elem_fx.py rsqrt). R < 2^RW.
// start with S, se, eps on the inputs (captured); done pulses when R and er are valid; they hold
// until the next done. 5 clocks to form v, VW/2 - 1 = 49 for the square root, 32 + RX = 47 for the
// division (the first 33 + RX quotient bits are zero whenever v0 >= 2^65, which holds for every
// non-zero sum or normal eps; otherwise all K + 1 steps run), 1 to finish: 102 clocks at RX = 15.
module moe_rsqrt
    import moe_fp_pkg::*;
(
    input  logic clk, rst_n,
    input  logic start,
    input  logic [80:0] S,
    input  logic signed [15:0] se,               // exponent of S's LSB, including the division by n
    input  logic [31:0] eps,                     // f32
    output logic busy, done,
    output logic [RW-1:0] R,
    output logic signed [15:0] er
);
    localparam int VW = 70 + 2 * RX;           // radicand bits
    localparam int K = 64 + 2 * RX;            // R = floor(2^K / root)
    localparam int TW = 36 + RX, MW = 40 + RX, DW = 36 + RX;
    typedef enum logic [3:0] {IDLE, N1, N2, N3, N3B, N4, N5, SQRT, DIV} st_t;
    st_t st;
    logic [80:0] s_r;
    logic signed [15:0] se_r;
    logic [31:0] eps_r;
    wire [7:0] n_c;
    wire nz_c;
    moe_msb #(.W(81)) lead (.x(s_r), .n(n_c), .nz(nz_c));
    logic [7:0] n_q;
    logic nz_q;
    logic [63:0] m_q;
    logic signed [17:0] em_q, lsb_q, da_q, db_q;
    logic [71:0] a_q, b_q;
    logic [VW-1:0] v;
    logic signed [17:0] ev2;
    logic [TW-1:0] root;
    logic [MW-1:0] rem;
    logic [7:0] i;
    logic [DW-1:0] drem;
    logic [RW-1:0] rq;
    wire [23:0] me = {1'b1, eps_r[22:0]};
    wire signed [17:0] ee = $signed({10'b0, eps_r[30:23]}) - 18'sd150;
    // N3, N3B: which term sets the window. With d = em - ee: the sum's top (em + 64) is above eps's (ee + 24)
    // when d > -40; the window's LSB is 66 below the higher top, so
    //   sum above:  lsb = em - 2,  da = em - lsb = 2,       db = ee - lsb = 2 - d
    //   eps above:  lsb = ee - 42, da = em - lsb = d + 42,  db = 42
    logic signed [17:0] d_q;
    wire sumdom = nz_q && (d_q > -18'sd40);
    // N4: align (shift amounts are at most 2 and 42 to the left; a right shift past the width gives 0)
    wire signed [17:0] nda = -da_q;
    wire signed [17:0] ndb = -db_q;
    wire [71:0] a_c = !nz_q ? 72'd0 : (!da_q[17]) ? (72'(m_q) << da_q[1:0]) : (nda > 18'sd63) ? 72'd0 : 72'(m_q >> nda[5:0]);
    wire [71:0] b_c = (eps_r[30:23] == 0) ? 72'd0 : (!db_q[17]) ? (72'(me) << db_q[5:0]) : (ndb > 18'sd23) ? 72'd0 : 72'(me >> ndb[4:0]);
    // N5
    wire [71:0] v0 = a_q + b_q;                 // < 2^67
    wire [71:0] v0s = lsb_q[0] ? (v0 << 1) : v0; // < 2^68
    // SQRT step
    wire [MW-1:0] r2 = {rem[MW-3:0], v[VW-1:VW-2]};
    wire [MW:0] sd = {1'b0, r2} - {1'b0, MW'({root, 2'b01})};
    // DIV step
    wire [DW:0] d2 = {drem, 1'b0};
    wire [DW+1:0] dd = {1'b0, d2} - {2'b0, root};
    always_ff @(posedge clk) begin
        done <= 1'b0;
        if (!rst_n) begin                       // zeroize: every register of the unit
            st <= IDLE; busy <= 1'b0;
            s_r <= '0; se_r <= '0; eps_r <= '0; n_q <= '0; nz_q <= 1'b0; m_q <= '0; em_q <= '0; d_q <= '0;
            lsb_q <= '0; da_q <= '0; db_q <= '0; a_q <= '0; b_q <= '0; v <= '0; ev2 <= '0; root <= '0; rem <= '0;
            i <= '0; drem <= '0; rq <= '0; R <= '0; er <= '0;
        end else case (st)
            IDLE: if (start) begin s_r <= S; se_r <= se; eps_r <= eps; busy <= 1'b1; st <= N1; end
            N1: begin n_q <= n_c; nz_q <= nz_c; st <= N2; end
            N2: begin
                m_q <= !nz_q ? 64'd0 : (n_q >= 8'd63) ? 64'(s_r >> (n_q - 8'd63)) : 64'(s_r << (8'd63 - n_q));
                em_q <= 18'(se_r) + $signed({10'b0, n_q}) - 18'sd63;
                st <= N3;
            end
            N3: begin d_q <= em_q - ee; st <= N3B; end
            N3B: begin
                lsb_q <= sumdom ? em_q - 18'sd2 : ee - 18'sd42;
                da_q <= sumdom ? 18'sd2 : d_q + 18'sd42;
                db_q <= sumdom ? 18'sd2 - d_q : 18'sd42;
                st <= N4;
            end
            N4: begin a_q <= a_c; b_q <= b_c; st <= N5; end
            N5: begin
                // v = v0s << 2*RX has its top two bits clear (v0s < 2^68): the first root step is skipped
                v <= VW'({v0s, {(2*RX){1'b0}}}) << 2;
                ev2 <= (lsb_q - $signed({17'b0, lsb_q[0]})) - 18'(2 * RX);
                root <= '0; rem <= '0; i <= 8'd1; st <= SQRT;
            end
            SQRT: begin                               // root = floor(sqrt(v)) < 2^(34 + RX)
                if (!sd[MW]) begin rem <= sd[MW-1:0]; root <= {root[TW-2:0], 1'b1}; end
                else begin rem <= r2; root <= {root[TW-2:0], 1'b0}; end
                v <= v << 2;
                i <= i + 8'd1;
                if (i == 8'(VW / 2 - 1)) begin
                    rq <= '0; st <= DIV;
                    // quotient bits 0 .. 32+RX are zero when v0 >= 2^65 (root > 2^(32+RX)): start after them
                    if (v0[66:65] != 0) begin drem <= DW'(1) << (32 + RX); i <= 8'(33 + RX); end
                    else begin drem <= '0; i <= 8'd0; end
                end
            end
            DIV: begin                                // R = floor(2^K / root); step 0 brings in the dividend's 1
                if (i == 8'd0) begin
                    // d2 = 1: quotient bit 1 only for root <= 1
                    if (root <= TW'(1)) begin drem <= DW'(1) - DW'(root); rq <= {rq[RW-2:0], 1'b1}; end
                    else begin drem <= DW'(1); rq <= {rq[RW-2:0], 1'b0}; end
                end else if (!dd[DW+1]) begin drem <= dd[DW-1:0]; rq <= {rq[RW-2:0], 1'b1}; end
                else begin drem <= d2[DW-1:0]; rq <= {rq[RW-2:0], 1'b0}; end
                i <= i + 8'd1;
                if (i == 8'(K)) begin
                    st <= IDLE; busy <= 1'b0; done <= 1'b1;
                    R <= (i == 8'd0) ? rq : ((!dd[DW+1]) ? {rq[RW-2:0], 1'b1} : {rq[RW-2:0], 1'b0});
                    er <= 16'(-18'(K) - (ev2 >>> 1));
                end
            end
            default: st <= IDLE;
        endcase
    end
endmodule

// Round (-1)^s * mag * 2^e to nearest even, bf16 (y[15:0]) or f32 (F32 = 1): fp_round of the model.
// z forces a signed zero. Three stages: leading one | normalize, guard and sticky | round and pack.
module moe_nrm_round #(parameter int W = 96, parameter int EW = 18, parameter bit F32 = 0) (
    input  logic clk,
    input  logic s,
    input  logic [W-1:0] mag,
    input  logic signed [EW-1:0] e,
    input  logic z,
    output logic [31:0] y
);
    localparam int F = F32 ? 23 : 7;
    wire [7:0] n_c;
    wire nz_c;
    moe_msb #(.W(W)) lead (.x(mag), .n(n_c), .nz(nz_c));
    logic [W-1:0] mag_q;
    logic [7:0] n_q;
    logic s1, z1, s2, z2;
    logic signed [EW-1:0] e1;
    wire [W-1:0] nrm = mag_q << (8'(W - 1) - n_q);
    logic [F:0] q_q;
    logic g_q, st_q;
    logic signed [EW+1:0] ex_q;
    wire [F+1:0] qr = {1'b0, q_q} + (F+2)'(g_q && (st_q || q_q[0]));
    wire [F:0] qf = qr[F+1] ? qr[F+1:1] : qr[F:0];
    wire signed [EW+1:0] fld = ex_q + (EW+2)'(qr[F+1]) + (EW+2)'(127);     // biased exponent field
    always_ff @(posedge clk) begin
        mag_q <= mag; n_q <= n_c; s1 <= s; z1 <= z || !nz_c; e1 <= e;
        q_q <= nrm[W-1 -: F+1]; g_q <= nrm[W-F-2]; st_q <= |nrm[W-F-3:0];
        ex_q <= (EW+2)'(e1) + $signed({{(EW-6){1'b0}}, n_q}); s2 <= s1; z2 <= z1;
        if (z2 || fld <= 0) y <= F32 ? {s2, 31'b0} : {16'b0, s2, 15'b0};
        else y <= packed_y;
    end
    logic [31:0] packed_y;
    if (F32) begin : pf assign packed_y = {s2, fld[7:0], qf[F-1:0]}; end
    else begin : pb assign packed_y = {16'b0, s2, fld[7:0], qf[F-1:0]}; end
endmodule

// x * R * 2^er * w, exact product, rounded once to bf16 (y[15:0]) or f32 (OUT_F32 = 1).
// x: bf16 in x[15:0], or f32 with F32 = 1. R and er are sampled with x. LAT_NORM_MUL = 7 clocks.
// Stages: x * R carry-save | add | (x R) * w carry-save | add | moe_nrm_round (3).
module moe_norm_mul
    import moe_fp_pkg::*;
#(
    parameter bit F32 = 0,
    parameter bit OUT_F32 = 0
)(
    input  logic clk,
    input  logic [31:0] x,
    input  logic [RW-1:0] R,
    input  logic signed [15:0] er,
    input  logic [31:0] w,                       // f32
    output logic [31:0] y
);
    localparam int MW = F32 ? 24 : 8, EO = F32 ? 23 : 7, OFF = F32 ? 150 : 134;
    localparam int AW = MW + RW, PW = AW + 24;
    wire [7:0] ex = x[EO +: 8];
    wire sx = F32 ? x[31] : x[15];
    wire [MW-1:0] mx = {1'b1, x[0 +: MW-1]};
    wire [AW-1:0] as, ac, as_q_w;
    moe_mulcs #(.AW(RW), .BW(MW)) m1 (.a(R), .b(mx), .s(as), .c(ac));
    logic [AW-1:0] as_q, ac_q, a_q;
    logic [23:0] mw1, mw2;
    logic [3:0] sg, zr;
    logic signed [17:0] e1, e2, e3, e4;
    wire [PW-1:0] ps, pc;
    moe_mulcs #(.AW(AW), .BW(24)) m2 (.a(a_q), .b(mw2), .s(ps), .c(pc));
    logic [PW-1:0] ps_q, pc_q, p_q;
    assign as_q_w = as_q;
    always_ff @(posedge clk) begin
        as_q <= as; ac_q <= ac; mw1 <= {1'b1, w[22:0]};
        e1 <= $signed({10'b0, ex}) + $signed({10'b0, w[30:23]}) + 18'(er) - 18'(OFF + 150);
        sg <= {sg[2:0], sx ^ w[31]};
        zr <= {zr[2:0], ex == 0 || w[30:23] == 0 || R == 0};
        a_q <= as_q + ac_q; mw2 <= mw1; e2 <= e1;
        ps_q <= ps; pc_q <= pc; e3 <= e2;
        p_q <= ps_q + pc_q; e4 <= e3;
    end
    moe_nrm_round #(.W(PW), .EW(18), .F32(OUT_F32)) rnd (.clk, .s(sg[3]), .mag(p_q), .e(e4), .z(zr[3]), .y);
    wire unused = ^as_q_w;
endmodule

// Align, sum and round: y = round(sum_i (-1)^s_i * m_i * 2^e_i), the model's align_sum then fp_round.
// Term i: s[i], m[MW*i +: MW] (0: absent), e[EW*i +: EW] (two's complement). Terms are aligned to a
// common LSB WIN bits below the top (largest e + MW) of the non-zero terms; lower bits of a term are
// dropped (inexact). Stages: largest e | align (negative terms inverted, counted) | carry-save tree and the sum in
// two halves for both carries | moe_nrm_round (3; its first stage also joins the halves and picks the
// magnitude). LAT_ASR = 6 clocks. N <= 8.
module moe_asr #(
    parameter int N = 2,
    parameter int MW = 16,
    parameter int WIN = 100,
    parameter int EW = 12,
    parameter bit F32 = 0
)(
    input  logic clk,
    input  logic [N-1:0] s,
    input  logic [N*MW-1:0] m,
    input  logic [N*EW-1:0] e,
    output logic [31:0] y,
    output logic inexact
);
    localparam int W = WIN + $clog2(N) + 2;      // signed accumulator
    localparam int FW = WIN + MW;                // shifter field: WIN bits kept, MW bits to see what is dropped
    // ---- stage 1: the largest exponent among the non-zero terms
    logic [N-1:0] nzv;
    logic signed [EW-1:0] emx;
    always_comb begin
        logic [8*EW-1:0] t;
        logic [7:0] v;
        t = '0; v = '0;
        for (int i = 0; i < N; i++) begin
            nzv[i] = |m[MW*i +: MW];
            t[EW*i +: EW] = e[EW*i +: EW]; v[i] = nzv[i];
        end
        for (int l = 0; l < 3; l++)
            for (int i = 0; i < (4 >> l); i++) begin
                logic pick;                       // take the upper of the pair
                pick = v[2*i+1] && (!v[2*i] || $signed(t[EW*(2*i+1) +: EW]) > $signed(t[EW*(2*i) +: EW]));
                t[EW*i +: EW] = pick ? t[EW*(2*i+1) +: EW] : t[EW*(2*i) +: EW];
                v[i] = v[2*i+1] || v[2*i];
            end
        emx = $signed(t[EW-1:0]);
    end
    logic [N-1:0] s1, nz1;
    logic [N*MW-1:0] m1;
    logic [N*EW-1:0] e1;
    logic signed [EW-1:0] emx_q;
    // ---- stage 2: align
    logic [N*WIN-1:0] t_q;
    logic [N-1:0] s2, ix;
    logic [3:0] nrow_q;                          // max(number of negative terms - 1, 0): a row of the sum
    logic pz_q;                                  // no negative term
    logic signed [EW+1:0] lsb_q;
    for (genvar i = 0; i < N; i++) begin : al
        wire signed [EW:0] g = {emx_q[EW-1], emx_q} - $signed({e1[EW*i + EW-1], e1[EW*i +: EW]});   // >= 0 for a non-zero term
        wire far = g >= $signed((EW+1)'(WIN));     // the whole term lies below the window: all of it is dropped
        wire [FW-1:0] full = {m1[MW*i +: MW], {WIN{1'b0}}};
        wire [FW-1:0] sh = full >> g[$clog2(FW)-1:0];
        // a negative term is stored inverted (its +1 is in the last row): the sign's fan-out to WIN bits sits
        // beside the shifter here, not in front of the carry-save tree and the add of the next stage
        wire [WIN-1:0] al_v = (far || !nz1[i]) ? '0 : sh[FW-1:MW];
        always_ff @(posedge clk) begin
            t_q[WIN*i +: WIN] <= al_v ^ {WIN{s1[i]}};
            ix[i] <= nz1[i] && (far || |sh[MW-1:0]);
        end
    end
    // ---- stage 3: sum of the signed terms as s + c - 1 (then X = s + c + 1 - 1 with a carry in, Y = X - 1)
    logic [(N+1)*W-1:0] rows;
    // Each inverted term needs its +1, and the tree below gives X - 1 next to X when that is wanted for the
    // magnitude of a negative X. With no negative term X >= 0 and X - 1 is not needed: the row is then 0 and
    // the "+1" adder gets no carry in (both sums are X). So the row is never the all-ones pattern of -1,
    // whose single source would fan out to all W columns of the tree.
    logic [3:0] negs;
    always_comb begin
        negs = '0;
        for (int i = 0; i < N; i++) negs = negs + 4'(s1[i]);
    end
    for (genvar i = 0; i < N; i++) begin : rw
        assign rows[W*i +: W] = {{(W-WIN){s2[i]}}, t_q[WIN*i +: WIN]};
    end
    assign rows[W*N +: W] = W'(nrow_q);          // the +1 of each negated term, and -1 (when there is one)
    wire [W-1:0] cs, cc;
    moe_csa #(.N(N + 1), .W(W)) tree (.x(rows), .s(cs), .c(cc));
    // With a negative term: X = s + c + 1 is the signed sum and Y = X - 1 = s + c; |X| = X, or ~Y when X < 0.
    // Without one: X = s + c (the carry in is 0) and X >= 0. Each is added in
    // two halves with the upper half for both carries (carry select), registered; the halves are joined and
    // the magnitude chosen in the next stage, in front of the leading-one search.
    localparam int HL = W / 2, HH = W - HL;
    logic signed [EW+1:0] lsb4;
    logic ix4, ix5, ix6, ix7;
    wire [HL:0]   lo0_c = {1'b0, cs[HL-1:0]} + {1'b0, cc[HL-1:0]};
    wire [HL+1:0] lo1_x = {1'b0, cs[HL-1:0], 1'b1} + {1'b0, cc[HL-1:0], !pz_q};
    wire [HH-1:0] hi0_c = cs[W-1:HL] + cc[W-1:HL];
    wire [HH:0]   hi1_x = {cs[W-1:HL], 1'b1} + {cc[W-1:HL], 1'b1};
    logic [HL:0] lo0_q, lo1_q;
    logic [HH-1:0] hi0_q, hi1_q;
    wire [W-1:0] yv = {lo0_q[HL] ? hi1_q : hi0_q, lo0_q[HL-1:0]};      // X - 1
    wire [W-1:0] xv = {lo1_q[HL] ? hi1_q : hi0_q, lo1_q[HL-1:0]};      // X
    wire rs_c = xv[W-1];
    wire [W-2:0] mag_c = rs_c ? ~yv[W-2:0] : xv[W-2:0];
    always_ff @(posedge clk) begin
        s1 <= s; nz1 <= nzv; m1 <= m; e1 <= e; emx_q <= emx;
        s2 <= s1; nrow_q <= (negs == 4'd0) ? 4'd0 : negs - 4'd1; pz_q <= (negs == 4'd0);
        lsb_q <= (EW+2)'(emx_q) + (EW+2)'(MW) - (EW+2)'(WIN);
        lo0_q <= lo0_c; lo1_q <= lo1_x[HL+1:1]; hi0_q <= hi0_c; hi1_q <= hi1_x[HH:1];
        lsb4 <= lsb_q; ix4 <= |ix;
        ix5 <= ix4; ix6 <= ix5; ix7 <= ix6;
    end
    assign inexact = ix7;
    moe_nrm_round #(.W(W - 1), .EW(EW + 2), .F32(F32)) rnd (.clk, .s(rs_c), .mag(mag_c), .e(lsb4), .z(1'b0), .y);
endmodule

// routed = bf16(sum of the K weighted expert outputs), y = bf16(routed + shared).
// on[16*k +: 16]: expert k's normalized output, wt[16*k +: 16]: its routing weight (both bf16).
// routed leaves LAT_COMBINE_ROUTED = 7 clocks after the inputs, y and inexact LAT_COMBINE = 13.
module moe_combine
    import moe_fp_pkg::*;
#(parameter int K = 8) (
    input  logic clk,
    input  logic [16*K-1:0] on,
    input  logic [16*K-1:0] wt,
    input  logic [15:0] sn,                      // normalized shared-expert output, bf16
    output logic [15:0] routed, y,
    output logic inexact
);
    localparam int EW = 11;
    logic [K-1:0] s_q;
    logic [K*16-1:0] m_q;
    logic [K*EW-1:0] e_q;
    for (genvar k = 0; k < K; k++) begin : pr
        wire [15:0] a = on[16*k +: 16], b = wt[16*k +: 16];
        always_ff @(posedge clk) begin
            s_q[k] <= a[15] ^ b[15];
            m_q[16*k +: 16] <= (a[14:7] == 0 || b[14:7] == 0) ? 16'd0 : {1'b1, a[6:0]} * {1'b1, b[6:0]};
            e_q[EW*k +: EW] <= EW'({3'b0, a[14:7]}) + EW'({3'b0, b[14:7]}) - EW'(268);
        end
    end
    wire [31:0] r32, y32;
    wire ix1, ix2;
    moe_asr #(.N(K), .MW(16), .WIN(100), .EW(EW), .F32(0)) sum1 (.clk, .s(s_q), .m(m_q), .e(e_q), .y(r32), .inexact(ix1));
    logic [16*LAT_COMBINE_ROUTED-1:0] sn_d;
    logic [LAT_ASR-1:0] ix_d;
    always_ff @(posedge clk) begin
        sn_d <= {sn_d[16*(LAT_COMBINE_ROUTED-1)-1:0], sn};
        ix_d <= {ix_d[LAT_ASR-2:0], ix1};
    end
    wire [15:0] snd = sn_d[16*(LAT_COMBINE_ROUTED-1) +: 16];
    wire [15:0] rt = r32[15:0];
    wire [1:0] s2 = {snd[15], rt[15]};
    wire [15:0] m2 = {(snd[14:7] == 0) ? 8'd0 : {1'b1, snd[6:0]}, (rt[14:7] == 0) ? 8'd0 : {1'b1, rt[6:0]}};
    wire [2*EW-1:0] e2 = {EW'({3'b0, snd[14:7]}) - EW'(134), EW'({3'b0, rt[14:7]}) - EW'(134)};
    moe_asr #(.N(2), .MW(8), .WIN(100), .EW(EW), .F32(0)) sum2 (.clk, .s(s2), .m(m2), .e(e2), .y(y32), .inexact(ix2));
    assign routed = rt;
    assign y = y32[15:0];
    assign inexact = ix2 || ix_d[LAT_ASR-1];
    wire unused = ^{r32[31:16], y32[31:16]};
endmodule

// h' = bg * (y * R * 2^er * npf) + rg * h, rounded once to f32. y: the branch (bf16); R, er sampled
// with it. LAT_RESGATE = 10 clocks.
// Stages: npf * bg, y * R, rg * h carry-save | adds | (y R) * (npf bg) carry-save | add | moe_asr (6).
module moe_resgate
    import moe_fp_pkg::*;
(
    input  logic clk,
    input  logic [15:0] y,                       // bf16
    input  logic [RW-1:0] R,
    input  logic signed [15:0] er,
    input  logic [31:0] npf, bg, rg, h,          // f32
    output logic [31:0] hn,
    output logic inexact
);
    localparam int EW = 18, M0 = 56 + RW;
    wire [47:0] cs, cc, hs, hc;
    wire [RW+7:0] as, ac;
    moe_mulcs #(.AW(24), .BW(24)) mc (.a({1'b1, npf[22:0]}), .b({1'b1, bg[22:0]}), .s(cs), .c(cc));
    moe_mulcs #(.AW(RW), .BW(8))  ma (.a(R), .b({1'b1, y[6:0]}), .s(as), .c(ac));
    moe_mulcs #(.AW(24), .BW(24)) mh (.a({1'b1, rg[22:0]}), .b({1'b1, h[22:0]}), .s(hs), .c(hc));
    logic [47:0] cs_q, cc_q, hs_q, hc_q, c_q, m1a, m1b, m1c;
    logic [RW+7:0] as_q, ac_q, a_q;
    logic [3:0] s0, s1, z0, z1;
    logic signed [EW-1:0] e0a, e0b, e0c, e0d, e1a, e1b, e1c, e1d;
    wire [M0-1:0] ps, pc;
    moe_mulcs #(.AW(RW + 8), .BW(48)) mp (.a(a_q), .b(c_q), .s(ps), .c(pc));
    logic [M0-1:0] ps_q, pc_q, m0_q;
    always_ff @(posedge clk) begin
        cs_q <= cs; cc_q <= cc; as_q <= as; ac_q <= ac; hs_q <= hs; hc_q <= hc;
        s0 <= {s0[2:0], y[15] ^ npf[31] ^ bg[31]};
        s1 <= {s1[2:0], rg[31] ^ h[31]};
        z0 <= {z0[2:0], y[14:7] == 0 || npf[30:23] == 0 || bg[30:23] == 0 || R == 0};
        z1 <= {z1[2:0], rg[30:23] == 0 || h[30:23] == 0};
        e0a <= $signed({10'b0, y[14:7]}) + $signed({10'b0, npf[30:23]}) + $signed({10'b0, bg[30:23]}) + EW'(er) - EW'(434);
        e1a <= $signed({10'b0, rg[30:23]}) + $signed({10'b0, h[30:23]}) - EW'(300);
        c_q <= cs_q + cc_q; a_q <= as_q + ac_q; m1a <= hs_q + hc_q; e0b <= e0a; e1b <= e1a;
        ps_q <= ps; pc_q <= pc; m1b <= m1a; e0c <= e0b; e1c <= e1b;
        m0_q <= ps_q + pc_q; m1c <= m1b; e0d <= e0c; e1d <= e1c;
    end
    wire [2*M0-1:0] mm = {z1[3] ? M0'(0) : M0'(m1c), z0[3] ? M0'(0) : m0_q};
    moe_asr #(.N(2), .MW(M0), .WIN(200), .EW(EW), .F32(1)) sum (.clk, .s({s1[3], s0[3]}), .m(mm), .e({e1d, e0d}),
        .y(hn), .inexact);
endmodule
