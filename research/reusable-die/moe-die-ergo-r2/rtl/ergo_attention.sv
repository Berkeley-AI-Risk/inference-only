// ergo_attention: one die's attention for one Ergo layer and one user (revision 2).
//
// 8 query heads share the die's 1 K/V head of 128 (GQA 64:8 over W = 8 dies). One decode position
// attends to n = 1..MAXCTX positions (512 on sliding layers, the whole context on global layers).
// RoPE and the Q/K norms are applied before this unit (ergo_qk_prep).
//
// Derived from the hardened tree (analysis/fault-hardening-z2s/integrated/k3-lka1-z2s-fh/source, copies
// in ../copied/hardened with SHA256SUMS). What changed, module by module:
//   qwen_attention_pair  2 query heads -> 8 (HQ); one position per step -> P positions per clock. Same
//                        three passes, same start/length rules (1..32,768), same fault rule: any
//                        arithmetic error zeroes the result and raises out_error. Q is latched at start
//                        from a bus instead of a 16-bit write port.
//   qwen_qk_dot128       unchanged arithmetic (FP32 products, FP32 adjacent-pair tree over 128
//                        coordinates, BF16 round, x 0x3db504f3, BF16 round), unrolled: one full
//                        128-coordinate dot per clock per (head, position) instead of one per 8 clocks.
//   qwen_softmax         unchanged arithmetic (BF16 max, FP32 distance, qwen_exp_negative copied
//                        unchanged, exact integer sum rounded once by its round_total, FP32 reciprocal by
//                        divSqrtRecFN_small, probability = BF16(FP32(exp x reciprocal))). P positions
//                        per clock: the max is a comparison tree with the hardened order (+0 beats -0),
//                        and the exact sum adds P exponentials per clock (exact, so order-free).
//                        The score/exponential stores are P positions wide; the zeroize sweep is kept.
//   qwen_av_stream16     the one change of arithmetic ORDER: each clock's P products FP32(p x v) are
//                        summed by an FP32 adjacent-pair tree over the P positions, then added to
//                        accumulator (group mod 2) in FP32; the two accumulators are added at the end and
//                        rounded to BF16. golden/attn_fx.py defines this order; P = 1 is the old one.
//
// Simulation shortcut (as revision 1's MAC groups): heads >= CH are copies of the same datapath and
// are not computed (their outputs read zero). Their timing is identical by construction.
module ergo_attention #(
    parameter int HQ     = 8,
    parameter int P      = 16,
    parameter int MAXCTX = 32768,
    parameter int CH     = 8,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex"
)(
    input  logic clk, rst_n, clear,
    input  logic                  start_valid,
    output logic                  start_ready,
    input  logic [15:0]           length,
    input  logic [HQ*2048-1:0]    q,              // latched at start
    input  logic                  k_valid,
    output logic                  k_ready,
    input  logic [P*2048-1:0]     k_data,         // positions g*P .. g*P+P-1 (rows >= n are ignored)
    input  logic                  v_valid,
    output logic                  v_ready,
    input  logic [P*2048-1:0]     v_data,
    output logic                  out_valid,
    input  logic                  out_ready,
    output logic [HQ*2048-1:0]    out_data,       // 8 x 128 BF16
    output logic                  out_error,
    output logic [3:0]            phase           // observation: the state
);
    localparam int MAXG = MAXCTX / P;
    localparam int GW   = $clog2(MAXG + 1);
    localparam int LP   = $clog2(P);
    localparam int L_QK = 21;                     // k register 1 + dot 20
    localparam int L_EX = 12;                     // read 1 + distance 2 + exp 9
    localparam int L_PR = 4;                      // read 1 + mul 2 + narrow register 1
    localparam int L_AV = 2 + 2 * LP;             // product + tree over P

    typedef enum logic [3:0] {S_SCRUB, S_IDLE, S_QK, S_EXP, S_SUM, S_RECIP, S_PV, S_FIN, S_OUT} st_t;
    st_t st;
    assign phase = st;
    wire alive = rst_n && !clear;

    logic [15:0] n;
    logic [GW-1:0] G, issued, landed;
    logic err;
    logic [HQ*2048-1:0] qreg;

    // ---------------- stores (P positions wide) and zeroize sweep ----------------
    logic [HQ*P*16-1:0] score_mem [0:MAXG-1];
    logic [HQ*P*32-1:0] exp_mem   [0:MAXG-1];
    logic [GW-1:0] sweep;
    logic          s_we, e_we;
    logic [GW-1:0] s_wa, e_wa;
    logic [HQ*P*16-1:0] s_wd;
    logic [HQ*P*32-1:0] e_wd;
    always_ff @(posedge clk) begin
        if (st == S_SCRUB) begin
            score_mem[sweep[GW-2:0]] <= '0; exp_mem[sweep[GW-2:0]] <= '0;
        end else begin
            if (s_we) score_mem[s_wa[GW-2:0]] <= s_wd;
            if (e_we) exp_mem[e_wa[GW-2:0]] <= e_wd;
        end
    end

    // position-valid mask of group g
    function automatic logic [P-1:0] pmask(input logic [GW-1:0] g, input logic [15:0] len);
        for (int p = 0; p < P; p++) pmask[p] = (32'(g) * P + p) < 32'(len);
    endfunction
    // the hardened BF16 order: a > b ("score_greater"); +0 > -0
    function automatic logic gt16(input logic [15:0] a, input logic [15:0] b);
        if (a[15] != b[15]) return !a[15];
        return a[15] ? (a[14:0] < b[14:0]) : (a[14:0] > b[14:0]);
    endfunction

    // ================= pass 1: scores =================
    assign k_ready = alive && st == S_QK && issued < G;
    wire k_take = k_valid && k_ready;
    logic [P*2048-1:0] kreg;
    logic [L_QK-1:0] qk_v;
    logic [GW-1:0]   qk_g [0:L_QK-1];
    always_ff @(posedge clk) begin
        if (!alive) kreg <= '0;
        else if (k_take) begin
            logic [P-1:0] m;
            m = pmask(issued, n);
            for (int p = 0; p < P; p++) kreg[2048*p +: 2048] <= m[p] ? k_data[2048*p +: 2048] : '0;
        end
    end
    always_ff @(posedge clk) begin
        if (!alive) qk_v <= '0;
        else qk_v <= {qk_v[L_QK-2:0], k_take};
        qk_g[0] <= issued;
        for (int i = 1; i < L_QK; i++) qk_g[i] <= qk_g[i-1];
    end
    logic [15:0] sc [0:HQ-1][0:P-1];
    logic [P-1:0] sc_err [0:HQ-1];
    for (genvar h = 0; h < HQ; h++) begin : qk_heads
        for (genvar p = 0; p < P; p++) begin : qk_pos
            if (h < CH) begin : c
                ergo_attn_dot128 dot (.clk, .zero(!alive), .q(qreg[2048*h +: 2048]), .k(kreg[2048*p +: 2048]),
                                      .score(sc[h][p]), .err(sc_err[h][p]));
            end else begin : z
                assign sc[h][p] = '0; assign sc_err[h][p] = 1'b0;
            end
        end
    end
    // running maximum per head over valid positions
    logic [15:0] mx [0:HQ-1];
    logic        mx_any;
    wire  qk_out = qk_v[L_QK-1];
    wire [P-1:0] qk_mask = pmask(qk_g[L_QK-1], n);
    always_comb begin
        s_we = 0; s_wa = qk_g[L_QK-1]; s_wd = '0;
        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++) s_wd[16*(P*h+p) +: 16] = sc[h][p];
        if (st == S_QK && qk_out) s_we = 1;
    end
    always_ff @(posedge clk) begin
        if (!alive || st == S_IDLE) begin
            mx_any <= 0;
            for (int h = 0; h < HQ; h++) mx[h] <= '0;
        end else if (st == S_QK && qk_out) begin
            for (int h = 0; h < HQ; h++) begin
                logic [15:0] m;
                logic        any;
                m = mx[h]; any = mx_any;
                for (int p = 0; p < P; p++)
                    if (qk_mask[p] && (!any || gt16(sc[h][p], m))) begin m = sc[h][p]; any = 1; end
                mx[h] <= m;
            end
            mx_any <= 1;
        end
    end

    // ================= pass 2: exponentials and the exact sum =================
    logic [L_EX-1:0] ex_v;
    logic [GW-1:0]   ex_g [0:L_EX-1];
    logic [HQ*P*16-1:0] s_rd;
    always_ff @(posedge clk) begin
        if (!alive) ex_v <= '0;
        else ex_v <= {ex_v[L_EX-2:0], st == S_EXP && issued < G};
        ex_g[0] <= issued;
        for (int i = 1; i < L_EX; i++) ex_g[i] <= ex_g[i-1];
        s_rd <= score_mem[issued[GW-2:0]];
    end
    logic [31:0] ex [0:HQ-1][0:P-1];
    logic [P-1:0] ex_err [0:HQ-1];
    for (genvar h = 0; h < HQ; h++) begin : ex_heads
        wire [32:0] max_rec;
        fNToRecFN #(8, 24) dmax (.in({mx[h], 16'b0}), .out(max_rec));
        for (genvar p = 0; p < P; p++) begin : ex_pos
            if (h < CH) begin : c
                wire [15:0] s = s_rd[16*(P*h+p) +: 16];
                wire [32:0] neg_rec, dist_rec;
                wire [31:0] dist_bits;
                wire dist_err, e_rdy, e_vld;
                fNToRecFN #(8, 24) dneg (.in({!s[15], s[14:0], 16'b0}), .out(neg_rec));
                qwen_fp32_add_stage distance (.clk, .advance(1'b1), .zero(!alive), .a(max_rec), .b(neg_rec),
                                              .in_error(1'b0), .result(dist_rec), .out_error(dist_err));
                recFNToFN #(8, 24) edist (.in(dist_rec), .out(dist_bits));
                qwen_exp_negative #(.ROM_FILE(EXP_ROM_FILE)) e (.clk, .rst_n, .clear(!alive),
                    .in_valid(ex_v[2]), .in_ready(e_rdy), .distance(dist_bits), .out_valid(e_vld), .out_ready(1'b1),
                    .result(ex[h][p]), .out_error(ex_err[h][p]));
                wire unused = ^{dist_err, e_rdy, e_vld};
            end else begin : z
                assign ex[h][p] = '0; assign ex_err[h][p] = 1'b0;
            end
        end
    end
    wire ex_out = ex_v[L_EX-1];
    wire [P-1:0] ex_mask = pmask(ex_g[L_EX-1], n);
    logic [164:0] total [0:HQ-1];
    function automatic logic [164:0] expint(input logic [31:0] x);
        return x[30:23] == 0 ? {142'b0, x[22:0]} : ({141'b0, 1'b1, x[22:0]} << (x[30:23] - 8'd1));
    endfunction
    always_comb begin
        e_we = st == S_EXP && ex_out; e_wa = ex_g[L_EX-1]; e_wd = '0;
        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++)
            e_wd[32*(P*h+p) +: 32] = ex_mask[p] ? ex[h][p] : 32'b0;
    end
    always_ff @(posedge clk) begin
        if (!alive || st == S_IDLE) begin
            for (int h = 0; h < HQ; h++) total[h] <= '0;
        end else if (st == S_EXP && ex_out) begin
            for (int h = 0; h < HQ; h++) begin
                logic [164:0] t;
                t = total[h];
                for (int p = 0; p < P; p++) if (ex_mask[p]) t = t + expint(ex[h][p]);
                total[h] <= t;
            end
        end
    end

    // ================= reciprocal of the rounded sum =================
    function automatic logic [31:0] round_total(input logic [164:0] t);   // qwen_softmax, unchanged
        logic [3:0] exponent;
        logic [164:0] shifted;
        logic [24:0] window, rounded;
        logic sticky;
        logic [7:0] biased;
        exponent = 0;
        for (int i = 0; i < 16; i++) if (t[149+i]) exponent = 4'(i);
        shifted = t >> (8'd125 + {4'b0, exponent}); window = shifted[24:0];
        shifted = t << (8'd40 - {4'b0, exponent}); sticky = |shifted;
        rounded = {1'b0, window[24:1]} + {{24{1'b0}}, (window[0] && (sticky || window[1]))};
        biased = 8'd127 + {4'b0, exponent} + {7'b0, rounded[24]};
        return {1'b0, biased, (rounded[24] ? rounded[23:1] : rounded[22:0])};
    endfunction
    logic [31:0] den [0:HQ-1];
    logic [32:0] inv [0:HQ-1];
    logic [HQ-1:0] div_rdy, div_vld, inv_ok;
    logic div_rst_n_q;
    always_ff @(posedge clk) div_rst_n_q <= alive && st != S_IDLE && st != S_SCRUB;
    wire [32:0] one_rec;
    fNToRecFN #(8, 24) one_dec (.in(32'h3f800000), .out(one_rec));
    for (genvar h = 0; h < HQ; h++) begin : recip
        if (h < CH) begin : c
            wire [32:0] den_rec, quo;
            wire [4:0] fl;
            wire sq;
            fNToRecFN #(8, 24) dden (.in(den[h]), .out(den_rec));
            divSqrtRecFN_small #(8, 24, 0) div (.nReset(div_rst_n_q), .clock(clk), .control(1'b1),
                .inReady(div_rdy[h]), .inValid(st == S_RECIP && !inv_ok[h] && alive), .sqrtOp(1'b0),
                .a(one_rec), .b(den_rec), .roundingMode(3'b000), .outValid(div_vld[h]), .sqrtOpOut(sq),
                .out(quo), .exceptionFlags(fl));
            always_ff @(posedge clk)
                if (!alive || st == S_IDLE) begin inv[h] <= '0; inv_ok[h] <= 0; end
                else if (st == S_RECIP && div_vld[h]) begin inv[h] <= quo; inv_ok[h] <= 1; end
            wire unused = ^{fl[1:0], sq};
        end else begin : z
            assign div_rdy[h] = 1'b1; assign div_vld[h] = 1'b0;
            always_ff @(posedge clk) begin inv[h] <= '0; inv_ok[h] <= 1; end
        end
    end

    // ================= pass 3: probabilities and the AV sum =================
    assign v_ready = alive && st == S_PV && issued < G;
    wire v_take = v_valid && v_ready;
    logic [L_PR-1:0] pr_v;
    logic [GW-1:0]   pr_g [0:L_PR-1];
    logic [HQ*P*32-1:0] e_rd;
    logic [P*2048-1:0]  vs [0:L_PR-1];
    always_ff @(posedge clk) begin
        if (!alive) begin pr_v <= '0; for (int i = 0; i < L_PR; i++) vs[i] <= '0; end
        else begin
            logic [P-1:0] m;
            m = pmask(issued, n);
            pr_v <= {pr_v[L_PR-2:0], v_take};
            for (int p = 0; p < P; p++) vs[0][2048*p +: 2048] <= m[p] ? v_data[2048*p +: 2048] : '0;
            for (int i = 1; i < L_PR; i++) vs[i] <= vs[i-1];
        end
        pr_g[0] <= issued;
        for (int i = 1; i < L_PR; i++) pr_g[i] <= pr_g[i-1];
        e_rd <= exp_mem[issued[GW-2:0]];
    end
    // AV valid/parity pipeline (product 2 + tree 2*LP), then the accumulator add (2)
    logic [L_AV+1:0] av_v;
    logic [L_AV+1:0] av_par;
    always_ff @(posedge clk) begin
        if (!alive) begin av_v <= '0; av_par <= '0; end
        else begin
            av_v <= {av_v[L_AV:0], pr_v[L_PR-1]};
            av_par <= {av_par[L_AV:0], pr_g[L_PR-1][0]};
        end
    end
    wire tree_v = av_v[L_AV-1];           // tree output valid this clock
    wire tree_par = av_par[L_AV-1];
    wire acc_v = av_v[L_AV+1];            // accumulator add result valid this clock
    wire acc_par = av_par[L_AV+1];
    logic [HQ*2048-1:0] res;
    logic [HQ-1:0] pv_err, fin_err;
    logic [2:0] fin_cnt;
    for (genvar h = 0; h < HQ; h++) begin : av_heads
        if (h < CH) begin : c
            wire [32:0] inv_h = inv[h];
            logic [15:0] prob [0:P-1];
            logic [P-1:0] perr;
            for (genvar p = 0; p < P; p++) begin : pr
                wire [32:0] e_rec, prod;
                wire [16:0] pb_rec;
                wire [15:0] pb;
                wire [4:0] fl;
                wire perr_m;
                fNToRecFN #(8, 24) de (.in(e_rd[32*(P*h+p) +: 32]), .out(e_rec));
                qwen_fp32_mul_stage scale (.clk, .advance(1'b1), .zero(!alive), .a(e_rec), .b(inv_h),
                                           .in_error(1'b0), .result(prod), .out_error(perr_m));
                recFNToRecFN #(8, 24, 8, 8) nar (.control(1'b1), .in(prod), .roundingMode(3'b000), .out(pb_rec),
                                                .exceptionFlags(fl));
                recFNToFN #(8, 8) enc (.in(pb_rec), .out(pb));
                always_ff @(posedge clk)
                    if (!alive) begin prob[p] <= '0; perr[p] <= 0; end
                    else begin prob[p] <= pb; perr[p] <= perr_m || |fl[4:2] || pb > 16'h3f80; end
            end
            // per coordinate: P products, adjacent-pair tree, accumulator
            logic [127:0] derr;
            for (genvar d = 0; d < 128; d++) begin : coord
                wire [32:0] t [1:2*P-1];
                wire        te [1:2*P-1];
                for (genvar p = 0; p < P; p++) begin : prods
                    wire [32:0] pr_rec, v_rec;
                    fNToRecFN #(8, 24) dp (.in({prob[p], 16'b0}), .out(pr_rec));
                    fNToRecFN #(8, 24) dv (.in({vs[L_PR-1][2048*p + 16*d +: 16], 16'b0}), .out(v_rec));
                    qwen_fp32_mul_stage m (.clk, .advance(1'b1), .zero(!alive), .a(pr_rec), .b(v_rec), .in_error(1'b0),
                                           .result(t[P+p]), .out_error(te[P+p]));
                end
                for (genvar i = 1; i < P; i++) begin : tree
                    qwen_fp32_add_stage a (.clk, .advance(1'b1), .zero(!alive), .a(t[2*i]), .b(t[2*i+1]),
                                           .in_error(te[2*i] || te[2*i+1]), .result(t[i]), .out_error(te[i]));
                end
                // accumulators 0/1 by group parity; forwarding covers back-to-back groups of one parity
                logic [32:0] acc [0:1];
                wire  [32:0] sum;
                wire         sum_e;
                wire  [32:0] acc_in = (acc_v && acc_par == tree_par) ? sum : acc[tree_par];
                wire  [32:0] fa = (st == S_FIN) ? acc[0] : acc_in;
                wire  [32:0] fb = (st == S_FIN) ? acc[1] : t[1];
                qwen_fp32_add_stage acc_add (.clk, .advance(1'b1), .zero(!alive), .a(fa), .b(fb),
                                             .in_error(te[1]), .result(sum), .out_error(sum_e));
                wire [16:0] o_rec;
                wire [15:0] o;
                wire [4:0] ofl;
                recFNToRecFN #(8, 24, 8, 8) onar (.control(1'b1), .in(sum), .roundingMode(3'b000), .out(o_rec),
                                                 .exceptionFlags(ofl));
                recFNToFN #(8, 8) oenc (.in(o_rec), .out(o));
                logic [15:0] o_q;
                assign res[2048*h + 16*d +: 16] = o_q;
                always_ff @(posedge clk) begin
                    if (!alive || st == S_IDLE) begin acc[0] <= '0; acc[1] <= '0; derr[d] <= 0; o_q <= '0; end
                    else if (st == S_PV && acc_v) begin
                        acc[acc_par] <= sum; derr[d] <= derr[d] | sum_e;
                    end else if (st == S_FIN && fin_cnt == 3'd3) begin
                        o_q <= o; derr[d] <= derr[d] | sum_e | |ofl[4:2];
                    end
                end
            end
            always_ff @(posedge clk)
                if (!alive || st == S_IDLE) pv_err[h] <= 0;
                else if (st == S_PV && pr_v[L_PR-1]) pv_err[h] <= pv_err[h] | |perr;
            assign fin_err[h] = |derr;
        end else begin : z
            assign res[2048*h +: 2048] = '0;
            assign pv_err[h] = 1'b0; assign fin_err[h] = 1'b0;
        end
    end

    // ================= control =================
    assign start_ready = alive && st == S_IDLE;
    assign out_valid = alive && st == S_OUT;
    assign out_data = err ? '0 : res;
    assign out_error = err;
    always_ff @(posedge clk) begin
        if (!alive) begin
            st <= S_SCRUB; sweep <= '0; n <= 0; G <= 0; issued <= 0; landed <= 0; err <= 0; qreg <= '0;
            fin_cnt <= 0;
            for (int h = 0; h < HQ; h++) den[h] <= '0;
        end else begin
            case (st)
                S_SCRUB: if (32'(sweep) + 1 >= MAXG) st <= S_IDLE; else sweep <= sweep + 1;
                S_IDLE: if (start_valid) begin
                    n <= length; G <= GW'((32'(length) + P - 1) / P); issued <= 0; landed <= 0;
                    err <= length == 0 || 32'(length) > MAXCTX; qreg <= q;
                    st <= (length == 0 || 32'(length) > MAXCTX) ? S_OUT : S_QK;
                end
                S_QK: begin
                    if (k_take) issued <= issued + 1;
                    if (qk_out) begin
                        landed <= landed + 1;
                        for (int h = 0; h < HQ; h++) if (|(sc_err[h] & qk_mask)) err <= 1;
                        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++)
                            if (qk_mask[p] && &sc[h][p][14:7]) err <= 1;
                        if (landed + 1 == G) begin st <= S_EXP; issued <= 0; landed <= 0; end
                    end
                end
                S_EXP: begin
                    if (issued < G) issued <= issued + 1;
                    if (ex_out) begin
                        landed <= landed + 1;
                        for (int h = 0; h < HQ; h++) if (|(ex_err[h] & ex_mask)) err <= 1;
                        if (landed + 1 == G) begin st <= S_SUM; issued <= 0; landed <= 0; end
                    end
                end
                S_SUM: begin
                    for (int h = 0; h < CH; h++) begin
                        den[h] <= round_total(total[h]);
                        if (total[h][164:149] == 0 || (total[h][164] && |total[h][163:0])) err <= 1;
                    end
                    st <= S_RECIP;
                end
                S_RECIP: if (&inv_ok) st <= S_PV;
                S_PV: begin
                    if (v_take) issued <= issued + 1;
                    if (acc_v) begin
                        landed <= landed + 1;
                        if (landed + 1 == G) begin st <= S_FIN; fin_cnt <= 0; end
                    end
                end
                S_FIN: begin       // acc0 + acc1 enters the adder at fin_cnt 0; result at 2; BF16 latched at 3
                    fin_cnt <= fin_cnt + 1;
                    if (fin_cnt == 3'd4) begin
                        if (|pv_err || |fin_err) err <= 1;
                        st <= S_OUT;
                    end
                end
                S_OUT: if (out_ready) st <= S_IDLE;
                default: st <= S_IDLE;
            endcase
        end
    end
    wire unused = ^div_rdy;
endmodule

// One (head, position) score: the hardened qwen_qk_dot128 arithmetic unrolled to one dot per clock.
// Latency 20 clocks: products 2, seven tree levels 2 each, BF16 register 1, scale 2, BF16 register 1.
module ergo_attn_dot128 (
    input  logic clk, zero,
    input  logic [2047:0] q, k,
    output logic [15:0] score,
    output logic err
);
    wire [32:0] t [1:255];
    wire        te [1:255];
    for (genvar i = 0; i < 128; i++) begin : prods
        wire [15:0] qi = q[16*i +: 16], ki = k[16*i +: 16];
        wire [32:0] qr, kr;
        fNToRecFN #(8, 24) dq (.in({qi, 16'b0}), .out(qr));
        fNToRecFN #(8, 24) dk (.in({ki, 16'b0}), .out(kr));
        qwen_fp32_mul_stage m (.clk, .advance(1'b1), .zero, .a(qr), .b(kr), .in_error((&qi[14:7]) || (&ki[14:7])),
                               .result(t[128+i]), .out_error(te[128+i]));
    end
    for (genvar i = 1; i < 128; i++) begin : tree
        qwen_fp32_add_stage a (.clk, .advance(1'b1), .zero, .a(t[2*i]), .b(t[2*i+1]), .in_error(te[2*i] || te[2*i+1]),
                               .result(t[i]), .out_error(te[i]));
    end
    wire [16:0] dot_rec, s_rec;
    wire [15:0] dot_bits, s_bits;
    wire [4:0] dfl, sfl;
    recFNToRecFN #(8, 24, 8, 8) dn (.control(1'b1), .in(t[1]), .roundingMode(3'b000), .out(dot_rec), .exceptionFlags(dfl));
    recFNToFN #(8, 8) de (.in(dot_rec), .out(dot_bits));
    logic [15:0] dot_reg;
    logic dot_err;
    always_ff @(posedge clk)
        if (zero) begin dot_reg <= '0; dot_err <= 0; end
        else begin dot_reg <= dot_bits; dot_err <= te[1] || |dfl[4:2] || &dot_bits[14:7]; end
    wire [32:0] dw, sr, scaled;
    wire se;
    fNToRecFN #(8, 24) dd (.in({dot_reg, 16'b0}), .out(dw));
    fNToRecFN #(8, 24) ds (.in(32'h3db504f3), .out(sr));
    qwen_fp32_mul_stage sm (.clk, .advance(1'b1), .zero, .a(dw), .b(sr), .in_error(dot_err), .result(scaled), .out_error(se));
    recFNToRecFN #(8, 24, 8, 8) sn (.control(1'b1), .in(scaled), .roundingMode(3'b000), .out(s_rec), .exceptionFlags(sfl));
    recFNToFN #(8, 8) sen (.in(s_rec), .out(s_bits));
    always_ff @(posedge clk)
        if (zero) begin score <= '0; err <= 0; end
        else begin score <= s_bits; err <= se || |sfl[4:2] || &s_bits[14:7]; end
    wire unused = ^{dfl[1:0], sfl[1:0]};
endmodule
