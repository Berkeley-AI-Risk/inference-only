// moe_router: Ergo's router on the MoE die (issues the first revision, revision 3). Revision 3 of the file, worker
// the design team: revision 1's arithmetic with the same numbers, now (a) sv2v-safe (no signed
// unpacked arrays: review D3 found the sv2v output zero-extending the lane sums and comparing scores
// unsigned), (b) pipelined, (c) split into router_score (one die's own 32 experts) and router_top8
// (the same top 8 on every die from the 256 exchanged pairs). router_select is the two together.
//
// Ergo routes with sigmoid scores: logit_e = x . gate_kernel[:, e] (x = rmsnorm(h) in bf16, 8,192
// wide; gate_kernel bf16 [8192, 256]); score_e = sigmoid(logit_e) + router_bias_e; the 8 largest
// scores pick the experts (ties: lower index first); weight_i = sigmoid_i / sum(sigmoid of the 8)
// * 2*sqrt(2), rounded to bf16.
//
// The router is a FIXED-POINT function, defined by golden/router_fx.py, and every die computes the
// same one. It is not "exact" (review D5):
//   - the logit is the sum of exact bf16 products inside a window whose top is the largest possible
//     product of this token and layer (2^(exmax + ewmax)) and whose LSB is F = 40 bits below it;
//     bits of a product below the window are dropped toward zero (at most 8,192 * 2^-40 of the
//     largest product in all);
//   - the logit is then floored to Q.20 (up to 2^-20 in the logit, 2.4e-7 in the score);
//   - the sigmoid is a 32,769-entry Q0.32 table with linear interpolation (about 1e-8);
//   - the weights are the exact quotient of the table sigmoids, rounded once to bf16.
// So two experts whose true scores differ by less than about 2.5e-7 can be ordered differently
// from exact arithmetic (and from float32, which errs by more). On real layer-1 data see
// results/*-r3-vec-router.
//
// router_lane     one HBM lane's share: x[64l .. 64l+63] times the die's 32 expert columns, one
//                 input element per beat. LAT_ROUTER_LANE = 4 clocks from a beat to its partial sums
//                 (select the x element, register the weights | product and shift amounts | shift | add).
// router_core     N lanes, the x register files (128 bf16 per clock, running maximum exponent), and
//                 the adder across lanes (carry-save in groups of 16 lanes | across the groups | add):
//                 32 logits of AW bits, valid LAT_ROUTER_CORE = 7 clocks after the last beat. ewmax: the
//                 layer's largest gate_kernel exponent, a constant of the layer (it must not be smaller
//                 than the true maximum: a smaller value overflows the lane sums without a flag).
//                 exmax is complete moe_fp_pkg::LAT_VMAX clocks after the last x_we; exmax and ewmax
//                 must be stable from ONE CLOCK BEFORE the first beat (so the first beat comes no earlier
//                 than LAT_VMAX + 1 clocks after the last x_we) until the last beat.
// router_score    logit -> Q.20 -> sigmoid -> + bias, one per clock, LAT_ROUTER_SCORE = 7 clocks
//                 (shift | saturate, magnitude | table | difference | multiply | sigmoid | + bias).
//                 exmax and ewmax stable from one clock before the first lg_valid.
// router_top8     running top 8 of the scores fed in index order, then the 8 weights by division.
//
// Zeroize (review C9 / M-T6). router_top8, router_score, router_select: with rst_n low and constant inputs
// no register holds a value derived from an earlier input after 1 clock (router_top8: every register
// clears) or LAT_ROUTER_SCORE + 1 = 8 clocks (router_score: the bias table clears on !rst_n, the pipeline
// loads every clock). router_core / router_lane keep their x registers and partial sums through !rst_n
// (2 x 3,072 flops per lane without a reset): the top writes zeros to all 64 x chunks, pulses x_clear
// (exmax <= 0; not in the same clock as x_we), then gives ONE beat with en = first = 1 (any k, any w): part
// is zero LAT_ROUTER_LANE = 4 clocks after the beat and logit LAT_ROUTER_CORE = 7 after it. The lane's
// other registers load every clock. Test: sim/tb_zeroize.cpp.
//
// The board: each die computes and scores its 32 experts, the dies exchange {sigmoid, score} of the
// 32 (stage 7 of the layer), and every die runs router_top8 on the same 256 pairs in index order.

package moe_router_pkg;
    localparam int LAT_ROUTER_LANE = 4;        // beat (en) -> part
    localparam int LAT_ROUTER_CORE = 7;        // last beat -> logit
    localparam int LAT_ROUTER_SCORE = 7;       // lg_valid -> sc_valid
    localparam int ROUTER_DIV_CLOCKS = 94;     // finish -> done (1 + 2 + 89 + 2)
endpackage

module router_lane #(
    parameter int F = 40,
    parameter int LW = 64                    // lane partial-sum width: 64 products < 2^(16+F) each
)(
    input  logic clk, rst_n,
    input  logic        x_we,                // load the lane's 64 x elements
    input  logic [1023:0] x_wdata,
    input  logic [7:0]  exmax, ewmax,        // biased exponents: the token's largest |x|, the layer's largest |w|
    input  logic        en, first,           // a beat this clock; first beat of the token's slice
    input  logic [5:0]  k,                   // which of the lane's 64 x elements the beat multiplies
    input  logic [511:0] w,                  // 32 bf16 weights (expert j in w[16j +: 16])
    output logic [32*LW-1:0] part            // expert j's partial sum in part[LW*j +: LW], two's complement
);
    localparam int MG = 16 + F;                  // a product in the window: < 2^(16 + F)
    logic [1023:0] xr;
    always_ff @(posedge clk) if (x_we) xr <= x_wdata;
    // stage 0: the beat's x element (a 64:1 select whose result fans out to the 32 experts) and its weights
    logic [15:0] xk;
    logic [511:0] w_q;
    logic en_p, first_p, en_q, first_q;
    logic signed [10:0] base_q;                  // exmax + ewmax - F: a constant of the token
    always_ff @(posedge clk) begin
        xk <= xr[16*k +: 16]; w_q <= w;
        en_p <= en && rst_n; first_p <= first;
        en_q <= en_p && rst_n; first_q <= first_p;
        base_q <= $signed({3'b0, exmax}) + $signed({3'b0, ewmax}) - 11'(F);
    end
    for (genvar j = 0; j < 32; j++) begin : ex
        wire [15:0] wj = w_q[16*j +: 16];
        wire signed [10:0] ee = $signed({3'b0, xk[14:7]}) + $signed({3'b0, wj[14:7]});
        wire signed [10:0] sc = ee - base_q;     // the product's LSB above the window's (left shift), <= F
        wire signed [10:0] ns = base_q - ee;     // or below it (right shift)
        logic [15:0] p_q;
        logic [5:0] sl_q;
        logic [3:0] sr_q;
        logic neg_q, sg_q, z_q, sg_r;
        logic en_r, first_r;                     // one copy per expert: each drives 64 bits
        logic [MG-1:0] mag_q;                    // the shifted product, inverted for a negative one
        always_ff @(posedge clk) begin
            p_q <= {1'b1, xk[6:0]} * {1'b1, wj[6:0]};
            sl_q <= sc[5:0]; sr_q <= ns[3:0]; neg_q <= sc[10]; sg_q <= xk[15] ^ wj[15];
            z_q <= (xk[14:7] == 0 || wj[14:7] == 0 || sc < -11'sd15);
            mag_q <= (z_q ? '0 : (!neg_q) ? (MG'(p_q) << sl_q) : MG'(p_q >> sr_q)) ^ {MG{sg_q}};
            sg_r <= sg_q;
            en_r <= en_q && rst_n; first_r <= first_q;
        end
        // part + (-1)^sg * mag as one add with a carry in
        wire [LW-1:0] base = first_r ? '0 : part[LW*j +: LW];
        wire [LW:0] sum = {base, 1'b1} + {{(LW-MG){sg_r}}, mag_q, sg_r};
        always_ff @(posedge clk) if (en_r) part[LW*j +: LW] <= sum[LW:1];
    end
endmodule

module router_core #(
    parameter int N_LANES = 128,
    parameter int F = 40,
    parameter int AW = 72
)(
    input  logic clk, rst_n,
    // x load: 128 bf16 per clock, chunk c = elements 128c .. 128c+127 (lanes 2c and 2c+1)
    input  logic        x_clear,
    input  logic        x_we,
    input  logic [5:0]  x_chunk,
    input  logic [2047:0] x_wdata,
    input  logic [7:0]  ewmax,
    output logic [7:0]  exmax,               // complete moe_fp_pkg::LAT_VMAX clocks after the last x_we
    // weight beats, one per lane
    input  logic        en, first,
    input  logic [5:0]  k,
    input  logic [N_LANES*512-1:0] w,
    output logic [32*AW-1:0] logit           // expert j in logit[AW*j +: AW], two's complement; LAT_ROUTER_CORE after the last beat
);
    moe_vmax #(.V(128), .F32(0)) xmax (.clk, .rst_n, .clear(x_clear), .en(x_we), .x(x_wdata), .emax(exmax));
    logic [N_LANES*32*64-1:0] part;
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        router_lane #(.F(F)) ln (.clk, .rst_n,
            .x_we(x_we && x_chunk == 6'(l / 2)), .x_wdata(x_wdata[1024*(l % 2) +: 1024]),
            .exmax, .ewmax, .en, .first, .k, .w(w[512*l +: 512]), .part(part[32*64*l +: 32*64]));
    end
    localparam int GS = 16, NGR = (N_LANES + GS - 1) / GS;       // carry-save trees of at most 6 levels per stage
    for (genvar j = 0; j < 32; j++) begin : sum
        logic [2*NGR*AW-1:0] grow, grow_q;
        for (genvar g = 0; g < NGR; g++) begin : grp
            logic [GS*AW-1:0] rows;
            for (genvar i = 0; i < GS; i++) begin : r
                if (GS*g + i < N_LANES) begin : on
                    assign rows[AW*i +: AW] = {{(AW-64){part[64*(32*(GS*g + i) + j) + 63]}}, part[64*(32*(GS*g + i) + j) +: 64]};
                end else begin : off
                    assign rows[AW*i +: AW] = '0;
                end
            end
            moe_csa #(.N(GS), .W(AW)) tree (.x(rows), .s(grow[AW*(2*g) +: AW]), .c(grow[AW*(2*g + 1) +: AW]));
        end
        wire [AW-1:0] cs, cc;
        logic [AW-1:0] cs_q, cc_q;
        moe_csa #(.N(2*NGR), .W(AW)) tree (.x(grow_q), .s(cs), .c(cc));
        always_ff @(posedge clk) begin
            grow_q <= grow;
            cs_q <= cs; cc_q <= cc;
            logit[AW*j +: AW] <= cs_q + cc_q;
        end
    end
endmodule

// logit -> Q.20 (floor, saturated at +-32) -> sigmoid (Q0.32 table, linear interpolation) -> + bias.
// One logit per clock; sc_valid LAT_ROUTER_SCORE = 7 clocks after lg_valid. NB biases (32 for a die's
// own experts, 256 in router_select); lg_idx and sc_idx are IW bits. exmax and ewmax: stable from one
// clock before the first lg_valid. In synthesis the table is a ROM outside the unit: its address
// comes straight from a register and its data goes straight into registers (a whole clock for the ROM).
module router_score #(
    parameter int AW = 72,
    parameter int F = 40,
    parameter int IW = 5,
    parameter string LUT = "sigmoid_q32.hex"
)(
    input  logic clk, rst_n,
    input  logic [7:0]  exmax, ewmax,
    input  logic        bias_we,
    input  logic [IW-1:0] bias_addr,
    input  logic [35:0] bias_wdata,          // round(bias * 2^32), two's complement
    input  logic        lg_valid,
    input  logic [IW-1:0] lg_idx,
    input  logic [AW-1:0] lg,                // logit = lg * 2^(exmax + ewmax - 268 - F), two's complement
    output logic        sc_valid,
    output logic [IW-1:0] sc_idx,
    output logic [32:0] sig,                 // sigmoid, Q0.32
    output logic [36:0] score                // sigmoid + bias, Q.32, two's complement
`ifdef SYNTHESIS
    // Area and timing runs: the 32,769 x 33-bit sigmoid table (1.08 Mbit) is a ROM macro outside the logic [G].
    , output logic [15:0] lut_addr
    , input  logic [32:0] lut_t0, lut_t1
`endif
);
`ifndef SYNTHESIS
    logic [32:0] T [0:32768];
    initial $readmemh(LUT, T);
`endif
    logic [35:0] bias [0:(1<<IW)-1];             // weights: cleared on !rst_n (zeroize)
    always_ff @(posedge clk) begin
        if (bias_we) bias[bias_addr] <= bias_wdata;
        if (!rst_n) for (int i = 0; i < (1 << IW); i++) bias[i] <= '0;
    end
    localparam int LS = moe_router_pkg::LAT_ROUTER_SCORE;
    // the shift to Q.20: a constant of the token
    logic signed [11:0] sh_q, nsh_q;
    wire signed [11:0] sh = 12'sd268 + 12'(F) - 12'sd20 - $signed({4'b0, exmax}) - $signed({4'b0, ewmax});
    // stage 1: shift
    wire signed [AW-1:0] lgs = $signed(lg);
    logic signed [AW-1:0] v_q;
    // stage 2: saturate, magnitude
    wire signed [26:0] lq = (v_q >= $signed(AW'(32 << 20))) ? 27'sd33554431 : (v_q <= -$signed(AW'(32 << 20))) ? -27'sd33554431 : 27'(v_q);
    logic [25:0] a_q;
    // stage 3: table
    wire [15:0] ti = 16'(a_q >> 10);
    logic [32:0] t0_c, t1_c;
`ifdef SYNTHESIS
    assign lut_addr = (ti >= 16'd32768) ? 16'd32768 : ti;
    assign t0_c = lut_t0;
    assign t1_c = (ti >= 16'd32768) ? lut_t0 : lut_t1;
`else
    always_comb begin
        if (ti >= 16'd32768) begin t0_c = T[32768]; t1_c = T[32768]; end
        else begin t0_c = T[ti]; t1_c = T[ti + 16'd1]; end
    end
`endif
    logic [32:0] t0_q, t1_q, t0_r, t0_s, dt_q;
    logic [9:0] f_q, f_r;
    logic [LS-1:0] vq;
    logic [4:0] ng;
    logic [LS*IW-1:0] iq;
    wire [42:0] ds, dc;
    moe_mulcs #(.AW(33), .BW(10)) mul (.a(dt_q), .b(f_r), .s(ds), .c(dc));
    logic [42:0] d_q;
    wire [32:0] sp = t0_s + 33'(d_q >> 10);
    logic [32:0] sig_q;
    logic [35:0] bias_q;                         // the bias, read one stage before it is added
    always_ff @(posedge clk) begin
        sh_q <= sh; nsh_q <= -sh;
        vq <= {vq[LS-2:0], lg_valid && rst_n};
        iq <= {iq[(LS-1)*IW-1:0], lg_idx};
        v_q <= (!sh_q[11]) ? (lgs >>> sh_q[10:0]) : (lgs <<< nsh_q[10:0]);                      // 1
        a_q <= lq[26] ? 26'(-lq) : 26'(lq); ng <= {ng[3:0], lq[26]};                            // 2: ng[0]
        t0_q <= t0_c; t1_q <= t1_c; f_q <= a_q[9:0];                                            // 3: ng[1]
        dt_q <= t1_q - t0_q; t0_r <= t0_q; f_r <= f_q;                                          // 4: ng[2]
        d_q <= ds + dc; t0_s <= t0_r;                                                           // 5: ng[3]
        sig_q <= ng[3] ? (33'h1_0000_0000 - sp) : sp; bias_q <= bias[iq[(LS-3)*IW +: IW]];      // 6
        sig <= sig_q;                                                                           // 7
        score <= {4'b0, sig_q} + {bias_q[35], bias_q};
    end
    assign sc_valid = vq[LS-1];
    assign sc_idx = iq[(LS-1)*IW +: IW];
    wire unused = ng[4];
endmodule

// Running top 8 of the (sigmoid, score) pairs (descending score; an equal score keeps the earlier
// entry, so feeding in index order gives ties to the lower index), then the weights
// w_i = sig_i * RSF / sum, RSF = 2 sqrt 2, by 8 restoring dividers, rounded once to bf16.
// start (one clock) clears; in_valid at most one pair per clock; finish (level or pulse) with or after the
// last pair: done ROUTER_DIV_CLOCKS after the first clock with finish seen and no pair, held until the next start.
// Slot j of the outputs: top_idx[8j +: 8], top_w[16j +: 16], top_score[37j +: 37], top_sig[33j +: 33].
// Zero cases (golden/router_fx.py top8, review M1 of 2026-12-05): a selected sigmoid of 0 gets the weight
// +0 (its quotient is 0); when the sum of the eight is 0 (all eight are 0: logits at or below about
// -22.87) all eight weights are +0 and the dividers' all-ones quotients are not used (sz_q). The
// selection is the same in both cases. Directed test: sim/tb_top8_zero.cpp.
module router_top8 (
    input  logic clk, rst_n,
    input  logic        start,
    input  logic        in_valid,
    input  logic [7:0]  in_idx,
    input  logic [32:0] in_sig,
    input  logic [36:0] in_score,
    input  logic        finish,
    output logic        done,
    output logic [63:0] top_idx,
    output logic [127:0] top_w,
    output logic [8*37-1:0] top_score,
    output logic [8*33-1:0] top_sig
);
    // ---- running top 8
    logic [3:0] cnt;
    logic [7:0] gt;                              // the new score goes above slot j
    always_comb for (int j = 0; j < 8; j++) gt[j] = (4'(j) >= cnt) || ($signed(in_score) > $signed(top_score[37*j +: 37]));
    always_ff @(posedge clk) begin
        if (!rst_n) begin cnt <= '0; top_score <= '0; top_idx <= '0; top_sig <= '0; end     // zeroize
        else if (start) cnt <= '0;
        else if (in_valid) begin
            for (int j = 0; j < 8; j++) begin
                if (gt[j] && (j == 0 || !gt[j == 0 ? 0 : j - 1])) begin              // insert here
                    top_score[37*j +: 37] <= in_score; top_idx[8*j +: 8] <= in_idx; top_sig[33*j +: 33] <= in_sig;
                end else if (j > 0 && gt[j == 0 ? 0 : j - 1]) begin                    // shift down
                    top_score[37*j +: 37] <= top_score[37*(j == 0 ? 0 : j - 1) +: 37];
                    top_idx[8*j +: 8] <= top_idx[8*(j == 0 ? 0 : j - 1) +: 8];
                    top_sig[33*j +: 33] <= top_sig[33*(j == 0 ? 0 : j - 1) +: 33];
                end
            end
            if (gt[7] && cnt < 4'd8) cnt <= cnt + 4'd1;
        end
    end

    // ---- weights: N = sig_i * RSFQ << 24 (RSFQ = round(2 sqrt 2 * 2^30)); Q = N / sum = w * 2^54
    localparam logic [31:0] RSFQ = 32'd3037000500;
    localparam int NW = 33 + 32 + 24;                 // 89-bit dividend
    typedef enum logic [2:0] {W_IDLE, W_MUL, W_NUM, W_DIV, W_RND, W_DONE} wst_t;
    wst_t ws;
    logic [35:0] sum;
    logic sz_q;                                  // the sum of the eight sigmoids is 0
    logic [6:0] step;
    logic fin_l;                                 // finish seen (it may come as a pulse together with the last pair)
    logic [8*65-1:0] ps_q, pc_q;
    logic [8*NW-1:0] num, quo;
    logic [8*37-1:0] rem;
    wire [35:0] s_c;
    wire [35:0] ss, sc2;
    logic [8*36-1:0] srows;
    for (genvar j = 0; j < 8; j++) begin : sr assign srows[36*j +: 36] = 36'(top_sig[33*j +: 33]); end
    moe_csa #(.N(8), .W(36)) stree (.x(srows), .s(ss), .c(sc2));
    assign s_c = ss + sc2;
    for (genvar j = 0; j < 8; j++) begin : dv
        wire [64:0] ms, mc;
        moe_mulcs #(.AW(33), .BW(32)) mul (.a(top_sig[33*j +: 33]), .b(RSFQ), .s(ms), .c(mc));
        wire [64:0] prod = ps_q[65*j +: 65] + pc_q[65*j +: 65];
        wire [36:0] r = {rem[37*j +: 36], num[NW*j + NW - 1]};
        wire [37:0] df = {1'b0, r} - {2'b0, sum};
        // bf16 of Q * 2^-54, nearest even (sticky: lower quotient bits or a remainder)
        wire [7:0] n_c;
        wire nz_c;
        moe_msb #(.W(NW)) lead (.x(quo[NW*j +: NW]), .n(n_c), .nz(nz_c));
        logic [7:0] n_q;
        logic nz_q;
        wire [NW-1:0] nrm = quo[NW*j +: NW] << (8'(NW - 1) - n_q);
        wire stk = (rem[37*j +: 37] != 0) || (|nrm[NW-10:0]);
        wire [8:0] t = {1'b0, nrm[NW-1 -: 8]} + 9'(nrm[NW-9] && (stk || nrm[NW-8]));
        wire signed [9:0] eb = $signed({2'b0, n_q}) - 10'sd54 + 10'sd127 + $signed({9'b0, t[8]});
        always_ff @(posedge clk) begin
            case (ws)
                W_MUL: begin ps_q[65*j +: 65] <= ms; pc_q[65*j +: 65] <= mc; end
                W_NUM: begin num[NW*j +: NW] <= NW'(prod) << 24; quo[NW*j +: NW] <= '0; rem[37*j +: 37] <= '0; end
                W_DIV: begin
                    num[NW*j +: NW] <= num[NW*j +: NW] << 1;
                    if (!df[37]) begin rem[37*j +: 37] <= df[36:0]; quo[NW*j +: NW] <= {quo[NW*j +: NW-1], 1'b1}; end
                    else begin rem[37*j +: 37] <= r; quo[NW*j +: NW] <= {quo[NW*j +: NW-1], 1'b0}; end
                    n_q <= n_c; nz_q <= nz_c;
                end
                W_RND: begin n_q <= n_c; nz_q <= nz_c; end
                default: ;
            endcase
            if (ws == W_DONE && !done) top_w[16*j +: 16] <= (!nz_q || sz_q) ? 16'd0 : {1'b0, eb[7:0], t[8] ? t[7:1] : t[6:0]};
            if (!rst_n) begin                   // zeroize
                ps_q[65*j +: 65] <= '0; pc_q[65*j +: 65] <= '0; num[NW*j +: NW] <= '0; quo[NW*j +: NW] <= '0;
                rem[37*j +: 37] <= '0; n_q <= '0; nz_q <= 1'b0; top_w[16*j +: 16] <= '0;
            end
        end
    end
    always_ff @(posedge clk) begin
        if (finish) fin_l <= 1'b1;
        if (!rst_n || start) begin
            ws <= W_IDLE; done <= 1'b0; step <= '0; fin_l <= 1'b0;
            if (!rst_n) begin sum <= '0; sz_q <= 1'b0; end   // zeroize
        end else case (ws)
            W_IDLE: if ((finish || fin_l) && !in_valid) ws <= W_MUL;
            W_MUL:  begin sum <= s_c; ws <= W_NUM; end
            W_NUM:  begin step <= '0; sz_q <= (sum == '0); ws <= W_DIV; end
            W_DIV:  begin step <= step + 7'd1; if (step == 7'(NW - 1)) ws <= W_RND; end
            W_RND:  ws <= W_DONE;
            W_DONE: done <= 1'b1;
            default: ws <= W_IDLE;
        endcase
    end
endmodule

// router_score for all 256 experts and router_top8 together (revision 1's router_select, same numbers):
// logits one per clock in index order, then finish.
module router_select #(
    parameter int AW = 72,
    parameter int F = 40,
    parameter string LUT = "sigmoid_q32.hex"
)(
    input  logic clk, rst_n,
    input  logic        start,               // new token: clear the top 8
    input  logic [7:0]  exmax, ewmax,
    input  logic        bias_we,
    input  logic [7:0]  bias_addr,
    input  logic [35:0] bias_wdata,          // round(bias * 2^32)
    input  logic        lg_valid,
    input  logic [7:0]  lg_idx,
    input  logic [AW-1:0] lg,
    input  logic        finish,              // after the last logit (may be raised with or after it)
    output logic        done,
    output logic [63:0] top_idx,             // descending score
    output logic [127:0] top_w,              // bf16
    output logic [8*37-1:0] top_score,
    output logic [8*33-1:0] top_sig
`ifdef SYNTHESIS
    , output logic [15:0] lut_addr
    , input  logic [32:0] lut_t0, lut_t1
`endif
);
    import moe_router_pkg::*;
    wire sc_valid;
    wire [7:0] sc_idx;
    wire [32:0] sig;
    wire [36:0] score;
    router_score #(.AW(AW), .F(F), .IW(8), .LUT(LUT)) sc (.clk, .rst_n, .exmax, .ewmax, .bias_we, .bias_addr, .bias_wdata,
        .lg_valid, .lg_idx, .lg, .sc_valid, .sc_idx, .sig, .score
`ifdef SYNTHESIS
        , .lut_addr, .lut_t0, .lut_t1
`endif
    );
    // hold finish back until the score pipeline has drained
    logic [LAT_ROUTER_SCORE:0] busy_q;
    logic fin;
    always_ff @(posedge clk) begin
        busy_q <= {busy_q[LAT_ROUTER_SCORE-1:0], lg_valid};
        if (!rst_n || start) begin fin <= 1'b0; busy_q <= '0; end
        else if (finish) fin <= 1'b1;
    end
    router_top8 top (.clk, .rst_n, .start, .in_valid(sc_valid), .in_idx(sc_idx), .in_sig(sig), .in_score(score),
        .finish(fin && !lg_valid && busy_q == '0), .done, .top_idx, .top_w, .top_score, .top_sig);
endmodule
