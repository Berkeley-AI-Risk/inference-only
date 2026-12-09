// moe_router: Ergo's router on the MoE die (the first revision). New RTL.
//
// Ergo routes with sigmoid scores: logit_e = x . gate_kernel[:, e] (x = rmsnorm(h) in bf16, 8,192
// wide; gate_kernel bf16 [8192, 256]); score_e = sigmoid(logit_e) + router_bias_e; the 8 largest
// scores pick the experts (ties: lower index first); weight_i = sigmoid_i / sum(sigmoid of the 8)
// * 2*sqrt(2), rounded to bf16. Near-ties decide routing (on real layer-1 data the 8th and 9th
// scores differ by as little as 4.5e-8), so the logits are summed nearly exactly:
//
// router_lane     one HBM lane's share. The die computes the logits of its own 32 experts. Lane l
//                 holds x[64l .. 64l+63] and streams gate_kernel rows 64l..64l+63 restricted to the
//                 die's 32 experts: one 64-byte beat = one input element k times 32 experts. Each
//                 product of two bf16 significands (16 bits, exact) is shifted to a fixed window
//                 whose top is the largest possible product of this token and layer
//                 (2^(Exmax + Ewmax)) and whose LSB is F = 40 bits below it; bits below the window
//                 are dropped toward zero. So every product within 2^-40 of the largest is exact.
// router_core     N lanes, the x register files (loaded at 128 bf16 per clock with the running
//                 maximum exponent), and the exact adder tree across lanes: 32 logits of 72 bits.
// router_select   logit -> Q.20 -> sigmoid (Q0.32, 32,769-entry table with linear interpolation:
//                 error about 1e-8) -> + bias (Q.32) -> running top 8 (one score per clock) -> the
//                 8 weights by exact division, rounded to bf16 (ties to even).
//
// The board: each die computes and scores its 32 experts, the dies exchange the 32 scores (an
// 8 x 32 x 5-byte all-gather), and every die runs the same top 8 on the same 256 scores.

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
    output logic signed [LW-1:0] part [0:31]
);
    logic [15:0] xr [0:63];
    always_ff @(posedge clk) if (x_we) for (int i = 0; i < 64; i++) xr[i] <= x_wdata[16*i +: 16];
    wire [15:0] xk = xr[k];
    logic signed [LW-1:0] prod [0:31];
    always_comb begin
        for (int j = 0; j < 32; j++) begin
            logic [15:0] wj;
            logic [15:0] p;
            logic signed [10:0] s;
            logic [LW-1:0] mag;
            wj = w[16*j +: 16];
            p = {8'd1, xk[6:0]} * {8'd1, wj[6:0]};
            s = $signed({3'b0, xk[14:7]}) + $signed({3'b0, wj[14:7]}) - $signed({3'b0, exmax}) - $signed({3'b0, ewmax}) + 11'(F);
            if (xk[14:7] == 0 || wj[14:7] == 0 || s < -15) mag = '0;
            else if (s >= 0) mag = LW'(p) << s[5:0];
            else mag = LW'(p >> (-s));
            prod[j] = (xk[15] ^ wj[15]) ? -$signed(mag) : $signed(mag);
        end
    end
    always_ff @(posedge clk)
        if (en) for (int j = 0; j < 32; j++) part[j] <= (first ? '0 : part[j]) + prod[j];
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
    output logic [7:0]  exmax,
    // weight beats, one per lane
    input  logic        en, first,
    input  logic [5:0]  k,
    input  logic [N_LANES*512-1:0] w,
    output logic signed [AW-1:0] logit [0:31]
);
    logic [7:0] m;
    always_comb begin
        m = 0;
        for (int i = 0; i < 128; i++) if (x_wdata[16*i + 7 +: 8] > m) m = x_wdata[16*i + 7 +: 8];
    end
    always_ff @(posedge clk)
        if (!rst_n || x_clear) exmax <= 0;
        else if (x_we && m > exmax) exmax <= m;
    logic signed [63:0] part [0:N_LANES-1][0:31];
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        router_lane #(.F(F)) ln (.clk, .rst_n,
            .x_we(x_we && x_chunk == 6'(l / 2)), .x_wdata(x_wdata[1024*(l % 2) +: 1024]),
            .exmax, .ewmax, .en, .first, .k, .w(w[512*l +: 512]), .part(part[l]));
    end
    always_comb begin
        for (int j = 0; j < 32; j++) begin
            logit[j] = '0;
            for (int l = 0; l < N_LANES; l++) logit[j] = logit[j] + AW'(part[l][j]);
        end
    end
endmodule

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
    input  logic signed [35:0] bias_wdata,   // round(bias * 2^32)
    input  logic        lg_valid,
    input  logic [7:0]  lg_idx,
    input  logic signed [AW-1:0] lg,         // logit = lg * 2^(exmax + ewmax - 268 - F)
    input  logic        finish,              // all 256 scores are in: compute the weights
    output logic        done,
    output logic [7:0]  top_idx [0:7],       // descending score
    output logic [15:0] top_w   [0:7],       // bf16
    output logic signed [36:0] top_score [0:7],
    output logic [32:0] top_sig [0:7]
`ifdef SYNTHESIS
    // Area runs: the 32,769 x 33-bit sigmoid table (1.08 Mbit) is a ROM macro outside the logic [G].
    , output logic [15:0] lut_addr
    , input  logic [32:0] lut_t0, lut_t1
`endif
);
`ifndef SYNTHESIS
    logic [32:0] T [0:32768];
    initial $readmemh(LUT, T);
`endif
    logic signed [35:0] bias [0:255];
    always_ff @(posedge clk) if (bias_we) bias[bias_addr] <= bias_wdata;

    // ---- logit -> Q.20, sigmoid, score (combinational; one per clock) ----
    logic signed [26:0] lq;
    logic [32:0] sig;
    logic signed [36:0] score;
    always_comb begin
        logic signed [11:0] sh;
        logic signed [AW-1:0] v;
        logic [25:0] a;
        logic [15:0] i;
        logic [9:0] f;
        logic [32:0] sp, t0, t1;
        logic [43:0] d;
        sh = 12'sd268 + 12'(F) - 12'sd20 - $signed({4'b0, exmax}) - $signed({4'b0, ewmax});
        v = (sh >= 0) ? (lg >>> sh) : (lg <<< (-sh));
        if (v >= $signed(AW'(32 << 20))) lq = 27'sd33554431;
        else if (v <= -$signed(AW'(32 << 20))) lq = -27'sd33554431;
        else lq = 27'(v);
        a = lq[26] ? 26'(-lq) : 26'(lq);
        i = 16'(a >> 10);
        f = a[9:0];
`ifdef SYNTHESIS
        lut_addr = (i >= 16'd32768) ? 16'd32768 : i;
        t0 = lut_t0; t1 = (i >= 16'd32768) ? lut_t0 : lut_t1;
`else
        if (i >= 16'd32768) begin t0 = T[32768]; t1 = T[32768]; end
        else begin t0 = T[i]; t1 = T[i + 1]; end
`endif
        d = 44'(t1 - t0) * 44'(f);
        sp = t0 + 33'(d >> 10);
        sig = lq[26] ? (33'h1_0000_0000 - sp) : sp;
        score = $signed({4'b0, sig}) + 37'(bias[lg_idx]);
    end

    // ---- running top 8 (descending; equal scores keep the earlier, lower index) ----
    logic [3:0] cnt;
    always_ff @(posedge clk) begin
        if (!rst_n || start) cnt <= 0;
        else if (lg_valid) begin
            int pos;
            pos = 8;
            for (int j = 7; j >= 0; j--) if (j >= cnt || score > top_score[j]) pos = j;
            if (pos < 8) begin
                for (int j = 7; j > 0; j--) if (j > pos) begin
                    top_score[j] <= top_score[j - 1]; top_idx[j] <= top_idx[j - 1]; top_sig[j] <= top_sig[j - 1];
                end
                top_score[pos] <= score; top_idx[pos] <= lg_idx; top_sig[pos] <= sig;
                if (cnt < 8) cnt <= cnt + 1;
            end
        end
    end

    // ---- weights: w_i = sig_i * RSF / sum, 8 restoring dividers in parallel ----
    // N = sig_i * RSFQ << 24 (RSFQ = round(2*sqrt(2) * 2^30)); Q = N / sum = w * 2^54.
    localparam logic [31:0] RSFQ = 32'd3037000500;     // round(2.8284271247461903 * 2^30)
    localparam int NW = 33 + 32 + 24;                 // 89-bit dividend
    logic [35:0] sum;
    logic [6:0] step;
    logic busy;
    logic [NW-1:0] num [0:7];
    logic [NW-1:0] quo [0:7];
    logic [36:0] rem [0:7];
    always_ff @(posedge clk) begin
        if (!rst_n || start) begin busy <= 0; done <= 0; step <= 0; end
        else if (finish && !busy) begin
            logic [35:0] s;
            s = 0;
            for (int j = 0; j < 8; j++) s = s + 36'(top_sig[j]);
            sum <= s;
            for (int j = 0; j < 8; j++) begin
                num[j] <= NW'(65'(top_sig[j]) * 65'(RSFQ)) << 24; quo[j] <= 0; rem[j] <= 0;
            end
            busy <= 1; step <= 0; done <= 0;
        end else if (busy) begin
            for (int j = 0; j < 8; j++) begin
                logic [36:0] r;
                r = {rem[j][35:0], num[j][NW-1 - step]};
                if (r >= 37'(sum)) begin rem[j] <= r - 37'(sum); quo[j] <= {quo[j][NW-2:0], 1'b1}; end
                else begin rem[j] <= r; quo[j] <= {quo[j][NW-2:0], 1'b0}; end
            end
            if (step == 7'(NW - 1)) begin busy <= 0; done <= 1; end
            step <= step + 1;
        end
    end
    // bf16 of Q * 2^-54, round to nearest even (sticky: lower quotient bits or a remainder)
    for (genvar j = 0; j < 8; j++) begin : wround
        always_comb begin
            int n;
            logic [8:0] t;
            logic g, s;
            logic signed [9:0] e;
            n = 0; t = 0; g = 0; s = 0; e = 0;
            for (int b = 0; b < NW; b++) if (quo[j][b]) n = b + 1;
            if (n == 0) top_w[j] = 16'd0;
            else begin
                // keep bits n-1 .. n-8
                t = 9'(quo[j] >> (n - 8));
                g = (n >= 9) ? quo[j][n - 9] : 1'b0;
                s = (rem[j] != 0);
                for (int b = 0; b < NW; b++) if (b < n - 9 && quo[j][b]) s = 1'b1;
                t = t + 9'(g && (s || t[0]));
                e = 10'(n - 1 - 54);
                if (t[8]) begin t = t >> 1; e = e + 1; end
                top_w[j] = {1'b0, 8'(e + 127), t[6:0]};
            end
        end
    end
endmodule
