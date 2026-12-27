// ergo_attention: one die's attention for one Ergo layer and one user.
//
// 8 query heads share the die's 1 K/V head of 128 (GQA 64:8 over W = 8 dies). One decode position
// attends to n = 1..MAXCTX positions (512 on sliding layers, the whole context on global layers).
// RoPE and the Q/K norms are applied before this unit (ergo_qk_prep).
//
// Derived from the attention unit of the project's smaller chips. The module names below are that unit's, and its files
// aren't in this release. The arithmetic cells are, in ../copied/hardened. What changed, module by module:
//   qwen_attention_pair  2 query heads -> 8 (HQ); one position per step -> P positions per clock. Same
//                        three passes, same start/length rules (1..MAXCTX), same fault rule: any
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
//                        rounded to BF16. golden/attn_fx.py defines this order; P = 1 is the hardened unit's order.
//
// Simulation shortcut: heads >= CH are copies of the same datapath and
// are not computed (their outputs read zero). Their timing is identical by construction.
//
// Checks:
//   abort     It acts on this unit exactly as `clear` does: the run ends without an output,
//             every pipeline register is zeroed in that clock, and the score and exponential stores are swept
//             before start_ready returns (MAXCTX / P clocks). One clock of abort is enough. The K/V path raises
//             it when a record fails (ergo_kv_path at_abort).
//   L2        the three fault checks of qwen_softmax follow the hardened rules:
//             the distance stage's error flag (unless the distance is +infinity), the reciprocal divider's
//             invalid / divide-by-zero / overflow flags, and an exponential above 1.0. None can fire without
//             a hardware fault, so the golden model needs no rule for them.
//   L3        the sum rule is the hardened one and is right: a sum of exactly MAXCTX x 2^149 (MAXCTX exponentials
//             of 1.0; 2^164 at 32,768) is legal; golden/attn_fx.py has the same rule. The golden
//             model also has the RTL's rule for a non-finite AV sum.
//   L4        the running maximum is a pair tree over the P positions of a clock (same value as the hardened
//             sequential maximum: gt16 is a strict total order on finite BF16, +0 above -0), then one compare
//             with the running value.
//   L5        the stores hold nothing between runs: each group of scores is overwritten with zero in the clock
//             after pass 2 reads it, and each group of exponentials in the clock after pass 3 reads it (the
//             stores need one read and one write port, at different addresses in a clock). The sweep after
//             reset, clear or abort is the local ergo_kv_sweep_checked, and its two
//             erase-complete lines come out as erase_done[1:0] for the die's combined erase lines. The
//             read registers of both stores are zeroed with the pipelines.
//   L6        elaboration checks: P a power of two >= 2, MAXCTX a multiple of P, MAXCTX / P a power of two
//             >= 2, MAXCTX <= 1,048,576. The divider is started once per run (a start flag per head).
//   20-bit positions: length is 21 bits (1 .. MAXCTX, MAXCTX up to 1,048,576; the default is
//             131,072). The exact sum has 150 + log2(MAXCTX) bits and round_total's exponent runs to
//             log2(MAXCTX); at MAXCTX = 32,768 both are the hardened ones bit for bit. The largest legal sum is
//             MAXCTX exponentials of 1.0 = 2^(149 + log2 MAXCTX). The stores are MAXCTX / P words; their sweep
//             takes MAXCTX / P clocks, which SWEEP_BUDGET (the die's zeroize hold) must cover: the hardened
//             sweep stops elaboration if it does not (8,192 at the default with P = 16, inside 8,194).
module ergo_attention #(
    parameter int HQ     = 8,
    parameter int P      = 16,
    parameter int MAXCTX = 131072,                // store depth in positions: a power of two, <= 1,048,576
    parameter int CH     = 8,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter int SWEEP_BUDGET = 8194             // clocks the die holds a clear (qwen_zeroize_hold); the sweep needs MAXCTX / P
)(
    input  logic clk, rst_n, clear,
    input  logic                  abort,          // end the run without an output; stores swept before the next start
    input  logic                  start_valid,
    output logic                  start_ready,
    input  logic [20:0]           length,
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
    output logic [HQ*128-1:0]     out_parity,     // generated before the result flops
    output logic                  out_error,
    output logic [1:0]            erase_done,     // the store sweep is complete (two independent lines, ergo_kv_sweep_checked)
    output logic                  ctl_bad,
    output logic [3:0]            phase           // observation: the state
);
    localparam int MAXG = MAXCTX / P;
    localparam int GW   = $clog2(MAXG + 1);
    localparam int NB   = $clog2(MAXCTX);        // the largest sum is MAXCTX x 2^149 = 2^(149 + NB)
    localparam int TW   = 150 + NB;              // width of the exact sum
    localparam int LP   = $clog2(P);
    localparam int L_QK = 21;                     // k register 1 + dot 20
    localparam int L_EX = 14;                     // read 1 + read data register 1 + distance 3 (its register) + exp 9
    localparam int L_PR = 5;                      // read 1 + read data register 1 + mul 2 + narrow register 1
    localparam int L_AV = 2 + 2 * LP;             // product + tree over P

    typedef enum logic [3:0] {S_SCRUB, S_IDLE, S_QK, S_EXP, S_SUM, S_RECIP, S_PV, S_FIN, S_OUT} st_t;
    st_t st;
    wire [3:0] guard_st_n;
    assign phase = st;
    wire alive = rst_n && !clear && !abort;
    // L6: the stores are indexed by [GW-2:0] and the AV tree has log2(P) levels.
`ifndef SYNTHESIS
    if (P < 2 || (P & (P - 1)) != 0 || MAXCTX % P != 0 || MAXG < 2 || (MAXG & (MAXG - 1)) != 0 || MAXCTX > 1048576 || CH > HQ)
        begin : bad_parameters
            $fatal(1, "ergo_attention: P must be a power of two >= 2, MAXCTX a multiple of P with MAXCTX / P a power of two >= 2, MAXCTX <= 1048576, CH <= HQ");
        end
`endif

    logic [20:0] n;
    logic [GW-1:0] G, issued, landed;
    logic err;
    logic [HQ*2048-1:0] qreg;

    // ---------------- stores (P positions wide) and zeroize sweep ----------------
    logic [HQ*P*16-1:0] score_mem [0:MAXG-1];
    logic [HQ*P*33-1:0] exp_mem   [0:MAXG-1];     // each exponential in HardFloat's recoded form (33 bits), see e_wd
    logic          s_we, e_we, s_zero, e_zero;
    logic [GW-1:0] s_wa, e_wa, s_za, e_za;
    logic [HQ*P*16-1:0] s_wd;
    logic [HQ*P*33-1:0] e_wd;
    // The sweep (separate wipe history per line): one zero write per clock while the unit is not alive or is in S_SCRUB.
    wire sweep_write;
    wire [GW-2:0] sweep_address;
    ergo_kv_sweep_checked #(.DEPTH(MAXG), .BUDGET(SWEEP_BUDGET), .SCRUB(S_SCRUB)) store_sweep (
        .clk, .rst_n, .clear, .abort_a(abort), .abort_b(abort), .phase(st), .phase_n(guard_st_n),
        .sweep_write, .sweep_address, .erase_done);
    // One write port per store: the sweep first, then the pass that fills it, then the zero written behind the
    // pass that reads it (L5). The fill and the zero are in different states, so they never meet.
    always_ff @(posedge clk) begin
        if (sweep_write) begin
            score_mem[sweep_address] <= '0; exp_mem[sweep_address] <= '0;
        end else begin
            if (s_we) score_mem[s_wa[GW-2:0]] <= s_wd;
            else if (s_zero) score_mem[s_za[GW-2:0]] <= '0;
            if (e_we) exp_mem[e_wa[GW-2:0]] <= e_wd;
            else if (e_zero) exp_mem[e_za[GW-2:0]] <= '0;
        end
    end
`ifdef ERGO_ATTN_RESIDUE
    // Test-only observation (small MAXCTX builds): some word of a store is not zero.
    logic store_residue /*verilator public_flat_rd*/;
    always_comb begin
        store_residue = 1'b0;
        for (int g = 0; g < MAXG; g++) store_residue |= |score_mem[g] || |exp_mem[g];
    end
`endif

    // position-valid mask of group g
    function automatic logic [P-1:0] pmask(input logic [GW-1:0] g, input logic [20:0] len);
        for (int p = 0; p < P; p++) pmask[p] = (32'(g) * P + p) < 32'(len);
    endfunction
    // the hardened BF16 order: a > b ("score_greater"); +0 > -0
    function automatic logic gt16(input logic [15:0] a, input logic [15:0] b);
        if (a[15] != b[15]) return !a[15];
        return a[15] ? (a[14:0] < b[14:0]) : (a[14:0] > b[14:0]);
    endfunction
    // L4: the largest valid score of one clock's P positions, as a pair tree. {valid, score}; ties keep the left.
    function automatic logic [16:0] max_tree(input logic [P*16-1:0] s, input logic [P-1:0] m);
        logic [2*P*17-1:0] t;
        logic [16:0] a, b;
        t = '0;
        for (int p = 0; p < P; p++) t[17*(P+p) +: 17] = {m[p], s[16*p +: 16]};
        for (int i = P - 1; i >= 1; i--) begin
            a = t[17*(2*i) +: 17]; b = t[17*(2*i+1) +: 17];
            t[17*i +: 17] = !b[16] ? a : !a[16] ? b : gt16(b[15:0], a[15:0]) ? b : a;
        end
        return t[17 +: 17];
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
    (* keep = "true", dont_touch = "true" *) logic mx_any, mx_any_n;
    wire  qk_out = qk_v[L_QK-1];
    // the masks of the group leaving each pipeline, computed a clock ahead from the stage before it (it keeps the path n -> pmask -> the max tree -> mx short). n is set
    // in S_IDLE, L_QK and L_EX clocks before the first group leaves, and the g stages shift every clock.
    (* keep = "true", dont_touch = "true" *) logic [P-1:0] qk_mask, qk_mask_n;
    always_comb begin
        s_we = 0; s_wa = qk_g[L_QK-1]; s_wd = '0;
        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++) s_wd[16*(P*h+p) +: 16] = sc[h][p];
        if (st == S_QK && qk_out) s_we = 1;
    end
    // The group's maximum is registered (best_q) and taken into mx a clock later (the tree
    // and the compare with mx in one clock are a long path). The same updates in the same order, one clock
    // late: the last group's lands in S_EXP's first clock, before the first distance reads mx (ex_v[0] + 1).
    // A group enters only for g < ceil(n/P), so its first position g*P
    // exists even in the partial last group. The tree ORs leaf validity.
    logic [15:0] best_q [0:HQ-1];
`ifndef SYNTHESIS
    // Check the removed bit at the original point of use, a clock after
    // qk_out. These probes are absent from the hardware.
    logic [HQ-1:0] tree_valid_q;
    logic [P-1:0] tree_mask_q;
    always_ff @(posedge clk) begin
        if (st == S_QK && qk_out) tree_mask_q <= qk_mask;
        if (best_v) begin
            if (tree_valid_q !== '1 || (|tree_mask_q) !== 1'b1)
                $fatal(1, "empty score group at best_v");
`ifdef ERGO_ATTN_TRACE_MAX
            $display("MAX_VALID heads=%0d lanes=%0d", HQ, $countones(tree_mask_q));
`endif
        end
    end
`endif
    (* keep = "true", dont_touch = "true" *) logic best_v, best_v_n;
    wire best_d, best_n_d;
    ergo_kv_best_next #(.INV(0), .IDLE(S_IDLE), .QK(S_QK)) best_a (
        .alive, .qk_out, .phase, .value_d(best_d));
    ergo_kv_best_next #(.INV(1), .IDLE(S_IDLE), .QK(S_QK)) best_b (
        .alive, .qk_out, .phase, .value_d(best_n_d));
    always_ff @(posedge clk) best_v <= best_d;
    always_ff @(posedge clk) best_v_n <= best_n_d;
    wire mx_any_d, mx_any_n_d;
    ergo_kv_mx_any_next #(.INV(0), .IDLE(S_IDLE)) any_a (
        .rst_n, .clear, .abort, .phase_q(st), .any_q(mx_any), .best_q(best_v), .any_d(mx_any_d));
    ergo_kv_mx_any_next #(.INV(1), .IDLE(S_IDLE)) any_b (
        .rst_n, .clear, .abort, .phase_q(guard_st_n), .any_q(mx_any_n), .best_q(best_v_n), .any_d(mx_any_n_d));
    always_ff @(posedge clk) mx_any_n <= mx_any_n_d;
    always_ff @(posedge clk) mx_any <= mx_any_d;
    always_ff @(posedge clk) begin
        if (!alive || st == S_IDLE) begin
            for (int h = 0; h < HQ; h++) begin mx[h] <= '0; best_q[h] <= '0; end
        end else begin
            if (st == S_QK && qk_out)
                for (int h = 0; h < HQ; h++) begin
                    logic [P*16-1:0] row;
                    logic [16:0] candidate;
                    for (int p = 0; p < P; p++) row[16*p +: 16] = sc[h][p];
                    candidate = max_tree(row, qk_mask);
                    best_q[h] <= candidate[15:0];
`ifndef SYNTHESIS
                    tree_valid_q[h] <= candidate[16];
`endif
                end
            if (best_v) begin
                for (int h = 0; h < HQ; h++)
                    if (!mx_any || gt16(best_q[h], mx[h])) mx[h] <= best_q[h];
            end
        end
    end

    // ================= pass 2: exponentials and the exact sum =================
    logic [L_EX-1:0] ex_v;
    logic [GW-1:0]   ex_g [0:L_EX-1];
    logic [HQ*P*16-1:0] s_rd, s_rd2;
    // s_rd2 / e_rd2: one register after each store's read data (the store-read
    // timing): with score_mem and exp_mem as SRAM macros, s_rd and e_rd are the macros' output, whose clock-to-data
    // would sit in front of the distance add (s_rd -> ergo_attn_exp1)
    // and the multiplier (e_rd -> scale). One clock more in pass 2 and in pass 3; the same values.
    always_ff @(posedge clk) begin
        if (!alive) ex_v <= '0;
        else ex_v <= {ex_v[L_EX-2:0], st == S_EXP && issued < G};
        ex_g[0] <= issued;
        for (int i = 1; i < L_EX; i++) ex_g[i] <= ex_g[i-1];
        if (!alive) s_rd <= '0; else s_rd <= score_mem[issued[GW-2:0]];
        if (!alive) s_rd2 <= '0; else s_rd2 <= s_rd;
    end
    assign s_zero = ex_v[0];                      // L5: the group read into s_rd in the last clock
    assign s_za = ex_g[0];
    logic [31:0] ex [0:HQ-1][0:P-1];
    logic [P-1:0] ex_err [0:HQ-1];
    logic [P-1:0] dist_bad [0:HQ-1];              // L2: qwen_softmax's distance fault (valid with ex_v[4])
    for (genvar h = 0; h < HQ; h++) begin : ex_heads
        wire [32:0] max_rec;
        fNToRecFN #(8, 24) dmax (.in({mx[h], 16'b0}), .out(max_rec));
        for (genvar p = 0; p < P; p++) begin : ex_pos
            if (h < CH) begin : c
                ergo_attn_exp1 #(.EXP_ROM_FILE(EXP_ROM_FILE)) e (.clk, .rst_n, .zero(!alive), .max_rec,
                    .s(s_rd2[16*(P*h+p) +: 16]), .in_valid(ex_v[4]), .ex(ex[h][p]), .ex_err(ex_err[h][p]),
                    .dist_bad(dist_bad[h][p]));
            end else begin : z
                assign ex[h][p] = '0; assign ex_err[h][p] = 1'b0; assign dist_bad[h][p] = 1'b0;
            end
        end
    end
    wire ex_out = ex_v[L_EX-1];
    (* keep = "true", dont_touch = "true" *) logic [P-1:0] ex_mask, ex_mask_n;
    wire [20:0] guard_n_n;
    wire [P-1:0] qk_d, qk_n_d, ex_d, ex_n_d;
    ergo_kv_masks_next #(.P(P), .GW(GW), .INV(0)) masks_a (
        .qk_group(qk_g[L_QK-2]), .ex_group(ex_g[L_EX-2]), .count(n),
        .score(qk_d), .exponent(ex_d));
    ergo_kv_masks_next #(.P(P), .GW(GW), .INV(1)) masks_b (
        .qk_group(qk_g[L_QK-2]), .ex_group(ex_g[L_EX-2]), .count(guard_n_n),
        .score(qk_n_d), .exponent(ex_n_d));
    always_ff @(posedge clk) qk_mask_n <= qk_n_d;
    always_ff @(posedge clk) qk_mask <= qk_d;
    always_ff @(posedge clk) ex_mask_n <= ex_n_d;
    always_ff @(posedge clk) ex_mask <= ex_d;
    // The exact sum, in units of 2^-149: n exponentials of at most 1.0 (2^149) need 150 + log2(MAXCTX) bits. At
    // MAXCTX = 32,768 this is qwen_softmax's 165-bit sum; a deeper build has the same sum with more bits on top.
    logic [TW-1:0] total [0:HQ-1];
    function automatic logic [TW-1:0] expint(input logic [31:0] x);
        return x[30:23] == 0 ? TW'(x[22:0]) : (TW'({1'b1, x[22:0]}) << (x[30:23] - 8'd1));
    endfunction
    // The store keeps each exponential recoded (fNToRecFN at the write), so pass 3 reads the multiplier's operand
    // directly: the read register e_rd -> fNToRecFN -> qwen_fp32_mul_stage's input logic was
    // a long path (the store read). The same values: a masked position stores
    // recoded +0 (all zeros), and fNToRecFN is exact.
    logic [32:0] ex_rec [0:HQ-1][0:P-1];
    for (genvar h = 0; h < HQ; h++) begin : ex_rc
        for (genvar p = 0; p < P; p++) begin : p_
            fNToRecFN #(8, 24) ewr (.in(ex[h][p]), .out(ex_rec[h][p]));
        end
    end
    always_comb begin
        e_we = st == S_EXP && ex_out; e_wa = ex_g[L_EX-1]; e_wd = '0;
        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++)
            e_wd[33*(P*h+p) +: 33] = ex_mask[p] ? ex_rec[h][p] : 33'b0;
    end
    // Pipelined: the sum of a group's P terms doesn't fit in one clock at P = 16. Level 0 registers each position's term (0 where masked), levels 1 .. LV add pairs,
    // and the total takes level LV's one sum. Integer addition is exact, so the order does not change the total.
    // S_SUM waits until no group is in the levels (sum_v == 0): LV + 1 more clocks per run. The levels hold zeros
    // again LV + 1 clocks after the last group (level 0 is written with 0 when no group comes).
    localparam int LV = $clog2(P);
    logic [TW-1:0] lvl [0:HQ-1][0:LV][0:P-1];     // level l uses entries 0 .. (P >> l) - 1
    logic [LV:0]   sum_v;
    always_ff @(posedge clk) begin
        if (!alive || st == S_IDLE) begin
            sum_v <= '0;
            for (int h = 0; h < HQ; h++) begin
                total[h] <= '0;
                for (int l = 0; l <= LV; l++) for (int p = 0; p < P; p++) lvl[h][l][p] <= '0;
            end
        end else begin
            sum_v[0] <= st == S_EXP && ex_out;
            for (int l = 1; l <= LV; l++) sum_v[l] <= sum_v[l-1];
            for (int h = 0; h < HQ; h++) begin
                for (int p = 0; p < P; p++)
                    lvl[h][0][p] <= (st == S_EXP && ex_out && ex_mask[p]) ? expint(ex[h][p]) : '0;
                for (int l = 1; l <= LV; l++) for (int p = 0; p < (P >> l); p++)
                    lvl[h][l][p] <= lvl[h][l-1][2*p] + lvl[h][l-1][2*p+1];
                // Bubbles enter level 0 as zeros. sum_v only times the drain.
                total[h] <= total[h] + lvl[h][LV][0];
            end
        end
    end

    // ================= reciprocal of the rounded sum =================
    // qwen_softmax's round_total (round to nearest even, once), with the exponent range 0 .. NB instead of
    // 0 .. 15: the same function at MAXCTX = 32,768 (NB = 15, a 165-bit sum).
    function automatic logic [31:0] round_total(input logic [TW-1:0] t);
        logic [4:0] exponent;
        logic [TW-1:0] shifted;
        logic [24:0] window, rounded;
        logic sticky;
        logic [7:0] biased;
        exponent = 0;
        for (int i = 0; i <= NB; i++) if (t[149+i]) exponent = 5'(i);
        shifted = t >> (8'd125 + {3'b0, exponent}); window = shifted[24:0];
        shifted = t << (8'(TW - 125) - {3'b0, exponent}); sticky = |shifted;
        rounded = {1'b0, window[24:1]} + {{24{1'b0}}, (window[0] && (sticky || window[1]))};
        biased = 8'd127 + {3'b0, exponent} + {7'b0, rounded[24]};
        return {1'b0, biased, (rounded[24] ? rounded[23:1] : rounded[22:0])};
    endfunction
    logic [31:0] den [0:HQ-1];
    logic [32:0] inv [0:HQ-1];
    logic [HQ-1:0] div_rdy, div_vld, inv_ok, div_sent, div_bad, div_ctl_bad;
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
            // The divider answers a fixed LAT clocks after entry,
            // whatever den is (the bare divider takes 24 or 25 here, by skipCycle2). See ergo_div_ct below.
            ergo_div_ct #(8, 24) div (.nReset(div_rst_n_q), .clock(clk),
                .inReady(div_rdy[h]), .inValid(st == S_RECIP && !div_sent[h] && alive),
                .a(one_rec), .b(den_rec), .outValid(div_vld[h]), .out(quo), .exceptionFlags(fl));
            assign sq = 1'b0;
            // A = 1, B = round_total (biased exponent 127..148). Neither a special
            // operand nor a zero reciprocal is possible in an active head.
            assign div_ctl_bad[h] = (st == S_RECIP && div_vld[h] && !inv_ok[h] && fl[4]) ||
                                    (st == S_PV && inv[h][32:30] == 0);
            // L2: qwen_softmax faults on the divider's invalid, divide-by-zero and overflow flags.
            assign div_bad[h] = st == S_RECIP && div_vld[h] && !inv_ok[h] && |fl[4:2];
            always_ff @(posedge clk)
                if (!alive || st == S_IDLE) begin inv[h] <= '0; inv_ok[h] <= 0; div_sent[h] <= 0; end
                else begin
                    if (st == S_RECIP && div_rdy[h] && !div_sent[h]) div_sent[h] <= 1;      // L6: one start per run
                    if (st == S_RECIP && div_vld[h] && !inv_ok[h]) begin inv[h] <= quo; inv_ok[h] <= 1; end
                end
            wire unused = ^{fl[1:0], sq};
        end else begin : z
            assign div_ctl_bad[h] = 1'b0;
            assign div_rdy[h] = 1'b1; assign div_vld[h] = 1'b0; assign div_bad[h] = 1'b0;
            always_ff @(posedge clk) begin inv[h] <= '0; inv_ok[h] <= 1; div_sent[h] <= 1; end
        end
    end

    // ================= pass 3: probabilities and the AV sum =================
    assign v_ready = alive && st == S_PV && issued < G;
    wire v_take = v_valid && v_ready;
    logic [L_PR-1:0] pr_v;
    logic [GW-1:0]   pr_g [0:L_PR-1];
    logic [HQ*P*33-1:0] e_rd, e_rd2;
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
        if (!alive) e_rd <= '0; else e_rd <= exp_mem[issued[GW-2:0]];
        if (!alive) e_rd2 <= '0; else e_rd2 <= e_rd;
    end
    assign e_zero = pr_v[0];                      // L5: the group read into e_rd in the last clock
    assign e_za = pr_g[0];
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
                wire [32:0] e_rec, prod;   // e_rec: stored recoded (e_wd)
                wire [16:0] pb_rec;
                wire [15:0] pb;
                wire [4:0] fl;
                wire perr_m;
                assign e_rec = e_rd2[33*(P*h+p) +: 33];
                qwen_fp32_mul_stage scale (.clk, .advance(1'b1), .zero(!alive), .a(e_rec), .b(inv_h),
                                           .in_error(1'b0), .result(prod), .out_error(perr_m));
                recFNToRecFN #(8, 24, 8, 8) nar (.control(1'b1), .in(prod), .roundingMode(3'b000), .out(pb_rec),
                                                .exceptionFlags(fl));
                recFNToFN #(8, 8) enc (.in(pb_rec), .out(pb));
                always_ff @(posedge clk)
                    if (!alive) begin prob[p] <= '0; perr[p] <= 0; end
                    else begin prob[p] <= pb; perr[p] <= perr_m || |fl[4:2] || pb > 16'h3f80; end
            end
            // per coordinate: P products, adjacent-pair tree, accumulators (ergo_attn_av_head: 128 ergo_attn_av_coord)
            logic [P*16-1:0] prob_bus;
            for (genvar p = 0; p < P; p++) assign prob_bus[16*p +: 16] = prob[p];
            ergo_attn_av_head #(.P(P)) av (.clk, .zero(!alive), .idle(st == S_IDLE), .pv(st == S_PV), .fin(st == S_FIN),
                .fin_latch(st == S_FIN && fin_cnt == 3'd3), .acc_v, .acc_par, .tree_par, .prob(prob_bus), .v(vs[L_PR-1]),
                .o_q(res[2048*h +: 2048]), .parity_q(out_parity[128*h +: 128]), .derr(fin_err[h]));
            always_ff @(posedge clk)
                if (!alive || st == S_IDLE) pv_err[h] <= 0;
                else if (st == S_PV && pr_v[L_PR-1]) pv_err[h] <= pv_err[h] | |perr;
        end else begin : z
            assign res[2048*h +: 2048] = '0;
            assign out_parity[128*h +: 128] = '0;
            assign pv_err[h] = 1'b0; assign fin_err[h] = 1'b0;
        end
    end

    // ================= control =================
    assign start_ready = alive && st == S_IDLE;
    assign out_valid = alive && st == S_OUT;
    wire r14_bad;
    wire erased_a, sum_done_a, recip_done_a, erased_b, sum_done_b, recip_done_b;
    ergo_kv_phase_done #(.LV(LV), .HQ(HQ), .SECOND(0)) done_a (
        .erase_done, .sum_v, .inv_ok, .erased(erased_a), .sum_done(sum_done_a), .recip_done(recip_done_a));
    ergo_kv_phase_done #(.LV(LV), .HQ(HQ), .SECOND(1)) done_b (
        .erase_done, .sum_v, .inv_ok, .erased(erased_b), .sum_done(sum_done_b), .recip_done(recip_done_b));
    ergo_kv_attn_guard_state #(.P(P), .MAXCTX(MAXCTX)) ctl_guard (
        .clk, .alive, .erased(erased_b), .start_valid, .length, .k_take, .qk_out, .ex_out,
        .sum_done(sum_done_b), .recip_done(recip_done_b), .v_take, .acc_v, .out_ready,
        .phase, .n, .G, .issued, .landed, .fin_cnt, .bad(r14_bad), .length_n(guard_n_n), .phase_n(guard_st_n));
    // R14 group identity at the score, exponential, erase and accumulator uses.
    assign ctl_bad = r14_bad || (alive && (
        (qk_out && (qk_g[L_QK-1] != landed || qk_mask != ~qk_mask_n)) ||
        (ex_out && (ex_g[L_EX-1] != landed || ex_mask != ~ex_mask_n)) ||
        (pr_v[0] && pr_g[0] != issued - 1'b1) ||
        (ex_v[0] && ex_g[0] != issued - 1'b1) ||
        (acc_v && acc_par != landed[0]) ||
        mx_any == mx_any_n || best_v == best_v_n || |div_ctl_bad));
    assign out_data = (err || ctl_bad) ? '0 : res;
    assign out_error = err || ctl_bad;
    always_ff @(posedge clk) begin
        if (!alive) begin
            st <= S_SCRUB; n <= 0; G <= 0; issued <= 0; landed <= 0; err <= 0; qreg <= '0;
            fin_cnt <= 0;
            for (int h = 0; h < HQ; h++) den[h] <= '0;
        end else begin
            case (st)
                S_SCRUB: if (erased_a) st <= S_IDLE;       // both lines: every word of both stores was written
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
                    // L2: the distance fault of qwen_softmax, for the positions that exist
                    if (ex_v[4]) for (int h = 0; h < HQ; h++) if (|(dist_bad[h] & pmask(ex_g[4], n))) err <= 1;
                    if (ex_out) begin
                        landed <= landed + 1;
                        for (int h = 0; h < HQ; h++) if (|(ex_err[h] & ex_mask)) err <= 1;
                        // L2: no exponential is above 1.0
                        for (int h = 0; h < HQ; h++) for (int p = 0; p < P; p++)
                            if (ex_mask[p] && ex[h][p] > 32'h3f800000) err <= 1;
                        if (landed + 1 == G) begin st <= S_SUM; issued <= 0; landed <= 0; end
                    end
                end
                S_SUM: if (sum_done_a) begin     // the last group has reached the total
                    for (int h = 0; h < CH; h++) begin
                        den[h] <= round_total(total[h]);
                        if (total[h][TW-1:149] == 0 || (total[h][TW-1] && |total[h][TW-2:0])) err <= 1;
                    end
                    st <= S_RECIP;
                end
                S_RECIP: begin
                    if (|div_bad) err <= 1;
                    if (recip_done_a) st <= S_PV;
                end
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

// The two mask instances take the same group indices and separate
// representations of the accepted request length.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_masks_next #(parameter int P = 16, GW = 14, parameter bit INV = 0) (
    input logic [GW-1:0] qk_group, ex_group,
    input logic [20:0] count,
    output logic [P-1:0] score, exponent
);
    wire [20:0] len = INV ? ~count : count;
    for (genvar p = 0; p < P; p++) begin : lanes
        assign score[p] = INV ^ ((32'(qk_group) * P + p) < 32'(len));
        assign exponent[p] = INV ^ ((32'(ex_group) * P + p) < 32'(len));
    end
endmodule

(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_best_next #(
    parameter bit INV = 0,
    parameter logic [3:0] IDLE = 4'd1, QK = 4'd2
) (
    input logic alive, qk_out,
    input logic [3:0] phase,
    output logic value_d
);
    always_comb begin
        if (!alive || phase == IDLE) value_d = INV;
        else value_d = INV ^ (phase == QK && qk_out);
    end
endmodule

// Each copy reduces the original vectors inside the kept boundary.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_phase_done #(parameter int LV=4, HQ=8, parameter bit SECOND=0) (
    input logic [1:0] erase_done,
    input logic [LV:0] sum_v,
    input logic [HQ-1:0] inv_ok,
    output logic erased, sum_done, recip_done
);
    assign erased = SECOND ? !(|(~erase_done)) : &erase_done;
    assign sum_done = SECOND ? !(|sum_v) : sum_v == '0;
    assign recip_done = SECOND ? !(|(~inv_ok)) : &inv_ok;
endmodule

(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_mx_any_next #(parameter bit INV=0, parameter logic [3:0] IDLE=4'd1) (
    input logic rst_n, clear, abort,
    input logic [3:0] phase_q,
    input logic any_q, best_q,
    output logic any_d
);
    wire [3:0] phase = INV ? ~phase_q : phase_q;
    always_comb begin
        any_d = any_q;
        if (!rst_n || clear || abort || phase == IDLE) any_d = INV;
        else if (best_q != INV) any_d = !INV;
    end
endmodule

// The two histories use their own phase and request, including on abort.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_wiping #(parameter bit INV=0, parameter logic [3:0] SCRUB=4'd0) (
    input logic clk, rst_n, clear, abort,
    input logic [3:0] phase_q,
    output logic wipe, wiping
);
    wire [3:0] phase = INV ? ~phase_q : phase_q;
    assign wipe = !rst_n || clear || abort || phase == SCRUB;
    (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk)
        wiping <= rst_n && wipe;
endmodule

// Attention-local copy of qwen_zeroize_sweep_checked. The address
// generator follows A. Each completion line starts from its own request
// and credits only writes observed at the shared store port.
module ergo_kv_sweep_checked #(parameter int DEPTH=2, BUDGET=4096, parameter logic [3:0] SCRUB=4'd0)(
    input logic clk, rst_n, clear, abort_a, abort_b,
    input logic [3:0] phase, phase_n,
    output logic sweep_write,
    output logic [(DEPTH>1 ? $clog2(DEPTH) : 1)-1:0] sweep_address,
    output logic [1:0] erase_done
);
    localparam int AW=DEPTH>1 ? $clog2(DEPTH) : 1;
    localparam int RW=$clog2(DEPTH+1);
    wire wipe_a, wipe_b;
    qwen_zeroize_sweep #(.DEPTH(DEPTH),.BUDGET(BUDGET)) sweep(.clk,.wipe(wipe_a),.sweep_write,.sweep_address);
    // coverage line
    (* keep = "true", dont_touch = "true" *) logic wiping_a;
    (* keep = "true", dont_touch = "true" *) logic [RW-1:0] run_a, run_a_next;
    logic [AW-1:0] last_a;
    wire start_a=!rst_n || (wipe_a && !wiping_a);
    wire in_order=sweep_address==((last_a>=AW'(DEPTH-1)) ? AW'(0) : last_a+1'b1);
    always_comb
        if(start_a) run_a_next=RW'(sweep_write);
        else if(!sweep_write) run_a_next=run_a;
        else if(!in_order) run_a_next=RW'(1);
        else run_a_next=(run_a==RW'(DEPTH)) ? run_a : run_a+1'b1;
    // count line
    (* keep = "true", dont_touch = "true" *) logic wiping_b;
    (* keep = "true", dont_touch = "true" *) logic [RW-1:0] count_b, count_b_next;
    wire start_b=!rst_n || (wipe_b && !wiping_b);
    always_comb
        if(start_b) count_b_next=RW'(sweep_write);
        else count_b_next=(count_b==RW'(DEPTH)) ? count_b : count_b+RW'(sweep_write);
    ergo_kv_wiping #(.INV(0), .SCRUB(SCRUB)) coverage_history (
        .clk, .rst_n, .clear, .abort(abort_a), .phase_q(phase), .wipe(wipe_a), .wiping(wiping_a));
    ergo_kv_wiping #(.INV(1), .SCRUB(SCRUB)) count_history (
        .clk, .rst_n, .clear, .abort(abort_b), .phase_q(phase_n), .wipe(wipe_b), .wiping(wiping_b));
    always_ff @(posedge clk) begin
        run_a<=run_a_next; count_b<=count_b_next;
        if(sweep_write) last_a<=sweep_address;
        erase_done <= {rst_n && count_b_next == RW'(DEPTH),
                       rst_n && run_a_next == RW'(DEPTH)};
    end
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

// One (head, position) exponential of pass 2: FP32 distance = max - score, then the hardened qwen_exp_negative.
// The arithmetic of qwen_softmax, unchanged. dist_bad is its distance fault (valid three clocks after s).
// The distance is registered between its add stage and the exponential (a shorter
// path at the cost of one clock; the same values).
module ergo_attn_exp1 #(parameter EXP_ROM_FILE = "softmax-exp2.hex") (
    input  logic clk, rst_n, zero,
    input  logic [32:0] max_rec,
    input  logic [15:0] s,
    input  logic in_valid,
    output logic [31:0] ex,
    output logic ex_err, dist_bad
);
    wire [32:0] neg_rec, dist_rec;
    wire [31:0] dist_bits;
    wire dist_err, e_rdy, e_vld;
    fNToRecFN #(8, 24) dneg (.in({!s[15], s[14:0], 16'b0}), .out(neg_rec));
    qwen_fp32_add_stage distance (.clk, .advance(1'b1), .zero, .a(max_rec), .b(neg_rec),
                                  .in_error(1'b0), .result(dist_rec), .out_error(dist_err));
    recFNToFN #(8, 24) edist (.in(dist_rec), .out(dist_bits));
    logic [31:0] dist_q;
    logic dist_err_q;
    always_ff @(posedge clk) begin
        if (!rst_n || zero) begin dist_q <= '0; dist_err_q <= 1'b0; end
        else begin dist_q <= dist_bits; dist_err_q <= dist_err; end
    end
    qwen_exp_negative #(.ROM_FILE(EXP_ROM_FILE)) e (.clk, .rst_n, .clear(zero),
        .in_valid, .in_ready(e_rdy), .distance(dist_q), .out_valid(e_vld), .out_ready(1'b1),
        .result(ex), .out_error(ex_err));
    assign dist_bad = dist_err_q && dist_q != 32'h7f800000;
    wire unused = ^{e_rdy, e_vld};
endmodule

// One head of pass 3: its 128 output coordinates, each an ergo_attn_av_coord on that coordinate of the P value
// rows of the clock. Hierarchy only: a simulator builds one head once and the top wires 8 of them,
// instead of 8 x 128 coordinate cells with P slices each (the top of a P = 16, eight-head build did not get
// through Verilator's scoping pass in 40 minutes when the coordinates were wired there).
module ergo_attn_av_head #(parameter int P = 16) (
    input  logic clk, zero,
    input  logic idle, pv, fin, fin_latch,       // the parent's state: S_IDLE, S_PV, S_FIN, and S_FIN with fin_cnt == 3
    input  logic acc_v, acc_par, tree_par,
    input  logic [P*16-1:0] prob,                // BF16 probabilities of the P positions
    input  logic [P*2048-1:0] v,                 // the P value rows
    output logic [2047:0] o_q,
    output logic [127:0] parity_q,
    output logic derr
);
    logic [127:0] de;
    for (genvar d = 0; d < 128; d++) begin : coord
        logic [P*16-1:0] v_bus;
        for (genvar p = 0; p < P; p++) assign v_bus[16*p +: 16] = v[2048*p + 16*d +: 16];
        ergo_attn_av_coord #(.P(P)) c (.clk, .zero, .idle, .pv, .fin, .fin_latch, .acc_v, .acc_par, .tree_par,
                                       .prob, .v(v_bus), .o_q(o_q[16*d +: 16]), .parity_q(parity_q[d]), .derr(de[d]));
    end
    assign derr = |de;
endmodule

// One output coordinate of one head in pass 3: the P products FP32(p x v) of a clock, their adjacent-pair
// tree, the two accumulators (group parity; forwarding covers back-to-back groups of one parity), the final
// add of the two and the BF16 rounding. A module of its own so that a simulator can
// build it once (it is instantiated 8 x 128 times).
module ergo_attn_av_coord #(parameter int P = 16) (
    input  logic clk, zero,
    input  logic idle, pv, fin, fin_latch,       // the parent's state: S_IDLE, S_PV, S_FIN, and S_FIN with fin_cnt == 3
    input  logic acc_v, acc_par, tree_par,
    input  logic [P*16-1:0] prob, v,              // BF16 probabilities and this coordinate of the P value rows
    output logic [15:0] o_q,
    output logic parity_q,
    output logic derr
);
    wire [32:0] t [1:2*P-1];
    wire        te [1:2*P-1];
    for (genvar p = 0; p < P; p++) begin : prods
        wire [32:0] pr_rec, v_rec;
        fNToRecFN #(8, 24) dp (.in({prob[16*p +: 16], 16'b0}), .out(pr_rec));
        fNToRecFN #(8, 24) dv (.in({v[16*p +: 16], 16'b0}), .out(v_rec));
        qwen_fp32_mul_stage m (.clk, .advance(1'b1), .zero, .a(pr_rec), .b(v_rec), .in_error(1'b0),
                               .result(t[P+p]), .out_error(te[P+p]));
    end
    for (genvar i = 1; i < P; i++) begin : tree
        qwen_fp32_add_stage a (.clk, .advance(1'b1), .zero, .a(t[2*i]), .b(t[2*i+1]),
                               .in_error(te[2*i] || te[2*i+1]), .result(t[i]), .out_error(te[i]));
    end
    logic [32:0] acc0, acc1;
    wire  [32:0] sum;
    wire         sum_e;
    wire  [32:0] acc_in = (acc_v && acc_par == tree_par) ? sum : (tree_par ? acc1 : acc0);
    wire  [32:0] fa = fin ? acc0 : acc_in;
    wire  [32:0] fb = fin ? acc1 : t[1];
    qwen_fp32_add_stage acc_add (.clk, .advance(1'b1), .zero, .a(fa), .b(fb),
                                 .in_error(te[1]), .result(sum), .out_error(sum_e));
    wire [16:0] o_rec;
    wire [15:0] o;
    wire [4:0] ofl;
    recFNToRecFN #(8, 24, 8, 8) onar (.control(1'b1), .in(sum), .roundingMode(3'b000), .out(o_rec),
                                     .exceptionFlags(ofl));
    recFNToFN #(8, 8) oenc (.in(o_rec), .out(o));
    // Carry the original parity through both registers to the consumer.
    always_ff @(posedge clk)
        if (zero || idle) parity_q <= 1'b0;
        else if (fin_latch) parity_q <= ^o;
    always_ff @(posedge clk) begin
        if (zero || idle) begin acc0 <= '0; acc1 <= '0; derr <= 0; o_q <= '0; end
        else if (pv && acc_v) begin
            if (acc_par) acc1 <= sum; else acc0 <= sum;
            derr <= derr | sum_e;
        end else if (fin_latch) begin
            o_q <= o; derr <= derr | sum_e | |ofl[4:2];
        end
    end
    wire unused = ^ofl[1:0];
endmodule


// ergo_div_ct: constant-latency division (the answer time must not depend on the operands).
//
// HardFloat's divSqrtRecFN_small (../copied/hardened, unchanged) takes a number of clocks that depends on its
// operands: a normal divide takes sigWidth or sigWidth + 1 by the remainder (skipCycle2), and NaN, infinity and
// zero cases finish at once. In ergo_attention that is 1.0 / the softmax total, so without this wrapper the run's clock count
// would show about one clock per divide. This wrapper leaves the divider's text alone and fixes the answer
// clock instead: every operation answers exactly LAT = sigWidth + 1 clocks after the clock it enters (counted
// as tb_div_ct.sv counts them), which is the divider's longest case. Take the result and flags when it answers.
// An answer before LAT-1 also raises invalid (only special operands can finish that early on a healthy core).
// The attention unit only supplies positive normal operands. inReady is low from entry until
// the answer clock, and high in it (back to back). If the divider has not answered by then (impossible without a fault), the wrapper still
// answers in the LAT clock, with the invalid flag set, so ergo_attention's L2 rule faults the run.
// Division only, round to nearest even, control 1 (what ergo_attention uses). Synchronous reset; captured
// result and flags are zeroed while nReset is low (the divider's own zeroize, Z35, clears its operands).
module ergo_div_ct #(parameter int EXPW = 8, parameter int SIGW = 24) (
    input  logic nReset,
    input  logic clock,
    output logic inReady,
    input  logic inValid,
    input  logic [EXPW+SIGW:0] a,
    input  logic [EXPW+SIGW:0] b,
    output logic outValid,
    output logic [EXPW+SIGW:0] out,
    output logic [4:0] exceptionFlags
);
    localparam int LAT = SIGW + 1;
    localparam int HW = $clog2(LAT + 2);
    logic c_rdy, c_vld, c_sq, got;
    logic [EXPW+SIGW:0] c_out, q_out;
    logic [4:0] c_fl, q_fl;
    logic [HW-1:0] hold;
    assign inReady = c_rdy && hold <= HW'(1);          // the answer clock may take the next entry
    wire entering = inReady && inValid;
    divSqrtRecFN_small #(EXPW, SIGW, 0) core (.nReset(nReset), .clock(clock), .control(1'b1),
        .inReady(c_rdy), .inValid(inValid && hold <= HW'(1)), .sqrtOp(1'b0), .a(a), .b(b), .roundingMode(3'b000),
        .outValid(c_vld), .sqrtOpOut(c_sq), .out(c_out), .exceptionFlags(c_fl));
    always_ff @(posedge clock)
        if (!nReset) begin hold <= '0; got <= 1'b0; q_out <= '0; q_fl <= '0; end
        else begin
            if (entering) begin hold <= HW'(LAT + 1); got <= 1'b0; end
            else if (hold != '0) hold <= hold - 1'b1;
            if (c_vld && hold > HW'(1) && !got) begin
                got <= 1'b1; q_out <= c_out;
                q_fl <= c_fl | {hold > HW'(2), 4'b0};
            end
        end
    assign outValid = hold == HW'(1);
    assign out = got ? q_out : c_out;
    assign exceptionFlags = got ? q_fl : (c_vld ? c_fl : 5'b10000);
    wire unused = c_sq;
endmodule
