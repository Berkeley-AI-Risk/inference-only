// RoPE angle unit (issues revision 2, revision 3). Revision 3 of the file (worker the design team): revision 2's
// arithmetic with every step cut to one short operation per clock, a 20-bit position, and (parent's
// comments on revision 3 of 2026-12-05 19:25Z and 19:45Z) the RELEASED code's rule: the 64 float32 inverse
// frequencies of torch in the ROM, and float32 cos and sin out (no rounding to BF16).
// Revision 2 did the float64 product and its rounding in one clock, a 154-bit add with a shifted
// operand per multiplier step, and negate + leading-one + shift + two roundings in the output clock
// (3,446 ps longest path; and synth's built-in `abc -fast` pass did not finish on it, which is why
// revision 2 has no timing for it).
//
// For one position, computes Ergo's 64 interleaved-RoPE pairs (theta = 1e6, head dim 128) as the
// released code gets them (analysis/trillion-scale/e2d/attn_released.py, rule "released"):
//   cos_j, sin_j = float32(cos / sin(float64(pos) * float64(inv32_j)))
// with no table of positions. The unit is DEFINED by golden/rope_fx.py's rope_pairs32 (bit for bit);
// that model against numpy: results/*-r3-vec-rope. Per pair:
//   S_ROM  the frequency's significand M_j and exponent E_j from the ROM (float64(inv32_j): 24
//          significant bits, the low 29 of the 53 are zero and synthesis removes them).
//   S_PM1, S_PM2  pos * M_j (20 x 53 bits): carry-save rows, then one 73-bit add.
//   S_N1 .. S_N3  the product as a 53-bit significand and an exponent, ang = A * 2^ea (leading one |
//          shift | round: the rounding of a float64 multiply, which never rounds a 20 x 24-bit product).
//   S_MUL  A * round(2^100 / 2pi), one bit of A per clock (53 clocks): a 102-bit add into a
//          right-shifting accumulator.
//   S_PH   phase = 64 fraction bits of ang / 2pi (a right shift of the product by 36 - ea).
//   S_COR  quadrant from the top 2 bits; 62 CORDIC iterations in turns (x, y: 64 fraction bits,
//          truncating arithmetic shifts), two clocks each (shift and invert the operands to subtract | add).
//   S_Q    magnitude and sign of the quadrant's cos and sin.
//   S_RR   moe_nrm_round (rtl/moe_elem.sv): each once to float32 (ties to even); S_WR writes pair j
//          (float32 cos and sin; a zero is +0).
// 188 clocks per pair, 12,032 per position. As built (ergo_vec.sv), the unit starts when the token's
// embedding arrives and layer 0's Q/K step waits for rope_ok: about 8.7 k clocks per token are on the
// token's path (the design review review), not in its shadow. The next token's position is known a whole token
// ahead, so starting its table after the current token's last RoPE use would hide it (not built; one
// unit per die; at B > 1 one table of 64 pairs per user, 4 Kbit each).
// Needs rtl/moe_elem.sv (moe_fp_pkg, moe_mulcs, moe_msb, moe_nrm_round) in the same compile.
// Zeroize (review C9 / M-T6): every register of the state machine clears on !rst_n; the two rounders'
// pipelines follow in LAT_NRM = 3 clocks: nothing derived from a position is left after 4 clocks of
// rst_n low. Test: sim/tb_zeroize.cpp.
module ergo_rope_angle (
    input  logic        clk, rst_n,
    input  logic        start,
    input  logic [19:0] pos,                 // absolute position, up to 1,048,575 (revision 3: 20-bit position field)
    output logic        busy, done,
    output logic        we,
    output logic [5:0]  widx,
    output logic [31:0] wcos, wsin           // float32
);
    import moe_fp_pkg::*;
`include "ergo_rope_consts.svh"
    typedef enum logic [3:0] {S_IDLE, S_ROM, S_PM1, S_PM2, S_N1, S_N2, S_N3, S_MUL, S_PH, S_COR, S_Q, S_RR, S_WR} st_t;
    st_t st;
    logic [19:0] p_r;
    logic [5:0]  j;
    logic [52:0] mj_q;
    logic signed [8:0] ej_q, ea;                 // E_j is -72 .. -52; ea = E_j + (0 .. 21)
    logic [72:0] ps_q, pc_q, pm_q;
    logic [7:0]  n1_q;
    logic        nz1_q;
    logic [4:0]  sh_q;
    logic [52:0] qs_q;
    logic [20:0] rem_q, half_q;
    logic [52:0] A;
    logic [101:0] acc;                           // the product's upper part; {acc, lo} = A * ROPE_INV2PI after 53 steps
    logic [52:0] lo;
    logic [5:0]  mi;
    logic signed [9:0] r_q;
    logic [63:0] ph_q;
    logic signed [66:0] x, y, xs_q, ys_q;        // xs_q, ys_q, t_q: the shifted operand, inverted when it is subtracted
    logic signed [65:0] z, t_q;
    logic        dn_q;                           // the iteration's direction: z < 0 (x + ys, y - xs, z + t)
    logic [1:0]  quad;
    logic        zero_ph, cph;
    logic [5:0]  it;
    logic [1:0]  rr;
    logic [66:0] cm_q, sm_q;                     // |cos|, |sin| (64 fraction bits)
    logic        cg_q, sg_q;

    // pos * M_j
    wire [72:0] ps_c, pc_c;
    moe_mulcs #(.AW(53), .BW(20)) pmul (.a(mj_q), .b(p_r), .s(ps_c), .c(pc_c));
    wire [7:0] n1_c;
    wire nz1_c;
    moe_msb #(.W(73)) lead (.x(pm_q), .n(n1_c), .nz(nz1_c));

    // the float64 rounding of the product: more than 53 bits -> drop sh bits, nearest even
    wire [4:0]  sh = (nz1_q && n1_q >= 8'd53) ? 5'(n1_q - 8'd52) : 5'd0;       // 0 .. 20
    wire [72:0] qs = pm_q >> sh;
    wire        up = (sh_q != 5'd0) && (rem_q > half_q || (rem_q == half_q && qs_q[0]));
    wire [53:0] q1 = {1'b0, qs_q} + 54'(up);

    // one multiplier step
    wire [101:0] t = acc + (A[0] ? 102'(ROPE_INV2PI) : 102'd0);

    // phase = (A * INV2PI) >> (36 - ea), 64 bits. 36 - ea is 67 .. 108 for the ROM's exponents.
    wire [154:0] prod = {acc, lo};
    wire [63:0] ph_c = 64'(prod >> r_q[7:0]);

    // the arithmetic shifts on their own (signed) wires: inside an expression with an unsigned operand
    // `>>>` would shift in zeros
    wire signed [66:0] xsh = x >>> it;
    wire signed [66:0] ysh = y >>> it;
    // one CORDIC add: operand + (inverted) shifted operand + carry in, as one adder each
    wire [67:0] xa = {x, 1'b1} + {ys_q, !dn_q};
    wire [67:0] ya = {y, 1'b1} + {xs_q, dn_q};
    wire [66:0] za = {z, 1'b1} + {t_q, !dn_q};

    // |v| and the sign of +-v
    wire [66:0] ax = x[66] ? 67'(-x) : 67'(x);
    wire [66:0] ay = y[66] ? 67'(-y) : 67'(y);

    // fixed-point magnitude (64 fraction bits) -> float32 (RNE); then -> bf16 (RNE) in S_WR
    wire [31:0] fc, fs;
    moe_nrm_round #(.W(67), .EW(9), .F32(1)) rc (.clk, .s(cg_q), .mag(cm_q), .e(-9'sd64), .z(1'b0), .y(fc));
    moe_nrm_round #(.W(67), .EW(9), .F32(1)) rs (.clk, .s(sg_q), .mag(sm_q), .e(-9'sd64), .z(1'b0), .y(fs));
    wire [31:0] bc = (fc[30:0] == 31'd0) ? 32'd0 : fc;                // a zero is +0
    wire [31:0] bs = (fs[30:0] == 31'd0) ? 32'd0 : fs;
    wire unused = ^{r_q[9:8], q1[0], qs[72:53]};

    always_ff @(posedge clk) begin
        we <= 0; done <= 0;
        if (!rst_n) begin                       // zeroize: every register (the position and all derived from it)
            st <= S_IDLE; busy <= 0;
            p_r <= '0; j <= '0; mj_q <= '0; ej_q <= '0; ea <= '0; ps_q <= '0; pc_q <= '0; pm_q <= '0;
            n1_q <= '0; nz1_q <= 1'b0; sh_q <= '0; qs_q <= '0; rem_q <= '0; half_q <= '0; A <= '0;
            acc <= '0; lo <= '0; mi <= '0; r_q <= '0; ph_q <= '0; x <= '0; y <= '0; xs_q <= '0; ys_q <= '0;
            z <= '0; t_q <= '0; dn_q <= 1'b0; quad <= '0; zero_ph <= 1'b0; cph <= 1'b0; it <= '0; rr <= '0;
            cm_q <= '0; sm_q <= '0; cg_q <= 1'b0; sg_q <= 1'b0; widx <= '0; wcos <= '0; wsin <= '0;
        end else case (st)
            S_IDLE: if (start) begin p_r <= pos; j <= 0; busy <= 1; st <= S_ROM; end
            S_ROM: begin mj_q <= ROPE_M[j]; ej_q <= 9'(ROPE_E[j]); st <= S_PM1; end
            S_PM1: begin ps_q <= ps_c; pc_q <= pc_c; st <= S_PM2; end
            S_PM2: begin pm_q <= ps_q + pc_q; st <= S_N1; end
            S_N1: begin n1_q <= n1_c; nz1_q <= nz1_c; st <= S_N2; end
            S_N2: begin
                sh_q <= sh; qs_q <= qs[52:0];
                rem_q <= {1'b0, pm_q[19:0]} & ((21'd1 << sh) - 21'd1);
                half_q <= (sh == 5'd0) ? 21'd0 : (21'd1 << (sh - 5'd1));
                st <= S_N3;
            end
            S_N3: begin
                if (sh_q == 5'd0) begin A <= pm_q[52:0]; ea <= ej_q; end
                else if (q1[53]) begin A <= q1[53:1]; ea <= ej_q + 9'(sh_q) + 9'sd1; end
                else begin A <= q1[52:0]; ea <= ej_q + 9'(sh_q); end
                acc <= '0; lo <= '0; mi <= 0; st <= S_MUL;
            end
            S_MUL: begin
                acc <= t >> 1; lo <= {t[0], lo[52:1]}; A <= A >> 1;
                r_q <= 10'sd36 - 10'(ea);
                mi <= mi + 6'd1;
                if (mi == 6'd52) st <= S_PH;
            end
            S_PH: begin ph_q <= ph_c; it <= 0; cph <= 0; st <= S_COR; end
            S_COR: begin
                if (it == 0) begin
                    quad <= ph_q[63:62]; zero_ph <= (ph_q == 64'd0);
                    z <= $signed({4'b0, ph_q[61:0]}) - $signed(66'(ROPE_T[0]));
                    x <= 67'(ROPE_X0);
                    y <= 67'(ROPE_X0);                              // iteration 0 (d = +1): y = 0 + x0
                    it <= 1; cph <= 0;
                end else if (!cph) begin                            // shift, and invert what the add will subtract
                    // z >= 0: x - ys, y + xs, z - t;  z < 0: x + ys, y - xs, z + t  (a - b = a + ~b + 1)
                    xs_q <= xsh ^ {67{z[65]}}; ys_q <= ysh ^ {67{!z[65]}};
                    t_q <= $signed(66'(ROPE_T[it])) ^ {66{!z[65]}};
                    dn_q <= z[65];
                    cph <= 1;
                end else begin                                      // add (the carry in completes a subtraction)
                    x <= 67'(xa[67:1]); y <= 67'(ya[67:1]); z <= 66'(za[66:1]);
                    cph <= 0;
                    it <= it + 6'd1;
                    if (it == 6'(ROPE_NIT - 1)) st <= S_Q;
                end
            end
            S_Q: begin                                              // cos, sin = (x, y), (-y, x), (-x, -y), (y, -x)
                case (quad)
                    2'd0: begin cm_q <= ax; cg_q <= x[66];  sm_q <= ay; sg_q <= y[66];  end
                    2'd1: begin cm_q <= ay; cg_q <= !y[66]; sm_q <= ax; sg_q <= x[66];  end
                    2'd2: begin cm_q <= ax; cg_q <= !x[66]; sm_q <= ay; sg_q <= !y[66]; end
                    default: begin cm_q <= ay; cg_q <= y[66]; sm_q <= ax; sg_q <= !x[66]; end
                endcase
                rr <= 0; st <= S_RR;
            end
            S_RR: begin                                             // moe_nrm_round: LAT_NRM clocks from cm_q, sm_q
                rr <= rr + 2'd1;
                if (rr == 2'(LAT_NRM - 1)) st <= S_WR;
            end
            S_WR: begin
                we <= 1; widx <= j;
                wcos <= zero_ph ? 32'h3F80_0000 : bc;
                wsin <= zero_ph ? 32'h0000_0000 : bs;
                j <= j + 6'd1;
                if (j == 6'd63) begin st <= S_IDLE; busy <= 0; done <= 1; end
                else st <= S_ROM;
            end
            default: st <= S_IDLE;
        endcase
    end
`ifndef SYNTHESIS
    always_ff @(posedge clk) if (rst_n && st == S_PH && r_q < 10'sd0) $error("ergo_rope_angle: phase shift out of range");
`endif
endmodule
