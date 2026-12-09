// ergo_lane_mac: one lane's MAC for the Ergo die (revision 2: revision 2;
// revision 3: revision 3, items 7 and 8 below).
//
// Derived from revision 1's moe_lane_mac.sv (research/reusable-die/moe-die-ergo/rtl/, the first revision, commit
// earlier RTL). What changed and why:
//
//   1. Per-32-block activation scales (mode bit blk_mode). Revision 1 quantizes a token's activation
//      vector to int16 codes with ONE power-of-two scale (stream64.fx_matmul). the numerical reference measured that one
//      scale per 32-element block (q16blk, aligned with the MXFP4 E8M0 blocks) brings layer 1 to the
//      float noise floor (1.2e-4 vs 4.3e-4 relative RMS). Each beat now also carries the block exponent
//      fields xe[b] (the BF16 exponent of the block's largest |x|) and the token's maximum xetok; the
//      block sum's shift gains d_b = xe[b] - xetok (<= 0). The accumulator LSB is unchanged: top-aligned
//      to the row's largest weight scale and the token's largest activation scale, so revision 1's
//      40-bit worst-case bound still holds and the truncation rule (floor of every block below the
//      LSB) is the same. With blk_mode = 0, d_b = 0 and the lane is revision 1's, bit for bit.
//      The golden model is golden/blk_fx.py.
//   2. INT16 weights per row (fmt = 2: "two int8 halves"). A 64-byte beat holds 32 int16 weights
//      (element j in w[16j +: 16], little endian: low byte unsigned, high byte signed). The same 128
//      5-bit x int16 multipliers take the four nibbles of each weight (nibble 3 signed, 0-2 unsigned);
//      nibble k's product is shifted left 4k. Revision 1's INT8 split (fmt = 1) is the two-nibble case
//      of the same structure.
//   3. Block sums are formed from four sub-sums by nibble position (8 products each) and then
//      shifted per format (FP4 0/0/0/0, INT8 0/4/0/4, INT16 0/4/8/12). This keeps the 32-input adder
//      trees at 24 bits; only the final 4-input sum is wide (35 bits with INT16, 27 without).
//   4. INT rows may also be shifted: shift = -int_lsb (+ d_b in per-block mode), floor below the LSB
//      exactly as FP4 blocks. int_lsb = 0 with blk_mode = 0 is revision 1's INT8 (no shift).
//      Per-block d_b in the INT formats applies to the activation block of the beat's elements
//      (INT8: bsums 0-1 -> xe[0], 2-3 -> xe[1]; INT16: all four -> xe[0]); floors act per bsum
//      (16 INT8 or 8 INT16 elements), and the golden model (golden/int_ref.py) does the same.
//
//   6. Native BF16 weights (fmt = 3; added 2026-12-05 after Wes's decision on revision 2 that 16-bit non-expert
//      weights as released are the default). 32 BF16 weights per beat; the golden model is the numerical reference's E2d
//      fx_bf16.py (commit earlier RTL, see the bf16 results README). Each weight's signed 8-bit significand
//      is two nibbles on the existing multipliers (64 of the 128), so the products are shared; added are
//      32 per-element shift amounts and shifters, a 32-input sum and the row header bf_lsb (MSB - W).
//      In the same module (not a sibling) because it shares the multipliers, the codes, the block
//      exponent difference and the accumulator; HAS_BF16 = 0 removes it.
//   5. (after the review of the design review, 2026-12-05) No unpacked or array ports or signals that are signed:
//      sh is a packed 4 x 11-bit vector, xe a packed 4 x 8-bit vector, the block sums packed, each
//      read with $signed(). sv2v (the area flow) flattens unpacked arrays into unsigned part-selects;
//      in revision 1 that made `sh >= 0` always true and Yosys removed the floor path (review D3).
//      The INT8-only block sum is 28 bits, not 27 (review D8; 16 x (-128) x (-32768) = 2^26).
//
//   7. (revision 3, revision 3) BF16 rounding forms of fx_bf16.py at earlier RTL,
//      selected by BF_FORM (0 floor, 1 "rhu", 2 "rhu2"); bad_weight (a BF16 weight with exponent field 255
//      in a MAC beat); ACC_BITS defaults to 48.
//
//   8. (revision 3, revision 3) Pipelined so that every stage meets 1 ns at synthesis level (ASAP7 RVT TT cell
//      delays in the Yosys/ABC flow of sim/run_area_lane.sh with ABCDELAY=1; revision 2's group was one stage of
//      2.4 to 4.5 ns in that script's ABCFAST mapping). Same function, bit for
//      bit; only the latency changed. The MAC is now two parts:
//        ergo_lane_front  the weight side, ONE per lane however many groups share the lane's weight stream:
//                         the scale unit, the decode of the beat into 128 multiplier operands (sign and 4-bit
//                         magnitude), the BF16 per-element shifts (weight exponent and region bound), the
//                         row controls.
//        ergo_lane_group  the activation side, one per group: code select, partial products, carry-save
//                         trees, shifters, the row accumulator.
//      Stages (clock t = the clock in which the beat is presented with en; one beat per clock, no bubbles
//      needed, rows back to back, any change of format from one beat to the next):
//        S1 (registers at the end of t)    operand decode, code select, partial products, first tree: each
//                                          sub-sum of 8 products down to 4 rows (FP4/INT), or each BF16
//                                          element product down to 2 rows. One shared register bank.
//                                          Scale beats: table write, four candidates of the beat maximum.
//        S2 (end of t+1)                   FP4/INT: the four block sums, nibble shifts applied, each down to 2
//                                          rows. BF16: the 32 element products (25-bit adds). Shared bank.
//                                          Scale unit: row maximum.
//        S3 (end of t+2)                   FP4/INT: block sums added, shifted to the row LSB (floor): 4 rows.
//                                          BF16: the 32 element shifts with their round bits, tree down to
//                                          R3N rows. Shared bank.
//        S4 (end of t+3)                   accumulate: rows + accumulator through one carry-save tree and one adder.
//                                          row_sum is the accumulator, row_valid the clock after the last beat's S4.
//        BF_FORM = 2 only: S4a (end of t+3) adds the beat's rows; S4 (end of t+4) shifts that sum by the block
//                                          exponent difference (half up) and accumulates.
//      LATENCY: row_valid is high in clock t_last + 4, or t_last + 5 in a build with HAS_BF16 = 1 and
//      BF_FORM = 2 (S4a exists only there; a build without BF16 has 4 whatever BF_FORM is), t_last the
//      clock of the row's last beat, for every format (FP4, INT8, INT16, BF16, per-token and per-block) of the
//      build. bad_weight comes with the same delay after its beat; row_sum and row_lsb8 are valid in the
//      row_valid clock only (the next row may overwrite the accumulator in the clock after). Rows of any
//      formats may follow each other with no gap; an FP4 row's scale beats may start in the clock after the
//      previous row's last beat.
//      Arithmetic notes. (a) Partial-product rows are made non-negative: a signed row has its top bit
//      inverted and the constant this adds is taken off once, later. A carry-save tree of non-negative rows
//      whose total fits its width never wraps, so the rows that leave S1 can be widened and shifted in S2
//      (rows of a wrapped two's complement tree could not). (b) A negative operand inverts its four rows;
//      the four +1 are one small count row per tree. (c) Shifters are one arithmetic right shift of
//      {value, 64 zeros} by R = 64 + (right shift) each; in the BF16 shifters the bit below the LSB is the
//      half-up round bit, so rounding costs no second selector. Round bits ride in the free LSBs of the
//      tree's carry rows.

// ---------------------------------------------------------------------------------------------------------
// Carry-save reduction of N rows of W bits by 3:2 compressors until at most STOP rows are left (recursive).
// o holds the rows left (zero-padded to STOP rows). inj: NI extra bits of weight 1, each placed in the free
// LSB of one carry row (there are as many places as compressor rows; a bit without a place is NOT added, so
// NI must not exceed that number: N - STOP when STOP >= 2).
// sum of o's rows = sum of v's rows + number of ones in inj (mod 2^W).
module ergo_csa_tree #(
    parameter int N = 4,
    parameter int W = 48,
    parameter int STOP = 2,
    parameter int NI = 1
)(
    input  logic [N*W-1:0] v,
    input  logic [NI-1:0] inj,
    output logic [STOP*W-1:0] o
);
    if (N <= STOP) begin : base
        if (N == STOP) begin : full assign o = v; end
        else begin : pad assign o = {{((STOP-N)*W){1'b0}}, v}; end
    end else begin : red
        localparam int G = N / 3;
        localparam int R = N % 3;
        localparam int M = 2 * G + R;
        localparam int NJ = (NI > G) ? NI - G : 1;
        logic [M*W-1:0] nx;
        for (genvar i = 0; i < G; i++) begin : fa
            wire [W-1:0] a = v[(3*i)*W +: W];
            wire [W-1:0] b = v[(3*i+1)*W +: W];
            wire [W-1:0] d = v[(3*i+2)*W +: W];
            wire [W-1:0] mj = (a & b) | (a & d) | (b & d);
            assign nx[(2*i)*W +: W] = a ^ b ^ d;
            if (i < NI) begin : withinj assign nx[(2*i+1)*W +: W] = {mj[W-2:0], inj[i]}; end
            else begin : noinj assign nx[(2*i+1)*W +: W] = {mj[W-2:0], 1'b0}; end
        end
        for (genvar i = 0; i < R; i++) begin : pass
            assign nx[(2*G+i)*W +: W] = v[(3*G+i)*W +: W];
        end
        if (NI > G) begin : more
            ergo_csa_tree #(.N(M), .W(W), .STOP(STOP), .NI(NJ)) sub (.v(nx), .inj(inj[NI-1:G]), .o);
        end else begin : last
            ergo_csa_tree #(.N(M), .W(W), .STOP(STOP), .NI(1)) sub (.v(nx), .inj(1'b0), .o);
        end
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_lane_scale: the FP4 rows' scale table and row maximum (revision 1's moe_lane_scale, re-timed).
// A scale beat writes its 64 E8M0 bytes into the table at once and registers four candidates of its largest
// byte (stage A); the row maximum emax follows one clock later (stage B) and is final two clocks after the
// row's last scale beat, which is the first data beat's S2. The row LSB is lsb8 = emax + cmw_h (cmw as given
// with the scale beats); the front forms it. scl_q: the four block scales of the beat at beat_idx, registered.
module ergo_lane_scale #(
    parameter int MAX_BLOCKS = 256           // blocks per row (8,192 FP4 weights)
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic [511:0] w,
    output logic [31:0] scl_q,               // block b of the data beat presented in the previous clock, in scl_q[8b +: 8]
    output logic [7:0]  emax,                // the row's largest scale
    output logic signed [7:0] cmw_h          // cmw of the row's scale beats
);
    logic [7:0] scl [0:MAX_BLOCKS-1];
    // largest of the beat's 64 bytes: a balanced tree, 4 levels here (16 bytes per candidate), 2 in stage B
    logic [31:0] cand;
    always_comb begin
        logic [511:0] t;
        t = w;
        for (int n = 32; n >= 4; n = n / 2)
            for (int i = 0; i < n; i++)
                t[8*i +: 8] = (t[16*i +: 8] > t[16*i + 8 +: 8]) ? t[16*i +: 8] : t[16*i + 8 +: 8];
        cand = t[31:0];
    end
    logic       bv_q, bfirst_q;
    logic [31:0] cand_q;
    logic signed [7:0] cmw_q;
    wire [7:0] m01 = (cand_q[7:0] > cand_q[15:8]) ? cand_q[7:0] : cand_q[15:8];
    wire [7:0] m23 = (cand_q[23:16] > cand_q[31:24]) ? cand_q[23:16] : cand_q[31:24];
    wire [7:0] bmax = (m01 > m23) ? m01 : m23;
    always_ff @(posedge clk) begin
        for (int b = 0; b < 4; b++) scl_q[8*b +: 8] <= scl[{beat_idx[5:0], 2'(b)}];
        cand_q <= cand; bfirst_q <= first; cmw_q <= cmw;
        if (!rst_n) begin emax <= 0; cmw_h <= 0; bv_q <= 0; end
        else begin
            bv_q <= en && is_scale;
            if (en && is_scale)
                for (int i = 0; i < 64; i++) scl[{beat_idx[1:0], 6'(i)}] <= w[8*i +: 8];
            if (bv_q) begin
                emax <= (bfirst_q || bmax > emax) ? bmax : emax;
                cmw_h <= cmw_q;
            end
        end
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_lane_front: the weight side of the lane MAC, one per lane (item 8).
// D (below): clocks from the beat's clock to the clock of its accumulate stage (3; 4 with BF_FORM 2).
module ergo_lane_front #(
    parameter int MAX_BLOCKS = 256,
    parameter bit HAS_INT8  = 1,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BF16  = 1,
    parameter int BF_FORM   = 2
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first, last,
    input  logic [1:0]  fmt,                 // 0 FP4, 1 INT8, 2 INT16, 3 BF16
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0]  cmw,
    input  logic signed [5:0]  int_lsb,
    input  logic signed [10:0] bf_lsb,
    input  logic [511:0] w,
    // in the beat's clock (combinational), to every group's S1
    output logic         i8, i16, ibf,
    output logic [511:0] mg,                 // 128 operand magnitudes (4 bits), i in mg[4i +: 4]
    output logic [127:0] ng,                 // 128 operand signs (1 = negative)
    // registered at S1, to every group's S2
    output logic         i8_1, i16_1, ibf_1,
    output logic [287:0] bf_rw_1,            // BF_FORM 0, 1: weight part of each element's shift, signed 9 bits, e in [9e +: 9]
    // registered at S2, to every group's S3
    output logic         ibf_2,
    output logic [43:0]  wsh_2,              // weight-side shift of the beat's 4 block sums to the row LSB (signed 11 bits each)
    output logic [223:0] bf_r_2,             // BF_FORM 2: each element's shift R (7 bits), e in [7e +: 7]
    // aligned with every group's accumulate stage (the clock before row_valid)
    output logic         a_v, a_zero, a_clr, a_last, bad_a,
    output logic signed [9:0] lsb8_a
);
    localparam int D = (HAS_BF16 && BF_FORM == 2) ? 4 : 3;
    assign i8  = HAS_INT8  && (fmt == 2'd1);
    assign i16 = HAS_INT16 && (fmt == 2'd2);
    assign ibf = HAS_BF16  && (fmt == 2'd3);

    // ---------------- multiplier operands: sign and magnitude (products are revision 2's, exactly) ----------------
    //   FP4    nibble i: 2 x E2M1 magnitude (0,1,2,3,4,6,8,12), sign bit 3
    //   INT8   byte i/2: low nibble unsigned (even i), high nibble signed -8..7 (odd i)
    //   INT16  word i/4: nibbles 0-2 unsigned, nibble 3 signed
    //   BF16   word i/2 (i < 64): the 8-bit significand {exponent field != 0, fraction}: low nibble (even i), high
    //          nibble (odd i), both with the weight's sign; multipliers 64-127 get 0
    always_comb
        for (int i = 0; i < 128; i++) begin
            logic [3:0] n4, mfp, mag;
            logic sgn, neg;
            logic [7:0] sig;
            sig = {w[16*((i%64)/2) + 7 +: 8] != 8'd0, w[16*((i%64)/2) +: 7]};
            n4  = i16 ? w[16*(i/4) + 4*(i%4) +: 4] : w[8*(i/2) + 4*(i%2) +: 4];
            sgn = i16 ? (i % 4 == 3) : (i % 2 == 1);                  // this nibble is the INT weight's signed top nibble
            case (w[4*i +: 3])
                3'd0: mfp = 4'd0;  3'd1: mfp = 4'd1;  3'd2: mfp = 4'd2;  3'd3: mfp = 4'd3;
                3'd4: mfp = 4'd4;  3'd5: mfp = 4'd6;  3'd6: mfp = 4'd8;  default: mfp = 4'd12;
            endcase
            if (ibf) begin
                mag = (i >= 64) ? 4'd0 : (i % 2 == 0) ? sig[3:0] : sig[7:4];
                neg = (i < 64) && w[16*((i%64)/2) + 15];
            end else if (i16 || i8) begin
                neg = sgn && n4[3];
                mag = neg ? (~n4 + 4'd1) : n4;
            end else begin
                mag = mfp;
                neg = w[4*i + 3];
            end
            mg[4*i +: 4] = mag;
            ng[i] = neg;
        end

    // ---------------- BF16: each element's shift from its exponent and the region bound ----------------
    // fx_bf16.py: w = S * 2^E, E = max(exponent field, 1) - 134; right shift of the product
    // s = bf_lsb - E (+ ex_token - ex_block in the one-shift forms); s <= 0 shifts left. The shifters take
    // R = 63 + s, limited to 0..88 (a left shift of 63 or more gives 0 at ACC_BITS <= 62; a right shift of 25
    // or more leaves the sign). Weight part: rw = bf_lsb + 197 - max(exponent field, 1), kept in -255..88 so
    // that adding ex_token - ex_block (0..255) and limiting again gives the same R.
    logic bf_bad;
    logic [223:0] bf_r;
    logic [287:0] bf_rw;
    always_comb begin
        bf_bad = 1'b0;
        bf_rw = '0;
        bf_r = '0;
        if (HAS_BF16)
            for (int e = 0; e < 32; e++) begin
                logic [7:0] eb;
                logic signed [12:0] rw;
                eb = w[16*e + 7 +: 8];
                if (eb == 8'd255) bf_bad = 1'b1;
                rw = 13'(bf_lsb) + 13'sd197 - $signed({5'b0, (eb == 8'd0) ? 8'd1 : eb});
                bf_rw[9*e +: 9] = (rw < -13'sd255) ? -9'sd255 : (rw > 13'sd88) ? 9'sd88 : rw[8:0];
                bf_r[7*e +: 7]  = (rw < 13'sd0) ? 7'd0 : (rw > 13'sd88) ? 7'd88 : rw[6:0];
            end
    end

    // ---------------- scale unit; the weight-side block shift (S2) ----------------
    logic [31:0] scl_q;
    logic [7:0]  emax;
    logic signed [7:0] cmw_h;
    ergo_lane_scale #(.MAX_BLOCKS(MAX_BLOCKS)) scale (.clk, .rst_n, .en, .is_scale, .first, .beat_idx, .cmw, .w, .scl_q, .emax, .cmw_h);
    logic signed [5:0] int_lsb_1;
    logic [223:0] bf_r_1;
    wire signed [9:0] lsb8 = $signed({2'b0, emax}) + 10'(cmw_h);       // the row's LSB (E8M0 units), final by the first data beat's S2
    logic [43:0] wsh;
    // FP4: e8 - lsb8; INT: -int_lsb
    always_comb
        for (int b = 0; b < 4; b++)
            wsh[11*b +: 11] = (i8_1 || i16_1) ? -11'(int_lsb_1)
                                              : ($signed({3'b0, scl_q[8*b +: 8]}) - $signed({3'b0, emax}) - 11'(cmw_h));

    // ---------------- registers; the row controls travel with the beat ----------------
    logic [D:1] pv, pzero, pclr, plast, pbad;   // index j: valid in clock t + j
    logic [10*(D+1)-1:0] plsb;               // lsb8, entry j (j >= 2) valid in clock t + j
    always_ff @(posedge clk) begin
        i8_1 <= i8; i16_1 <= i16; ibf_1 <= ibf; int_lsb_1 <= int_lsb;
        bf_rw_1 <= (BF_FORM != 2) ? bf_rw : '0;
        bf_r_1  <= (BF_FORM == 2) ? bf_r : '0;
        ibf_2 <= ibf_1; wsh_2 <= wsh; bf_r_2 <= bf_r_1;
        plsb[10*2 +: 10] <= lsb8;
        for (int j = 3; j <= D; j++) plsb[10*j +: 10] <= plsb[10*(j-1) +: 10];
        if (!rst_n) begin pv <= '0; pzero <= '0; pclr <= '0; plast <= '0; pbad <= '0; end
        else begin
            pv    <= {pv[D-1:1], en && !is_scale};
            pzero <= {pzero[D-1:1], (i8 || i16 || ibf) && first};
            pclr  <= {pclr[D-1:1], en && is_scale && first};
            plast <= {plast[D-1:1], last};
            pbad  <= {pbad[D-1:1], en && !is_scale && ibf && bf_bad};
        end
    end
    assign a_v = pv[D];
    assign a_zero = pzero[D];
    assign a_clr = pclr[D];
    assign a_last = plast[D];
    assign bad_a = pbad[D];
    assign lsb8_a = $signed(plsb[10*D +: 10]);
endmodule

// ---------------------------------------------------------------------------------------------------------
// S1 of a group: code select, partial products, first trees; the activation side of the shifts.
module ergo_lane_s1 #(
    parameter bit HAS_BLK   = 1,
    parameter bit HAS_BF16  = 1,
    parameter int BF_FORM   = 2,
    parameter int ACC_BITS  = 48
)(
    input  logic clk,
    input  logic          i8, i16, ibf,
    input  logic          blk_mode,
    input  logic [511:0]  mg,
    input  logic [127:0]  ng,
    input  logic [2047:0] x,                 // 128 int16 codes, code i in x[16i +: 16]
    input  logic [31:0]   xe,                // exponent field of the max |x| of each activation block of the beat
    input  logic [7:0]    xetok,             // the token's largest xe
    output logic [1599:0] r1,                // FP4/INT: 16 sub-sums x 4 rows x 23 bits (block b, nibble position k at 92(4b+k));
                                             // BF16: 32 element products x 2 rows x 25 bits (signed modulo 2^25)
    output logic [35:0]   dq,                // block exponent difference xe - xetok of each block sum (signed 9 bits)
    output logic signed [8:0] exd,           // BF_FORM 0, 1: xetok - xe of the beat's block
    output logic [6:0]    ec                 // BF_FORM 2: the beat's block shift, 0..ACC_BITS
);
    localparam int PW = 23;                  // a sub-sum's rows: 8 products x 15 x 2^16 + 32 < 2^23, never wraps
    localparam int PB = 25;                  // BF16 element product: |S| <= 255, |c| <= 2^15 -> |p| < 2^23
    wire bm = HAS_BLK && blk_mode;

    // The four rows of multiplier i, each as a non-negative 20-bit number:
    //   signed row k = (mag[k] ? c << k : 0), inverted if the operand is negative (-v = ~v + 1; the +1s are added
    //   as a count), a (16 + k)-bit signed number v; the row here is v + 2^(15+k) (top bit inverted).
    // Product = sum of the four rows + 4 * neg - 15 * 2^15.
    logic [128*80-1:0] u;
    always_comb
        for (int i = 0; i < 128; i++) begin
            logic [15:0] c;
            // FP4: code i; INT16: element i/4; INT8 and BF16: element i/2 (BF16 uses multipliers 0-63; the others' operands are 0)
            c = i16 ? x[16*(i/4) +: 16] : (i8 || ibf) ? x[16*(i/2) +: 16] : x[16*i +: 16];
            for (int k = 0; k < 4; k++) begin
                logic [19:0] row;
                row = '0;
                for (int j = 0; j < k + 16; j++)
                    if (j < k) row[j] = ng[i];
                    else if (j < k + 15) row[j] = (mg[4*i + k] & c[j - k]) ^ ng[i];
                    else row[j] = ~((mg[4*i + k] & c[15]) ^ ng[i]);
                u[20*(4*i + k) +: 20] = row;
            end
        end

    // FP4 / INT: sub-sum (b, k) = products 32b + 4q + k, q = 0..7: 32 rows and the count row, down to 4 rows
    logic [16*4*PW-1:0] fr;
    for (genvar g = 0; g < 16; g++) begin : sub
        logic [33*PW-1:0] rows;
        always_comb begin
            logic [3:0] cnt;
            cnt = '0;
            for (int q = 0; q < 8; q++) begin
                cnt = cnt + 4'(ng[32*(g/4) + 4*q + (g%4)]);
                for (int k = 0; k < 4; k++)
                    rows[PW*(4*q + k) +: PW] = PW'(u[20*(4*(32*(g/4) + 4*q + (g%4)) + k) +: 20]);
            end
            rows[PW*32 +: PW] = PW'({cnt, 2'b00});
        end
        ergo_csa_tree #(.N(33), .W(PW), .STOP(4)) tree (.v(rows), .inj(1'b0), .o(fr[4*PW*g +: 4*PW]));
    end

    // BF16: element e = product 2e (low nibble) + 16 x product 2e+1 (high nibble): 8 rows and one row holding the
    // sign count (4 per negative operand) and the constant -(15 x 2^15 x 17) modulo 2^25, down to 2 rows
    logic [32*2*PB-1:0] br;
    if (HAS_BF16) begin : bfp
        localparam logic [PB-1:0] NEGK = PB'((1 << PB) - 255 * (1 << 15));
        for (genvar e = 0; e < 32; e++) begin : el
            logic [9*PB-1:0] rows;
            always_comb begin
                for (int k = 0; k < 4; k++) begin
                    rows[PB*k +: PB] = PB'(u[20*(4*(2*e) + k) +: 20]);
                    rows[PB*(4 + k) +: PB] = PB'(u[20*(4*(2*e + 1) + k) +: 20]) << 4;
                end
                rows[PB*8 +: PB] = NEGK | PB'({ng[2*e + 1], 3'b000, ng[2*e], 2'b00});    // 4 per negative low operand, 64 per negative high
            end
            ergo_csa_tree #(.N(9), .W(PB), .STOP(2)) tree (.v(rows), .inj(1'b0), .o(br[2*PB*e +: 2*PB]));
        end
    end else begin : nobf
        assign br = '0;
    end

    logic [35:0]  dq_d;
    logic signed [8:0] exd_d;
    logic [6:0]   ec_d;
    always_comb begin
        logic signed [9:0] d0;               // xe[0] - xetok
        for (int b = 0; b < 4; b++) begin
            logic [7:0] xeb;
            xeb = i16 ? xe[7:0] : i8 ? xe[8*(b/2) +: 8] : xe[8*b +: 8];
            dq_d[9*b +: 9] = bm ? ($signed({1'b0, xeb}) - $signed({1'b0, xetok})) : 9'sd0;
        end
        d0 = bm ? ($signed({2'b0, xe[7:0]}) - $signed({2'b0, xetok})) : 10'sd0;
        exd_d = (HAS_BF16 && BF_FORM != 2) ? 9'(-d0) : 9'sd0;
        ec_d = 7'd0;
        if (HAS_BF16 && BF_FORM == 2 && ibf && d0 < 0) ec_d = (-d0 >= ACC_BITS) ? 7'(ACC_BITS) : 7'(-d0);
    end
    always_ff @(posedge clk) begin
        r1 <= (HAS_BF16 && ibf) ? br : {{(1600 - 16*4*PW){1'b0}}, fr};
        dq <= dq_d; exd <= exd_d; ec <= ec_d;
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// S2 of a group. FP4/INT: block sums (nibble shifts applied, constants taken off) down to 2 rows each.
// BF16: the 32 element products; BF_FORM 0, 1: each element's shift.
module ergo_lane_s2 #(
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BF16  = 1,
    parameter int BF_FORM   = 2
)(
    input  logic clk,
    input  logic          i8_1, i16_1, ibf_1,
    input  logic [1599:0] r1,
    input  logic [287:0]  bf_rw_1,
    input  logic signed [8:0] exd_1,
    output logic [799:0]  r2,                // FP4/INT: block b's sum as 2 rows of SB bits at 2 SB b; BF16: 32 signed 25-bit products
    output logic [223:0]  bf_r_2             // BF_FORM 0, 1: each element's shift R = 63 + right shift, 0..88
);
    localparam int PW = 23;
    localparam int PB = 25;
    // Block sum widths at the extremes of both operands (any weight bits, any int16 code, both signs):
    // INT16 8 x (-2^15)(-2^15) = 2^33 -> 35 bits; INT8 16 x (-2^7)(-2^15) = 2^26 -> 28 bits (27 is one short:
    // review D8 of revision 1); FP4 32 x 12 x 2^15 < 2^24.
    localparam int SB = HAS_INT16 ? 35 : 28;
    // the constant the non-negative rows carry: 15 x 2^15 per product, 8 products per sub-sum, each sub-sum shifted
    localparam logic [SB-1:0] KSUB = SB'(8 * 15 * (1 << 15));
    localparam logic [SB-1:0] NK_FP  = -(KSUB * SB'(4));
    localparam logic [SB-1:0] NK_I8  = -(KSUB * SB'(34));               // 1 + 16 + 1 + 16
    localparam logic [SB-1:0] NK_I16 = -(KSUB * SB'(4369));             // 1 + 16 + 256 + 4096
    logic [4*2*SB-1:0] fs;
    for (genvar b = 0; b < 4; b++) begin : blk
        logic [17*SB-1:0] rows;
        always_comb begin
            for (int k = 0; k < 4; k++)
                for (int r = 0; r < 4; r++) begin
                    logic [SB-1:0] z;
                    z = SB'(r1[PW*(4*(4*b + k) + r) +: PW]);
                    // nibble position k: INT16 0/4/8/12, INT8 0/4/0/4, FP4 0
                    rows[SB*(4*k + r) +: SB] = i16_1 ? (z << (4*k)) : i8_1 ? (z << (4*(k%2))) : z;
                end
            rows[SB*16 +: SB] = i16_1 ? NK_I16 : i8_1 ? NK_I8 : NK_FP;
        end
        ergo_csa_tree #(.N(17), .W(SB), .STOP(2)) tree (.v(rows), .inj(1'b0), .o(fs[2*SB*b +: 2*SB]));
    end
    logic [799:0] pe;
    logic [223:0] bf_r_d;
    always_comb begin
        pe = '0;
        bf_r_d = '0;
        if (HAS_BF16)
            for (int e = 0; e < 32; e++) begin
                logic signed [10:0] r;
                pe[PB*e +: PB] = r1[2*PB*e +: PB] + r1[2*PB*e + PB +: PB];
                r = 11'($signed(bf_rw_1[9*e +: 9])) + 11'(exd_1);
                if (BF_FORM != 2) bf_r_d[7*e +: 7] = (r < 11'sd0) ? 7'd0 : (r > 11'sd88) ? 7'd88 : r[6:0];
            end
    end
    always_ff @(posedge clk) begin
        r2 <= (HAS_BF16 && ibf_1) ? pe : {{(800 - 8*SB){1'b0}}, fs};
        bf_r_2 <= bf_r_d;
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// S3 of a group: shift to the row LSB. FP4/INT: 4 block sums, floor. BF16: 32 elements with round bits, then a
// tree down to R3N rows.
module ergo_lane_s3 #(
    parameter int ACC_BITS  = 48,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BF16  = 1,
    parameter int BF_FORM   = 2,
    parameter int R3N       = 4              // rows handed to the accumulate stage (4 or more)
)(
    input  logic clk,
    input  logic          ibf_2,
    input  logic [799:0]  r2,
    input  logic [43:0]   wsh_2,
    input  logic [35:0]   dq_2,
    input  logic [223:0]  bf_r,              // each BF16 element's shift R
    output logic [R3N*ACC_BITS-1:0] r3       // the beat's contribution to the row = the sum of these rows
);
    localparam int PB = 25;
    localparam int SB = HAS_INT16 ? 35 : 28;
    localparam int W  = ACC_BITS;
    logic [4*W-1:0] fv;
    always_comb
        for (int b = 0; b < 4; b++) begin
            logic signed [SB-1:0] bs;
            logic signed [11:0] s;
            logic [6:0] r;
            logic signed [SB+63:0] wide;
            bs = r2[2*SB*b +: SB] + r2[2*SB*b + SB +: SB];
            // s >= 0: left by s[5:0]; s < 0: right by min(-s, SB), floor (0 or -1 at SB). One shifter: R = 64 - left or 64 + right.
            s = 12'($signed(wsh_2[11*b +: 11])) + 12'($signed(dq_2[9*b +: 9]));
            if (s >= 0) r = 7'd64 - {1'b0, s[5:0]};
            else if (-s >= SB) r = 7'd64 + 7'(SB);
            else r = 7'd64 + 7'(-s);
            wide = $signed({bs, 64'b0}) >>> r;
            fv[W*b +: W] = wide[W-1:0];
        end
    logic [R3N*W-1:0] bo;
    if (HAS_BF16) begin : bf
        logic [33*W-1:0] bv;
        logic [31:0] rb;
        always_comb begin
            for (int e = 0; e < 32; e++) begin
                logic signed [PB+63:0] wide;
                // {product, 64 zeros} >>> R: bits W..1 are the shifted product (left: exact; right: floor), bit 0 is
                // the bit just below the LSB (0 for a left shift): the half-up round bit
                wide = $signed({r2[PB*e +: PB], 64'b0}) >>> bf_r[7*e +: 7];
                bv[W*e +: W] = wide[W:1];
                rb[e] = (BF_FORM != 0) && wide[0];
            end
        end
        // 32 round bits: the tree from 33 rows to 4 has 29 free carry LSBs; the other three round bits are the 33rd row
        always_comb bv[32*W +: W] = W'(rb[29]) + W'(rb[30]) + W'(rb[31]);
        ergo_csa_tree #(.N(33), .W(W), .STOP(R3N), .NI(29)) btree (.v(bv), .inj(rb[28:0]), .o(bo));
    end else begin : nobf
        assign bo = '0;
    end
    always_ff @(posedge clk)
        r3 <= (HAS_BF16 && ibf_2) ? bo : {{((R3N-4)*W){1'b0}}, fv};
endmodule

// ---------------------------------------------------------------------------------------------------------
// S4a of a group, BF_FORM = 2 only: the beat's rows added (for the block shift in S4).
module ergo_lane_s4a #(
    parameter int ACC_BITS = 48,
    parameter int R3N = 4
)(
    input  logic clk,
    input  logic [R3N*ACC_BITS-1:0] r3,
    output logic [ACC_BITS-1:0] t
);
    logic [2*ACC_BITS-1:0] p;
    ergo_csa_tree #(.N(R3N), .W(ACC_BITS), .STOP(2)) tree (.v(r3), .inj(1'b0), .o(p));
    always_ff @(posedge clk) t <= p[ACC_BITS-1:0] + p[2*ACC_BITS-1:ACC_BITS];
endmodule

// Block shift of BF_FORM = 2 (combinational, in S4): t shifted right by ec, half up (fx_bf16 "rhu2", second stage).
module ergo_lane_bshift #(
    parameter int ACC_BITS = 48
)(
    input  logic [ACC_BITS-1:0] t,
    input  logic [6:0] ec,                   // 0..ACC_BITS
    output logic [ACC_BITS-1:0] v,
    output logic rb                          // v + rb is the beat's contribution
);
    logic signed [ACC_BITS:0] wide;
    always_comb begin
        wide = $signed({t, 1'b0}) >>> ec;    // bit 0: the bit just below the LSB (0 when ec = 0); at ec = ACC_BITS: sign + sign bit = 0
        v = wide[ACC_BITS:1];
        rb = wide[0];
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// S4 of a group: the row accumulator. The rows and the accumulator go through one carry-save tree and one adder.
// row_sum is the accumulator; row_valid marks the clock after a row's last beat was added.
module ergo_lane_s4 #(
    parameter int ACC_BITS = 48,
    parameter int N = 4                      // rows in
)(
    input  logic clk, rst_n,
    input  logic v, zero, clr, last,         // a data beat; its row starts from zero; clear (FP4 first scale beat); the row's last beat
    input  logic [N*ACC_BITS-1:0] rows,
    input  logic cin,
    output logic row_valid,
    output logic signed [ACC_BITS-1:0] row_sum
);
    // cin is a row of its own (a tree of two rows has no free carry LSB to hold it)
    logic [(N+2)*ACC_BITS-1:0] tv;
    logic [2*ACC_BITS-1:0] p;
    assign tv = {{(ACC_BITS-1){1'b0}}, cin, zero ? {ACC_BITS{1'b0}} : row_sum, rows};
    ergo_csa_tree #(.N(N + 2), .W(ACC_BITS), .STOP(2), .NI(1)) tree (.v(tv), .inj(1'b0), .o(p));
    always_ff @(posedge clk)
        if (!rst_n) begin row_sum <= '0; row_valid <= 0; end
        else begin
            row_valid <= v && last;
            if (v) row_sum <= p[ACC_BITS-1:0] + p[2*ACC_BITS-1:ACC_BITS];
            if (clr) row_sum <= '0;
        end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_lane_group: the activation side of the lane MAC, one per group (item 8). Its weight-side inputs come
// from the lane's ergo_lane_front.
module ergo_lane_group #(
    parameter int ACC_BITS  = 48,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BLK   = 1,             // 0: per-token activation scales only (revision 1)
    parameter bit HAS_BF16  = 1,             // native BF16 weights (fmt = 3)
    parameter int BF_FORM   = 2              // BF16 shift form (item 7): 0 one shift, floor; 1 one shift, round half up; 2 two stages, round half up
)(
    input  logic clk, rst_n,
    // from the lane's front
    input  logic          i8, i16, ibf,
    input  logic [511:0]  mg,
    input  logic [127:0]  ng,
    input  logic          i8_1, i16_1, ibf_1,
    input  logic [287:0]  bf_rw_1,
    input  logic          ibf_2,
    input  logic [43:0]   wsh_2,
    input  logic [223:0]  bf_r_2,
    input  logic          a_v, a_zero, a_clr, a_last,
    // this group's activations, in the beat's clock
    input  logic          blk_mode,          // 1: per-32-block activation scales
    input  logic [2047:0] x,
    input  logic [31:0]   xe,
    input  logic [7:0]    xetok,
    output logic          row_valid,
    output logic signed [ACC_BITS-1:0] row_sum
);
    localparam int R3N = 4;
    logic [1599:0] r1;
    logic [35:0]   dq_1, dq_2;
    logic signed [8:0] exd_1;
    logic [6:0]    ec_1;
    ergo_lane_s1 #(.HAS_BLK(HAS_BLK), .HAS_BF16(HAS_BF16), .BF_FORM(BF_FORM), .ACC_BITS(ACC_BITS)) s1 (
        .clk, .i8, .i16, .ibf, .blk_mode, .mg, .ng, .x, .xe, .xetok, .r1, .dq(dq_1), .exd(exd_1), .ec(ec_1));
    logic [799:0]  r2;
    logic [223:0]  bf_r_g;
    ergo_lane_s2 #(.HAS_INT16(HAS_INT16), .HAS_BF16(HAS_BF16), .BF_FORM(BF_FORM)) s2 (
        .clk, .i8_1, .i16_1, .ibf_1, .r1, .bf_rw_1, .exd_1, .r2, .bf_r_2(bf_r_g));
    always_ff @(posedge clk) dq_2 <= dq_1;
    logic [R3N*ACC_BITS-1:0] r3;
    ergo_lane_s3 #(.ACC_BITS(ACC_BITS), .HAS_INT16(HAS_INT16), .HAS_BF16(HAS_BF16), .BF_FORM(BF_FORM), .R3N(R3N)) s3 (
        .clk, .ibf_2, .r2, .wsh_2, .dq_2, .bf_r((BF_FORM == 2) ? bf_r_2 : bf_r_g), .r3);
    if (HAS_BF16 && BF_FORM == 2) begin : two
        logic [6:0] ec_2, ec_3, ec_4;
        logic [ACC_BITS-1:0] t, tv;
        logic rb;
        always_ff @(posedge clk) begin ec_2 <= ec_1; ec_3 <= ec_2; ec_4 <= ec_3; end
        ergo_lane_s4a #(.ACC_BITS(ACC_BITS), .R3N(R3N)) s4a (.clk, .r3, .t);
        ergo_lane_bshift #(.ACC_BITS(ACC_BITS)) bsh (.t, .ec(ec_4), .v(tv), .rb);
        ergo_lane_s4 #(.ACC_BITS(ACC_BITS), .N(1)) s4 (.clk, .rst_n, .v(a_v), .zero(a_zero), .clr(a_clr), .last(a_last), .rows(tv), .cin(rb), .row_valid, .row_sum);
    end else begin : one
        ergo_lane_s4 #(.ACC_BITS(ACC_BITS), .N(R3N)) s4 (.clk, .rst_n, .v(a_v), .zero(a_zero), .clr(a_clr), .last(a_last), .rows(r3), .cin(1'b0), .row_valid, .row_sum);
    end
endmodule

// ---------------------------------------------------------------------------------------------------------
// ergo_lane_mac: one front and one group. Ports as revision 2's, plus bad_weight.
module ergo_lane_mac #(
    parameter int ACC_BITS = 48,
    parameter int MAX_BLOCKS = 256,
    parameter bit HAS_INT8  = 1,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BLK   = 1,
    parameter bit HAS_BF16  = 1,
    parameter int BF_FORM   = 2
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first, last,
    input  logic [1:0]  fmt,
    input  logic        blk_mode,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic signed [5:0] int_lsb,
    input  logic signed [10:0] bf_lsb,
    input  logic [511:0]  w,
    input  logic [2047:0] x,
    input  logic [31:0]   xe,
    input  logic [7:0]    xetok,
    output logic          row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8,      // FP4 rows: the row's LSB (E8M0 units), with row_valid
    output logic          bad_weight         // a BF16 MAC beat held a weight with exponent field 255 (Inf or NaN); one clock, as late after its beat as row_valid after a last beat
);
    logic i8, i16, ibf, i8_1, i16_1, ibf_1, ibf_2, a_v, a_zero, a_clr, a_last, bad_a;
    logic [511:0] mg;
    logic [127:0] ng;
    logic [287:0] bf_rw_1;
    logic [43:0]  wsh_2;
    logic [223:0] bf_r_2;
    logic signed [9:0] lsb8_a;
    ergo_lane_front #(.MAX_BLOCKS(MAX_BLOCKS), .HAS_INT8(HAS_INT8), .HAS_INT16(HAS_INT16), .HAS_BF16(HAS_BF16), .BF_FORM(BF_FORM)) front (
        .clk, .rst_n, .en, .is_scale, .first, .last, .fmt, .beat_idx, .cmw, .int_lsb, .bf_lsb, .w,
        .i8, .i16, .ibf, .mg, .ng, .i8_1, .i16_1, .ibf_1, .bf_rw_1, .ibf_2, .wsh_2, .bf_r_2,
        .a_v, .a_zero, .a_clr, .a_last, .bad_a, .lsb8_a);
    ergo_lane_group #(.ACC_BITS(ACC_BITS), .HAS_INT16(HAS_INT16), .HAS_BLK(HAS_BLK), .HAS_BF16(HAS_BF16), .BF_FORM(BF_FORM)) group (
        .clk, .rst_n, .i8, .i16, .ibf, .mg, .ng, .i8_1, .i16_1, .ibf_1, .bf_rw_1, .ibf_2, .wsh_2, .bf_r_2,
        .a_v, .a_zero, .a_clr, .a_last, .blk_mode, .x, .xe, .xetok, .row_valid, .row_sum);
    always_ff @(posedge clk)
        if (!rst_n) begin row_lsb8 <= 0; bad_weight <= 0; end
        else begin
            if (a_v && a_last) row_lsb8 <= lsb8_a;
            bad_weight <= bad_a;
        end
endmodule
