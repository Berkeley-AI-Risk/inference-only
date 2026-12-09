// ergo_lane_mac: one lane's MAC for the Ergo die, revision 2 (revision 2).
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
// ergo_lane_scale is moe_lane_scale with the same logic; only its sh port is packed (item 5).
module ergo_lane_scale #(
    parameter int MAX_BLOCKS = 256           // blocks per row (8,192 FP4 weights)
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic [511:0] w,
    output logic [43:0] sh,                  // shift of each of the beat's 4 block sums to the row LSB (signed 11-bit, block b in sh[11b +: 11])
    output logic signed [9:0]  lsb8
);
    logic [7:0] scl [0:MAX_BLOCKS-1];
    logic [7:0] emax;
    logic [7:0] beat_max;
    always_comb begin
        beat_max = 8'd0;
        for (int i = 0; i < 64; i++) if (w[8*i +: 8] > beat_max) beat_max = w[8*i +: 8];
    end
    wire [7:0] emax_next = (first || beat_max > emax) ? beat_max : emax;
    always_comb
        for (int b = 0; b < 4; b++) sh[11*b +: 11] = $signed({3'b0, scl[{beat_idx[5:0], 2'(b)}]}) - 11'(lsb8);
    always_ff @(posedge clk) begin
        if (!rst_n) begin emax <= 0; lsb8 <= 0; end
        else if (en && is_scale) begin
            for (int i = 0; i < 64; i++) scl[{beat_idx[1:0], 6'(i)}] <= w[8*i +: 8];
            emax <= emax_next;
            lsb8 <= $signed({2'b0, emax_next}) + 10'(cmw);
        end
    end
endmodule

module ergo_lane_group #(
    parameter int ACC_BITS  = 40,
    parameter bit HAS_INT8  = 1,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BLK   = 1,             // 0: per-token activation scales only (revision 1)
    parameter bit HAS_BF16  = 1              // native BF16 weights (fmt = 3)
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first, last,
    input  logic [1:0]  fmt,                 // 0 FP4, 1 INT8, 2 INT16, 3 BF16
    input  logic        blk_mode,            // 1: per-32-block activation scales
    input  logic [43:0] sh,                  // signed 11-bit shift of block b in sh[11b +: 11]
    input  logic signed [9:0]  lsb8,
    input  logic signed [5:0]  int_lsb,      // INT rows: accumulator LSB in code x weight units (0 = revision 1)
    input  logic signed [10:0] bf_lsb,       // BF16 rows: MSB - W, the accumulator LSB exponent without the token's (row header)
    input  logic [511:0]  w,
    input  logic [2047:0] x,                 // 128 int16 codes, code i in x[16i +: 16]
    input  logic [31:0]   xe,                // BF16 exponent field of the max |x| of each activation block of the beat (block b in xe[8b +: 8])
    input  logic [7:0]    xetok,             // the token's largest xe
    output logic          row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8
);
    // Block sum widths at the extremes of both operands (any weight bits, any int16 code, both signs):
    // INT16 8 x (-2^15)(-2^15) = 2^33 -> 35 bits; INT8 16 x (-2^7)(-2^15) = 2^26 -> 28 bits (27 is one short:
    // review D8 of revision 1); FP4 32 x 12 x 2^15 < 2^24.
    localparam int SB = HAS_INT16 ? 35 : 28;
    localparam int PW = 24;                  // sub-sum of 8 products: 8 x 15 x 2^15 < 2^22
    wire i8  = HAS_INT8  && (fmt == 2'd1);
    wire i16 = HAS_INT16 && (fmt == 2'd2);
    wire bm  = HAS_BLK   && blk_mode;
    wire ibf = HAS_BF16  && (fmt == 2'd3);
    localparam int PB = 25;                  // BF16 element product c * S: |S| <= 255, |c| <= 2^15 -> |p| < 2^23

    function automatic logic signed [4:0] e2m1x2(input logic [3:0] n);
        logic [3:0] mag;
        case (n[2:0])
            3'd0: mag = 4'd0;  3'd1: mag = 4'd1;  3'd2: mag = 4'd2;  3'd3: mag = 4'd3;
            3'd4: mag = 4'd4;  3'd5: mag = 4'd6;  3'd6: mag = 4'd8;  default: mag = 4'd12;
        endcase
        return n[3] ? -$signed({1'b0, mag}) : $signed({1'b0, mag});
    endfunction

    // ---------------- products, sub-sums by nibble position, block sums ----------------
    // Packed vectors and scalars only, with $signed() at each use: sv2v flattens unpacked arrays into
    // unsigned part-selects, which changed revision 1's synthesized lane (review D3).
    logic [4*SB-1:0] bsum;                   // signed block sum b in bsum[SB*b +: SB]
    logic [64*PW-1:0] prod;                  // BF16: products of multipliers 0-63, signed, i in prod[PW*i +: PW]
    always_comb begin
        prod = '0;
        for (int b = 0; b < 4; b++) begin
            logic signed [PW-1:0] s0, s1, s2, s3;
            logic signed [SB-1:0] bs;
            s0 = '0; s1 = '0; s2 = '0; s3 = '0;
            for (int j = 0; j < 32; j++) begin
                int i;
                logic signed [4:0] m;
                logic signed [15:0] c;
                logic signed [PW-1:0] p;
                i = 32 * b + j;
                if (ibf) begin
                    // element i/2 of the 32 BF16 weights; its signed significand sv (9 bits: -255..255) is
                    // split into an unsigned low nibble (even i) and a signed 5-bit high part (odd i)
                    logic [7:0] mag;
                    logic signed [8:0] sv;
                    mag = (w[16*(i/2) + 7 +: 8] == 8'd0) ? {1'b0, w[16*(i/2) +: 7]} : {1'b1, w[16*(i/2) +: 7]};
                    sv = w[16*(i/2) + 15] ? -$signed({1'b0, mag}) : $signed({1'b0, mag});
                    m = (i >= 64) ? 5'sd0 : ((i % 2 == 0) ? $signed({1'b0, sv[3:0]}) : $signed(sv[8:4]));
                    c = (i >= 64) ? 16'sd0 : $signed(x[16*((i % 64)/2) +: 16]);
                end else if (i16) begin
                    // element i/4, nibble i%4 of its 16-bit weight; nibble 3 signed, 0-2 unsigned
                    m = (i % 4 == 3) ? $signed({w[16*(i/4) + 15], w[16*(i/4) + 12 +: 4]})
                                     : $signed({1'b0, w[16*(i/4) + 4*(i%4) +: 4]});
                    c = x[16*(i/4) +: 16];
                end else if (i8) begin
                    // element i/2 of the 64 int8 weights; even i: low nibble (unsigned), odd i: high nibble (signed)
                    m = (i % 2 == 0) ? $signed({1'b0, w[8*(i/2) +: 4]}) : $signed({w[8*(i/2) + 7], w[8*(i/2) + 4 +: 4]});
                    c = x[16*(i/2) +: 16];
                end else begin
                    m = e2m1x2(w[4*i +: 4]);
                    c = x[16*i +: 16];
                end
                p = PW'(m * c);
                if (i < 64) prod[PW*(i % 64) +: PW] = p;
                case (j % 4)
                    0: s0 = s0 + p;
                    1: s1 = s1 + p;
                    2: s2 = s2 + p;
                    default: s3 = s3 + p;
                endcase
            end
            if (i16)     bs = SB'(s0) + (SB'(s1) <<< 4) + (SB'(s2) <<< 8) + (SB'(s3) <<< 12);
            else if (i8) bs = SB'(s0) + (SB'(s1) <<< 4) + SB'(s2) + (SB'(s3) <<< 4);
            else         bs = SB'(s0) + SB'(s1) + SB'(s2) + SB'(s3);
            bsum[SB*b +: SB] = bs;
        end
    end

    // ---------------- shift to the row LSB and accumulate ----------------
    logic signed [ACC_BITS-1:0] dot;
    always_comb begin
        dot = '0;
        for (int b = 0; b < 4; b++) begin
            logic signed [ACC_BITS-1:0] v;
            logic signed [11:0] s, d;
            int xb;
            xb = i16 ? 0 : (i8 ? b / 2 : b);
            d = bm ? ($signed({4'b0, xe[8*xb +: 8]}) - $signed({4'b0, xetok})) : 12'sd0;
            s = ((i8 || i16) ? -12'(int_lsb) : 12'($signed(sh[11*b +: 11]))) + d;
            v = ACC_BITS'($signed(bsum[SB*b +: SB]));
            if (s >= 0) dot = dot + (v <<< s[5:0]);
            else if (-int'(s) >= SB) dot = dot + (v >>> SB);           // floor: 0 or -1
            else dot = dot + (v >>> (-s));
        end
    end

    // ---------------- BF16 rows: each element product at its own exponent ----------------
    // fx_bf16.py (the numerical reference E2d, commit earlier RTL): w = S * 2^E, E = max(biased exponent, 1) - 134; product
    // p = c * S exact; shift right by sh = (MSB - W) - E + (ex_token - ex_block), floor; sh <= 0 shifts left.
    // 32 per-element shifters and a 32-input sum at ACC width; the 64 products come from the shared
    // multipliers above (two per element).
    logic signed [ACC_BITS-1:0] dotbf;
    always_comb begin
        dotbf = '0;
        if (HAS_BF16) begin
            logic signed [11:0] d;
            d = bm ? ($signed({4'b0, xe[7:0]}) - $signed({4'b0, xetok})) : 12'sd0;      // = -(ex_token - ex_block)
            for (int e = 0; e < 32; e++) begin
                logic signed [PB-1:0] pe;
                logic signed [ACC_BITS-1:0] v;
                logic signed [12:0] s;
                logic [7:0] eb;
                pe = (PB'($signed(prod[PW*(2*e+1) +: PW])) <<< 4) + PB'($signed(prod[PW*(2*e) +: PW]));
                eb = w[16*e + 7 +: 8];
                s = 13'(bf_lsb) - ($signed({5'b0, (eb == 8'd0) ? 8'd1 : eb}) - 13'sd134) - 13'(d);
                v = ACC_BITS'(pe);
                if (s <= 0) dotbf = dotbf + (v <<< (-s));
                else if (s >= PB) dotbf = dotbf + (v >>> PB);           // floor: 0 or -1
                else dotbf = dotbf + (v >>> s);
            end
        end
    end

    logic signed [ACC_BITS-1:0] acc;
    always_ff @(posedge clk) begin
        if (!rst_n) begin acc <= '0; row_valid <= 0; row_sum <= '0; row_lsb8 <= 0; end
        else begin
            row_valid <= 0;
            if (en && !is_scale) begin
                logic signed [ACC_BITS-1:0] nxt;
                nxt = (((i8 || i16 || ibf) && first) ? '0 : acc) + (ibf ? dotbf : dot);
                acc <= nxt;
                if (last) begin row_valid <= 1; row_sum <= nxt; row_lsb8 <= lsb8; end
            end
            // FP4 rows clear the accumulator on their first scale beat
            if (en && is_scale && first) acc <= '0;
        end
    end
endmodule

module ergo_lane_mac #(
    parameter int ACC_BITS = 40,
    parameter int MAX_BLOCKS = 256,
    parameter bit HAS_INT8  = 1,
    parameter bit HAS_INT16 = 1,
    parameter bit HAS_BLK   = 1,
    parameter bit HAS_BF16  = 1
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
    output logic signed [9:0] row_lsb8
);
    logic [43:0] sh;
    logic signed [9:0]  lsb8;
    ergo_lane_scale #(.MAX_BLOCKS(MAX_BLOCKS)) scale (.clk, .rst_n, .en, .is_scale, .first, .beat_idx, .cmw, .w, .sh, .lsb8);
    ergo_lane_group #(.ACC_BITS(ACC_BITS), .HAS_INT8(HAS_INT8), .HAS_INT16(HAS_INT16), .HAS_BLK(HAS_BLK), .HAS_BF16(HAS_BF16)) group (
        .clk, .rst_n, .en, .is_scale, .first, .last, .fmt, .blk_mode, .sh, .lsb8, .int_lsb, .bf_lsb, .w, .x, .xe, .xetok,
        .row_valid, .row_sum, .row_lsb8);
endmodule
