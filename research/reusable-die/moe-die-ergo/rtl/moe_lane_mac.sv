// moe_lane_mac: one lane's MAC for the Ergo MoE die (the first revision). New RTL.
//
// One 64-byte beat per clock, in either of two formats:
//   FP4  (routed experts, MXFP4): 128 E2M1 weights, element i in w[4i +: 4] (low nibble = even
//        element, as Ergo's checkpoint stores them), times 128 int16 activation codes. The 128
//        elements are 4 blocks of 32; block b has the E8M0 scale e8_b. The product of one block is
//        exact: s_b = sum m_i x_i with m_i = 2 * E2M1_i in [-12, 12] (|s_b| < 2^24).
//        s_b is shifted to the row accumulator's LSB and added. The LSB is top-aligned to the row's
//        largest block scale: lsb8 = emax8 + C - ACC_BITS (C = ceil(log2(blocks per row) +
//        log2(32*12*32767)) + 1: 33 for an 8,192-wide up row, 32 for a 4,096-wide down row), so the
//        row's worst-case sum fits. A block below the LSB is shifted right arithmetically (floor),
//        exactly as fx_matmul in the numerical reference's stream64.py does; with ACC_BITS at least the row's exact
//        width nothing is dropped.
//   INT8 (attention, shared expert, layer-0 FFN, head; the the memory architecture format): 64 int8 weights times
//        codes 0..63, summed unshifted (the row's scale is applied after the sum, as on the memory architecture).
//
// One datapath serves both: 128 multipliers of a 5-bit signed weight by an int16 code. FP4 decodes
// each nibble to 2*E2M1 (5 bits); INT8 splits each byte into a signed high nibble and an unsigned
// low nibble (both 5-bit signed), and the high product is shifted left 4 before the block sums.
//
// A row in the lane's ring is: FP4: (blocks/64) scale beats, 64 E8M0 scales each, then
// (blocks/4) data beats; INT8: (bytes/64) data beats. Scale beats load the row's scale register
// and its running maximum; data beats multiply. Single-cycle, as the memory architecture's lane (its area note
// covers pipelining to 1 GHz).
//
// Split for the die: the G MAC groups of one HBM lane multiply the same weight beat by G tokens'
// codes, so one moe_lane_scale per lane (the 256 x 8-bit scale register, the row maximum and the
// four per-block shift amounts) feeds G moe_lane_group (products, block sums, shifts, accumulator).
// moe_lane_mac is one scale unit plus one group: the unit the bit-exact tests run.
module moe_lane_scale #(
    parameter int MAX_BLOCKS = 256           // blocks per row (8,192 FP4 weights)
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic [511:0] w,
    output logic signed [10:0] sh [0:3],     // shift of each of the beat's 4 block sums to the row LSB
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
        for (int b = 0; b < 4; b++) sh[b] = $signed({3'b0, scl[{beat_idx[5:0], 2'(b)}]}) - 11'(lsb8);
    always_ff @(posedge clk) begin
        if (!rst_n) begin emax <= 0; lsb8 <= 0; end
        else if (en && is_scale) begin
            for (int i = 0; i < 64; i++) scl[{beat_idx[1:0], 6'(i)}] <= w[8*i +: 8];
            emax <= emax_next;
            lsb8 <= $signed({2'b0, emax_next}) + 10'(cmw);
        end
    end
endmodule

module moe_lane_group #(
    parameter int ACC_BITS = 40,
    parameter bit HAS_INT8 = 1               // 0: FP4 only (area variant)
)(
    input  logic clk, rst_n,
    input  logic        en, is_scale, first, last, int8_mode,
    input  logic signed [10:0] sh [0:3],
    input  logic signed [9:0]  lsb8,
    input  logic [511:0]  w,
    input  logic [2047:0] x,                 // 128 int16 codes, code i in x[16i +: 16]
    output logic          row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8       // FP4: the row's LSB in E8M0 units (real LSB = 2^(row_lsb8 - 128) per code unit)
);
    localparam int SB = 27;                  // block-sum width: INT8 16 x |w*x| <= 2^26, FP4 < 2^24
    wire i8 = HAS_INT8 && int8_mode;
    // ---------------- products and block sums ----------------
    logic signed [SB-1:0] bsum [0:3];
    function automatic logic signed [4:0] e2m1x2(input logic [3:0] n);
        logic [3:0] mag;
        case (n[2:0])
            3'd0: mag = 4'd0;  3'd1: mag = 4'd1;  3'd2: mag = 4'd2;  3'd3: mag = 4'd3;
            3'd4: mag = 4'd4;  3'd5: mag = 4'd6;  3'd6: mag = 4'd8;  default: mag = 4'd12;
        endcase
        return n[3] ? -$signed({1'b0, mag}) : $signed({1'b0, mag});
    endfunction
    always_comb begin
        for (int b = 0; b < 4; b++) begin
            bsum[b] = '0;
            for (int j = 0; j < 32; j++) begin
                int i;
                logic signed [4:0] m;
                logic signed [15:0] c;
                logic signed [SB-1:0] p;
                i = 32 * b + j;
                if (i8) begin
                    // element i/2 of the 64 int8 weights; even i: low nibble (unsigned), odd i: high nibble (signed) << 4
                    m = (i % 2 == 0) ? $signed({1'b0, w[8*(i/2) +: 4]}) : $signed({w[8*(i/2) + 7], w[8*(i/2) + 4 +: 4]});
                    c = x[16*(i/2) +: 16];
                end else begin
                    m = e2m1x2(w[4*i +: 4]);
                    c = x[16*i +: 16];
                end
                p = SB'(m * c);
                if (i8 && (i % 2 == 1)) p = p <<< 4;
                bsum[b] = bsum[b] + p;
            end
        end
    end

    // ---------------- shift to the row LSB and accumulate ----------------
    logic signed [ACC_BITS-1:0] dot;
    always_comb begin
        dot = '0;
        for (int b = 0; b < 4; b++) begin
            logic signed [ACC_BITS-1:0] v;
            v = ACC_BITS'(bsum[b]);
            if (i8) dot = dot + v;
            else if (sh[b] >= 0) dot = dot + (v <<< sh[b][5:0]);
            else if (-int'(sh[b]) >= SB) dot = dot + (v >>> SB);          // floor: 0 or -1
            else dot = dot + (v >>> (-sh[b]));
        end
    end

    logic signed [ACC_BITS-1:0] acc;
    always_ff @(posedge clk) begin
        if (!rst_n) begin acc <= '0; row_valid <= 0; row_sum <= '0; row_lsb8 <= 0; end
        else begin
            row_valid <= 0;
            if (en && !is_scale) begin
                logic signed [ACC_BITS-1:0] nxt;
                nxt = ((i8 && first) ? '0 : acc) + dot;
                acc <= nxt;
                if (last) begin row_valid <= 1; row_sum <= nxt; row_lsb8 <= lsb8; end
            end
            // FP4 rows clear the accumulator on their first scale beat
            if (en && is_scale && first) acc <= '0;
        end
    end
endmodule

module moe_lane_mac #(
    parameter int ACC_BITS = 40,
    parameter int MAX_BLOCKS = 256           // blocks per row (8,192 FP4 weights)
)(
    input  logic clk, rst_n,
    input  logic        en,                  // a beat of this lane is consumed this clock
    input  logic        is_scale,            // the beat is a scale beat (FP4 rows only)
    input  logic        first,               // first beat of a row (scale beat for FP4, data beat for INT8)
    input  logic        last,                // last beat of a row: row_valid next clock
    input  logic        int8_mode,
    input  logic [7:0]  beat_idx,            // index of this beat among the row's scale beats, or among its data beats
    input  logic signed [7:0] cmw,           // C - ACC_BITS for this segment (FP4)
    input  logic [511:0]  w,
    input  logic [2047:0] x,                 // 128 int16 codes, code i in x[16i +: 16]
    output logic          row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8
);
    logic signed [10:0] sh [0:3];
    logic signed [9:0]  lsb8;
    moe_lane_scale #(.MAX_BLOCKS(MAX_BLOCKS)) scale (.clk, .rst_n, .en, .is_scale, .first, .beat_idx, .cmw, .w, .sh, .lsb8);
    moe_lane_group #(.ACC_BITS(ACC_BITS)) group (.clk, .rst_n, .en, .is_scale, .first, .last, .int8_mode, .sh, .lsb8, .w, .x,
        .row_valid, .row_sum, .row_lsb8);
endmodule
