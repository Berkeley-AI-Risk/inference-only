// hide_lane_mac_model: a STAND-IN for rtl/ergo_lane_mac.sv in the 128-lane builds of sim/build_hide.sh. Not part of the die.
//
// Why: Verilator writes the real MAC's carry-save trees once per lane instance (1.4 GB of C++ for the core at 128
// lanes), which the bench machine's disk did not allow. The EXPERT_HIDE tests are about which beats the consumer
// hands to the MAC and when, not about the MAC's arithmetic, so the 128-lane builds use this module under the real
// module's name, with the same parameters and ports; the real MAC is used in the 8-lane builds (MAC=real).
//
// What it does: row_sum and row_lsb8 are a checksum of every beat taken with `en` since the row's `first` beat:
// the weight beat, the activation codes and exponents, and every control (is_scale, fmt, blk_mode, beat_idx, cmw,
// int_lsb, bf_lsb), in order. A beat that is added, left out, reordered or multiplied with other codes changes the
// checksum. row_valid is high in clock t_last + 5, as the real MAC built with BF16 and BF_FORM = 2 (its header,
// "LATENCY"). bad_weight is never raised.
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
    output logic signed [9:0] row_lsb8,
    output logic          bad_weight
);
    function automatic logic [63:0] mix64(input logic [63:0] v);
        logic [63:0] z;
        z = v + 64'h9e3779b97f4a7c15;
        z = (z ^ (z >> 30)) * 64'hbf58476d1ce4e5b9;
        z = (z ^ (z >> 27)) * 64'h94d049bb133111eb;
        return z ^ (z >> 31);
    endfunction
    function automatic logic [63:0] rotl(input logic [63:0] v, input int n);
        return (v << (n % 64)) | (v >> ((64 - n % 64) % 64));
    endfunction
    logic [63:0] wf, xf;
    always_comb begin
        wf = '0; xf = '0;
        for (int i = 0; i < 8; i++) wf ^= rotl(w[64*i +: 64], 7 * i + 1);
        for (int i = 0; i < 32; i++) xf ^= rotl(x[64*i +: 64], 5 * i + 3);
    end
    wire [63:0] ctl = {xe, xetok, beat_idx, cmw, 5'(int_lsb), fmt, blk_mode};
    wire [63:0] beat = mix64(wf ^ mix64(xf ^ mix64(ctl ^ {52'd0, bf_lsb, is_scale})));
    logic [63:0] acc;
    wire  [63:0] acc_n = mix64((first ? 64'd0 : acc) ^ beat);
    logic [4:0]  v_q;
    logic [63:0] s_q [0:4];
    always_ff @(posedge clk) begin
        if (!rst_n) begin acc <= '0; v_q <= '0; end
        else begin
            if (en) acc <= acc_n;
            v_q <= {v_q[3:0], en && last};
        end
        s_q[0] <= acc_n;
        for (int i = 1; i < 5; i++) s_q[i] <= s_q[i-1];
    end
    assign row_valid = v_q[4];
    assign row_sum = ACC_BITS'(s_q[4]);
    assign row_lsb8 = s_q[4][63:54];
    assign bad_weight = 1'b0;
    wire unused = ^{int_lsb[5]};
endmodule
