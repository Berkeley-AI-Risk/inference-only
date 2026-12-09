// Area/timing block for item 3 (the memory architecture): one lane's MAC exactly as in hbm_stream_lane
// (64 int8 weights x 64 int16 codes summed into a 40-bit accumulator per clock), with its
// operand and accumulator registers. Not used in simulation.
module lane_mac #(parameter int ACC_BITS = 40)(
    input  logic clk, rst_n, consume, first_chunk,
    input  logic [511:0] w_in, input logic [1023:0] act_in,
    output logic signed [ACC_BITS-1:0] acc
);
    logic [511:0] w; logic [1023:0] act; logic first, v;
    always_ff @(posedge clk) begin w <= w_in; act <= act_in; first <= first_chunk; v <= consume; end
    logic signed [ACC_BITS-1:0] dot;
    always_comb begin
        dot = '0;
        for (int i = 0; i < 64; i++) dot = dot + ACC_BITS'($signed(w[8*i +: 8]) * $signed(act[16*i +: 16]));
    end
    always_ff @(posedge clk) if (!rst_n) acc <= '0; else if (v) acc <= (first ? '0 : acc) + dot;
endmodule
