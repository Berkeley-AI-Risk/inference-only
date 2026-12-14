// One full row scaler of eight. Register the selected chunk of the row
// buffer as the input, preserving all 40 integer bits and both FP32 scales.
module av_lane(
    input logic clk, rst_n, clear, valid,
    input logic signed [39:0] row,
    input logic [31:0] scale, vector_scale,
    output wire out_valid,
    output wire [15:0] result,
    output wire out_error
);
    logic signed [39:0] integer_sum;
    logic [31:0] factor, row_scale;
    logic in_valid;
    always_ff @(posedge clk) begin
        if(!rst_n || clear) begin integer_sum<=0; factor<=0; row_scale<=0; in_valid<=0; end
        else begin integer_sum<=row; factor<=vector_scale; row_scale<=scale; in_valid<=valid; end
    end
    qwen_projection_scale scale_lane(.clk,.rst_n,.clear,.in_valid,.in_ready(),.integer_sum,
        .row_scale,.vector_scale(factor),.out_valid,.out_ready(1'b1),.result,.out_error);
endmodule
