// One full activation-code lane of 32. Include registers on the activation
// and scale inputs to expose the real alignment and preshift path.
module av_lane(
    input logic clk, rst_n, clear, valid,
    input logic [15:0] sample,
    input logic [31:0] scale,
    output wire out_valid,
    output wire signed [15:0] code
);
    logic [15:0] activation;
    logic [31:0] factor;
    logic in_valid;
    always_ff @(posedge clk) begin
        if(!rst_n || clear) begin activation<=0; factor<=0; in_valid<=0; end
        else begin activation<=sample; factor<=scale; in_valid<=valid; end
    end
    qwen_exact_activation_pipeline quant(.clk,.rst_n,.clear,.in_valid,.activation,
        .vector_scale(factor),.out_valid,.code);
endmodule
