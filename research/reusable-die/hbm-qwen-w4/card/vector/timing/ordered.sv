// Isolate the complete eight-term recurrence, including its scalar FP32
// fallback. The input register models a separate square-store output bank.
module av_lane(
    input logic clk, live, start, valid,
    input logic [255:0] terms_in,
    output logic [31:0] total,
    output logic [2:0] offset,
    output logic fault
);
    logic [255:0] squares;
    wire [31:0] next_sum;
    wire [3:0] next_offset;
    wire sum_error;
    q533_ordered8 reduce(.acc(total),.terms(squares),.offset,.next_sum,.next_offset,.fault(sum_error));
    always_ff @(posedge clk) begin
        squares<=live ? terms_in : '0;
        if(!live || start) begin
            total<=0; offset<=0; fault<=0;
        end else if(valid) begin
            total<=next_sum;
            offset<=next_offset==8 ? 0 : next_offset[2:0];
            if(sum_error) fault<=1;
        end
    end
endmodule
