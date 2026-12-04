// Two registers written with nonblocking assignments in one always block.
// IEEE semantics: b must receive the OLD value of a (a 2-stage shift register),
// and m[idx] must use the OLD idx.
module nbtest (input clk, input d, input [1:0] din, output reg a, output reg b,
               output reg [1:0] idx, output reg [3:0] m);
  always @(posedge clk) begin
    a <= d;
    b <= a;
    idx <= din;
    m[idx] <= d;
  end
endmodule
