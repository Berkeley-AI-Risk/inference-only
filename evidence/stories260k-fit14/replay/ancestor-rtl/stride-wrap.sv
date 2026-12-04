module s14_stride(input [8:0] row, output [23:0] product);
  MULT12X12 unit(.DOUT(product), .A({3'b000, row}), .B(12'd172),
                 .CLK(2'b00), .CE(2'b11), .RESET(2'b00));
endmodule
