module s14_prom_modes (input clk, ce, input [13:0] ad,
                       output [31:0] one, four, sixteen);
pROM #(.BIT_WIDTH(1), .READ_MODE(1'b0), .RESET_MODE("SYNC")) w1
 (.CLK(clk), .CE(ce), .OCE(1'b0), .RESET(1'b0), .AD(ad), .DO(one));
pROM #(.BIT_WIDTH(4), .READ_MODE(1'b0), .RESET_MODE("SYNC")) w4
 (.CLK(clk), .CE(ce), .OCE(1'b0), .RESET(1'b0), .AD(ad), .DO(four));
pROM #(.BIT_WIDTH(16), .READ_MODE(1'b0), .RESET_MODE("SYNC")) w16
 (.CLK(clk), .CE(ce), .OCE(1'b0), .RESET(1'b0), .AD(ad), .DO(sixteen));
endmodule
