`timescale 1ns/1ps
module source_startup_test;
    logic clk = 0;
    wire tx;
    GSR GSR (.GSRI(1'b1));
    stories260k_boundary chip (.clk(clk), .reset_button(1'b0),
        .pll_lock(1'b1), .uart_rx(1'b1), .uart_tx(tx));

    initial begin
        #2;
        $display("Before first rising edge: rst_n=%b tx=%b", chip.service_rst_n, tx);
        if (chip.service_rst_n !== 1'b0 || tx !== 1'bx)
            $fatal(1, "Expected static reset and initially unassigned TX");
        #2 clk = 1;
        #2;
        $display("After first rising edge:  rst_n=%b tx=%b", chip.service_rst_n, tx);
        if (chip.service_rst_n !== 1'b0 || tx !== 1'b1)
            $fatal(1, "Expected the reset edge to put TX in idle");
        $finish;
    end
endmodule
