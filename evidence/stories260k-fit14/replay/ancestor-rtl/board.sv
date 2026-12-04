`timescale 1ns/1ps
module stories260k_board (
    input wire clk_50mhz, reset_button, uart_rx,
    output wire uart_tx
);
    wire core_clk, locked;
    // The board oscillator also clocks the vendor's lock/calibration circuit.
    // The exposed button is sampled exclusively in stories260k_boundary.
    Gowin_PLL pll (.clkin(clk_50mhz), .init_clk(clk_50mhz),
                   .enclk0(1'b1), .enclk1(1'b0), .enclk2(1'b0),
                   .clkout0(core_clk), .clkout1(), .clkout2(),
                   .lock(locked), .reset(1'b0));
    stories260k_boundary chip (.clk(core_clk), .reset_button(reset_button),
                               .pll_lock(locked), .uart_rx(uart_rx), .uart_tx(uart_tx));
endmodule
