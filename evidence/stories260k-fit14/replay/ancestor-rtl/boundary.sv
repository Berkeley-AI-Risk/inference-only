`timescale 1ns/1ps
// The raw button and PLL lock are sampled only at rising core edges. Move
// their qualified reset to the falling edge so all leaf and controller
// enables see the same reset on both sides of the next observed rising edge.
module stories260k_boundary (
    input wire clk, reset_button, pll_lock, uart_rx,
    output wire uart_tx
);
    (* async_reg="true", syn_preserve=1 *) logic [1:0] button_sync = 2'b11;
    (* async_reg="true", syn_preserve=1 *) logic [1:0] lock_sync = 2'b00;
    logic service_rst_n = 1'b0;
    always_ff @(posedge clk) begin
        button_sync <= {button_sync[0], reset_button};
        lock_sync <= {lock_sync[0], pll_lock};
    end
    always_ff @(negedge clk)
        service_rst_n <= !button_sync[1] && lock_sync[1];
    stories260k_service service (.clk(clk), .rst_n(service_rst_n),
                                 .uart_rx(uart_rx), .uart_tx(uart_tx));
endmodule
