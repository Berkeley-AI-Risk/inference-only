`timescale 1ns/1ps
module test_opcode;
    // Use the routed UART divider and send a complete frame through the RX pin.
    localparam int CYCLES = 436;
    bit clk, reset_n, altered, rx, reply;
    wire tx, clear, command, step, received;
    wire [8:0] token;
    wire [7:0] octet;
    int commands;
    bit [7:0] frame [0:4];
    bit [7:0] expected [0:4];

    tlm_token_uart #(.CLKS_PER_BIT(CYCLES)) dut (
        .clk(clk), .rst_n(reset_n), .uart_rx(rx), .uart_tx(tx),
        .clear_o(clear), .cmd_valid(command), .cmd_step(step), .cmd_token(token),
        .ready_i(1'b1), .outstanding_i(1'b0), .rep_valid(reply),
        .rep_kind(2'd2), .rep_token(9'd7)
    );
    fixed_uart_rx #(.CLKS_PER_BIT(CYCLES)) monitor (
        .clk(clk), .rst_n(reset_n), .serial_i(tx), .byte_valid_o(received), .byte_o(octet)
    );

    always #1 clk = !clk;
    always @(posedge clk) begin
        if (reset_n && clear) $fatal(1, "Unexpected CLEAR");
        reply <= command;
        if (command) begin
            if (altered) $fatal(1, "OPCODE_DISPATCHED");
            if (!step || token != 0) $fatal(1, "Wrong STEP");
            commands <= commands + 1;
        end
    end

    task automatic send(input bit level);
        rx = level;
        repeat (CYCLES) @(negedge clk);
    endtask

    initial begin
        repeat (60000) @(posedge clk);
        $fatal(1, "UART timeout");
    end

    initial begin
        altered = $test$plusargs("alter");
        $readmemh(altered ? "other.hex" : "step.hex", frame);
        $readmemh(altered ? "error.hex" : "reply.hex", expected);
        rx = 1;
        repeat (4) @(negedge clk);
        reset_n = 1;
        repeat (CYCLES) @(negedge clk);
        for (int i = 0; i < 5; i++) begin
            send(0);
            for (int j = 0; j < 8; j++) send(frame[i][j]);
            send(1);
        end
        for (int i = 0; i < 5; i++) begin
            while (!received) @(negedge clk);
            if (octet !== expected[i]) $fatal(1, "Wrong reply byte %0d", i);
            @(negedge clk);
        end
        repeat (CYCLES) @(negedge clk);
        if (commands != (altered ? 0 : 1)) $fatal(1, "Unexpected command count");
        if (altered) $display("PASS opcode refused 03 with a valid CRC");
        else $display("PASS opcode dispatched STEP and returned token 7");
        $finish;
    end
endmodule
