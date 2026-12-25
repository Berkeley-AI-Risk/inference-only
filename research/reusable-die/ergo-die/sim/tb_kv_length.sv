// Check reset, latching and retention of the length on ordinary starts.
// Use the largest legal MAXCTX so every length bit is exercised.
module tb_kv_length;
    logic clk, alive, start_valid;
    logic [3:0] phase;
    logic [20:0] length, n;
    logic [16:0] G;
    wire bad;
    ergo_kv_attn_guard #(.P(16), .MAXCTX(1048576)) guard (
        .clk, .alive, .erased(1'b1), .start_valid, .length,
        .k_take(1'b0), .qk_out(1'b0), .ex_out(1'b0), .sum_done(1'b0),
        .recip_done(1'b0), .v_take(1'b0), .acc_v(1'b0), .out_ready(1'b0),
        .phase, .n, .G, .issued(17'd0), .landed(17'd0), .fin_cnt(3'd0), .bad);
    task automatic tick;
        #1;
        if (bad !== 1'b0) $fatal(1, "unexpected control status, length %d", n);
        clk = 1; #1; clk = 0;
    endtask
    task automatic test_start(input logic [20:0] size);
        alive = 0; start_valid = 0; phase = 0; n = 0; G = 0; length = 0; tick();
        if (guard.n_n !== '1) $fatal(1, "length reset");
        alive = 1; tick();
        phase = 1; length = size; start_valid = 1; tick();
        phase = (size == 0 || size > 1048576) ? 8 : 2;
        n = size; G = 17'((32'(size) + 15) / 16);
        start_valid = 0; length = 0; repeat (3) tick();
        if (guard.n_n !== ~size) $fatal(1, "length capture %0d", size);
    endtask
    initial begin
        clk = 0;
        for (int b=0; b<=20; b++) test_start(21'd1 << b);
        test_start(15); test_start(17); test_start(131071);
        test_start(0); test_start(1048577);
        $display("PASS R14 reset, 21 length bits, group boundaries, invalid lengths and retention");
        $finish;
    end
endmodule
