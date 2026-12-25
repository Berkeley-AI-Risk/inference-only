// Interface tests for the K/V history check (rtl/ergo_kv_digest.sv). No model image, memory contents or internal probes.
// The source drives the advertised AP=16 attention protocol, including bubbles.
// The full K/V path bench separately compares the real datapath with attn_fx.
module tb_kv_response;
    logic clk, rst_n, waiting, qk, valid, valid_n, data_bad;
    logic [7:0] layer_id, user_id;
    logic [31:0] seq, reply_seq;
    wire take, fault_d, fault_l;
    ergo_kv_ao_guard consumer (
        .clk, .rst_n, .await_ao(waiting), .qk_valid(qk), .qk_layer(8'd31), .qk_user(8'd1),
        .qk_seq(seq), .ao_valid(valid), .ao_valid_n(valid_n), .ao_layer(layer_id),
        .ao_user(user_id), .ao_seq(reply_seq), .data_bad,
        .ao_take(take), .protocol_fault(fault_d), .logic_fault(fault_l));

    localparam int G = 131072 / 16;
    // Eight full expert pairs at one beat/lane/clock plus a synthetic refresh allowance.
    localparam int STALL = 8 * (272 + 272) + 2048;
    logic start, k_valid, v_valid, out_ready;
    logic [3:0] phase;
    wire schedule_bad, late, out_ok;
    logic k_window, v_window;
    wire k_ready = phase == 2 && k_window;
    wire v_ready = phase == 6 && v_window;
    ergo_kv_sched schedule (
        .clk, .rst_n, .wipe(1'b0), .abort(1'b0), .on(rst_n), .erase_done(2'b11),
        .start_valid(start), .length(21'd131072), .k_valid, .v_valid, .out_ready,
        .out_fire(phase == 8 && out_ready), .start_ready(phase == 1), .k_ready, .v_ready,
        .out_valid(phase == 8), .phase, .ph_bad(schedule_bad), .dl_bad(late), .out_ok);

    int elapsed;
    task automatic tick;
        #1;
        if (rst_n && (schedule_bad || late || (phase == 8) != out_ok))
            $fatal(1, "schedule disagreement in phase %d at %d", phase, elapsed);
        clk = 1; #1; clk = 0; elapsed++;
    endtask
    task automatic init;
        clk = 0; rst_n = 0; waiting = 0; qk = 0; valid = 0; valid_n = 1;
        layer_id = 31; user_id = 1; data_bad = 0; reply_seq = 1;
        phase = 0; start = 0; k_valid = 0; v_valid = 0;
        k_window = 0; v_window = 0; out_ready = 0;
        tick(); rst_n = 1; tick(); phase = 1;
        if (seq != 1 || fault_d || fault_l) $fatal(1, "initial state");
    endtask
    task automatic request;
        waiting = 1; qk = 1; reply_seq = seq; tick(); qk = 0;
        if (fault_d || fault_l) $fatal(1, "request rejected");
    endtask
    task automatic respond(input logic accept, input logic expect_l);
        valid = 1; valid_n = 0; #1;
        if (take != accept) $fatal(1, "wrong take");
        tick(); waiting = 0; valid = 0; valid_n = 1;
        repeat (2) tick();
        if (fault_l != expect_l || fault_d != (!accept && !expect_l))
            $fatal(1, "wrong sticky class D=%d L=%d", fault_d, fault_l);
    endtask
    initial begin
        init(); request();
        start = 1; tick(); start = 0; elapsed = 0;
        phase = 2; k_window = 1;
        repeat (STALL) tick();
        k_valid = 1; repeat (G) tick(); k_valid = 0; k_window = 0;
        repeat (21) tick();
        phase = 3; repeat (G+14) tick();
        phase = 4; repeat (6) tick();
        phase = 5; repeat (28) tick();
        phase = 6; v_window = 1; v_valid = 1; repeat (G) tick();
        v_window = 0; v_valid = 0; repeat (17) tick();
        phase = 7; repeat (5) tick();
        phase = 8; repeat (96) tick(); out_ready = 1; tick();
        $display("AP16 length=131072 bubble=%0d run_clocks=%0d deadline=%0d", STALL, elapsed, 4*65536+512+16*G);
        phase = 1; out_ready = 0; respond(1,0);
        request(); if (reply_seq != 2) $fatal(1, "second sequence");
        respond(1,0);
        // An accepted reply consumes its request. A second copy is unsolicited.
        respond(0,0);
        for (int value = 0; value < 2; value++) begin
            init(); request(); valid = value[0]; valid_n = value[0]; #1;
            if (take) $fatal(1, "accepted equal valid rails");
            tick(); valid = 0; valid_n = 1; repeat (2) tick();
            if (fault_d || !fault_l || take) $fatal(1, "equal rails must latch L");
        end
        init(); request(); waiting = 0; tick(); repeat (2) tick();
        if (!fault_d || fault_l || take) $fatal(1, "early await_ao drop must latch D");
        $display("PASS repeated reply D, both equal valid pairs L, early await_ao drop D");
        init(); request(); layer_id = 32; respond(0,0);
        init(); request(); user_id = 0; respond(0,0);
        init(); request(); reply_seq = 2; respond(0,0);
        init(); respond(0,0);
        init(); request(); data_bad = 1; respond(0,1);
        init(); request(); layer_id = 32; data_bad = 1; respond(0,1);
        init(); request(); repeat (16777215) tick(); respond(1,0);
        init(); request(); repeat (16777215) tick();
        if (fault_d || fault_l) $fatal(1, "early timeout");
        tick(); repeat (2) tick();
        if (!fault_d || fault_l || take) $fatal(1, "missing response");
        $display("PASS schedule, labels, sequence, parity status, class priority, final legal response and timeout");
        $finish;
    end
endmodule
