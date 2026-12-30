`timescale 1ns/1ps
module test_expiry;
    bit clk, power, session, grant, step, read_request, reply, token, altered;
    bit [63:0] now;
    wire append_ok, step_ok, publish, runtime, expired, failed;
    wire owned, live, issue, drained;
    wire [63:0] drops;
    localparam logic [63:0] START = 64'd123, DEADLINE = START + 64'd20000000;

    // Keep Home enabled to isolate the local trusted-time deadline. The
    // nonce, signature and model checks are upstream of this module.
    combined_lease_guard dut (
        .clk(clk), .power_reset_n(power), .session_reset_n(session),
        .admitted_i(1'b1), .context_valid_i(1'b1), .home_enabled_i(1'b1),
        .home_failed_i(1'b0), .new_lease_i(grant), .context_i(256'h7354),
        .epoch_i(32'd1), .trusted_now_i(now), .clear_i(1'b0), .consumer_idle_i(1'b0),
        .step_valid_i(step), .step_ready_i(1'b1), .token_valid_i(token),
        .token_ready_i(1'b1), .append_allowed_o(append_ok), .step_allowed_o(step_ok),
        .publication_allowed_o(publish), .runtime_reset_n_o(runtime), .expired_o(expired),
        .failed_o(failed), .memory_read_accepted_i(read_request), .memory_response_i(reply),
        .memory_response_owned_o(owned), .memory_response_live_o(live),
        .memory_issue_allowed_o(issue), .drained_o(drained), .dropped_response_count_o(drops)
    );

    always #1 clk = !clk;
    initial begin
        altered = $test$plusargs("alter");
        repeat (3) @(negedge clk);
        power = 1;
        session = 1;
        now = START;
        grant = 1;
        @(negedge clk);
        grant = 0;
        if (!runtime || !issue || !step_ok || !append_ok || publish || expired || failed)
            $fatal(1, "Grant did not open");
        step = 1;
        read_request = 1;
        @(negedge clk);
        step = 0;
        read_request = 0;
        now = DEADLINE - 2;
        @(negedge clk);
        if (!publish || !owned || !live || drained || failed || step_ok)
            $fatal(1, "No outstanding step or memory read");
        now = altered ? DEADLINE : DEADLINE - 1;
        token = 1;
        reply = 1;
        // Sample the combinational authorization used for this very edge.
        @(posedge clk);
        if (altered) begin
            if (publish || live || issue || append_ok || step_ok || runtime)
                $fatal(1, "EXPIRED_PERMISSION_LIVE");
            if (!expired || !owned) $fatal(1, "No expiry or read owner");
        end else if (!publish || !live || !runtime || !issue || !owned || expired || failed)
            $fatal(1, "Permission ended too soon");
        @(negedge clk);
        token = 0;
        reply = 0;
        if (owned || !drained || publish) $fatal(1, "Did not retire response");
        if (altered) begin
            if (!failed || runtime || drops != 1) $fatal(1, "No latched expiry or drop");
            $display("PASS expiry denied token and dropped return at deadline");
        end else begin
            if (failed || !runtime || !step_ok || drops != 0) $fatal(1, "Lost live grant");
            $display("PASS expiry permitted token one tick before deadline");
        end
        $finish;
    end
endmodule
