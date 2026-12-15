`timescale 1ns/1ps
`default_nettype none
// Drive the physical gate at its shared-verifier seam. The Python driver
// authenticates both frames and schedules each successful verdict.
module tb_renewal_deadlines;
    `include "fixture.svh"
    reg clk = 0, reset_n = 0, nonce_valid = 1;
    always #5 clk = ~clk;
    reg [255:0] nonce = FIRST_NONCE;
    reg [7:0] frames [0:2839];
    reg [7:0] data;
    reg valid = 0, last = 0, done = 0;
    wire send, send_last, ready, enabled, failed, accepted, start;
    wire [7:0] request_byte;

    home_boot_gate #(
        .USE_SHARED_VERIFIER(1'b1), .DEVICE_ID(DEVICE), .GEOMETRY(GEOMETRY),
        .RESPONSE_LIMIT_CYCLES(LIMIT), .LEASE_CYCLES(LEASE), .RENEW_LEAD_CYCLES(LEAD)
    ) dut (
        .clk(clk), .reset_n(reset_n), .nonce_valid_i(nonce_valid),
        .nonce_fault_i(1'b0), .nonce_i(nonce), .admitted_root_valid_i(1'b1),
        .model_fault_i(1'b0), .admitted_root_i(ROOT),
        .request_valid_o(send), .request_byte_o(request_byte),
        .request_last_o(send_last), .request_ready_i(1'b1),
        .grant_valid_i(valid), .grant_last_i(last), .grant_byte_i(data),
        .grant_ready_o(ready), .inference_enabled_o(enabled), .failed_o(failed),
        .new_lease_o(accepted), .shared_start_o(start),
        .shared_signature_address_i(11'd0), .shared_message_address_i(8'd0),
        .shared_busy_i(1'b0), .shared_done_i(done), .shared_valid_i(done),
        .shared_fault_i(1'b0)
    );

    integer tick, issue, count, verdict, age, base, offset;
    reg late_frame;
    initial begin
        if (!$value$plusargs("issue=%d", issue) || !$value$plusargs("bytes=%d", count)
                || !$value$plusargs("verdict=%d", verdict))
            $fatal(1, "missing renewal stimulus");
        $readmemh("frames.hex", frames);
        repeat (3) @(negedge clk);
        reset_n = 1;
        wait (send);
        @(negedge clk);
        nonce = SECOND_NONCE;
        // Hold back any third nonce, so the renewed lease also expires.
        for (tick = 0; tick <= issue + LEASE; tick = tick + 1) begin
            nonce_valid = tick == issue - 2;
            base = tick < issue ? 0 : 1420;
            age = tick < issue ? tick : tick - issue;
            // For a late reply, offer all bytes after timeout. None may
            // transfer and the gate must never start verification.
            late_frame = count == 0 && verdict >= 0 && tick >= issue + LIMIT;
            offset = late_frame ? age - LIMIT : age - 128;
            valid = offset >= 0 && offset < (tick < issue || late_frame ? 1420 : count);
            data = valid ? frames[base + offset] : 0;
            last = valid && offset == 1419;
            done = tick == FIRST_VERDICT || (tick == verdict && count == 1420);
            #1; // Observe settled permission before the next rising edge.
            if (send !== (age < 128) || (send &&
                    (request_byte !== frames[base + age] || send_last !== (age == 127))))
                $fatal(1, "request mismatch at %0d", tick);
            if (valid && ready !== !late_frame)
                $fatal(1, "grant readiness mismatch at %0d", tick);
            if (start !== (age == 1550 && (base == 0 || count == 1420)))
                $fatal(1, "unexpected verifier start at %0d", tick);
            $display("TRACE %0d %b%b%b", tick, enabled, failed, accepted);
            @(negedge clk);
        end
        $finish;
    end
    initial begin
        #(30 * LEASE);
        $fatal(1, "gate simulation timed out");
    end
endmodule
`default_nettype wire
