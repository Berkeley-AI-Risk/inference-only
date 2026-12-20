// Directed reachability witness for the controller with abstract verdicts.
module witness;
    logic clk = 0, por_n = 0, revoke = 0, grant_valid = 0;
    logic [2559:0] frame = 0;
    logic cmd_valid = 0, out_ready = 0;
    logic [1:0] cmd = 0;
    logic [17:0] cmd_token = 0;
    logic [3:0] die_complete = 0;
    wire purge, grant_ready, cmd_ready, out_valid, fault, start, retire, permit;
    wire [17:0] out_token, token;
    wire [11:0] position, erase_idx;
    wire [31:0] session;
    q533_service dut(.clk, .por_n, .clear(1'b0), .revoke,
        .grant_key(256'd0), .card_id(128'd42), .keys_ready(1'b1), .key_fault(1'b0),
        .boot_epoch(16'd5), .grant_valid, .grant_data(frame), .cmd_valid, .cmd,
        .cmd_token, .out_ready, .die_ready(4'hf), .die_complete, .die_fault(4'd0),
        .predictions({4{18'd11}}), .link_fault(1'b0), .*);
    integer replies = 0;
    always @(posedge clk) if (out_valid && out_ready) replies <= replies + 1;
    task automatic tick;
        begin #2; clk = 1; #2; clk = 0; #1; end
    endtask
    task automatic send;
        begin
            grant_valid = 1;
            #1;
            if (grant_ready !== 1) $fatal(1, "record not accepted");
            tick();
            grant_valid = 0;
        end
    endtask
    task automatic verdict(input integer seqno, input integer old_limit, input integer limit);
        begin
            frame[671:640] = session;
            frame[703:672] = seqno;
            frame[799:736] = old_limit;
            frame[863:800] = limit;
            dut.authority.opener.plain = frame;
            dut.authority.opener.opened = 1;
            #1;
        end
    endtask
    task automatic finish_verdict;
        begin
            tick();
            dut.authority.opener.opened = 0;
            #1;
        end
    endtask
    task automatic reply;
        begin
            cmd_valid = 1;
            cmd = 1;
            cmd_token = 0;
            #1;
            if (start !== 1) $fatal(1, "STEP missing");
            tick();
            cmd_valid = 0;
            die_complete = 4'hf;
            tick();
            die_complete = 0;
            #1;
            if ({out_valid,out_token} !== {1'b1,18'd11}) $fatal(1, "missing reply");
        end
    endtask
    task automatic begin_session(input integer gen);
        begin
            repeat (4096) begin
                if ({grant_ready,permit,out_valid,out_token} !== 0) $fatal(1, "scrub");
                tick();
            end
            if (session !== 32'h50000 + gen) $fatal(1, "generation");
            frame[2384+:4] = 13;
            send();
            frame[2384+:4] = 0;
            verdict(0, 0, 8);
            finish_verdict();
            if (permit !== 1 || dut.pending !== 0 || position !== 0) $fatal(1, "admission");
            cmd_valid = 1;
            cmd = 0;
            cmd_token = 9707;
            tick();
            out_ready = 0;
            reply();
        end
    endtask
    task automatic stopped;
        begin
            if ({permit,out_valid,out_token,dut.authority.age_q,dut.authority.until_q,
                 dut.authority.serial_q} !== 0) $fatal(1, "expected stop");
        end
    endtask
    initial begin
        dut.authority.opener.ready = 1;
        dut.authority.opener.opened = 0;
        dut.authority.opener.failed = 0;
        dut.authority.opener.plain = 0;
        frame[255:0] = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df;
        frame[511:256] = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a;
        frame[639:512] = 42;
        frame[735:704] = 32'h00020001;
        tick();
        por_n = 1;
        begin_session(1);
        send();
        verdict(1, 8, 12);
        finish_verdict();
        if (out_valid !== 1 || dut.authority.serial_q !== 1) $fatal(1, "renewal 1");
        out_ready = 1;
        tick();
        out_ready = 0;
        reply();
        send();
        verdict(2, 12, 16);
        finish_verdict();
        if (out_valid !== 1 || dut.authority.serial_q !== 2) $fatal(1, "renewal 2");
        repeat (4) tick();
        send();
        verdict(3, 16, 20);
        out_ready = 1;
        #1;
        if (dut.authority.age_q !== 15 || dut.authority.renewal_ok !== 1 ||
            out_valid !== 1 || purge !== 1) $fatal(1, "final edge");
        finish_verdict();
        stopped();
        if (replies !== 2) $fatal(1, "reply count");
        $display("PASS two live extensions and a final-edge transfer at expiry");

        begin_session(2);
        send();
        verdict(1, 8, 12);
        revoke = 1;
        out_ready = 1;
        #1;
        if (dut.authority.renewal_ok !== 1 || out_valid !== 0 || out_token !== 0 ||
            purge !== 1) $fatal(1, "revoke");
        finish_verdict();
        revoke = 0;
        #1;
        stopped();
        if (replies !== 2) $fatal(1, "revoked reply");
        $display("PASS revoke on a valid renewal verdict with a stalled reply");

        begin_session(3);
        repeat (5) tick();
        stopped();
        out_ready = 1;
        grant_valid = 1;
        verdict(1, 8, 12);
        if (grant_ready !== 0) $fatal(1, "late record");
        finish_verdict();
        grant_valid = 0;
        stopped();
        if (replies !== 2) $fatal(1, "expired reply");
        $display("PASS expiry under backpressure and late record");
        $finish;
    end
endmodule
