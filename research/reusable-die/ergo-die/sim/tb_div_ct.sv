// tb_div_ct.sv (the answer time must not depend on the operands): ergo_div_ct (rtl/ergo_attention.sv) against the bare HardFloat
// divider it wraps (../copied/hardened/divSqrtRecFN_small.v).
// Both get the same division in the same clock. For every operation it checks that
//   - the result matches and the flags match with invalid added for zero, infinite or NaN operands;
//   - the wrapper answers (outValid) exactly LAT = 25 clocks after entry, whatever the operands, and in no other clock;
//   - the wrapper's inReady is low from entry until the answer clock, and high in it (back-to-back entry is tested).
// It reports the bare divider's latencies, which vary with the operands. Operands: half the time ergo_attention's own
// case (a = 1.0, b = a softmax total: a normal number from 1.0 up to 2^20), otherwise random float32 bit patterns,
// zeros, infinities, NaNs, subnormals, negatives and powers of two. Define NEGATIVE to put the bare divider in the
// wrapper's place: a control that must FAIL the latency checks.
`timescale 1ns/1ps
module tb_div_ct;
    localparam int LAT = 25, N = 200000;
    reg clk = 0, nReset = 0;
    always #1 clk = ~clk;
    reg [31:0] fa, fb;
    reg inValid = 0;
    wire [32:0] ra, rb;
    fNToRecFN #(8,24) ca(.in(fa), .out(ra));
    fNToRecFN #(8,24) cb(.in(fb), .out(rb));
    wire rdyN, valN, rdyO, valO, sqO;
    wire [32:0] outN, outO;
    wire [4:0] flN, flO;
`ifdef NEGATIVE
    wire sqN;
    divSqrtRecFN_small #(8,24,0) dn(.nReset(nReset), .clock(clk), .control(1'b1), .inReady(rdyN), .inValid(inValid),
        .sqrtOp(1'b0), .a(ra), .b(rb), .roundingMode(3'b000), .outValid(valN), .sqrtOpOut(sqN), .out(outN),
        .exceptionFlags(flN));
`else
    ergo_div_ct #(8,24) dn(.nReset(nReset), .clock(clk), .inReady(rdyN), .inValid(inValid), .a(ra), .b(rb),
        .outValid(valN), .out(outN), .exceptionFlags(flN));
`endif
    divSqrtRecFN_small #(8,24,0) dold(.nReset(nReset), .clock(clk), .control(1'b1), .inReady(rdyO),
        .inValid(inValid && rdyN), .sqrtOp(1'b0), .a(ra), .b(rb), .roundingMode(3'b000), .outValid(valO),
        .sqrtOpOut(sqO), .out(outO), .exceptionFlags(flO));
    function automatic [31:0] pick();
        int r; r = $urandom % 16;
        case (r)
            0: pick = 32'h00000000; 1: pick = 32'h80000000; 2: pick = 32'h7f800000; 3: pick = 32'hff800000;
            4: pick = 32'h7fc00000 | ($urandom & 32'h003fffff);              // quiet NaN
            5: pick = 32'h7f800001 | ($urandom & 32'h003fffff);              // signalling NaN
            6: pick = $urandom & 32'h807fffff;                                // subnormal or zero
            7: pick = {1'b0, 8'd127 + 8'($urandom % 9) - 8'd4, 23'd0};        // powers of two
            8: pick = {1'b0, 8'd1 + 8'($urandom % 3), 23'($urandom)};          // smallest normals
            9: pick = {1'b0, 8'd252 + 8'($urandom % 3), 23'($urandom)};       // largest normals
            default: pick = $urandom;
        endcase
    endfunction
    function automatic [31:0] total();                                        // ergo_attention's denominators
        int r; r = $urandom % 4;
        case (r)
            0: total = {1'b0, 8'd127, 23'd0};                                  // exactly 1.0 (one position)
            1: total = {1'b0, 8'd127 + 8'($urandom % 4), 23'($urandom)};       // 1.0 to 16
            2: total = {1'b0, 8'd127 + 8'($urandom % 16), 23'($urandom)};      // up to 2^16 (32,768 positions of 1.0)
            default: total = {1'b0, 8'd127 + 8'($urandom % 20), 23'($urandom)};  // below 2^20
        endcase
    endfunction
    int ops = 0, bad = 0, badLat = 0, badReady = 0, b2b = 0, histO[64], nrm = 0, attn = 0;
    function automatic logic special(input logic [31:0] x);
        return x[30:0] == 0 || &x[30:23];
    endfunction
    int tO, special_ops = 0;
    reg [32:0] gotO; reg [4:0] gotFlO; reg seenO;
    initial begin
        for (int i = 0; i < 64; i++) histO[i] = 0;
        repeat (4) @(posedge clk); nReset <= 1; @(posedge clk); #0.1;
        while (ops < N) begin
            if ($urandom % 2) begin fa = 32'h3f800000; fb = total(); attn++; end
            else begin fa = pick(); fb = pick(); end
            inValid = 1;
            #0.1; if (!rdyN) begin
                $display("FAIL not ready at entry, op %0d (rdyN %b rdyO %b)", ops, rdyN, rdyO);
                bad++; break;
            end
            @(posedge clk); #0.1; inValid = 0; seenO = 0;
            for (int c = 0; c <= LAT; c++) begin  // c = clock edges since the entry edge
                if (valO && !seenO) begin seenO = 1; gotO = outO; gotFlO = flO; tO = c; end
                if (c < LAT && (valN || rdyN)) badReady++;
                if (c == LAT) begin
                    if (!valN || !rdyN) badLat++;
                    if (!seenO) begin $display("FAIL bare divider did not answer by %0d, op %0d", LAT, ops); bad++; end
                    else begin
                        histO[tO]++;
                        if (special(fa) || special(fb)) special_ops++;
                        if (gotO !== outN || (gotFlO | {special(fa) || special(fb), 4'b0}) !== flN) begin
                            bad++;
                            if (bad < 10) $display("MISMATCH op %0d a %08h b %08h bare %09h/%02h wrapper %09h/%02h",
                                                   ops, fa, fb, gotO, gotFlO, outN, flN);
                        end
                    end
                    if ($urandom % 2) begin b2b++; break; end   // enter the next operation in this answer clock
                end
                @(posedge clk); #0.1;
            end
            ops++;
            if ($urandom % 997 == 0) begin nReset = 0; @(posedge clk); #0.1; nReset = 1; nrm++; end
        end
        $display("ops %0d (attention operands %0d) back-to-back %0d resets %0d", ops, attn, b2b, nrm);
        $display("special operand pairs %0d", special_ops);
        $write("bare divider latencies:"); for (int i = 0; i < 64; i++) if (histO[i]) $write(" %0d:%0d", i, histO[i]); $display("");
        $display("wrapper latency %0d always: %0s; ready/valid early: %0d; result or flag mismatches: %0d", LAT,
                 badLat == 0 ? "yes" : "NO", badReady, bad);
        if (ops == N && special_ops > 0 && special_ops < N && bad == 0 && badLat == 0 && badReady == 0) $display("PASS"); else $display("FAIL");
        $finish;
    end
endmodule
