// Focused post-reset checks on the real arithmetic, storage and address source.
// The outer rank and its other copies are deliberately outside this unit test.
module tb;
    reg clk=0, por_n=0, rst_n=0;
    reg start=0, score_valid=0, operands=0;
    reg poison=0, fill=0, inspect=0, inspect_memory=0;
    wire [10:0] sweep;
    wire sm_ready, sm_in, sm_valid, sm_error, sm_last;
    wire [14:0] sm_index;
    wire [31:0] probability;
    wire av_ready, av_in, av_valid, av_error;
    wire [15:0] av_result;
    wire qk_in, qk_valid, qk_error;
    wire [15:0] score;

    q533_attention_sweep scrub(.clk(clk), .por_n(por_n), .rst_n(rst_n), .sweep(sweep));
    qwen_softmax sm(.clk(clk),.rst_n(rst_n),.clear(1'b0),.sweep(sweep),
        .start_valid(start),.start_ready(sm_ready),.context_length(16'd2),
        .in_valid(score_valid),.in_ready(sm_in),.score(32'h3f80_3f80),
        .out_valid(sm_valid),.out_ready(1'b0),.out_error(sm_error),.out_index(sm_index),
        .out_last(sm_last),.probability(probability));
    qwen_av128_pair #(.LANES(1)) av(.clk(clk),.rst_n(rst_n),.clear(1'b0),
        .start_valid(start),.start_ready(av_ready),.context_length(16'd2),
        .in_valid(operands),.in_ready(av_in),.probabilities(32'h3f00_3f00),.values(32'h4040_3f80),
        .out_valid(av_valid),.out_ready(1'b0),.result(av_result),.out_error(av_error));
    qwen_qk_dot128 qk(.clk(clk),.rst_n(rst_n),.clear(1'b0),
        .in_valid(operands),.in_ready(qk_in),.query({128{16'h3f80}}),.key({128{16'h3f80}}),
        .out_valid(qk_valid),.out_ready(1'b0),.score(score),.out_error(qk_error));

    // Test-only hierarchical deposits and four-state comparisons, generated
    // by verify.py. None of these writes belong to the synthesizable design.
    `include "inspect.svh"

    task tick;
        begin #1; clk=1; #1; clk=0; #1; end
    endtask

    task erase(input integer cold);
        integer n;
        begin
            rst_n=0;
            if (cold) begin
                // Dirty every data register and every word, including the
                // deferred write and its address, with nonzero bit patterns.
                poison=1; fill=1; #1; poison=0; fill=0;
            end
            // Keep nonzero inputs asserted, including valid, during reset.
            score_valid=1; operands=1; start=1;
            for (n=0;n<4096;n=n+1) begin
                if (sweep !== n[10:0]) $fatal(1,"sweep clock %0d gave %h",n,sweep);
                tick;
                if ({sm_valid,av_valid,qk_valid} !== '0) $fatal(1,"valid after wipe");
                if (n==1 || n==2047 || n==4095) begin
                    inspect=1; #1; inspect=0;
                end
                if (n==2047 || n==4095) begin
                    inspect_memory=1; #1; inspect_memory=0;
                    if (cold && n==2047) begin fill=1; #1; fill=0; end
                end
            end
            if (sweep !== 0) $fatal(1,"counter failed to wrap");
            score_valid=0; operands=0; start=0;
            rst_n=1; #1;
        end
    endtask

    task run(input integer interrupt);
        integer wait_cycles;
        begin
            if ({sm_ready,av_ready} !== 2'b11) $fatal(1,"restart");
            start=1; tick; start=0;
            score_valid=1; operands=1; #1;
            if ({sm_in,av_in,qk_in} !== 3'b111) $fatal(1,"first inputs");
            tick; operands=0;
            if (sm_in !== 1'b1) $fatal(1,"second score");
            tick; score_valid=0;
            if (interrupt) begin
                for (wait_cycles=0;wait_cycles<128 && !sm.divide_valid &&
                     sm.divide.divSqrtRecFNToRaw.cycleNum<=2;wait_cycles=wait_cycles+1) tick;
                if ((sm.divide.divSqrtRecFNToRaw.cycleNum>2) !== 1'b1)
                    $fatal(1,"never reached in-flight division");
                $display("PASS interrupted a live reciprocal");
            end else begin
                for (wait_cycles=0;wait_cycles<128 && !(sm_valid && av_valid && qk_valid);
                     wait_cycles=wait_cycles+1) tick;
                repeat(3) tick;
                if ({sm_valid,av_valid,qk_valid,sm_last} !== 4'b1111 ||
                    {sm_error,av_error,qk_error,sm_index} !== '0 ||
                    {score,probability,av_result} !== 64'h4135_3f00_3f00_4000)
                    $fatal(1,"stalled result qk=%h sm=%h av=%h",score,probability,av_result);
                $display("PASS held BF16 outputs qk=%h sm=%h av=%h",score,probability,av_result);
            end
        end
    endtask

    initial begin
        // The shared counter starts as X in this four-state simulation.
        tick;
        if (sweep !== 0) $fatal(1,"POR");
        por_n=1;
        erase(1);
        $display("PASS POR and two independently dirtied 2048-clock sweeps");
        run(0);
        erase(0);
        $display("PASS wipe with all three outputs stalled");
        run(1);
        erase(0);
        $display("PASS wipe during division");
        run(0);
        $display("PASS restart after both warm wipes");
        $finish(0);
    end
endmodule
