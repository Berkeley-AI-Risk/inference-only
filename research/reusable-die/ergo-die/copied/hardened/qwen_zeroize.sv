// Zeroization helpers for on-die memories.
//
// qwen_zeroize_sweep: zero writes over a memory of DEPTH words, one word per clock, through the
// memory's existing write port, for as long as `wipe` is high. The address wraps (any address at or
// past DEPTH-1 goes to 0), so the sweep depends on no earlier state: whatever the counter holds when
// `wipe` rises - after power-on, a warm or retention reset that left the SRAM powered, or a clear that
// began without a clock edge outside `wipe` - any NEED consecutive clocks of `wipe` (DEPTH, or DEPTH+1 if DEPTH is not a
// power of two) write every word. The die holds every child clear for at least CLOCKS+1 clocks
// (the trigger clock and CLOCKS after it). Cost: a module held in clear keeps writing zeros, one word per
// clock, until it leaves clear (idle write power). The functional logic never writes or reads the
// memory while wiped, so a short wipe (the per-exchange lane clear) is harmless.
module qwen_zeroize_sweep #(parameter int DEPTH=2, parameter int BUDGET=4096)(
    input logic clk, wipe,
    output logic sweep_write,
    output logic [(DEPTH>1 ? $clog2(DEPTH) : 1)-1:0] sweep_address
);
    localparam int AW=DEPTH>1 ? $clog2(DEPTH) : 1;
    // Clocks needed from an arbitrary counter value: DEPTH, plus one when the counter can hold an
    // out-of-range value (DEPTH not a power of two). Checked against the die's hold at elaboration.
    localparam int NEED=DEPTH + ((1<<AW)==DEPTH ? 0 : 1);
    initial if(NEED > BUDGET) $fatal(1, "qwen_zeroize_sweep: DEPTH %0d needs %0d clocks; the hold gives %0d", DEPTH, NEED, BUDGET);
    always_ff @(posedge clk)
        if(wipe) sweep_address <= (sweep_address >= AW'(DEPTH-1)) ? '0 : sweep_address+1'b1;
    assign sweep_write=wipe && (sweep_address <= AW'(DEPTH-1));
endmodule

// qwen_zeroize_hold: `hold` rises with `trigger` and stays high while `trigger` is high and until
// CLOCKS clocks have passed since the trigger rose (its entry). The count runs from entry and
// keeps running while the trigger is still held (CLEAR held, a sticky fault, permit withdrawn), so
// erasure finishes under a held cause; when the cause lifts after CLOCKS or more clocks, `hold` falls
// with it. (A counter restarted on every clock of a
// held cause defers erasure until the cause lifts.) Reset reloads on every clock
// while rst_n is low (power-on leaves the counter undefined), so a reset is followed by CLOCKS clocks.
// The die ORs `hold` into its flush so every child clear lasts at least CLOCKS+1 clocks, which lets
// every sweep in the die finish, and keeps the bind and start ready signals low until then.
// It needs clock edges while rst_n is low (the die's own reset is synchronous as well) and a running
// clock for CLOCKS edges after the entry; clock gating of the die or of any swept memory must be
// forced open while `hold` is high. Readiness above the die waits for `hold` to fall (Z11, Z39).
//
// FAULT HARDENING.
// qwen_zeroize_sweep_checked (E3, below the hold) adds two erase-complete lines to qwen_zeroize_sweep.
// qwen_zeroize_hold:
//  E1 Counter check: the count from entry is kept twice, down (remaining) and up (elapsed). Whenever
//     remaining+elapsed != CLOCKS (one of them was upset) both restart, so the hold lasts a full CLOCKS
//     again; `hold` stays high until remaining==0 AND elapsed==CLOCKS AND they agree. One upset can only
//     lengthen the erasure, never shorten it.
//  E2 Entry check: the trigger history is kept true (armed) and inverted (armed_n), and each copy makes
//     its own entry decision for its own counter (entry_down restarts remaining, entry_up restarts
//     elapsed). If one upset or glitch hides the entry from one counter, the counters disagree and both
//     restart on the next clock (E1), so a short trigger pulse still gets a full hold.
module qwen_zeroize_hold #(parameter int CLOCKS=4096)(
    input logic clk, rst_n, trigger,
    output logic hold
);
    localparam int CW=$clog2(CLOCKS+1);
    (* keep = "true", dont_touch = "true" *) logic [CW-1:0] remaining, elapsed;
    (* keep = "true", dont_touch = "true" *) logic armed;    // the trigger was high on the last clock (so this is not an entry)
    (* keep = "true", dont_touch = "true" *) logic armed_n;  // E2: the same history, inverted
    wire entry_down=trigger && !armed;
    wire entry_up=trigger && armed_n;
    // E1
    (* keep *) wire agree=({1'b0,remaining}+{1'b0,elapsed})==(CW+1)'(CLOCKS);
    always_ff @(posedge clk) begin
        if(!rst_n) begin remaining<=CW'(CLOCKS); elapsed<='0; armed<=1'b1; armed_n<=1'b0; end
        else begin
            armed<=trigger; armed_n<=!trigger;
            if(entry_down || !agree) remaining<=CW'(CLOCKS);
            else if(remaining!=0) remaining<=remaining-1'b1;
            if(entry_up || !agree) elapsed<='0;
            else if(elapsed!=CW'(CLOCKS)) elapsed<=elapsed+1'b1;
        end
    end
    assign hold=!rst_n || trigger || remaining!=0 || elapsed!=CW'(CLOCKS) || !agree;
endmodule

// E3:
// qwen_zeroize_sweep_checked is qwen_zeroize_sweep (instantiated as it is, so sweep_write and
// sweep_address are exactly its own) plus two independent erase-complete lines, both registers:
//   erase_done[0] (coverage): DEPTH consecutive sweep writes, each at the previous write's address + 1
//                 (mod DEPTH), since the latest episode start. DEPTH such writes touch every word.
//                 A skipped, repeated or out-of-order address restarts the run at 1.
//   erase_done[1] (count): at least DEPTH sweep writes since the latest episode start (saturating).
// An episode starts on every clock rst_n is low and on the first clock of each wipe; each line has its
// own episode detector (wiping_a, wiping_b), so one upset cannot hide an episode start from both if
// synthesis keeps both.
// Both lines stay set after the episode until the next one starts. Single-fault argument: if one upset
// or glitch sets one line early, the other line is honest; the count line can only be honest when the
// address is (an address fault breaks the run on the coverage line), and then DEPTH honest writes run in
// order and cover every word. Writes that the parent drops after this module (its RAM write enable) are
// invisible here; the die's hold (two passes) rewrites them.
module qwen_zeroize_sweep_checked #(parameter int DEPTH=2, parameter int BUDGET=4096)(
    input logic clk, rst_n, wipe,
    output logic sweep_write,
    output logic [(DEPTH>1 ? $clog2(DEPTH) : 1)-1:0] sweep_address,
    output logic [1:0] erase_done
);
    localparam int AW=DEPTH>1 ? $clog2(DEPTH) : 1;
    localparam int RW=$clog2(DEPTH+1);
    qwen_zeroize_sweep #(.DEPTH(DEPTH),.BUDGET(BUDGET)) sweep(.clk,.wipe,.sweep_write,.sweep_address);
    // coverage line
    (* keep = "true", dont_touch = "true" *) logic wiping_a;
    (* keep = "true", dont_touch = "true" *) logic [RW-1:0] run_a, run_a_next;
    logic [AW-1:0] last_a;
    wire start_a=!rst_n || (wipe && !wiping_a);
    wire in_order=sweep_address==((last_a>=AW'(DEPTH-1)) ? AW'(0) : last_a+1'b1);
    always_comb
        if(start_a) run_a_next=RW'(sweep_write);
        else if(!sweep_write) run_a_next=run_a;
        else if(!in_order) run_a_next=RW'(1);
        else run_a_next=(run_a==RW'(DEPTH)) ? run_a : run_a+1'b1;
    // count line
    (* keep = "true", dont_touch = "true" *) logic wiping_b;
    (* keep = "true", dont_touch = "true" *) logic [RW-1:0] count_b, count_b_next;
    wire start_b=!rst_n || (wipe && !wiping_b);
    always_comb
        if(start_b) count_b_next=RW'(sweep_write);
        else count_b_next=(count_b==RW'(DEPTH)) ? count_b : count_b+RW'(sweep_write);
    always_ff @(posedge clk) begin
        wiping_a<=rst_n && wipe; wiping_b<=rst_n && wipe;
        run_a<=run_a_next; count_b<=count_b_next;
        if(sweep_write) last_a<=sweep_address;
        erase_done[0]<=rst_n && run_a_next==RW'(DEPTH);
        erase_done[1]<=rst_n && count_b_next==RW'(DEPTH);
    end
endmodule
