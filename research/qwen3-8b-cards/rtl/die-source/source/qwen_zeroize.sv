// Zeroization helpers for the encrypted Qwen card (analysis/zeroize/DESIGN.md).
//
// qwen_zeroize_sweep: zero writes over a memory of DEPTH words, one word per clock, through the
// memory's existing write port, for as long as `wipe` is high. The address wraps (any address at or
// past DEPTH-1 goes to 0), so the sweep depends on no earlier state: whatever the counter holds when
// `wipe` rises - after power-on, a warm or retention reset that left the SRAM powered, or a clear that
// began without a clock edge outside `wipe` - any NEED consecutive clocks of `wipe` (DEPTH, or DEPTH+1 if DEPTH is not a
// power of two) write every word. The die holds every child clear for at least CLOCKS+1 clocks
// (the trigger clock and CLOCKS after it). (internal review: the earlier version stopped after one pass and relied on an edge with
// `wipe` low to restart at word 0.) Cost: a module held in clear keeps writing zeros, one word per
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
// with it. (internal review pattern, coordinator 2026-11-30: a counter restarted on every clock of a
// held cause defers erasure until the cause lifts. The earlier version of this hold reloaded while
// the trigger was high; it still erased under a held cause, because every child sweep advances on its
// own wipe level, but it added CLOCKS of hold after every release.) Reset reloads on every clock
// while rst_n is low (power-on leaves the counter undefined), so a reset is followed by CLOCKS clocks.
// The die ORs `hold` into its flush so every child clear lasts at least CLOCKS+1 clocks, which lets
// every sweep in the die finish, and keeps the bind and start ready signals low until then.
// It needs clock edges while rst_n is low (the die's own reset is synchronous as well) and a running
// clock for CLOCKS edges after the entry; clock gating of the die or of any swept memory must be
// forced open while `hold` is high. Readiness above the die waits for `hold` to fall (Z11, Z39).
module qwen_zeroize_hold #(parameter int CLOCKS=4096)(
    input logic clk, rst_n, trigger,
    output logic hold
);
    localparam int CW=$clog2(CLOCKS+1);
    logic [CW-1:0] remaining;
    logic armed;    // the trigger was high on the last clock (so this is not an entry)
    always_ff @(posedge clk) begin
        if(!rst_n) begin remaining<=CW'(CLOCKS); armed<=1'b1; end
        else begin
            armed<=trigger;
            if(trigger && !armed) remaining<=CW'(CLOCKS);
            else if(remaining!=0) remaining<=remaining-1'b1;
        end
    end
    assign hold=!rst_n || trigger || remaining!=0;
endmodule
