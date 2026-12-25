// ergo_fault_counter: integrity faults counted across power cycles. One per die, instantiated by ergo_controls. CONTROLS.md section 4 has the reasons.
//
// WHAT IT DOES
//   The die may hold a session only while this module's `allow` pair is open. The pair opens after
//     (1) the non-volatile word was read and passed its check (two complemented copies),
//     (2) the back-off for the stored fault count has run (a clock count, below),
//     (3) the word was written back with `armed` = 1 and the write was acknowledged.
//   A session ends cleanly when `want` (the live pin and the lease) falls with no fault: the word is written with
//   armed = 0. An integrity fault in an open session adds one to its class count and is written at once with
//   armed = 0; the pair stays open until `want` falls (the die is already closed by its own fault latch and
//   revocation, and dropping the pair would clear that latch without the board's CLEAR). If `want` falls before
//   the record is written (F_HITC), the pair closes and stays closed until the write is acknowledged, so no new
//   session can start while a fault is not yet recorded.
//   A fault of either class that rises while the record is being written, or after it (F_HIT, F_HITC, F_DEAD), is
//   counted too, and the word is written again until the cell holds the counts as they are (a second write when the
//   counts changed during the first).
//   Every write has a time-out (NV_TIMEOUT clocks): an acknowledge that comes late or never is a self-fault (F_STOP
//   until reset; the cell still holds armed = 1, so the next power-on counts an unclean end).
//   A reset or power loss while armed = 1 (an "unclean end") is found at the next power-on and counted before
//   anything else: as one class L event (UNCLEAN_L = 1, the default) or one class D event (UNCLEAN_L = 0). So cutting
//   power after a detected fault, before the write is finished, does not save the try (the anti-tearing rule of a
//   PIN retry counter), and with UNCLEAN_L = 1 it does not turn a class L event into a forgivable D event either.
//   The cost: every real power loss during an open session also counts in L.
//
// CLASSES
//   L, logic integrity: a disagreement inside the die's own redundant control logic (a token pair, an illegal
//      state or token code, a complemented counter). No input from the board, the memory or a link can cause one,
//      except a reset or power loss during an open session (counted here when UNCLEAN_L = 1, above);
//      in a healthy die only a particle upset in a few hundred control flops can. ergo_controls
//      also counts the datapath's numeric range errors here (num_fault): they
//      are unreachable on an authenticated image, so one means a hardware fault. Never forgiven. At L_LIMIT the
//      die stops for good.
//   D, data authentication: a failed tag or check on data from outside the die (a weight page, a K/V record, a
//      link frame, the admission blocks, the lease tag, a refused request), and an unclean end. An uncorrected
//      memory error or a link bit error is a tag failure, so a healthy deployment sees these at a low rate.
//      FORGIVE_TOKENS tokens released in ONE session without a fault take one D count away (0 = never forgive). A
//      session of ergo_die_top ends long before the default FORGIVE_TOKENS, so in that die no D count is ever taken
//      away. At D_LIMIT the die stops for good.
//   Not counted: DENY, CLEAR, lease expiry, a full context.
//
// BACK-OFF (clocks during which no session can start), from total = L + D:
//   total <= FREE_FAULTS: none.   Otherwise 2^(BACKOFF_BASE_LOG2 + min(total - FREE_FAULTS - 1, BACKOFF_MAX_SHIFT)).
//   It runs at every power-on (so a power cycle does not skip it) and after every counted fault.
//
// NON-VOLATILE INTERFACE (modelled). One word of 2 * NVW bits: {~x, x}, x = {l_count, d_count, armed}.
//   nv_rd_valid, nv_rd_data: the stored word; valid from the first clock the macro can be read.
//   nv_wr_valid, nv_wr_data, nv_wr_done: one word write; done pulses when the cell holds the new word.
//   EMULATION = 1 (FPGA and simulation; LABELLED EMULATION): ergo_fault_nv_emu, a register that rst_n does not
//     touch and that takes NV_WRITE_CLOCKS clocks per write. It models an on-die rewritable non-volatile cell
//     across resets; on an FPGA it is lost with the configuration.
//   EMULATION = 0 (ASIC): ergo_fault_nv_macro, a placeholder for the on-die cell (for example multi-time
//     programmable anti-fuse or embedded flash). It never shows valid, so an ASIC build without the macro never
//     opens. The real macro must (a) be inside the die, with no pin that reads or writes it, (b) write atomically
//     (two slots and a sequence bit, or write and verify), (c) come from manufacture holding the valid zero word.
//
// SINGLE-FAULT RULES (flops end in _q; every one is in the upset test, sim/tb_ctl_harden.cpp)
//   F1 state: extended Hamming [8,4,4] codes; any other value stops the die until reset.
//   F2 counts, `armed`, the forgiveness counter, the write-busy flag, the write time-out, the written snapshot,
//      the committed flag and the previous fault levels are kept with complemented copies, written together; a
//      disagreement stops the die.
//   F3 allow is a token pair from two registers: the state code (side A) and an 8-bit token written only by the
//      acknowledged arm write (side B).
//   F4 the back-off counter is kept twice, down and up; a disagreement reloads both (longer, never shorter).
//   F5 a word that fails its check at power-on stops the die (the count is unknown).
module ergo_fault_counter #(
    parameter bit EMULATION         = 1,
    parameter int L_LIMIT           = 16,       // class L events before the permanent stop (1..255)
    parameter int D_LIMIT           = 255,      // class D events before the permanent stop (1..255)
    parameter int FREE_FAULTS       = 3,        // stored events with no back-off
    parameter int BACKOFF_BASE_LOG2 = 20,       // first back-off: 2^20 clocks
    parameter int BACKOFF_MAX_SHIFT = 16,       // longest back-off: 2^(20+16) clocks
    parameter longint FORGIVE_TOKENS = 64'd4194304,   // released tokens per forgiven D event; 0 = never
    parameter int NV_WRITE_CLOCKS   = 16,       // the emulated cell's write time
    parameter int NV_TIMEOUT        = 4 * NV_WRITE_CLOCKS + 16,   // clocks a write may take before it is a self-fault
    parameter bit UNCLEAN_L         = 1         // an unclean end counts in L (1) or in D (0)
)(
    input  logic clk, rst_n,
    input  logic want,                 // the board asks for a session (live pin, lease not expired)
    input  logic fault_l, fault_d,     // an integrity fault of class L / D in this clock (levels)
    input  logic token_taken,          // one released token
    output logic allow_a, allow_b,     // token pair: open = (1, 1). Side A from the state, side B from the token.
    output logic stopped,              // the die has stopped for good (or until reset after a self-check failure)
    output logic backing_off,          // a back-off is running
    output logic back_soon,            // in F_BACK with a back-off due: high from the clock before backing_off rises
    output logic self_fault,           // the counter's own redundancy failed in this clock (class L)
    output logic [7:0] l_count, d_count,  // observation (simulation and the die's own status only; not a pin)
    output logic rec_pending           // in F_HIT or F_HITC (a fault's record may be unwritten); ergo_controls
                                       // waits for it to fall before it restarts the link entropy unit; nothing here reads it
);
    localparam int NVW = 17;
    localparam logic [7:0] F_BOOT = 8'h00, F_FIX = 8'h1E, F_BACK = 8'h2D, F_IDLE = 8'h33, F_ARM = 8'h4B,
                           F_OPEN = 8'h55, F_HIT = 8'h66, F_DEAD = 8'h78, F_CLOSE = 8'h87, F_HITC = 8'h99,
                           F_STOP = 8'hFF;
    localparam logic [7:0] T_OPEN = 8'hA5;
    localparam int BW = BACKOFF_BASE_LOG2 + BACKOFF_MAX_SHIFT + 1;
    if (L_LIMIT < 1 || L_LIMIT > 255 || D_LIMIT < 1 || D_LIMIT > 255 || FREE_FAULTS < 0 || BACKOFF_BASE_LOG2 < 1 ||
        BACKOFF_MAX_SHIFT < 0 || BW > 62 || NV_WRITE_CLOCKS < 1 || NV_TIMEOUT <= NV_WRITE_CLOCKS)
        begin: bad_param $fatal(1, "ergo_fault_counter: limits 1..255, back-off below 2^62 clocks"); end

    // ---- the non-volatile word ----
    logic nv_rd_valid, nv_wr_valid, nv_wr_done;
    logic [2*NVW-1:0] nv_rd_data, nv_wr_data;
    if (EMULATION) begin: emu
        ergo_fault_nv_emu #(.W(2*NVW), .WRITE_CLOCKS(NV_WRITE_CLOCKS), .INIT({{NVW{1'b1}}, {NVW{1'b0}}})) cell_emu(
            .clk, .rst_n, .rd_valid(nv_rd_valid), .rd_data(nv_rd_data), .wr_valid(nv_wr_valid), .wr_data(nv_wr_data),
            .wr_done(nv_wr_done));
    end else begin: asic
        ergo_fault_nv_macro #(.W(2*NVW)) cell_macro(.clk, .rst_n, .rd_valid(nv_rd_valid), .rd_data(nv_rd_data),
            .wr_valid(nv_wr_valid), .wr_data(nv_wr_data), .wr_done(nv_wr_done));
    end
    wire nv_ok = nv_rd_valid && nv_rd_data[2*NVW-1:NVW] == ~nv_rd_data[NVW-1:0];
    wire [7:0] nv_l = nv_rd_data[16:9], nv_d = nv_rd_data[8:1];
    wire nv_armed = nv_rd_data[0];

    // ---- state (F1), counts (F2), token (F3), back-off (F4) ----
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] state_q;
    (* keep = "true", dont_touch = "true" *) logic [7:0] l_q, l_qn, d_q, d_qn;
    (* keep = "true", dont_touch = "true" *) logic [7:0] tok_q;
    (* keep = "true", dont_touch = "true" *) logic armed_q, armed_qn;
    (* keep = "true", dont_touch = "true" *) logic [BW-1:0] rem_q, el_q, goal_q;
    // a back-off is due in this pass through F_BACK (written on every entry to F_BACK from the counts it backs off
    // for), so the die's fault_out register can rise with backing_off and not one clock after it (fault_out must be high through a whole back-off). Report only: it gates nothing.
    (* keep = "true", dont_touch = "true" *) logic due_q;
    (* keep = "true", dont_touch = "true" *) logic [63:0] fg_q, fg_qn;   // released tokens since the last forgiven event; complement
    (* keep = "true", dont_touch = "true" *) logic wr_busy_q, wr_busy_qn;     // a write is in flight; complement
    (* keep = "true", dont_touch = "true" *) logic [31:0] wto_q, wto_qn;      // clocks left for the write in flight
    (* keep = "true", dont_touch = "true" *) logic [15:0] snap_q, snap_qn;    // {l, d} of the write last requested
    (* keep = "true", dont_touch = "true" *) logic cm_q, cm_qn;               // the record holds the counts as they are
    (* keep = "true", dont_touch = "true" *) logic fpl_q, fpl_qn, fpd_q, fpd_qn;   // the fault levels one clock ago

    wire state_ok = state_q == F_BOOT || state_q == F_FIX || state_q == F_BACK || state_q == F_IDLE || state_q == F_ARM ||
                    state_q == F_OPEN || state_q == F_HIT || state_q == F_DEAD || state_q == F_CLOSE || state_q == F_HITC ||
                    state_q == F_STOP;
    (* keep *) wire cnt_bad = l_q != ~l_qn || d_q != ~d_qn || armed_q == armed_qn || fg_q != ~fg_qn ||
                              wr_busy_q == wr_busy_qn || wto_q != ~wto_qn || snap_q != ~snap_qn || cm_q == cm_qn ||
                              fpl_q == fpl_qn || fpd_q == fpd_qn;
    wire wr_late = wr_busy_q && wto_q == 32'd0;        // the write's time-out ran out (a self-fault)
    (* keep *) wire tok_bad = (tok_q != 8'h00 && tok_q != T_OPEN) ||
                              ((tok_q == T_OPEN) != (state_q == F_OPEN || state_q == F_HIT || state_q == F_DEAD));
    (* keep *) wire back_bad = ({1'b0, rem_q} + {1'b0, el_q}) != {1'b0, goal_q};
    assign self_fault = rst_n && state_q != F_STOP && (!state_ok || (state_q != F_BOOT && cnt_bad) || tok_bad || wr_late);
    // a fault of each class that rises in this clock (counted in F_HIT, F_HITC and F_DEAD; F_OPEN counts the level)
    wire rise_l = fault_l && !fpl_q, rise_d = fault_d && !fpd_q;
    wire recording = state_q == F_HIT || state_q == F_HITC || state_q == F_DEAD;
    wire over = int'(l_q) >= L_LIMIT || int'(d_q) >= D_LIMIT;

    // back-off length for a total
    function automatic logic [BW-1:0] backoff(input logic [7:0] l, input logic [7:0] d);
        int total, sh;
        total = int'(l) + int'(d);
        if (total <= FREE_FAULTS) return '0;
        sh = total - FREE_FAULTS - 1;
        if (sh > BACKOFF_MAX_SHIFT) sh = BACKOFF_MAX_SHIFT;
        return BW'(1) << (BACKOFF_BASE_LOG2 + sh);
    endfunction

    // the word to write: the counts as they are now and the wanted armed bit
    logic w_armed;
    wire [NVW-1:0] w_x = {l_q, d_q, w_armed};
    assign nv_wr_data = {~w_x, w_x};
    assign w_armed = state_q == F_ARM;
    assign nv_wr_valid = rst_n && !wr_busy_q && !self_fault && !cnt_bad &&
                         (state_q == F_FIX || state_q == F_ARM || state_q == F_CLOSE ||
                          ((state_q == F_HIT || state_q == F_HITC) && !cm_q && !rise_l && !rise_d));
    wire wr_done = wr_busy_q && nv_wr_done;
    wire same_as_snap = {l_q, d_q} == snap_q;

    assign allow_a = state_q == F_OPEN || state_q == F_HIT || state_q == F_DEAD;
    assign allow_b = tok_q == T_OPEN;
    assign stopped = state_q == F_STOP;
    assign backing_off = state_q == F_BACK && goal_q != '0;     // a real back-off (not the one-clock pass with none due)
    assign back_soon = state_q == F_BACK && due_q;
    assign rec_pending = state_q == F_HIT || state_q == F_HITC;
    // the counts of a boot with no unclean end to record, and whether they call for a back-off
    wire [7:0] l_boot = UNCLEAN_L && nv_armed && nv_l != 8'hFF ? nv_l + 8'd1 : nv_l;
    wire [7:0] d_boot = !UNCLEAN_L && nv_armed && nv_d != 8'hFF ? nv_d + 8'd1 : nv_d;
    assign l_count = l_q;
    assign d_count = d_q;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            state_q <= F_BOOT; l_q <= 8'h00; l_qn <= 8'hFF; d_q <= 8'h00; d_qn <= 8'hFF; tok_q <= 8'h00;
            armed_q <= 1'b0; armed_qn <= 1'b1; rem_q <= '0; el_q <= '0; goal_q <= '0; fg_q <= '0; fg_qn <= '1; due_q <= 1'b0;
            wr_busy_q <= 1'b0; wr_busy_qn <= 1'b1; wto_q <= '0; wto_qn <= '1; snap_q <= '0; snap_qn <= '1;
            cm_q <= 1'b0; cm_qn <= 1'b1; fpl_q <= 1'b0; fpl_qn <= 1'b1; fpd_q <= 1'b0; fpd_qn <= 1'b1;
        end else if (self_fault) begin
            state_q <= F_STOP; tok_q <= 8'h00; wr_busy_q <= 1'b0; wr_busy_qn <= 1'b1;    // F1, F2: stop until reset
        end else begin
            fpl_q <= fault_l; fpl_qn <= !fault_l; fpd_q <= fault_d; fpd_qn <= !fault_d;
            if (nv_wr_valid) begin
                wr_busy_q <= 1'b1; wr_busy_qn <= 1'b0;
                wto_q <= 32'(NV_TIMEOUT); wto_qn <= ~32'(NV_TIMEOUT);
                snap_q <= {l_q, d_q}; snap_qn <= ~{l_q, d_q};
            end else if (wr_busy_q) begin
                if (nv_wr_done) begin wr_busy_q <= 1'b0; wr_busy_qn <= 1'b1; end
                else begin wto_q <= wto_q - 32'd1; wto_qn <= wto_qn + 32'd1; end
            end
            // F_HIT, F_HITC, F_DEAD: a fault that rises is counted, and the record must be written again
            if (recording && (rise_l || rise_d)) begin
                if (rise_l && l_q != 8'hFF) begin l_q <= l_q + 8'd1; l_qn <= l_qn - 8'd1; end
                if (rise_d && d_q != 8'hFF) begin d_q <= d_q + 8'd1; d_qn <= d_qn - 8'd1; end
                cm_q <= 1'b0; cm_qn <= 1'b1;
            end else if ((state_q == F_HIT || state_q == F_HITC) && wr_done && same_as_snap) begin
                cm_q <= 1'b1; cm_qn <= 1'b0;                              // the cell holds the counts as they are
            end
            case (state_q)
                F_BOOT: if (nv_rd_valid) begin
                    if (!nv_ok) state_q <= F_STOP;                    // F5
                    else begin
                        // an unclean end is one event (saturating): class L with UNCLEAN_L, else class D
                        l_q <= UNCLEAN_L && nv_armed && nv_l != 8'hFF ? nv_l + 8'd1 : nv_l;
                        l_qn <= ~(UNCLEAN_L && nv_armed && nv_l != 8'hFF ? nv_l + 8'd1 : nv_l);
                        d_q <= !UNCLEAN_L && nv_armed && nv_d != 8'hFF ? nv_d + 8'd1 : nv_d;
                        d_qn <= ~(!UNCLEAN_L && nv_armed && nv_d != 8'hFF ? nv_d + 8'd1 : nv_d);
                        armed_q <= 1'b0; armed_qn <= 1'b1;
                        state_q <= nv_armed ? F_FIX : F_BACK;
                        due_q <= !nv_armed && backoff(l_boot, d_boot) != '0;
                        rem_q <= '0; el_q <= '0; goal_q <= '0;
                    end
                end
                F_FIX: if (wr_busy_q && nv_wr_done) begin state_q <= F_BACK; due_q <= backoff(l_q, d_q) != '0; end  // recorded
                F_BACK: begin                                              // F4: two counters
                    if (over) state_q <= F_STOP;
                    else if (goal_q != backoff(l_q, d_q) || back_bad) begin
                        goal_q <= backoff(l_q, d_q); rem_q <= backoff(l_q, d_q); el_q <= '0;
                    end else if (rem_q != '0) begin rem_q <= rem_q - 1'b1; el_q <= el_q + 1'b1; end
                    else if (el_q == goal_q) state_q <= F_IDLE;
                end
                F_IDLE: if (over) state_q <= F_STOP;
                        else if (want) state_q <= F_ARM;
                F_ARM: if (wr_busy_q && nv_wr_done) begin                  // F3: both sides written by the ack
                    armed_q <= 1'b1; armed_qn <= 1'b0; tok_q <= T_OPEN; state_q <= F_OPEN; fg_q <= '0; fg_qn <= '1;
                end
                F_OPEN: begin
                    if (fault_l || fault_d) begin                         // both classes if both are present
                        if (fault_l && l_q != 8'hFF) begin l_q <= l_q + 8'd1; l_qn <= l_qn - 8'd1; end
                        if (fault_d && d_q != 8'hFF) begin d_q <= d_q + 8'd1; d_qn <= d_qn - 8'd1; end
                        armed_q <= 1'b0; armed_qn <= 1'b1; cm_q <= 1'b0; cm_qn <= 1'b1;
                        state_q <= F_HIT;
                    end else if (!want) begin
                        armed_q <= 1'b0; armed_qn <= 1'b1; tok_q <= 8'h00; state_q <= F_CLOSE;
                    end else if (FORGIVE_TOKENS != 0 && token_taken) begin
                        if (fg_q + 64'd1 >= 64'(FORGIVE_TOKENS)) begin
                            fg_q <= '0; fg_qn <= '1;
                            if (d_q != 8'h00) begin d_q <= d_q - 8'd1; d_qn <= d_qn + 8'd1; end
                        end else begin fg_q <= fg_q + 64'd1; fg_qn <= fg_qn - 64'd1; end
                    end
                end
                // F_HIT: the record is being written; the pair stays open (the die is closed by its revocation)
                // until `want` falls, then F_HITC keeps it closed until the record is written
                F_HIT: if (!want) begin tok_q <= 8'h00; state_q <= F_HITC; end
                       else if (cm_q && !wr_busy_q && !rise_l && !rise_d) begin      // the fault is recorded
                           if (over) begin tok_q <= 8'h00; state_q <= F_STOP; end    // at a limit: stop now, for good
                           else state_q <= F_DEAD;
                       end
                F_HITC: if (cm_q && !wr_busy_q && !rise_l && !rise_d) begin
                           if (over) state_q <= F_STOP;
                           else begin state_q <= F_BACK; goal_q <= '0; rem_q <= '0; el_q <= '0; due_q <= backoff(l_q, d_q) != '0; end
                       end
                F_DEAD: if (rise_l || rise_d) state_q <= F_HIT;                    // a new fault: write again
                        else if (!want) begin
                            tok_q <= 8'h00; state_q <= F_BACK; goal_q <= '0; rem_q <= '0; el_q <= '0; due_q <= backoff(l_q, d_q) != '0;
                        end
                F_CLOSE: if (wr_busy_q && nv_wr_done) state_q <= F_IDLE;
                default: ;                                                  // F_STOP: until reset; and then by the word
            endcase
        end
    end
endmodule

// LABELLED EMULATION of the on-die non-volatile cell: a register that rst_n does not touch (it survives the resets
// that stand for power cycles in simulation), written WRITE_CLOCKS clocks after the request. A new request during
// a write is ignored. Not a secure store: on an FPGA it is lost with the configuration.
module ergo_fault_nv_emu #(parameter int W = 34, parameter int WRITE_CLOCKS = 16, parameter logic [W-1:0] INIT = '0) (
    input  logic clk, rst_n,
    output logic rd_valid, output logic [W-1:0] rd_data,
    input  logic wr_valid, input logic [W-1:0] wr_data, output logic wr_done
);
    logic [W-1:0] cell_q = INIT;               // no reset: the modelled cell
    logic [W-1:0] pend_q;
    logic [31:0] left_q;
    logic busy_q;
    assign rd_valid = rst_n;
    assign rd_data = cell_q;
    always_ff @(posedge clk) begin
        wr_done <= 1'b0;
        if (!rst_n) begin busy_q <= 1'b0; left_q <= '0; pend_q <= '0; end      // a write cut by a reset is lost
        else if (!busy_q) begin
            if (wr_valid) begin busy_q <= 1'b1; pend_q <= wr_data; left_q <= 32'(WRITE_CLOCKS - 1); end
        end else if (left_q != 0) left_q <= left_q - 1;
        else begin cell_q <= pend_q; busy_q <= 1'b0; wr_done <= 1'b1; end
    end
endmodule

// Placeholder for the ASIC's on-die non-volatile cell. It never shows valid, so the counter stays in F_BOOT and the
// die never opens: an ASIC build without the real macro cannot run.
module ergo_fault_nv_macro #(parameter int W = 34) (
    input  logic clk, rst_n,
    output logic rd_valid, output logic [W-1:0] rd_data,
    input  logic wr_valid, input logic [W-1:0] wr_data, output logic wr_done
);
    assign rd_valid = 1'b0;
    assign rd_data = '0;
    assign wr_done = 1'b0;
    /* verilator lint_off UNUSEDSIGNAL */
    wire unused = ^{clk, rst_n, wr_valid, wr_data};
    /* verilator lint_on UNUSEDSIGNAL */
endmodule
