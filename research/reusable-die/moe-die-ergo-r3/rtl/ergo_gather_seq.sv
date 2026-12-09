// ergo_gather_seq: the die-link collective sequencer of the Ergo MoE die, revision 3 (revision 3, worker
// the design team). One per die. It drives the gx_* ports of ergo_controls, that is the hardened all-gather
// endpoint gather_rank (copied/hardened/gather_rank.sv, gather_lane.sv, qwen_peer_gcm_frame.sv), which is NOT
// changed. This module adds no security mechanism: frames, keys, nonces and every check on a received word are
// gather_lane's. It re-expresses die_exchange.sv (k3-lka1-z2s-fh) for a payload that is read by index and a result
// that is read by (origin, word), and it is plain single-rail glue (see "Single-rail" below).
//
// ONE COLLECTIVE (an all-gather of `req_words` 256-bit words from each of the eight dies):
//   request   the vector path offers req_valid with (req_layer, req_stage, req_position, req_words) and holds them
//             until req_ready. ses_generation is sampled in the same clock.
//   clear     if the previous result was still held, gx_clear is high for one clock (gather_lane's load counter is
//             reset only by its clear; the clear also zeroes the lane's two traffic keys).
//   load      gx_loading. The sequencer reads the local payload: ld_idx in one clock, ld_data in the next, one
//             word per clock, words 0 .. 2*half-1 with half = ceil(req_words / 2). Words 0 .. half-1 go to lane 0
//             (the ring direction rank+1), words half .. 2*half-1 to lane 1 (rank-1); a word index >= req_words is
//             loaded as zero and ld_data is not used. gather_lane derives its traffic keys meanwhile.
//   phases    seven (gx_phase 0..6): gx_phase_start for one clock, then wait until both lanes report phase_done.
//   barrier   col_prepared is high once the seven phases are complete; the sequencer waits for col_commit. Tie
//             col_commit high if the board has no commit barrier (see SYNCHRONISATION).
//   result    `done` is high for one clock; from that clock on busy is low and the result can be read:
//             rd_origin, rd_idx in clock t -> rd_data in clock t+2 = word rd_idx of die rd_origin (the die's own
//             payload at its own rank); rd_data_b in clock t+2 = word rd_idx + rd_half of the same die (the other
//             lane's word at the same place), so a reader that walks rd_idx = 0 .. rd_half-1 gets two words per
//             clock. Both are zero for a word index >= req_words. The result stays readable until the next
//             request is accepted or rd_release is high for a clock; rd_data and rd_data_b are zero from the
//             clock after that one. Then gx_clear is high again. (gather_lane's clear resets the lane but does
//             not sweep its scratch: words of earlier collectives stay there, unreadable, behind the lane's and
//             this module's count masks, until a revocation's zeroize; review L3.)
//             The result-state mask here is a second gate: gather_lane already returns zero without
//             output_enable, so only the unit test's `leaky` endpoint can tell the two apart (review L5).
//
// SYNCHRONISATION OF THE EIGHT DIES. Each die runs its own sequencer when its own vector path asks; nothing on the
// board starts a phase. The link's ready/valid synchronises them: a gather_lane receiver takes a flit only inside
// a started phase, and exactly half_words words per phase, so a die that asks early waits with its header flit
// offered, and a die that asks late (or never) stalls its neighbours and through them the ring. A die at a
// different (generation, position, layer, stage) or word count fails gather_lane's descriptor compare on its
// neighbour: a fault, never a wrong word. So every die must issue the same sequence of collectives; the order
// must be a function of the schedule alone. The optional commit barrier (the hardened card's qwen_compute_group
// has it): the board ANDs the eight col_prepared lines into every col_commit, and then no die shows a result
// before all eight have verified theirs.
//
// TIME-OUT (independent review of revision 3, finding H1). Nothing in gather_lane or ergo_controls bounds a phase: a cut
// link, a die that never asks, or a neighbour that faulted and cleared its endpoint would leave this die busy for
// ever with no fault. So a collective is bounded here: if `done` has not been given COL_TIMEOUT clocks after the
// request was accepted, the sequencer raises its sticky `fault` (the die fault: the die revokes) and drops to idle.
// Every die that is waiting has its own counter, so a collective that cannot finish ends with every waiting die
// revoked, at most COL_TIMEOUT + 2 clocks after its own request was accepted. The board must then clear the group
// and bring it up again (`fault` is sticky until `linked` falls). What stretches a collective legitimately, and
// must fit inside the bound together with the exchange itself (338 + 245 * half clocks for half <= 32, 15,981
// clocks for 128 words; results/20261205-r3-link-ring): the time until the LAST of the eight dies asks (a die
// that asks early waits), back-pressure on the links, and the commit barrier (the wait for the slowest die's
// seventh phase). The default, 65,536, is four times the longest exchange; a board whose dies can differ by more
// than about 49,000 clocks in when they ask must raise it. COL_TIMEOUT = 0 builds no bound (the control).
// A die in the result state or idle has no time-out: it is not waiting for anybody.
//
// NONCE DISCIPLINE (CONTROLS.md C8). gather_lane's frame nonce is {link_sequence, position, layer, stage, phase,
// origin, offset} under a traffic key derived from (link master, generation). Here link_sequence is 0 and, under
// one set of link masters (the register below is cleared only by reset or while `linked` is low), a request is
// REFUSED unless {ses_generation, req_position, req_layer} is not below the last accepted one and, when it is
// equal, req_stage was not used under it (a 32-bit map; DESIGN.md section 2's stage numbers are not monotonic in
// time). Also refused: req_words 0 or > 2*MAX_WORDS, req_stage >= STAGES, req_position[15] (that bit selects the
// tape in gather_lane's key derivation). A refusal raises `fault` (registered, sticky until `linked` falls); the
// die top must OR it into ergo_controls.die_fault, which revokes the die. A refused request starts no exchange.
//
// FAULTS. A gather_lane fault (gx_fault: bad tag, bad descriptor, FSM or count fault) is already a die fault inside
// ergo_controls; it takes run_enable away, and this module then drops to idle in the same clock edge: `done` is
// never raised for that collective and rd_data is zero. gx_output_enable is high only in the result state.
// gather_lane faults if it is raised before the CURRENT phase is complete (H-G3), but it does not count phases:
// that all seven ran is this module's phase counter alone (as in die_exchange.sv).
//
// Single-rail (no duplicate, no encoded state): the state register, the phase counter, the latched request
// fields, the refusal register and map, the time-out counter, and the read path (index arithmetic, the lane
// select, rd_data).
//   - An upset of the time-out counter either faults the die early (safe) or lets one collective wait up to twice
//     the bound.
//   - An upset of a latched field, or one that skips or repeats a phase, shows as a gather_lane fault on this die
//     or a neighbour (the frames stop matching).
//   - An upset that ENDS the exchange early (state to the barrier or the result state before phase 6) is NOT
//     caught by gather_lane: this die would read a result in which the origins of the missing phases are zero or
//     words left in scratch by an earlier collective (authentic, but old), while its neighbours stall. With the
//     board's commit barrier this die alone cannot pass the barrier (the others never raise col_prepared);
//     without the barrier nothing stops it. The control `early_done` of build_link.sh shows the reading.
//   - An upset in the read path gives the reader a wrong word of the same verified collective, or zero, with no
//     check; an upset in the refusal register matters only together with a repeated request.
//
// PORTS
//   clk, rst_n
//   run_enable, linked     [ergo_controls]  the die may run; the link masters exist (refusal register's lifetime)
//   ses_generation[31:0]   [session]        the session generation, equal on all eight dies; it must change
//                                           before a position is used again under the same link masters
//   req_valid/req_ready, req_layer[7:0], req_stage[7:0], req_words[7:0] (1..128), req_position[15:0]
//   ld_idx[6:0] -> ld_data[255:0] one clock later   the local payload, read from the requester
//   busy                   an exchange is running (from the accepted request until `done`)
//   done                   one clock: the result is readable
//   rd_release             [vector path]    optional: end the result early (tie low if unused)
//   rd_origin[2:0], rd_idx[6:0] -> rd_data, rd_data_b two clocks later; rd_half[6:0] = ceil(req_words / 2)
//   fault                  a refused request, a load protocol error or a collective past COL_TIMEOUT (to
//                          ergo_controls.die_fault)
//   col_prepared, col_commit   the optional commit barrier
//   gx_*                   ergo_controls' all-gather endpoint
module ergo_gather_seq import qwen_card_shape::*; #(
    parameter int MAX_WORDS = 64,     // ergo_controls LINK_MAX_WORDS (words per origin and lane)
    parameter int STAGES    = 32,     // stage ids 0 .. STAGES-1 (the refusal map's width)
    parameter int COL_TIMEOUT = 65536,// clocks from the accepted request to `done` before the die faults; 0 = no bound
    parameter int UNITS     = 1,      // ergo_controls LINK_UNITS: parallel endpoints, each on an interleaved slice
    parameter int UB        = UNITS > 1 ? $clog2(UNITS) : 1   // derived
)(
    input  logic clk, rst_n,
    input  logic run_enable, linked,
    input  logic [31:0] ses_generation,
    // request
    input  logic req_valid, output logic req_ready,
    input  logic [7:0] req_layer, req_stage, req_words,
    input  logic [15:0] req_position,
    // local payload
    output logic [6:0] ld_idx, input logic [255:0] ld_data,
    // result
    output logic busy, done,
    input  logic rd_release,
    input  logic [RANK_BITS-1:0] rd_origin, input logic [6:0] rd_idx,
    output logic [255:0] rd_data, rd_data_b,
    output logic [6:0] rd_half,
    output logic fault,
    // optional commit barrier
    output logic col_prepared, input logic col_commit,
    // ergo_controls' all-gather endpoint (gather_rank)
    output logic gx_clear, gx_loading,
    output logic [UNITS-1:0] gx_phase_start, gx_output_enable,
    output logic [RANK_BITS-1:0] gx_phase,
    output logic [15:0] gx_generation, gx_generation_high, gx_position,
    output logic [31:0] gx_link_sequence,
    output logic [7:0] gx_layer_id, gx_stage_id,
    output logic [6:0] gx_half_words,
    output logic [UNITS-1:0][1:0] gx_local_valid, input logic [UNITS-1:0][1:0] gx_local_ready, gx_filled,
    output logic [UNITS-1:0][1:0][255:0] gx_local_data,
    input  logic [UNITS-1:0][1:0] gx_phase_done, gx_fault,
    output logic [RANK_BITS-1:0] gx_read_origin, output logic [5:0] gx_read_index,
    input  logic [UNITS-1:0][1:0][255:0] gx_result_data
);
    // LINK UNITS (revision 3, the die link's rate). With UNITS endpoints, word i of a lane's half (i < half, lane 0
    // holds words 0 .. half-1 of the payload and lane 1 words half .. 2*half-1, as before) is word j = i / UNITS of
    // unit u = i % UNITS. A collective uses units 0 .. nu-1, nu = min(UNITS, half) (so a small collective does not
    // pay for the units' contention on the link); every used unit gets the same half_words hw = ceil(half / UNITS)
    // per lane, and a slot with u + UNITS*j >= half is loaded as a zero word. The used units are loaded, started and
    // must finish every phase together; the others are neither loaded, started nor read. Faults of all are ORed. So rd_data and rd_data_b of one rd_idx come from the two lanes of one unit at
    // one index, as with one endpoint. UNITS = 1 drives the single endpoint as before, clock for clock (only ld_idx
    // differs while nothing is loaded).
    localparam int UBITS = UNITS > 1 ? $clog2(UNITS) : 0;
    if (UNITS < 1 || UNITS > 16 || (UNITS & (UNITS - 1)) != 0 || MAX_WORDS % UNITS != 0 || UB != (UNITS > 1 ? UBITS : 1))
        begin: bad_units $fatal(1, "ergo_gather_seq: UNITS 1, 2, 4, 8 or 16, dividing MAX_WORDS"); end
    if (MAX_WORDS < 1 || MAX_WORDS > 64) begin: bad_words $fatal(1, "ergo_gather_seq: MAX_WORDS 1..64"); end
    if (STAGES < 1 || STAGES > 256) begin: bad_stages $fatal(1, "ergo_gather_seq: STAGES 1..256"); end
    if (CARD_RANKS != 8) begin: bad_ranks $fatal(1, "ergo_gather_seq: eight dies"); end
    if (COL_TIMEOUT < 0) begin: bad_timeout $fatal(1, "ergo_gather_seq: COL_TIMEOUT >= 0"); end

    typedef enum logic [3:0] {S_IDLE, S_CLEAR, S_LOAD, S_KICK, S_EXCH, S_PREP, S_HOLD} state_t;
    state_t state;
    logic failed;                                  // sticky refusal / protocol fault
    logic done_q;
    logic [RANK_BITS-1:0] phase_q;
    logic [31:0] gen_q;
    logic [15:0] pos_q;
    logic [7:0] layer_q, stage_q, words_q;
    logic [6:0] half_q;                            // 1 .. MAX_WORDS
    logic [6:0] hw_q;                              // words per unit and lane: ceil(half / UNITS)
    logic [UNITS-1:0] use_q;                       // the units this collective uses: 0 .. min(UNITS, half) - 1
    logic [UB-1:0] ulast_q;                        // min(UNITS, half) - 1
    // refusal register: the last {generation, position, layer} and the stages used under it
    logic last_valid;
    logic [55:0] last_hi;
    logic [STAGES-1:0] used;
    // time-out: clocks since the request of the running collective was accepted
    localparam int WDW = COL_TIMEOUT > 1 ? $clog2(COL_TIMEOUT + 1) : 1;
    logic [WDW-1:0] wd_q;

    wire [6:0] req_half = 7'((9'(req_words) + 9'd1) >> 1);   // 1 .. 64 for an accepted request
    wire [6:0] req_hw = 7'((8'(req_half) + 8'(UNITS - 1)) >> UBITS);
    wire [7:0] req_nu = 8'(req_half) < 8'(UNITS) ? 8'(req_half) : 8'(UNITS);   // 1 .. UNITS
    logic [UNITS-1:0] req_use;
    always_comb for (int u = 0; u < UNITS; u++) req_use[u] = 8'(u) < req_nu;
    wire [55:0] req_hi = {ses_generation, req_position, req_layer};
    wire req_same = last_valid && req_hi == last_hi;
    wire req_stage_ok = int'(req_stage) < STAGES;
    wire req_bad = req_words == 8'd0 || int'(req_words) > 2 * MAX_WORDS || req_position[15] || !req_stage_ok ||
                   (last_valid && req_hi < last_hi) || (req_same && req_stage_ok && used[req_stage[$clog2(STAGES > 1 ? STAGES : 2)-1:0]]);
    wire ok = run_enable && !failed;
    assign req_ready = ok && (state == S_IDLE || state == S_HOLD);
    wire req_take = req_valid && req_ready;
    wire rd_end = req_take || rd_release;          // the held result ends with this clock
    assign busy = state == S_CLEAR || state == S_LOAD || state == S_KICK || state == S_EXCH || state == S_PREP;
    assign fault = failed;
    assign done = done_q && ok && state == S_HOLD;
    assign col_prepared = ok && state == S_PREP && !(|gx_fault);
    logic all_done, all_filled;
    always_comb begin
        all_done = 1'b1; all_filled = 1'b1;
        for (int u = 0; u < UNITS; u++) if (use_q[u]) begin
            all_done = all_done && (&gx_phase_done[u]); all_filled = all_filled && (&gx_filled[u]);
        end
    end
    wire wd_expired = COL_TIMEOUT != 0 && busy && wd_q == WDW'(COL_TIMEOUT);

    // ---- endpoint drive: functions of this module's registers only. gather_lane's fault is combinational in its
    // clear and output_enable and feeds ergo_controls' run_enable, so nothing here may follow run_enable in the
    // same clock (ergo_controls clears the endpoint itself in the clock run_enable falls; the state follows at
    // the next edge). ----
    assign gx_clear = failed || state == S_IDLE || state == S_CLEAR;
    assign gx_loading = !failed && state == S_LOAD;
    assign gx_phase_start = (!failed && state == S_KICK) ? use_q : '0;
    assign gx_output_enable = (!failed && state == S_HOLD) ? use_q : '0;
    assign gx_phase = phase_q;
    assign gx_generation = gen_q[15:0];
    assign gx_generation_high = gen_q[31:16];
    assign gx_position = pos_q;
    assign gx_link_sequence = 32'd0;               // ergo_controls puts the unit number in its low bits
    assign gx_layer_id = layer_q;
    assign gx_stage_id = stage_q;
    assign gx_half_words = hw_q;

    // ---- load: one word per clock; the index goes out in one clock, the word is presented in the next. Order:
    // lane l = 0, 1; within it j = 0 .. hw-1; within that u = 0 .. UNITS-1 (word l*half + u + UNITS*j) ----
    logic n_l, n_end;                              // next slot to request: lane, and "every slot requested"
    logic [6:0] n_j;
    logic [UB-1:0] n_u;
    logic ld_v;                                    // ld_data holds the word of slot (c_l, c_u) in this clock
    logic c_l, c_in;                               // c_in: the slot holds a payload word (else a zero is loaded)
    logic [UB-1:0] c_u;
    logic [7:0] c_wi;
    wire [7:0] n_off = 8'(n_u) + (8'(n_j) << UBITS);                        // u + UNITS*j
    wire n_slot_in = UNITS == 1 || n_off < 8'(half_q);
    wire [7:0] n_wi = (n_l ? 8'(half_q) : 8'd0) + n_off;
    wire [255:0] ld_word = c_in && c_wi < words_q ? ld_data : '0;
    assign ld_idx = n_slot_in ? n_wi[6:0] : 7'd0;
    for (genvar u = 0; u < UNITS; u++) begin: ldu
        assign gx_local_valid[u] = {gx_loading && ld_v && c_l && (UNITS == 1 || c_u == UB'(u)),
                                    gx_loading && ld_v && !c_l && (UNITS == 1 || c_u == UB'(u))};
        assign gx_local_data[u] = {ld_word, ld_word};
    end
    wire ld_stuck = gx_loading && ld_v && !gx_local_ready[UNITS == 1 ? 0 : c_u][c_l];   // cannot happen on a live lane
    wire ld_end = state == S_LOAD && !ld_v && n_end;                          // every slot was presented

    // ---- read: address in a register, data in a register ----
    logic rd_v, rd_v_b;
    logic [RANK_BITS-1:0] rd_origin_q;
    logic [5:0] rd_index_q;
    logic rd_sel;                                  // lane of rd_data (rd_data_b is always lane 1)
    logic [UB-1:0] rd_unit_q;
    wire rd_hi = rd_idx >= half_q;
    wire [5:0] rd_low = rd_hi ? 6'(rd_idx - half_q) : rd_idx[5:0];
    assign gx_read_origin = rd_origin_q;
    assign gx_read_index = rd_index_q;
    wire [1:0][255:0] rd_unit_data = gx_result_data[UNITS == 1 ? 0 : rd_unit_q];
    assign rd_half = half_q;

    always_ff @(posedge clk) begin
        done_q <= 1'b0;
        if (!rst_n || !linked) begin failed <= 1'b0; last_valid <= 1'b0; last_hi <= '0; used <= '0; end
        if (!rst_n || !ok) begin
            state <= S_IDLE; phase_q <= '0; n_l <= 1'b0; n_j <= '0; n_u <= '0; n_end <= 1'b0; ld_v <= 1'b0;
            c_l <= 1'b0; c_u <= '0; c_in <= 1'b0; c_wi <= '0; rd_unit_q <= '0;
            rd_v <= 1'b0; rd_v_b <= 1'b0; rd_data <= '0; rd_data_b <= '0;
        end else begin
            // read path (the result state only)
            rd_origin_q <= rd_origin; rd_index_q <= 6'(rd_low >> UBITS); rd_sel <= rd_hi;
            rd_unit_q <= UB'(rd_low);
            // (not in the clock a new request is accepted or the result is released: the result is given up with
            // that edge, and the read registers are zero from the next clock on; review L4)
            rd_v <= state == S_HOLD && !rd_end && {1'b0, rd_idx} < words_q;
            rd_v_b <= state == S_HOLD && !rd_end && !rd_hi && 8'(rd_idx) + 8'(half_q) < words_q;
            rd_data <= state == S_HOLD && !rd_end && rd_v ? rd_unit_data[rd_sel] : '0;
            rd_data_b <= state == S_HOLD && !rd_end && rd_v_b ? rd_unit_data[1] : '0;
            case (state)
                S_IDLE, S_HOLD: begin
                    if (req_take) begin
                        if (req_bad) begin failed <= 1'b1; state <= S_IDLE; end
                        else begin
                            gen_q <= ses_generation; pos_q <= req_position; layer_q <= req_layer; stage_q <= req_stage;
                            words_q <= req_words; half_q <= req_half; hw_q <= req_hw;
                            use_q <= req_use; ulast_q <= UB'(req_nu - 8'd1);
                            last_valid <= 1'b1; last_hi <= req_hi;
                            used <= (req_same ? used : '0) | (STAGES'(1) << req_stage);
                            phase_q <= '0; n_l <= 1'b0; n_j <= '0; n_u <= '0; n_end <= 1'b0; ld_v <= 1'b0;
                            state <= state == S_HOLD ? S_CLEAR : S_LOAD;
                        end
                    end else if (state == S_HOLD && rd_release) state <= S_IDLE;
                end
                S_CLEAR: state <= S_LOAD;
                S_LOAD: begin
                    ld_v <= !n_end; c_l <= n_l; c_u <= n_u; c_in <= n_slot_in; c_wi <= n_wi;
                    if (!n_end) begin
                        if (UNITS == 1 || n_u == ulast_q) begin
                            n_u <= '0;
                            if (n_j == hw_q - 7'd1) begin n_j <= '0; if (n_l) n_end <= 1'b1; else n_l <= 1'b1; end
                            else n_j <= n_j + 7'd1;
                        end else n_u <= n_u + 1'b1;
                    end
                    if (ld_stuck) begin failed <= 1'b1; state <= S_IDLE; end
                    else if (ld_end) begin
                        if (all_filled) state <= S_KICK;
                        else begin failed <= 1'b1; state <= S_IDLE; end
                    end
                end
                S_KICK: state <= S_EXCH;
                S_EXCH: if (all_done) begin
                    if (int'(phase_q) == CARD_RANKS - 2) state <= S_PREP;
                    else begin phase_q <= phase_q + 1'b1; state <= S_KICK; end
                end
                S_PREP: if (col_commit && !(|gx_fault)) begin state <= S_HOLD; done_q <= 1'b1; end
                default: state <= S_IDLE;
            endcase
            // time-out (after the case: it wins over a transition, and over a `done`, of the same edge)
            if (req_take) wd_q <= '0; else if (busy && !wd_expired) wd_q <= wd_q + 1'b1;
            if (wd_expired) begin failed <= 1'b1; state <= S_IDLE; done_q <= 1'b0; end
        end
    end
endmodule
