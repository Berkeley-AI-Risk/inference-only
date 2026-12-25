// ergo_gather_seq: the die-link collective sequencer of the Ergo MoE die. One per die. It drives the gx_* ports of ergo_controls, that is the hardened all-gather
// endpoint gather_rank (copied/hardened/gather_rank.sv, gather_lane.sv, qwen_peer_gcm_frame.sv). Frames, keys, nonces and every per-hop check on a received word are gather_lane's.
// The payload is read by index and the result by (origin, word).
// With BIND = 1 it also holds the share binding, which checks every share against its origin's
// commitment before the result is shown (see SHARE BINDING below); with BIND = 0 it adds no security mechanism.
//
// SHARE BINDING (BIND = 1; rtl/link_share_bind.sv has the argument and its limits). gather_lane
// authenticates a frame per hop only: a die relays the other dies' half-shares under its own keys. So, per
// collective:
//   commit    after the load, the die's commitment (a hash of its own share, of the collective's generation, position,
//             layer, stage and word count, and of the die's transcript of tokens and earlier collectives) is loaded
//             into BOTH lanes of one more endpoint unit, the commit unit (unit number UNITS; one word per lane).
//   first     COMMIT_FIRST: in phase 0 the data units' flits are held off the link (gx_tx_hold) until the commit
//             unit has finished phase 0, that is until this die holds both neighbours' commitments and both hold
//             its own. A die therefore fixes its own share before it is given any other die's share of the
//             collective.
//   verify    after the seven phases the die holds two copies of every origin's commitment, one from each ring
//             direction. It reads every origin's words and both copies through this module's read path (the endpoint's
//             output_enable on, rd_data still zero), recomputes each origin's commitment and requires
//             copy from lane 0 == copy from lane 1 == recomputed, for all eight origins. Only then does it go on
//             to the barrier and `done`. Any difference is a sticky fault (the die revokes) and no result is shown.
//             OVERLAP = 1 (the default; link_share_bind_ov.sv): the same check, done during the exchange. After each
//             phase (S_CAP, a read window between the phase's completion and the next phase_start, the only time
//             gather_lane lets its scratch be read) the halves that arrived in it, and their commitment copies, are
//             copied into the binding's banks and hashed while the next phase runs; the window's last read clock
//             starts the next phase. After the seventh only the last two halves, their roots and the eight-way
//             compare are left. The check still ends before `done`; a difference found during the exchange is
//             reported when the exchange ends. OVERLAP = 0 (link_share_bind.sv) reads and hashes everything after
//             the seventh phase (S_VRFY): the control that shows the serial cost.
// What a fault of the binding means: a share or a commitment was changed between its origin and this die, or the
// dies' histories differ (another token, another earlier collective). What it cannot see is in link_share_bind.sv:
// a die that misreports its OWN share the same way to all, and two faulty dies that sit on both ring paths.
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
//   commit    (BIND) the commitment into both lanes of the commit unit, once link_share_bind has it.
//   phases    seven (gx_phase 0..6): gx_phase_start for one clock, then wait until both lanes report phase_done.
//   verify    (BIND) every origin's share against the two copies of its commitment (SHARE BINDING above).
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
//             this module's count masks, until a revocation's zeroize.)
//             The result-state mask here is a second gate: gather_lane already returns zero without
//             output_enable, so only the unit test's `leaky` endpoint can tell the two apart.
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
// TIME-OUT. Nothing in gather_lane or ergo_controls bounds a phase: a cut
// link, a die that never asks, or a neighbour that faulted and cleared its endpoint would leave this die busy for
// ever with no fault. So a collective is bounded here: if `done` has not been given COL_TIMEOUT clocks after the
// request was accepted, the sequencer raises its sticky `fault` (the die fault: the die revokes) and drops to idle.
// Every die that is waiting has its own counter, so a collective that cannot finish ends with every waiting die
// revoked, at most COL_TIMEOUT + 2 clocks after its own request was accepted. The board must then clear the group
// and bring it up again (`fault` is sticky until `linked` falls). What stretches a collective legitimately, and
// must fit inside the bound together with the exchange itself (338 + 245 * half clocks for half <= 32, 15,981
// clocks for 128 words; with BIND a few percent more at one unit): the time until the LAST of the eight dies asks (a die
// that asks early waits), back-pressure on the links, and the commit barrier (the wait for the slowest die's
// seventh phase). The default, 65,536, is four times the longest exchange; a board whose dies can differ by more
// than about 49,000 clocks in when they ask must raise it. COL_TIMEOUT = 0 builds no bound (the control).
// A die in the result state or idle has no time-out: it is not waiting for anybody.
//
// NONCE DISCIPLINE (CONTROLS.md section 6). gather_lane's frame nonce is {link_sequence, position, layer, stage, phase,
// origin, offset} under a traffic key derived from (link master, generation). Here link_sequence is 0 and, under
// one set of link masters (the register below is cleared only by reset or while `linked` is low), a request is
// REFUSED unless {ses_generation, req_position, req_layer} is not below the last accepted one and, when it is
// equal, req_stage was not used under it (a 32-bit map; the stage numbers are not monotonic in
// time). Also refused: req_words 0 or > 2*MAX_WORDS, req_stage >= STAGES, req_position[15] (that bit selects the
// tape in gather_lane's key derivation). A refusal raises `fault` (registered, sticky until `linked` falls); the
// die top must OR it into ergo_controls.die_fault, which revokes the die. A refused request starts no exchange.
//
// FAULTS. A gather_lane fault (gx_fault: bad tag, bad descriptor, FSM or count fault) is already a die fault inside
// ergo_controls; it takes run_enable away, and this module then drops to idle in the same clock edge: `done` is
// never raised for that collective and rd_data is zero. gx_output_enable is high only in the result state.
// gather_lane faults if it is raised before the CURRENT phase is complete (H-G3), but it does not count phases:
// that all seven ran is this module's phase counter alone.
//
// CODED STATE. The state register holds one of nine extended Hamming [8,4,4] codewords and is kept
// twice, the second copy complemented; the phase counter is kept twice, the second copy complemented. Any other
// state code, or two copies that are not complements, is `code_bad`: in that same clock `fault` is high, the
// endpoint is held in clear, nothing is loaded, started, shown or accepted, and from the next clock the fault is
// sticky until `linked` falls. So one upset of any bit of the four registers fails closed (directed test over every
// bit in every state: sim/tb_gather_code.cpp, mode upset). Not covered: an upset of the next-state logic that both
// copies then store alike; that case is left to the checks below.
//
// Single-rail (no duplicate, no encoded state): the latched request fields, the refusal register and map, the
// time-out counter, the load and interleave counters, the read path (index arithmetic, the lane select, rd_data),
// and the binding unit's own control (link_share_bind.sv says what an upset there can do).
//   - An upset of the time-out counter either faults the die early (safe) or lets one collective wait up to twice
//     the bound.
//   - An upset of a latched field, or one that skips or repeats a phase, shows as a gather_lane fault on this die
//     or a neighbour (the frames stop matching).
//   - An exchange that ENDS early (the barrier or the result state before phase 6) is not caught by gather_lane.
//     With BIND = 1 the verification catches it: the origins of the missing phases have old or zero words and an
//     old or zero commitment copy, which do not agree with the other copy (control `early_done` of build_link.sh
//     in a BIND build: every die faults and none shows a result). With BIND = 0 this die would read a result in
//     which those origins are zero or words left in scratch by an earlier collective, while its neighbours stall;
//     only the board's commit barrier stops it (the same control in a BIND = 0 build shows the reading).
//   - An upset in the read path gives the reader a wrong word of the same verified collective, or zero, with no
//     check; an upset in the refusal register matters only together with a repeated request.
//
// PORTS
//   clk, rst_n
//   run_enable, linked     [ergo_controls]  the die may run; the link masters exist (refusal register's lifetime)
//   run_enable_n           [ergo_controls]  the false rail of run_enable (pair):
//                                           the module runs only on run_enable && !run_enable_n, and the two equal in
//                                           any clock after reset is `fault` (ergo_gather_rail, sticky until reset)
//   ses_generation[31:0]   [session]        the session generation, equal on all eight dies; it must change
//                                           before a position is used again under the same link masters
//   req_valid/req_ready, req_layer[7:0], req_stage[7:0], req_words[7:0] (1..128), req_position[15:0]
//   ld_idx[6:0] -> ld_data[255:0] one clock later   the local payload, read from the requester
//   busy                   an exchange is running (from the accepted request until `done`)
//   done                   one clock: the result is readable
//   rd_release             [vector path]    optional: end the result early (tie low if unused)
//   rd_origin[2:0], rd_idx[6:0] -> rd_data, rd_data_b two clocks later; rd_half[6:0] = ceil(req_words / 2)
//   fault                  a refused request, a load protocol error, a collective past COL_TIMEOUT, a bad state
//                          code, a fault of the share binding or a rail mismatch of the run pair
//                          (to ergo_controls.die_fault)
//   col_prepared, col_commit   the optional commit barrier
//   link_rank              [ergo_controls]  the die's bound rank (the binding's origin number)
//   bind_tok_valid, bind_tok_data[31:0], bind_tok_last, bind_tok_clear   [datapath]  the token ids the die's datapath
//                          takes for its next position, and the datapath's wipe (link_share_bind.sv: tok_*)
//   bind_chain[255:0]      observation: the die's transcript (not a secret; zero with BIND = 0)
//   gx_*                   ergo_controls' all-gather endpoint; gx_tx_hold[u]: unit u's flits stay off the link
module ergo_gather_seq import qwen_card_shape::*; #(
    parameter int MAX_WORDS = 64,     // ergo_controls LINK_MAX_WORDS (words per origin and lane)
    parameter int STAGES    = 32,     // stage ids 0 .. STAGES-1 (the refusal map's width)
    parameter int COL_TIMEOUT = 65536,// clocks from the accepted request to `done` before the die faults; 0 = no bound
    parameter int UNITS     = 1,      // ergo_controls LINK_UNITS: parallel endpoints, each on an interleaved slice
    parameter int UB        = UNITS > 1 ? $clog2(UNITS) : 1,  // derived
    // the share binding (see SHARE BINDING in the header). BIND = 1: every share is bound to its origin (link_share_bind.sv); the
    // endpoint then has one more unit, the commit unit (ergo_controls LINK_BIND = 1), at index UNITS.
    // COMMIT_FIRST = 1 (with BIND): in phase 0 the data units' flits are held off the link until the commit unit
    // has exchanged its phase-0 frames, so no die gives a neighbour any share before it holds that neighbour's
    // commitment. BIND_RPC: Keccak rounds per clock of the binding's sponges.
    parameter bit BIND         = 1'b1,     // default 1; 0 only set explicitly
    parameter bit COMMIT_FIRST = 1'b1,
    parameter int BIND_RPC     = 3,
    // OVERLAP = 1 (with BIND; the default): the check runs during the exchange (link_share_bind_ov.sv): after each
    // phase the halves that arrived are read out of the endpoint in a short window (S_CAP) and hashed while the next
    // phase runs. OVERLAP = 0: link_share_bind.sv, every half read and hashed after the seventh phase (S_VRFY); the
    // same check, kept as the control that shows the serial cost.
    parameter bit OVERLAP      = 1'b1,
    parameter int NU        = UNITS + (BIND ? 1 : 0)          // derived: endpoint units
)(
    input  logic clk, rst_n,
    input  logic run_enable, linked,
    input  logic run_enable_n,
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
    // the die's rank (ergo_controls link_rank), the datapath's token ids and its wipe, for the share
    // binding; unused with BIND = 0
    input  logic [RANK_BITS-1:0] link_rank,
    input  logic bind_tok_valid, input logic [31:0] bind_tok_data, input logic bind_tok_last, bind_tok_clear,
    output logic [255:0] bind_chain,               // observation: the die's transcript (zero with BIND = 0)
    // ergo_controls' all-gather endpoint (gather_rank)
    output logic gx_clear, gx_loading,
    output logic [NU-1:0] gx_tx_hold,              // unit u's flits are not offered on the link (commit first)
    output logic [NU-1:0] gx_phase_start, gx_output_enable,
    output logic [RANK_BITS-1:0] gx_phase,
    output logic [15:0] gx_generation, gx_generation_high, gx_position,
    output logic [31:0] gx_link_sequence,
    output logic [7:0] gx_layer_id, gx_stage_id,
    output logic [6:0] gx_half_words,
    output logic [NU-1:0][1:0] gx_local_valid, input logic [NU-1:0][1:0] gx_local_ready, gx_filled,
    output logic [NU-1:0][1:0][255:0] gx_local_data,
    input  logic [NU-1:0][1:0] gx_phase_done, gx_fault,
    output logic [RANK_BITS-1:0] gx_read_origin, output logic [5:0] gx_read_index,
    input  logic [NU-1:0][1:0][255:0] gx_result_data
);
    // LINK UNITS (the die link's rate). With UNITS endpoints, word i of a lane's half (i < half, lane 0
    // holds words 0 .. half-1 of the payload and lane 1 words half .. 2*half-1) is word j = i / UNITS of
    // unit u = i % UNITS. A collective uses units 0 .. nu-1, nu = min(UNITS, half) (so a small collective does not
    // pay for the units' contention on the link); every used unit gets the same half_words hw = ceil(half / UNITS)
    // per lane, and a slot with u + UNITS*j >= half is loaded as a zero word. The used units are loaded, started and
    // must finish every phase together; the others are neither loaded, started nor read. Faults of all are ORed. So rd_data and rd_data_b of one rd_idx come from the two lanes of one unit at
    // one index, as with one endpoint. UNITS = 1 drives a single endpoint.
    localparam int UBITS = UNITS > 1 ? $clog2(UNITS) : 0;
    if (UNITS < 1 || UNITS > 16 || (UNITS & (UNITS - 1)) != 0 || MAX_WORDS % UNITS != 0 || UB != (UNITS > 1 ? UBITS : 1))
        begin: bad_units $fatal(1, "ergo_gather_seq: UNITS 1, 2, 4, 8 or 16, dividing MAX_WORDS"); end
    if (MAX_WORDS < 1 || MAX_WORDS > 64) begin: bad_words $fatal(1, "ergo_gather_seq: MAX_WORDS 1..64"); end
    if (STAGES < 1 || STAGES > 256) begin: bad_stages $fatal(1, "ergo_gather_seq: STAGES 1..256"); end
    if (CARD_RANKS != 8) begin: bad_ranks $fatal(1, "ergo_gather_seq: eight dies"); end
    if (COL_TIMEOUT < 0) begin: bad_timeout $fatal(1, "ergo_gather_seq: COL_TIMEOUT >= 0"); end
    if (NU != UNITS + (BIND ? 1 : 0)) begin: bad_nu $fatal(1, "ergo_gather_seq: leave NU alone"); end

    // the share binding (CODED STATE in the header): the state is one of nine extended Hamming [8,4,4] codewords (pairwise
    // distance >= 4, as gather_lane's H-G1) and is kept twice, the second copy complemented; the phase counter is
    // kept twice, the second copy complemented. Any other state code, or copies that are not complements, is
    // `code_bad`: in that clock the endpoint is held in clear, nothing is offered, shown or accepted, and the die
    // faults (sticky).
    typedef enum logic [7:0] {S_IDLE = 8'h00, S_CLEAR = 8'h1E, S_LOAD = 8'h2D, S_KICK = 8'h33, S_EXCH = 8'h4B,
                              S_PREP = 8'h55, S_HOLD = 8'h66, S_CMT = 8'h78, S_VRFY = 8'h87, S_CAP = 8'h99} state_t;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) state_t state;
    (* keep = "true", dont_touch = "true" *) logic [7:0] state_n;                  // ~state
    logic failed;                                  // sticky refusal / protocol fault
    logic done_q;
    (* keep = "true", dont_touch = "true" *) logic [RANK_BITS-1:0] phase_q, phase_n;   // phase_n = ~phase_q
    wire state_legal = state == S_IDLE || state == S_CLEAR || state == S_LOAD || state == S_KICK || state == S_EXCH ||
                       state == S_PREP || state == S_HOLD || (BIND && (state == S_CMT || state == S_VRFY)) ||
                       (BIND && OVERLAP && state == S_CAP);
    logic [7:0] layer_q, stage_q, words_q;
    logic [6:0] half_q;                            // 1 .. MAX_WORDS
    logic [6:0] hw_q;                              // words per unit and lane: ceil(half / UNITS)
    logic [UNITS-1:0] use_q;                       // the units this collective uses: 0 .. min(UNITS, half) - 1
    // The registers that bound the reads (word count, half, words per unit, used units)
    // are kept twice, the second copy complemented, like the state; copies that are not complements are `code_bad`.
    // So no single upset of them opens a read past the count (the fill, the padding, or an unused unit).
    (* keep = "true", dont_touch = "true" *) logic [7:0] words_n;
    (* keep = "true", dont_touch = "true" *) logic [6:0] half_n, hw_n;
    (* keep = "true", dont_touch = "true" *) logic [UNITS-1:0] use_n;
    (* keep = "true", dont_touch = "true" *) wire par_bad = (words_q ^ words_n) != 8'hFF || (half_q ^ half_n) != 7'h7F ||
                                                           (hw_q ^ hw_n) != 7'h7F || (use_q ^ use_n) != '1;
    (* keep = "true", dont_touch = "true" *) wire code_bad = !state_legal || (8'(state) ^ state_n) != 8'hFF || (phase_q ^ phase_n) != '1 || par_bad;
    logic [31:0] gen_q;
    logic [15:0] pos_q;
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
    // The run pair at its point of use: run_on = run_enable && !run_enable_n gates
    // every use of run_enable here (`ok`); run_rail_bad (registered, sticky until reset) is a term of `fault`.
    // Kept as its own hierarchy so that a flattening synthesis cannot merge the rails when the false rail is
    // computed from the true one. The die top gives the real false rail,
    // ergo_controls' run_enable_n; sim/ergo_peer_stub.sv and sim/link_ring.sv still give !run_enable (no controls pair).
    logic run_on, run_rail_bad;
    (* keep_hierarchy = "yes", dont_touch = "true" *) ergo_gather_rail run_pair (.clk, .rst_n, .t(run_enable), .f(run_enable_n),
        .on(run_on), .bad(run_rail_bad));
    wire ok = run_on && !failed && !code_bad;
    assign req_ready = ok && (state == S_IDLE || state == S_HOLD);
    wire req_take = req_valid && req_ready;
    wire rd_end = req_take || rd_release;          // the held result ends with this clock
    assign busy = state == S_CLEAR || state == S_LOAD || state == S_KICK || state == S_EXCH || state == S_PREP ||
                  state == S_CMT || state == S_VRFY || state == S_CAP;
    assign fault = failed || code_bad || run_rail_bad;
    assign done = done_q && ok && state == S_HOLD;
    assign col_prepared = ok && state == S_PREP && !(|gx_fault);
    logic all_done, all_filled;
    logic [NU-1:0] use_all;                        // the used data units and, with BIND, the commit unit
    always_comb begin
        use_all = '0; use_all[UNITS-1:0] = use_q;
        if (BIND) use_all[NU-1] = 1'b1;
        all_done = 1'b1; all_filled = 1'b1;
        for (int u = 0; u < UNITS; u++) if (use_q[u]) begin
            all_done = all_done && (&gx_phase_done[u]); all_filled = all_filled && (&gx_filled[u]);
        end
        if (BIND) all_done = all_done && (&gx_phase_done[NU-1]);
    end
    wire wd_expired = COL_TIMEOUT != 0 && busy && wd_q == WDW'(COL_TIMEOUT);
    localparam int LAST_PH = CARD_RANKS - 2;             // the last of the seven phases
    // ---- the share binding, OVERLAP: the read windows (link_share_bind_ov.sv has the plan). The read in the window is
    // registered here (address and its meaning), so output_enable and the binding's capture are functions of
    // registers; the window's last read shares its clock with the next phase_start. ----
    logic [RANK_BITS-1:0] cap_ph;                  // the phase whose halves the window reads
    logic [1:0] cap_g;                             // group of the window
    logic [5:0] cap_jq;                            // read index in the group (unit u's word j)
    logic cap_vq, cap_first_q, cap_last_q, cap_endwin_q;
    logic [1:0] cap_lanes_q;
    logic [RANK_BITS-1:0] cap_o_q;
    logic b_cap_ok;
    // group g of the window after phase p: {lanes, origin}; lane 0 receives origin rank - 1 - p, lane 1 rank + 1 + p
    function automatic logic [RANK_BITS+1:0] cap_grp(input logic [RANK_BITS-1:0] p, input logic [1:0] g);
        logic [RANK_BITS-1:0] oa, ob;
        oa = RANK_BITS'(link_rank - RANK_BITS'(1) - p); ob = RANK_BITS'(link_rank + RANK_BITS'(1) + p);
        if (p == '0) cap_grp = g == 2'd0 ? {2'b11, link_rank} : g == 2'd1 ? {2'b01, oa} : {2'b10, ob};
        else if (int'(p) == CARD_RANKS / 2 - 1) cap_grp = {2'b11, oa};             // phase 3: oa == ob == rank + 4
        else cap_grp = g == 2'd0 ? {2'b01, oa} : {2'b10, ob};
    endfunction
    function automatic logic [1:0] cap_ngrp(input logic [RANK_BITS-1:0] p);
        cap_ngrp = p == '0 ? 2'd3 : int'(p) == CARD_RANKS / 2 - 1 ? 2'd1 : 2'd2;
    endfunction

    // ---- endpoint drive: functions of this module's registers only. gather_lane's fault is combinational in its
    // clear and output_enable and feeds ergo_controls' run_enable, so nothing here may follow run_enable in the
    // same clock (ergo_controls clears the endpoint itself in the clock run_enable falls; the state follows at
    // the next edge). ----
    wire stop = failed || code_bad;
    assign gx_clear = stop || state == S_IDLE || state == S_CLEAR;
    assign gx_loading = !stop && (state == S_LOAD || state == S_CMT);
    assign gx_phase_start = (!stop && (state == S_KICK ||
                              (BIND && OVERLAP && state == S_CAP && cap_endwin_q && int'(cap_ph) != LAST_PH))) ? use_all : '0;
    // the result state shows the used data units; the verification also reads the commit unit
    assign gx_output_enable = stop ? '0 : state == S_HOLD ? NU'(use_q) : (state == S_VRFY && !OVERLAP) ? use_all :
                              state == S_CAP ? use_all : '0;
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
    logic [5:0] c_j;                               // the loaded slot's word index j in its unit (the read fold, below)
    wire [7:0] n_off = 8'(n_u) + (8'(n_j) << UBITS);                        // u + UNITS*j
    wire n_slot_in = UNITS == 1 || n_off < 8'(half_q);
    wire [7:0] n_wi = (n_l ? 8'(half_q) : 8'd0) + n_off;
    wire [255:0] ld_word = c_in && c_wi < words_q ? ld_data : '0;
    assign ld_idx = n_slot_in ? n_wi[6:0] : 7'd0;
    for (genvar u = 0; u < UNITS; u++) begin: ldu
        assign gx_local_valid[u] = {gx_loading && state == S_LOAD && ld_v && c_l && (UNITS == 1 || c_u == UB'(u)),
                                    gx_loading && state == S_LOAD && ld_v && !c_l && (UNITS == 1 || c_u == UB'(u))};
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

    // ---- SHARE BINDING (link_share_bind.sv has the argument) ----
    // After the load the die's commitment (the root of its own share, hashed while it was loaded) is put in both
    // lanes of the commit unit (S_CMT). After the seven phases the binding reads every origin's words and the two
    // copies of its commitment through this module's read path (S_VRFY, the endpoint's output_enable on, rd_data
    // still zero) and only when all eight origins agree does the sequencer go on to the barrier and `done`.
    /* verilator lint_off UNUSEDSIGNAL */
    logic bind_fault, v_done, commit_valid, v_rd, cmt_sent, cf_open_q, vb_ok_q, v_go;
    logic [7:0] v_tok;
    logic [255:0] commit_word, vq_a, vq_b, vq_ca, vq_cb;
    logic [RANK_BITS-1:0] v_origin;
    logic [6:0] v_idx;
    /* verilator lint_on UNUSEDSIGNAL */
    // commit first (both binding variants): a register, no path from the commit unit's lanes to another unit's grant
    logic [NU-1:0] cf_hold;
    always_comb for (int u = 0; u < NU; u++) cf_hold[u] = COMMIT_FIRST && u < UNITS && !cf_open_q;
    wire col_take = req_take && !req_bad;
    wire col_newpos = !(last_valid && req_hi[55:8] == last_hi[55:8]);
    if (BIND && OVERLAP) begin: binding_ov
        link_share_bind_ov #(.RANK_BITS(RANK_BITS), .RPC(BIND_RPC), .UNITS(UNITS), .MAX_WORDS(MAX_WORDS)) b (
            .clk, .rst_n, .chain_clear(!linked), .tok_clear(bind_tok_clear), .run(ok),
            .tok_valid(bind_tok_valid), .tok_data(bind_tok_data), .tok_last(bind_tok_last),
            .col_start(col_take), .col_newpos, .my_rank(link_rank),
            .ctx_generation(ses_generation), .ctx_position(req_position), .ctx_layer(req_layer), .ctx_stage(req_stage),
            .ctx_words(req_words), .ctx_half(req_half),
            .own_valid(gx_loading && state == S_LOAD && ld_v && c_in), .own_lane(c_l), .own_word(ld_word),
            .commit_valid, .commit_word,
            .cap_v(cap_vq && state == S_CAP), .cap_lanes(cap_lanes_q), .cap_j(cap_jq), .cap_o(cap_o_q),
            .cap_first(cap_first_q), .cap_last(cap_last_q),
            .cap_data(gx_result_data[UNITS-1:0]), .cap_cdata(gx_result_data[NU-1]), .cap_ok(b_cap_ok),
            .v_start(v_go), .v_done, .v_tok, .fault(bind_fault), .chain(bind_chain));
        assign v_rd = 1'b0; assign v_origin = '0; assign v_idx = '0;
        assign gx_local_valid[NU-1] = {2{gx_loading && state == S_CMT && commit_valid && !cmt_sent}};
        assign gx_local_data[NU-1] = {commit_word, commit_word};
        for (genvar u = 0; u < NU; u++) begin: hold
            assign gx_tx_hold[u] = cf_hold[u];
        end
    end else if (BIND) begin: binding
        assign b_cap_ok = 1'b0;
        wire unused_cap = ^{cap_vq, cap_first_q, cap_lanes_q, cap_o_q};
        link_share_bind #(.RANK_BITS(RANK_BITS), .RPC(BIND_RPC), .RD_LAT(2)) b (
            .clk, .rst_n, .chain_clear(!linked), .tok_clear(bind_tok_clear), .run(ok),
            .tok_valid(bind_tok_valid), .tok_data(bind_tok_data), .tok_last(bind_tok_last),
            .col_start(col_take), .col_newpos, .my_rank(link_rank),
            .ctx_generation(ses_generation), .ctx_position(req_position), .ctx_layer(req_layer), .ctx_stage(req_stage),
            .ctx_words(req_words), .ctx_half(req_half),
            .own_valid(gx_loading && state == S_LOAD && ld_v && c_in), .own_lane(c_l), .own_word(ld_word),
            .commit_valid, .commit_word,
            .v_start(v_go), .v_rd, .v_origin, .v_idx,
            .v_word_a(vq_a), .v_word_b(vq_b), .v_commit_a(vq_ca), .v_commit_b(vq_cb),
            .v_done, .v_tok, .fault(bind_fault), .chain(bind_chain));
        assign gx_local_valid[NU-1] = {2{gx_loading && state == S_CMT && commit_valid && !cmt_sent}};
        assign gx_local_data[NU-1] = {commit_word, commit_word};
        // commit first: a register (no path from the commit unit's lanes to another unit's link grant)
        for (genvar u = 0; u < NU; u++) begin: hold
            assign gx_tx_hold[u] = cf_hold[u];
        end
    end else begin: nobind
        assign b_cap_ok = 1'b0;
        wire unused_cap = ^{cap_vq, cap_first_q, cap_lanes_q, cap_o_q, cf_hold};
        assign bind_fault = 1'b0; assign v_done = 1'b0; assign v_tok = '0; assign commit_valid = 1'b0; assign commit_word = '0;
        assign v_rd = 1'b0; assign v_origin = '0; assign v_idx = '0; assign bind_chain = '0; assign gx_tx_hold = '0;
        wire unused_nobind = ^{link_rank, bind_tok_valid, bind_tok_data, bind_tok_last, bind_tok_clear, col_take, col_newpos, vq_a, vq_b, vq_ca, vq_cb, v_go};
    end
    wire [6:0] v_low = v_idx;                      // the verification reads lane-0 word v_idx (< half) and its lane-1 partner

    // ---- READ FOLD (BIND and OVERLAP) ----
    // With OVERLAP the words that were hashed are the bank copies taken in the windows; the result state reads the
    // endpoint's scratch. So that an upset of a scratch word after its window cannot be shown unchecked, a 32-bit
    // fold (XOR of the eight 32-bit pieces of each word, XORed over the units) of every row (lane, origin, j) is kept:
    // written in the window from the very data the binding captures, and for the die's own share accumulated word by
    // word as it is loaded. In the result state the row of each read (all units, both lanes, from the endpoint at the
    // read's address) is folded again and compared in the clock rd_data is loaded: on a difference rd_data and
    // rd_data_b are zero and the die faults (sticky). Any single-bit change of a row changes its fold. Not a
    // cryptographic check: nothing on the link can write a slot after its phase (H-G3); this covers upsets.
    localparam int FJ = MAX_WORDS / UNITS;         // rows per lane and origin
    function automatic logic [31:0] fold32(input logic [255:0] w);
        fold32 = '0;
        for (int k = 0; k < 8; k++) fold32 ^= w[32*k +: 32];
    endfunction
    logic fold_bad;
    if (BIND && OVERLAP) begin: rfold
        logic [1:0][CARD_RANKS-1:0][FJ-1:0][31:0] ftab;
        logic [1:0][31:0] row_now;                 // the fold of the endpoint's row at its current read address
        always_comb begin
            row_now = '0;
            for (int u = 0; u < UNITS; u++) for (int l = 0; l < 2; l++) row_now[l] ^= fold32(gx_result_data[u][l]);
        end
        wire [5:0] rj = rd_index_q;
        assign fold_bad = row_now[0] != ftab[0][rd_origin_q][rj[$clog2(FJ > 1 ? FJ : 2)-1:0]] ||
                          row_now[1] != ftab[1][rd_origin_q][rj[$clog2(FJ > 1 ? FJ : 2)-1:0]] || int'(rj) >= FJ;
        always_ff @(posedge clk) begin
            if (!rst_n || col_take) ftab <= '0;
            else begin
                if (gx_loading && state == S_LOAD && ld_v && int'(c_j) < FJ)
                    ftab[c_l][link_rank][c_j] <= ftab[c_l][link_rank][c_j] ^ fold32(ld_word);
                if (cap_vq && state == S_CAP && int'(cap_jq) < FJ)
                    for (int l = 0; l < 2; l++) if (cap_lanes_q[l]) ftab[l][cap_o_q][cap_jq] <= row_now[l];
            end
        end
    end else begin: nofold
        assign fold_bad = 1'b0;
    end

    always_ff @(posedge clk) begin
        state_t nx;                                // the next state: written to both copies at the end
        logic [RANK_BITS-1:0] nph;                 // the next phase, likewise
        nx = state; nph = phase_q;
        done_q <= 1'b0; v_go <= 1'b0;
        if (!rst_n || !linked) begin failed <= 1'b0; last_valid <= 1'b0; last_hi <= '0; used <= '0; end
        if (!rst_n) begin
            words_q <= '0; half_q <= '0; hw_q <= '0; use_q <= '0; words_n <= '1; half_n <= '1; hw_n <= '1; use_n <= '1;
        end
        if (rst_n && linked && (code_bad || bind_fault)) failed <= 1'b1;   // fail closed, sticky
        if (!rst_n || !ok) begin
            nx = S_IDLE; nph = '0; n_l <= 1'b0; n_j <= '0; n_u <= '0; n_end <= 1'b0; ld_v <= 1'b0;
            c_l <= 1'b0; c_u <= '0; c_in <= 1'b0; c_wi <= '0; rd_unit_q <= '0;
            rd_v <= 1'b0; rd_v_b <= 1'b0; rd_data <= '0; rd_data_b <= '0;
            cmt_sent <= 1'b0; cf_open_q <= 1'b0; vb_ok_q <= 1'b0; cap_vq <= 1'b0; cap_endwin_q <= 1'b0; vq_a <= '0; vq_b <= '0; vq_ca <= '0; vq_cb <= '0;
        end else begin
            // read path (the result state; with BIND also the verification, into vq_* only)
            if (BIND && !OVERLAP && state == S_VRFY) begin
                rd_origin_q <= v_origin; rd_index_q <= 6'(v_low >> UBITS); rd_sel <= 1'b0; rd_unit_q <= UB'(v_low);
                vb_ok_q <= 8'(v_idx) + 8'(half_q) < words_q;
                vq_a <= rd_unit_data[0]; vq_b <= vb_ok_q ? rd_unit_data[1] : '0;
                vq_ca <= gx_result_data[NU-1][0]; vq_cb <= gx_result_data[NU-1][1];
            end else begin
                rd_origin_q <= rd_origin; rd_index_q <= 6'(rd_low >> UBITS); rd_sel <= rd_hi;
                rd_unit_q <= UB'(rd_low);
                vb_ok_q <= 1'b0; vq_a <= '0; vq_b <= '0; vq_ca <= '0; vq_cb <= '0;
            end
            // commit first: the data units' flits may go once the commit unit's phase 0 is complete
            if (BIND && state == S_EXCH && phase_q == '0 && (&gx_phase_done[NU-1])) cf_open_q <= 1'b1;
            // (not in the clock a new request is accepted or the result is released: the result is given up with
            // that edge, and the read registers are zero from the next clock on)
            rd_v <= state == S_HOLD && !rd_end && {1'b0, rd_idx} < words_q;
            rd_v_b <= state == S_HOLD && !rd_end && !rd_hi && 8'(rd_idx) + 8'(half_q) < words_q;
            rd_data <= state == S_HOLD && !rd_end && rd_v ? rd_unit_data[rd_sel] : '0;
            rd_data_b <= state == S_HOLD && !rd_end && rd_v_b ? rd_unit_data[1] : '0;
            // The row being shown must fold to what was hashed; else nothing
            // is shown and the die faults (sticky) in the same clock
            if (BIND && OVERLAP && state == S_HOLD && !rd_end && (rd_v || rd_v_b) && fold_bad) begin
                rd_data <= '0; rd_data_b <= '0; failed <= 1'b1;
            end
            case (state)
                S_IDLE, S_HOLD: begin
                    if (req_take) begin
                        if (req_bad) begin failed <= 1'b1; nx = S_IDLE; end
                        else begin
                            gen_q <= ses_generation; pos_q <= req_position; layer_q <= req_layer; stage_q <= req_stage;
                            words_q <= req_words; half_q <= req_half; hw_q <= req_hw;
                            use_q <= req_use; ulast_q <= UB'(req_nu - 8'd1);
                            words_n <= ~req_words; half_n <= ~req_half; hw_n <= ~req_hw; use_n <= ~req_use;
                            last_valid <= 1'b1; last_hi <= req_hi;
                            used <= (req_same ? used : '0) | (STAGES'(1) << req_stage);
                            nph = '0; n_l <= 1'b0; n_j <= '0; n_u <= '0; n_end <= 1'b0; ld_v <= 1'b0;
                            cmt_sent <= 1'b0; cf_open_q <= 1'b0;
                            nx = state == S_HOLD ? S_CLEAR : S_LOAD;
                        end
                    end else if (state == S_HOLD && rd_release) nx = S_IDLE;
                end
                S_CLEAR: nx = S_LOAD;
                S_LOAD: begin
                    ld_v <= !n_end; c_l <= n_l; c_u <= n_u; c_in <= n_slot_in; c_wi <= n_wi; c_j <= 6'(n_j);
                    if (!n_end) begin
                        if (UNITS == 1 || n_u == ulast_q) begin
                            n_u <= '0;
                            if (n_j == hw_q - 7'd1) begin n_j <= '0; if (n_l) n_end <= 1'b1; else n_l <= 1'b1; end
                            else n_j <= n_j + 7'd1;
                        end else n_u <= n_u + 1'b1;
                    end
                    if (ld_stuck) begin failed <= 1'b1; nx = S_IDLE; end
                    else if (ld_end) begin
                        if (all_filled) nx = BIND ? S_CMT : S_KICK;
                        else begin failed <= 1'b1; nx = S_IDLE; end
                    end
                end
                // the commitment goes into both lanes of the commit unit in one clock
                S_CMT: begin
                    if (!cmt_sent) begin
                        if (commit_valid) begin
                            if (&gx_local_ready[NU-1]) cmt_sent <= 1'b1;
                            else begin failed <= 1'b1; nx = S_IDLE; end     // cannot happen on a live lane
                        end
                    end else if (&gx_filled[NU-1]) nx = S_KICK;
                    else begin failed <= 1'b1; nx = S_IDLE; end
                end
                S_KICK: nx = S_EXCH;
                S_EXCH: if (all_done && (!(BIND && OVERLAP) || b_cap_ok)) begin
                    if (BIND && OVERLAP) begin
                        // open the read window of this phase: its first read (group 0, index 0) is set up here
                        logic [RANK_BITS+1:0] g0;
                        g0 = cap_grp(phase_q, 2'd0);
                        cap_ph <= phase_q; cap_g <= 2'd0; cap_jq <= '0; cap_vq <= 1'b1; cap_first_q <= 1'b1;
                        cap_last_q <= hw_q == 7'd1; cap_endwin_q <= hw_q == 7'd1 && cap_ngrp(phase_q) == 2'd1;
                        cap_lanes_q <= g0[RANK_BITS+1:RANK_BITS]; cap_o_q <= g0[RANK_BITS-1:0];
                        rd_origin_q <= g0[RANK_BITS-1:0]; rd_index_q <= '0;
                        if (int'(phase_q) != LAST_PH) nph = phase_q + 1'b1;
                        nx = S_CAP;
                    end else if (int'(phase_q) == LAST_PH) begin nx = BIND ? S_VRFY : S_PREP; v_go <= BIND; end
                    else begin nph = phase_q + 1'b1; nx = S_KICK; end
                end
                // the share binding, OVERLAP: one read per clock; the last read of a window starts the next phase (or ends
                // the exchange after the seventh)
                S_CAP: begin
                    if (!cap_endwin_q) begin
                        logic [1:0] g; logic [5:0] j; logic [RANK_BITS+1:0] gg;
                        if (cap_last_q) begin g = cap_g + 2'd1; j = '0; end else begin g = cap_g; j = cap_jq + 6'd1; end
                        gg = cap_grp(cap_ph, g);
                        cap_g <= g; cap_jq <= j; cap_first_q <= j == '0; cap_last_q <= 7'(j) == hw_q - 7'd1;
                        cap_endwin_q <= 7'(j) == hw_q - 7'd1 && g == cap_ngrp(cap_ph) - 2'd1;
                        cap_lanes_q <= gg[RANK_BITS+1:RANK_BITS]; cap_o_q <= gg[RANK_BITS-1:0];
                        rd_origin_q <= gg[RANK_BITS-1:0]; rd_index_q <= j;
                    end else begin
                        cap_vq <= 1'b0;
                        if (int'(cap_ph) == LAST_PH) begin nx = S_VRFY; v_go <= 1'b1; end
                        else nx = S_EXCH;
                    end
                end
                // every origin's share against its commitment; nothing is shown before
                S_VRFY: if (v_done && v_tok == 8'hA5 && !bind_fault && !(|gx_fault)) nx = S_PREP;
                S_PREP: if (col_commit && !(|gx_fault)) begin nx = S_HOLD; done_q <= 1'b1; end
                default: nx = S_IDLE;
            endcase
            // time-out (after the case: it wins over a transition, and over a `done`, of the same edge)
            if (req_take) wd_q <= '0; else if (busy && !wd_expired) wd_q <= wd_q + 1'b1;
            if (wd_expired) begin failed <= 1'b1; nx = S_IDLE; done_q <= 1'b0; end
        end
        state <= nx; state_n <= ~8'(nx);
        phase_q <= nph; phase_n <= ~nph;
    end
endmodule

// ergo_rail_pair (rtl/ergo_die.sv) under another name, so that the die-link builds, which do not compile
// ergo_die.sv, have it: on = t && !f; bad from the clock after any clock (after reset) with t == f, sticky.
/* verilator lint_off DECLFILENAME */
module ergo_gather_rail (
    input  logic clk, rst_n, t, f,
    output logic on, bad
);
    assign on = t && !f;
    always_ff @(posedge clk)
        if (!rst_n) bad <= 1'b0;
        else if (t == f) bad <= 1'b1;
endmodule
/* verilator lint_on DECLFILENAME */
