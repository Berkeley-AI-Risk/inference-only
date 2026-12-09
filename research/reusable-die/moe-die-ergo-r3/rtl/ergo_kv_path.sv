// ergo_kv_path: the K/V path of one Ergo die, revision 3 (revision 3; DESIGN.md section 4).
//
// One module beside the core (ergo_die) and the vector path. It contains
//   ergo_kv_ctx            the die's K/V key state (its own kv_record_kdf, the bind generations, round keys, H, M)
//   ergo_kv_open x N_LANES one record opener per lane (AES-256-GCM, two tag decisions, the K14 check block)
//   ergo_kv_seal           the sealer of the newest position's K and V records
//   ergo_attention         the attention unit (P = AP records per clock), with its abort input
// and, as plain single-rail glue written here (NO NEW SECURITY MECHANISM; the record scheme is ergo_kv_record's):
//   - the region queue and three walkers over it: descriptors to the openers, the lockstep beats, the verified rows;
//   - ring addressing: on a sliding layer position p is record p mod WIN; at position i record j holds position
//     i - ((i - j) mod WIN); a global layer stores position p at record p. Descriptors, nonces and headers carry the
//     ABSOLUTE position, never the ring index;
//   - the per-lane drop mask: the newest record (it is not in memory yet) and the records past the region's
//     length are dropped without a descriptor; nothing of a dropped beat is kept;
//   - the bypass: the newest K and V rows come from the registers that qk_valid filled, in their ring place;
//   - the two-slot staging (revision 2 had it in ergo_die.sv, with its fix for a partly used last row) that hands
//     the attention unit AP records per clock: only rows that an opener verified, or the bypass rows;
//   - the writer: the sealer's two records go out on the one K/V write bus. Record j of (layer, kind, user) is on
//     lane j mod N_LANES at beat address wq_base(layer, kind, user) + 5 * (j div N_LANES) + beat. Every record is
//     checked against the build-time fence [KV_LO, KV_HI) before its first beat, and every beat again when it is
//     issued; a write outside the fence is not issued and faults the die;
//   - the end of a session: a region or a newest record at a position >= CTX_MAX is not taken (kv_ctx_full), and
//     the sealer admits each (user, layer, position) once per bind generation, so no position is reused.
//
// POSITIONS ARE 20 BITS (ergo_kv_pkg::POSW; Ergo's limit is 1,048,576 positions): reg_pos, q_pos and qk_pos are
// [19:0], reg_len and the attention length [20:0]. The record's nonce, header and check block carry the 20 bits
// (ergo_kv_record.sv). CTX_MAX is the build's context limit (default 131,072, at most 1,048,576, at most MAXCTX):
// a session that reaches it stops cleanly. Its user's region or newest record at position CTX_MAX is not taken
// and kv_ctx_full[user] rises; it is not a fault, nothing is revoked, the other users stay bound and decode on,
// and no attention run ever sees fewer keys than its position has (a global layer's region is always
// position + 1 records; there is no cap that truncates a history). kv_ctx_full[user] falls when that user's
// session ends (sess_end) or a new one is bound.
//
// ---------------------------------------------------------------------------------------------------------------
// INTERFACE (what each side must do)
//
// ergo_controls -> here:  wipe = zeroize; permit = run_enable; rank = link_rank; kv_entropy_seed_emulation = the
//   board's kv_emulation_seed pin. NOT taken: kv_key_valid and kv_record_key. The record key is the one that
//   ergo_kv_ctx derives in its own kv_record_kdf (rotated on !live or on a K/V fault, as in
//   rank_authenticated_attention); it never leaves that module. ergo_controls' copy of the KDF is then unused:
//   leave its two outputs open (or have its owner remove the instance).
// here -> ergo_controls:  kv_fault and attn_err into die_fault; erase_done[1:0] into the erase AND (the attention
//   stores' sweep, MAXCTX / AP clocks after wipe or abort: 8,192 at the defaults; every other K/V store here is
//   flops, zero one clock after wipe). erase_done falls in the clock after wipe rises and rises again only when
//   every word of both stores has been written, so the die's erase lines cannot complete before the sweep.
//   SWEEP_BUDGET is the die's zeroize hold (ergo_controls) in clocks: the hardened sweep stops elaboration when
//   MAXCTX / AP is larger (the default 8,194 covers MAXCTX = 131,072 at AP = 16; 1,048,576 needs 65,536).
//
// Session (per user slot):  sess_bind_valid/ready/user binds a slot at the start of a session (a new generation;
//   positions start again at 0). sess_end[u] (level) releases it; the release is applied when nothing of that
//   user is in flight here. For one user the top can tie sess_bind_valid = !sess_bound[0], sess_bind_user = 0,
//   sess_end = 0: the session then ends with permit or wipe (every slot unbound, the record key rotated).
//   A region or record of an unbound user is a fault.
//
// Core (ergo_die) -> here:
//   reg_*        every K or V region when it is appended to the table, in table order: layer, user, kind (0 K, 1 V),
//                glob, pos [19:0] (the position being decoded), len [20:0] (records to read: pos + 1 on a global layer,
//                min(pos + 1, WIN) on a sliding one; checked here, a mismatch is a fault). K then V of the same
//                (layer, user, pos). reg_base is not used here (the write address comes from wq_base).
//   q_*, kv_ok   kv_ok is high when the K/V region at the consumer's head (q_role 1, 2, 9, 10; q_layer, q_user,
//                q_pos) is the next region this path expects beats of.
//   kv_beat_*    kv_beat_ready: this path can take one record beat of every lane now. kv_beat_valid: the consumer
//                takes it in this clock (the core raises it only with kv_beat_ready). beats = every lane's head
//                beat. 5 beats per row, rows 0 .. ceil(len / N_LANES) - 1 of the region, every lane, in order.
//   wq_*         combinational: the beat address of record row 0 of (wq_layer, wq_kind, wq_user).
//   kv_wr_idle   high when no newest record waits to be written or is being written. THE SEQUENCER MUST NOT APPEND
//                THE NEXT TOKEN'S K/V REGIONS WHILE IT IS LOW (gate S_TOK with it): a lane may request a region's
//                beats as soon as the region is in the table, and position i's record must be in memory before
//                token i + 1 reads it. If it is not, the read finds an older record and the opener faults.
// Vector path -> here:
//   qk_valid     one clock per layer and user of a token, with qk_layer, qk_user (0 for one user), qk_pos, qk_glob,
//                k_row, v_row (this position's K and V after norm and RoPE, dimension i at bits 16 i) and attn_q
//                (head g at bits 2048 g), all held until the next qk_valid. Until it comes, the layer's K region
//                waits (its verified rows stay in the openers and the lanes stall). The next qk_valid may come
//                only after this one's attention run has started (it starts when its K region is reached and the
//                attention unit is idle); a qk_valid that overruns is a fault.
// here -> vector path:
//   ao_valid     one clock, with ao (head g at bits 2048 g; heads >= ACH read zero), ao_layer, ao_user held until
//                the next. An output is released only after the K and V records of its own position are sealed,
//                written inside the fence and acknowledged by the memory (about 2 x 57 clocks of sealing after
//                qk_valid, plus the memory's write time; short contexts wait for it, long ones do not notice).
//                No ao_valid follows a faulted record or a refused or failed write: the run is aborted.
// here -> memory:
//   kv_wr_*      the one write bus: valid/ready, lane, beat address, 512-bit data, last (5 beats per record, K
//                record then V record), then kv_wr_ack_valid/error/ready once per record when it is in memory.
//
// Faults (kv_fault, a level until wipe): any opener, sealer or key-context fault; a write outside the fence; a
// record past the end of its region (the row count the core returns with the base); a write that waits
// WR_TIMEOUT clocks on the memory (a beat not taken or no acknowledge: revision 3 review H3); a verified row whose label is not the one expected; a bypass that does not match its region; a malformed
// announce; an overrun qk_valid; a beat taken while kv_beat_ready was low. On a fault every slot is unbound, the
// keys are wiped and rotated, the path's queues, staging and bypass registers are zeroed and the attention run is
// aborted (no output).
module ergo_kv_path import ergo_kv_pkg::*; #(
    parameter int N_LANES   = 128,              // a power of two
    parameter int AP        = 16,               // attention records per clock (divides N_LANES)
    parameter int ACH       = 8,                // attention heads computed (simulation shortcut of ergo_attention)
    parameter int WIN       = 512,              // sliding ring length, a power of two
    parameter int SLOTS     = 1,                // user slots
    parameter int LAYERS    = 64,
    parameter int CTX_MAX   = 131072,           // the context limit: no position at or above it (<= 1,048,576 and <= MAXCTX)
    parameter int MAXCTX    = 131072,           // the attention unit's store depth in positions (a power of two)
    parameter logic [31:0] KV_LO = 32'h0000_0000,   // build-time fence: K/V beat addresses are in [KV_LO, KV_HI).
    parameter logic [31:0] KV_HI = 32'h0000_0000,   // The default is the empty window: every write is refused (a fault)
                                                    // until the build gives the layout's window (revision 3 review M2).
    parameter int WR_TIMEOUT = 65536,               // clocks a K/V write may wait on the memory before it is a fault
    parameter int REGQ      = 8,                // announced regions held (a power of two >= 4)
    parameter int OPEN_FOLD = 1, parameter int SEAL_FOLD = 2, parameter int KS_DEPTH = 20, parameter int DESC_DEPTH = 8,
    parameter     EXP_ROM_FILE = "softmax-exp2.hex",
    parameter int SWEEP_BUDGET = 8194               // the die's zeroize hold in clocks; must be >= MAXCTX / AP (elaboration check)
)(
    input  logic clk, rst_n,
    // ergo_controls
    input  logic wipe,                           // zeroize
    input  logic permit,                         // run_enable
    input  logic [2:0] rank,                     // link_rank
    input  logic [255:0] kv_entropy_seed_emulation,   // FPGA/simulation emulation only (kv_entropy_source)
    output logic kv_fault,                       // level: to die_fault
    output logic attn_err,                       // level: an attention run ended with its arithmetic error flag
    output logic [1:0] erase_done,               // the attention stores' sweep is complete (two lines)
    // session, per user slot
    input  logic sess_bind_valid, output logic sess_bind_ready, input logic [7:0] sess_bind_user,
    input  logic [SLOTS-1:0] sess_end,
    output logic [SLOTS-1:0] sess_bound,
    output logic [SLOTS-1:0] kv_ctx_full,        // a region or record at a position >= CTX_MAX was refused
    // core: region announce
    input  logic reg_valid, output logic reg_ready,
    input  logic [7:0] reg_layer, reg_user, input logic reg_kind, reg_glob,
    input  logic [19:0] reg_pos, input logic [20:0] reg_len, input logic [31:0] reg_base,
    // core: the region at the consumer's head
    input  logic [4:0] q_role, input logic [7:0] q_layer, q_user, input logic [19:0] q_pos,
    output logic kv_ok,
    // core: record beats in lockstep
    input  logic kv_beat_valid, output logic kv_beat_ready,
    input  logic [N_LANES*512-1:0] beats,
    // core: write address query (combinational) and the append interlock
    output logic [7:0] wq_layer, wq_user, output logic wq_kind,
    input  logic [31:0] wq_base,
    input  logic [31:0] wq_beats,                // the region's size in beats (5 per row of N_LANES records)
    output logic kv_wr_idle,
    // vector path
    input  logic qk_valid,
    input  logic [7:0] qk_layer, qk_user, input logic [19:0] qk_pos, input logic qk_glob,
    input  logic [2047:0] k_row, v_row,
    input  logic [8*2048-1:0] attn_q,
    output logic ao_valid,
    output logic [8*2048-1:0] ao,
    output logic [7:0] ao_layer, ao_user,
    // memory: the one K/V write bus
    output logic kv_wr_valid, input logic kv_wr_ready,
    output logic [6:0] kv_wr_lane, output logic [31:0] kv_wr_addr, output logic [511:0] kv_wr_data, output logic kv_wr_last,
    input  logic kv_wr_ack_valid, kv_wr_ack_error, output logic kv_wr_ack_ready,
    // observation
    output logic [3:0] attn_phase,
    output logic kv_idle                          // nothing in flight here
);
    import ergo_kv_pkg::desc_parity;
    localparam int NG  = N_LANES / AP;
    localparam int LW  = $clog2(N_LANES);
    localparam int NGW = $clog2(NG + 1);
    localparam int QW  = $clog2(REGQ);
    localparam int SW  = SLOTS > 1 ? $clog2(SLOTS) : 1;
    localparam logic [20:0] WINM = 21'(WIN - 1);      // positions are 20 bits (ergo_kv_pkg::POSW); lengths, record indexes and rows 21
    // parameter check (revision 3 review M2): a bad set stops simulation ($fatal) and synthesis (the generate block
    // instantiates a module that does not exist, which every tool refuses)
    if (N_LANES < 2 || (N_LANES & (N_LANES - 1)) != 0 || N_LANES > 128 || AP < 2 || N_LANES % AP != 0 ||
        WIN < 2 || (WIN & (WIN - 1)) != 0 || WIN > 16384 || CTX_MAX > 1048576 || POSW != 20 || CTX_MAX > MAXCTX || CTX_MAX < 1 ||
        REGQ < 4 || (REGQ & (REGQ - 1)) != 0 || SLOTS < 1 || SLOTS > 256 || LAYERS > 256 || KV_HI <= KV_LO || WR_TIMEOUT < 2)
        begin : bad_parameters
`ifndef SYNTHESIS
            $fatal(1, "ergo_kv_path: bad parameters (see the parameter comments)");
`else
            ergo_kv_path_BAD_PARAMETERS stop_synthesis ();
`endif
        end

    // ---------------------------------------------------------------- key context, openers, sealer
    logic live, halt, keys_ready, key_valid, ctx_fault;
    logic [1919:0] round_keys;
    logic [127:0] h1, h2, h3, h4, m1, m2, m3, m4;
    logic [SLOTS-1:0] slot_bound;
    logic [SLOTS*32-1:0] slot_generation;
    logic bind_fire;
    logic [7:0] bind_fire_slot;
    logic [N_LANES-1:0] open_fault;
    logic seal_fault;
    logic pf_q;                                   // a fault found by this module's glue, one clock later
    wire [SLOTS-1:0] drop = kv_idle ? sess_end : '0;      // a release waits until nothing is in flight here
    ergo_kv_ctx #(.SLOTS(SLOTS)) ctx (.clk, .rst_n, .clear(wipe), .permit, .rank, .kv_entropy_seed_emulation,
        .bind_valid(sess_bind_valid), .bind_ready(sess_bind_ready), .bind_slot(sess_bind_user), .drop,
        .fault_in((|open_fault) || seal_fault || pf_q), .live, .halt, .keys_ready, .round_keys,
        .h1, .h2, .h3, .h4, .m1, .m2, .m3, .m4, .slot_bound, .slot_generation, .bind_fire, .bind_fire_slot,
        .key_valid, .fault(ctx_fault));
    assign kv_fault = ctx_fault;
    assign sess_bound = slot_bound;
    // The glue runs while the context is live and not failed. Both are registered state, so no handshake of this
    // module depends on a fault of the same clock (the openers and the sealer gate themselves on their own).
    wire on = live && !halt;

    // ---------------------------------------------------------------- region queue
    logic [7:0]  rq_layer [REGQ];
    logic [7:0]  rq_user [REGQ];
    logic [19:0] rq_pos [REGQ];
    logic [20:0] rq_len [REGQ];
    logic [REGQ-1:0] rq_kind, rq_glob;
    logic [QW:0] rq_w, d_p, b_p, c_p;             // write pointer; the three walkers
    wire [QW-1:0] di = d_p[QW-1:0], bi = b_p[QW-1:0], ci = c_p[QW-1:0];
    wire d_have = d_p != rq_w, b_have = b_p != rq_w, c_have = c_p != rq_w;
    wire rq_full = (QW+1)'(rq_w - d_p) == (QW+1)'(REGQ) || (QW+1)'(rq_w - b_p) == (QW+1)'(REGQ) || (QW+1)'(rq_w - c_p) == (QW+1)'(REGQ);
    // what an announce must be
    wire [20:0] reg_want = reg_glob ? 21'(reg_pos) + 21'd1 : (21'(reg_pos) + 21'd1 < 21'(WIN)) ? 21'(reg_pos) + 21'd1 : 21'(WIN);
    wire reg_over = 32'(reg_pos) >= CTX_MAX;                         // end of session: not taken, no fault
    logic kv_seen;                                                    // the last announce taken was a K region
    logic [7:0] last_layer, last_user;
    logic [19:0] last_pos;
    logic last_glob;
    wire reg_user_ok = reg_user < 8'(SLOTS) && slot_bound[SW'(reg_user)];
    wire reg_bad = reg_valid && !reg_over && on &&
                   (!reg_user_ok || reg_layer >= 8'(LAYERS) || reg_len != reg_want ||
                    (reg_kind ? (!kv_seen || reg_layer != last_layer || reg_user != last_user || reg_pos != last_pos || reg_glob != last_glob)
                              : kv_seen));
    assign reg_ready = on && !rq_full && !reg_over && !reg_bad;
    wire reg_take = reg_valid && reg_ready;

    // one row of a region: which lanes hold a record to open, which lane holds the newest record, and the
    // absolute position of each lane's record (ring addressing)
    function automatic logic [N_LANES*22-1:0] lane_info(input logic glob, input logic [19:0] pos, input logic [20:0] len, input logic [20:0] row);
        logic [20:0] jn, j, base, p;
        jn = glob ? {1'b0, pos} : ({1'b0, pos} & WINM);
        base = {1'b0, pos} & ~WINM;
        for (int l = 0; l < N_LANES; l++) begin
            j = 21'((32'(row) << LW) + l);
            p = glob ? j : (j <= jn) ? base + j : base + j - 21'(WIN);
            lane_info[22*l +: 22] = {j < len && j != jn, j < len && j == jn, p[19:0]};      // {keep, bypass, position}
        end
    endfunction
    function automatic logic [20:0] rows_of(input logic [20:0] len);
        return 21'((32'(len) + N_LANES - 1) >> LW);
    endfunction

    // ---------------------------------------------------------------- openers
    logic [N_LANES-1:0] od_valid, od_ready, ob_valid, ob_can, or_valid, or_ready;
    logic [N_LANES-1:0] lab_ok;                    // walker C's label check per lane, below
    logic [2047:0] or_data [N_LANES];
    logic [7:0] or_slot [N_LANES], or_layer [N_LANES];
    logic [N_LANES-1:0] or_kind;
    logic [19:0] or_pos [N_LANES];
    logic [N_LANES*22-1:0] d_info, b_info, c_info;
    logic [20:0] d_row, b_row, c_row;
    logic [2:0] b_beat;
    assign d_info = lane_info(rq_glob[di], rq_pos[di], rq_len[di], d_row);
    assign b_info = lane_info(rq_glob[bi], rq_pos[bi], rq_len[bi], b_row);
    assign c_info = lane_info(rq_glob[ci], rq_pos[ci], rq_len[ci], c_row);
    logic [N_LANES-1:0] d_keep, b_keep, c_keep, c_byp;
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        assign d_keep[l] = d_info[22*l+21]; assign b_keep[l] = b_info[22*l+21];
        assign c_keep[l] = c_info[22*l+21]; assign c_byp[l] = c_info[22*l+20];
        wire [19:0] dpos = d_info[22*l +: 20];
        // K12: the descriptor's parity is made here, where the descriptor is made (single rail up to this point)
        ergo_kv_open #(.SLOTS(SLOTS), .LAYERS(LAYERS), .FOLD(OPEN_FOLD), .KS_DEPTH(KS_DEPTH), .DESC_DEPTH(DESC_DEPTH)) open (
            .clk, .live, .halt, .rank, .keys_ready, .round_keys, .h1, .h2, .h3, .h4, .m1, .m2, .m3, .m4,
            .slot_bound, .slot_generation,
            .desc_valid(od_valid[l]), .desc_ready(od_ready[l]), .desc_slot(rq_user[di]), .desc_layer(rq_layer[di]),
            .desc_kind(rq_kind[di]), .desc_position(dpos), .desc_par(desc_parity(rq_user[di], rq_layer[di], rq_kind[di], dpos)),
            .beat_valid(ob_valid[l]), .beat_ready(), .beat_can(ob_can[l]), .beat_data(beats[512*l +: 512]),
            .beat_last(b_beat == 3'd4), .beat_error(1'b0),
            .row_valid(or_valid[l]), .row_ready(or_ready[l]), .row_data(or_data[l]),
            .row_slot(or_slot[l]), .row_layer(or_layer[l]), .row_kind(or_kind[l]), .row_position(or_pos[l]),
            .exp_slot(rq_user[ci]), .exp_layer(rq_layer[ci]), .exp_kind(rq_kind[ci]), .exp_position(c_info[22*l +: 20]),
            .row_label_ok(lab_ok[l]),
            .fault(open_fault[l]));
    end

    // ---- walker D: descriptors, one row of lanes per clock when every opener has room
    logic [N_LANES-1:0] d_sent;
    assign od_valid = (on && d_have) ? (d_keep & ~d_sent) : '0;
    wire [N_LANES-1:0] d_take = od_valid & od_ready;
    wire d_row_done = on && d_have && (d_keep & ~(d_sent | d_take)) == '0;
    wire d_last_row = d_row + 21'd1 == rows_of(rq_len[di]);

    // ---- walker B: the lockstep beats. A row's five beats go to the openers of the lanes that hold a record
    // to open; the other lanes' beats (the newest record, records past the length) are dropped here.
    assign kv_beat_ready = on && b_have && (b_keep & ~ob_can) == '0;
    wire b_take = kv_beat_valid && kv_beat_ready;
    assign ob_valid = b_take ? b_keep : '0;
    wire b_last_row = b_row + 21'd1 == rows_of(rq_len[bi]);
    wire q_is_kv = q_role == 5'd1 || q_role == 5'd2 || q_role == 5'd9 || q_role == 5'd10;
    wire q_is_v = q_role == 5'd2 || q_role == 5'd10;
    assign kv_ok = on && b_have && q_is_kv && b_row == 21'd0 && b_beat == 3'd0 && rq_layer[bi] == q_layer && rq_user[bi] == q_user &&
                   rq_kind[bi] == q_is_v && rq_pos[bi] == q_pos;

    // ---------------------------------------------------------------- the newest record (bypass) and its sealing
    logic hold_valid, hold_glob, hold_started, hold_kused, hold_vused, hold_sealed;
    logic [7:0] hold_user, hold_layer;
    logic [19:0] hold_pos;
    logic [2047:0] hold_k, hold_v;
    logic pend_valid, pend_glob;                  // a later qk_valid whose rows are still on the bus
    logic [7:0] pend_user, pend_layer;
    logic [19:0] pend_pos;
    wire qk_over = 32'(qk_pos) >= CTX_MAX;                            // end of session: not taken, no fault
    wire qk_user_ok = qk_user < 8'(SLOTS) && slot_bound[SW'(qk_user)];
    wire qk_bad = qk_valid && on && !qk_over && (!qk_user_ok || qk_layer >= 8'(LAYERS) || pend_valid || (hold_valid && !hold_started));
    wire qk_take = qk_valid && on && !qk_over && !qk_bad;
    wire hold_free = hold_valid && hold_vused && hold_sealed;

    logic s_append_ready, s_cmd_valid, s_cmd_ready, s_cmd_kind, s_write_valid, s_write_ready, s_write_last;
    logic s_ack_valid, s_ack_ready, seal_done, seal_busy;
    logic [7:0] s_cmd_slot, s_cmd_layer;
    logic [19:0] s_cmd_position;
    logic [511:0] s_write_data;
    wire s_append_valid = on && hold_valid && !hold_sealed;
    wire s_append = s_append_valid && s_append_ready;
    ergo_kv_seal #(.SLOTS(SLOTS), .LAYERS(LAYERS), .FOLD(SEAL_FOLD)) seal (.clk, .live, .halt, .rank,
        .keys_ready, .round_keys, .h1, .h2, .h3, .h4, .m1, .m2, .m3, .m4, .slot_bound, .slot_generation, .bind_fire, .bind_fire_slot,
        .append_valid(s_append_valid), .append_ready(s_append_ready), .append_slot(hold_user), .append_layer(hold_layer),
        .append_position(hold_pos), .append_key(hold_k), .append_value(hold_v),
        .cmd_valid(s_cmd_valid), .cmd_ready(s_cmd_ready), .cmd_slot(s_cmd_slot), .cmd_layer(s_cmd_layer), .cmd_kind(s_cmd_kind),
        .cmd_position(s_cmd_position),
        .write_valid(s_write_valid), .write_ready(s_write_ready), .write_data(s_write_data), .write_last(s_write_last),
        .ack_valid(s_ack_valid), .ack_error(s_ack_valid && kv_wr_ack_error), .ack_ready(s_ack_ready), .done(seal_done), .busy(seal_busy),
        .fault(seal_fault));
    logic job_valid, job_glob;                    // the sealer's job, as this module handed it over
    logic [7:0] job_user, job_layer;

    // ---------------------------------------------------------------- writer and fence
    typedef enum logic [2:0] {W_IDLE, W_BASE, W_CHECK, W_BODY, W_ACK, W_STOP} wst_t;
    wst_t wst;
    logic [7:0] w_user, w_layer;
    logic w_kind;
    logic [19:0] w_pos;
    logic [31:0] w_base, w_addr, w_cap;
    logic [6:0] w_lane;
    logic [2:0] w_beat;
    assign wq_layer = w_layer; assign wq_user = w_user; assign wq_kind = w_kind;
    // record index of the position: its ring place on a sliding layer
    wire [20:0] w_j = job_glob ? {1'b0, w_pos} : ({1'b0, w_pos} & WINM);
    wire [32:0] w_rec = 33'(w_base) + 33'(32'(w_j >> LW) * 32'd5);
    // The fence, twice: the whole record before its first beat, and each beat's own address when it is issued.
    wire rec_in_fence = w_rec >= 33'(KV_LO) && w_rec + 33'd5 <= 33'(KV_HI);
    // and inside its own region: the record's row ends within the region's size the core gave with the base
    // (revision 3 review M3; a wrong base inside the window is not caught here, a row past the region is)
    wire rec_in_region = 33'(32'(w_j >> LW) * 32'd5) + 33'd5 <= 33'(w_cap);
    wire [31:0] w_beat_addr = w_addr + 32'(w_beat);
    wire beat_in_fence = w_beat_addr >= KV_LO && w_beat_addr < KV_HI;
    wire w_cmd_match = s_cmd_slot == job_user && s_cmd_layer == job_layer && job_valid;
    wire w_check_bad = on && wst == W_CHECK && (!rec_in_fence || !rec_in_region || !w_cmd_match || !s_cmd_valid);
    wire w_body_bad = on && wst == W_BODY && s_write_valid && !beat_in_fence;
    assign s_cmd_ready = on && wst == W_CHECK && rec_in_fence && rec_in_region && w_cmd_match;
    // the writer's watchdog (revision 3 review H3, and the checkpoint-4 check's adv_drip): a record whose body and
    // acknowledge take WR_TIMEOUT clocks in all is a fault, however the memory spreads its beats (a memory that takes
    // one beat every WR_TIMEOUT - 8 clocks would never trip a per-beat bound). The untrusted memory cannot stop the
    // die, or hold one record for more than WR_TIMEOUT clocks, without a fault.
    localparam int WDW = $clog2(WR_TIMEOUT + 1);
    logic [WDW-1:0] w_wd;
    wire w_wait = wst == W_BODY || wst == W_ACK;
    wire w_done = s_ack_valid && s_ack_ready;     // the record's acknowledge: its wait ends
    wire w_stall_bad = on && w_wait && !w_done && w_wd == WDW'(WR_TIMEOUT - 1);
    assign kv_wr_valid = on && wst == W_BODY && s_write_valid && beat_in_fence;
    assign s_write_ready = on && wst == W_BODY && kv_wr_ready && beat_in_fence;
    assign kv_wr_lane = kv_wr_valid ? w_lane : '0;
    assign kv_wr_addr = kv_wr_valid ? w_beat_addr : '0;
    assign kv_wr_data = kv_wr_valid ? s_write_data : '0;
    assign kv_wr_last = kv_wr_valid && s_write_last;
    assign s_ack_valid = on && wst == W_ACK && kv_wr_ack_valid;
    assign kv_wr_ack_ready = on && wst == W_ACK && s_ack_ready;
    assign kv_wr_idle = !(hold_valid && !hold_sealed) && !pend_valid && !job_valid && !seal_busy && wst == W_IDLE;
`ifndef SYNTHESIS
    // CONTROLS.md section 4, as assertions on the write bus.
    //  1. every K/V write lands inside the K/V region of its (layer, kind, user): the base the core gave for
    //     it, and the region's capacity (a ring of WIN records, or CTX_MAX records on a global layer);
    //  2. no K/V write leaves the build-time K/V window, so none reaches a weight region.
    wire [31:0] cap_beats = 32'd5 * (((job_glob ? CTX_MAX : WIN) + N_LANES - 1) / N_LANES);
    kv_write_in_region: assert property (@(posedge clk) disable iff (!rst_n)
        kv_wr_valid |-> (kv_wr_addr >= w_base && kv_wr_addr - w_base < cap_beats))
        else $error("KV-ASSERT-1 K/V write outside its region: lane %0d addr %08x base %08x cap %0d", kv_wr_lane, kv_wr_addr, w_base, cap_beats);
    kv_write_in_window: assert property (@(posedge clk) disable iff (!rst_n)
        kv_wr_valid |-> (kv_wr_addr >= KV_LO && kv_wr_addr < KV_HI))
        else $error("KV-ASSERT-2 K/V write outside the K/V window: lane %0d addr %08x", kv_wr_lane, kv_wr_addr);
`endif

    // ---------------------------------------------------------------- walker C, staging and the attention unit
    logic [2047:0] slot [0:1][0:N_LANES-1];
    logic [1:0]    slot_full;
    logic [1:0]    slot_v;                         // the slot holds V records
    logic [NGW-1:0] slot_ng [0:1];                 // groups of the slot's row that hold records (a last row may be partly used)
    logic          fill_w, rd_s;
    logic [NGW-1:0] rd_g;
    logic          c_started;                      // the K region at walker C has started its attention run
    wire [7:0]  c_layer = rq_layer[ci], c_user = rq_user[ci];
    wire        c_kind = rq_kind[ci], c_glob = rq_glob[ci];
    wire [19:0] c_posn = rq_pos[ci];
    wire [20:0] c_len = rq_len[ci];
    // lab_ok[l]: lane l's buffer being released has the label of walker C's row (its opener's row_label_ok). It was the
    // same compare of the lane's labels gated by row_valid. lab_ok is used only with or_valid: in c_take beside
    // rows_ready (every kept lane valid) and in lab_bad masked by or_valid, where the gated labels equal the buffer's.
    // So c_take, or_ready and lab_bad are the same in every clock, without the compare waiting for row_valid (revision 3).
    wire rows_ready = (c_keep & ~or_valid) == '0;
    wire lab_bad = on && c_have && (c_keep & or_valid & ~lab_ok) != '0;          // a verified row with another label
    wire hold_match = hold_valid && hold_user == c_user && hold_layer == c_layer && hold_pos == c_posn && hold_glob == c_glob;
    // the bypass rows of this region are in the hold registers and not used yet
    wire byp_have = c_kind ? (hold_match && hold_kused && !hold_vused) : (hold_match && !hold_kused);
    // an unused newest record that is not this region's: the order of qk_valid and the regions is broken
    wire byp_bad = on && c_have && hold_valid &&
                   ((byp_row && (c_kind ? !hold_vused : !hold_kused) && !byp_have) ||
                    (!c_kind && c_row == 21'd0 && !c_started && !hold_started && !hold_match));
    wire byp_row = c_byp != '0;
    logic a_start_ready, a_k_ready, a_v_ready, a_out_valid, a_out_error;
    logic [8*2048-1:0] a_out;
    wire a_start_valid = on && c_have && !c_kind && c_row == 21'd0 && !c_started && hold_match && !hold_kused && !hold_started;
    wire a_start = a_start_valid && a_start_ready;
    // The row release is a two-clock handshake (Wes's decision on revision 3, comment 7508625563). In the agree clock
    // walker C and every kept lane show the row (c_cond) and c_go is registered; nothing is released. In the next
    // clock, the transfer clock, every kept lane's row_ready is c_xfer, from registers only, and each opener releases
    // (and erases) its row on that edge only if its own row_valid, with the K5 and K14 checks, still holds for the
    // buffer it showed in the agree clock (nothing is released between the two clocks, so it is the same buffer).
    // A fault of the K/V path (abort_q), a wipe or a loss of permission (!on) in the agree clock cancels the
    // transfer in every lane. Walker C accepts the row (c_take) only if c_cond still holds in the transfer clock;
    // where it does not (a lane's fault or the slot's release in that clock), the slot written in that clock is
    // zeroed in the next one (c_rej_q) and walker C does not move. The cross-lane join (rows_ready) no longer
    // reaches any opener in the clock it is computed; it ends at c_go and at walker C's own registers.
    wire c_cond = on && c_have && (c_kind || c_started) && rows_ready && (c_keep & ~lab_ok) == '0 && (!byp_row || byp_have) &&
                  !slot_full[fill_w];
    logic c_go, c_rej_q;
    logic abort_q;                                 // !on or a K/V fault in the previous clock
    wire c_agree = !c_go && c_cond;
    wire c_xfer = c_go && on && !abort_q;
    wire c_take = c_xfer && c_cond;
    assign or_ready = c_xfer ? c_keep : '0;
    wire c_last_row = c_row + 21'd1 == rows_of(c_len);
    logic [AP*2048-1:0] a_kv;
    always_comb for (int p = 0; p < AP; p++) a_kv[2048*p +: 2048] = slot[rd_s][32'(rd_g) * AP + p];
    wire a_k_valid = on && slot_full[rd_s] && !slot_v[rd_s];
    wire a_v_valid = on && slot_full[rd_s] && slot_v[rd_s];
    wire a_take = (a_k_valid && a_k_ready) || (a_v_valid && a_v_ready);
    // An attention output is released only after the K and V records of its own position are sealed, written
    // inside the fence and acknowledged by the memory. Runs and sealing jobs are both in qk_valid order, one of
    // each per newest record, so a count of finished jobs whose output is not yet released is enough. A refused
    // write, an acknowledge error or a sealer fault therefore stops the output of that position too.
    logic [1:0] wr_owed;
    wire job_done = on && seal_done;                 // the sealer's pulse after the V record's acknowledge (K was acknowledged before it)
    wire a_out_ready = on && (wr_owed != 2'd0 || job_done);
    wire a_out_fire = a_out_valid && a_out_ready;
    wire owed_bad = job_done && !a_out_fire && wr_owed == 2'd3;       // cannot happen: at most two jobs run ahead of the outputs
    ergo_attention #(.HQ(8), .P(AP), .MAXCTX(MAXCTX), .CH(ACH), .EXP_ROM_FILE(EXP_ROM_FILE), .SWEEP_BUDGET(SWEEP_BUDGET)) attn (
        .clk, .rst_n, .clear(wipe), .abort(abort_q), .start_valid(a_start_valid), .start_ready(a_start_ready), .length(c_len), .q(attn_q),
        .k_valid(a_k_valid), .k_ready(a_k_ready), .k_data(a_kv), .v_valid(a_v_valid), .v_ready(a_v_ready), .v_data(a_kv),
        .out_valid(a_out_valid), .out_ready(a_out_ready), .out_data(a_out), .out_error(a_out_error), .erase_done, .phase(attn_phase));
    logic run_busy;                                // an attention run is between its start and its output
    logic [7:0] run_layer, run_user;
    assign kv_idle = !d_have && !b_have && !c_have && !hold_valid && !pend_valid && !job_valid && !seal_busy && wst == W_IDLE &&
                     slot_full == 2'b00 && !run_busy;

    // ---------------------------------------------------------------- glue faults (single rail), one clock to the context
    wire beat_bad = kv_beat_valid && !kv_beat_ready && on;            // the core took a beat this path was not ready for
    wire job_bad = on && s_cmd_valid && wst == W_IDLE && !job_valid;  // a sealer command that this module did not start
    wire p_fault = reg_bad || qk_bad || lab_bad || byp_bad || w_check_bad || w_body_bad || w_stall_bad || beat_bad || job_bad || owed_bad;

    always_ff @(posedge clk) begin
        ao_valid <= 1'b0;
        abort_q <= !on || ctx_fault;
        pf_q <= on && p_fault;
        if (!rst_n || wipe) attn_err <= 1'b0;
        else if (a_out_valid && a_out_error) attn_err <= 1'b1;
        if (!on) begin
            // Reset, wipe, permit loss or a K/V fault: every register of the glue that can hold a K or V row is zeroed.
            rq_w <= '0; d_p <= '0; b_p <= '0; c_p <= '0; d_row <= '0; b_row <= '0; c_row <= '0; b_beat <= '0; d_sent <= '0;
            kv_seen <= 1'b0; last_layer <= '0; last_user <= '0; last_pos <= '0; last_glob <= 1'b0;
            hold_valid <= 1'b0; hold_glob <= 1'b0; hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
            hold_user <= '0; hold_layer <= '0; hold_pos <= '0; hold_k <= '0; hold_v <= '0;
            pend_valid <= 1'b0; pend_glob <= 1'b0; pend_user <= '0; pend_layer <= '0; pend_pos <= '0;
            job_valid <= 1'b0; job_glob <= 1'b0; job_user <= '0; job_layer <= '0;
            wst <= W_IDLE; w_user <= '0; w_layer <= '0; w_kind <= 1'b0; w_pos <= '0; w_base <= '0; w_addr <= '0; w_lane <= '0; w_beat <= '0;
            w_cap <= '0; w_wd <= '0;
            slot_full <= 2'b00; slot_v <= 2'b00; slot_ng[0] <= '0; slot_ng[1] <= '0; fill_w <= 1'b0; rd_s <= 1'b0; rd_g <= '0;
            c_started <= 1'b0; run_busy <= 1'b0; run_layer <= '0; run_user <= '0; wr_owed <= 2'd0; c_go <= 1'b0; c_rej_q <= 1'b0;
            for (int l = 0; l < N_LANES; l++) begin slot[0][l] <= '0; slot[1][l] <= '0; end
            kv_ctx_full <= '0;
            ao <= '0; ao_layer <= '0; ao_user <= '0;
        end else begin
            // ---- announce
            if (reg_valid && reg_over && reg_user < 8'(SLOTS)) kv_ctx_full[SW'(reg_user)] <= 1'b1;
            if (qk_valid && qk_over && qk_user < 8'(SLOTS)) kv_ctx_full[SW'(qk_user)] <= 1'b1;
            for (int s = 0; s < SLOTS; s++) if (drop[s] || (bind_fire && bind_fire_slot == 8'(s))) kv_ctx_full[s] <= 1'b0;
            if (reg_take) begin
                rq_layer[rq_w[QW-1:0]] <= reg_layer; rq_user[rq_w[QW-1:0]] <= reg_user; rq_kind[rq_w[QW-1:0]] <= reg_kind;
                rq_glob[rq_w[QW-1:0]] <= reg_glob; rq_pos[rq_w[QW-1:0]] <= reg_pos; rq_len[rq_w[QW-1:0]] <= reg_len;
                rq_w <= rq_w + 1'b1;
                kv_seen <= !reg_kind; last_layer <= reg_layer; last_user <= reg_user; last_pos <= reg_pos; last_glob <= reg_glob;
            end
            // ---- walker D
            if (d_row_done) begin
                d_sent <= '0;
                if (d_last_row) begin d_row <= '0; d_p <= d_p + 1'b1; end else d_row <= d_row + 21'd1;
            end else d_sent <= d_sent | d_take;
            // ---- walker B
            if (b_take) begin
                if (b_beat != 3'd4) b_beat <= b_beat + 3'd1;
                else begin
                    b_beat <= 3'd0;
                    if (b_last_row) begin b_row <= '0; b_p <= b_p + 1'b1; end else b_row <= b_row + 21'd1;
                end
            end
            // ---- the newest record
            if (hold_free) begin
                hold_valid <= 1'b0; hold_k <= '0; hold_v <= '0; hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
            end
            if (s_append) begin
                hold_sealed <= 1'b1; job_valid <= 1'b1; job_user <= hold_user; job_layer <= hold_layer; job_glob <= hold_glob;
            end else if (job_valid && !seal_busy && wst == W_IDLE) job_valid <= 1'b0;
            if (qk_take) begin
                if (!hold_valid) begin
                    hold_valid <= 1'b1; hold_user <= qk_user; hold_layer <= qk_layer; hold_pos <= qk_pos; hold_glob <= qk_glob;
                    hold_k <= k_row; hold_v <= v_row;
                    hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
                end else begin
                    pend_valid <= 1'b1; pend_user <= qk_user; pend_layer <= qk_layer; pend_pos <= qk_pos; pend_glob <= qk_glob;
                end
            end else if (pend_valid && !hold_valid) begin
                // the rows of the pending qk_valid are still on the bus (held until the next qk_valid)
                hold_valid <= 1'b1; hold_user <= pend_user; hold_layer <= pend_layer; hold_pos <= pend_pos; hold_glob <= pend_glob;
                hold_k <= k_row; hold_v <= v_row;
                hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
                pend_valid <= 1'b0;
            end
            // ---- writer
            case (wst)
                W_IDLE: if (s_cmd_valid && job_valid) begin
                    w_user <= s_cmd_slot; w_layer <= s_cmd_layer; w_kind <= s_cmd_kind; w_pos <= s_cmd_position; wst <= W_BASE;
                end
                W_BASE: begin w_base <= wq_base; w_cap <= wq_beats; wst <= W_CHECK; end
                W_CHECK: if (rec_in_fence && w_cmd_match && s_cmd_valid) begin
                    w_addr <= w_rec[31:0]; w_lane <= 7'(w_j[LW-1:0]); w_beat <= 3'd0; wst <= W_BODY;
                end else wst <= W_STOP;
                W_BODY: if (s_write_valid && !beat_in_fence) wst <= W_STOP;
                        else if (kv_wr_valid && kv_wr_ready) begin
                            w_beat <= w_beat + 3'd1;
                            if (s_write_last) wst <= W_ACK;
                        end
                W_ACK: if (s_ack_valid && s_ack_ready) wst <= W_IDLE;
                default: ;                         // W_STOP: a refused write; the fault wipes the path
            endcase
            w_wd <= (w_wait && !w_done && w_wd != WDW'(WR_TIMEOUT - 1)) ? w_wd + 1'b1 : '0;   // per record, from W_BODY to the acknowledge
            // ---- walker C and the staging
            if (a_start) begin
                c_started <= 1'b1; hold_started <= 1'b1; run_busy <= 1'b1; run_layer <= c_layer; run_user <= c_user;
            end
            c_go <= c_agree;
            c_rej_q <= c_xfer && !c_cond;
            if (c_rej_q)                               // a transfer walker C did not accept: the slot it wrote is zeroed
                for (int l = 0; l < N_LANES; l++) slot[fill_w][l] <= '0;
            if (c_xfer)                                // enabled from registers; slot[fill_w] is empty (c_cond held)
                for (int l = 0; l < N_LANES; l++)
                    slot[fill_w][l] <= c_keep[l] ? or_data[l] : c_byp[l] ? (c_kind ? hold_v : hold_k) : '0;
            if (c_take) begin
                begin : fill
                    // The attention unit takes ceil(n / AP) groups of a region, so the region's last row gives
                    // ceil(its records / AP) groups, which can be fewer than NG (revision 2's review, H1).
                    logic [31:0] left;
                    left = 32'(c_len) - (32'(c_row) << LW);
                    slot_ng[fill_w] <= (left >= N_LANES) ? NGW'(NG) : NGW'((left + AP - 1) / AP);
                end
                slot_full[fill_w] <= 1'b1; slot_v[fill_w] <= c_kind; fill_w <= !fill_w;
                if (byp_row) begin if (c_kind) hold_vused <= 1'b1; else hold_kused <= 1'b1; end
                if (c_last_row) begin c_row <= '0; c_p <= c_p + 1'b1; c_started <= 1'b0; end else c_row <= c_row + 21'd1;
            end
            if (a_take) begin
                if (32'(rd_g) + 1 >= 32'(slot_ng[rd_s])) begin
                    rd_g <= '0; slot_full[rd_s] <= 1'b0; rd_s <= !rd_s;
                    for (int l = 0; l < N_LANES; l++) slot[rd_s][l] <= '0;       // a staged row is zeroed when it has been read
                end else rd_g <= rd_g + 1'b1;
            end
            if (a_out_fire) begin
                run_busy <= 1'b0;
                if (!a_out_error) begin ao_valid <= 1'b1; ao <= a_out; ao_layer <= run_layer; ao_user <= run_user; end
            end
            wr_owed <= wr_owed + 2'(job_done) - 2'(a_out_fire);
        end
    end
    wire unused_ok = &{1'b0, reg_base, key_valid, keys_ready};
endmodule
