// ergo_kv_path: the K/V path of one Ergo die.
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
//   - the two-slot staging that hands
//     the attention unit AP records per clock: only rows that an opener verified, or the bypass rows;
//   - the writer: the sealer's two records go out on the one K/V write bus. Record j of (layer, kind, user) is on
//     lane j mod N_LANES at beat address wq_base(layer, kind, user) + 5 * (j div N_LANES) + beat. Every record is
//     checked against the build-time fence [KV_LO, KV_HI) before its first beat, and every beat again when it is
//     issued; a write outside the fence is not issued and faults the die;
//   - the end of a session: a region or a newest record at a position >= CTX_MAX is not taken (kv_ctx_full), and
//     the sealer admits each (user, layer, position) once per bind generation, so no position is reused.
//
// THREE CHECKS OF THE WRITER AND THE RELEASE. They are checks beside the record scheme, not a new scheme:
//   - the announced-base table: the base every region was announced with (reg_base at reg_take), per (layer, user,
//     kind), with the region's glob bit. A later announce of the same region with another base or glob bit is a
//     fault. The writer takes the answered wq_base only if the region has been announced and the answer equals the
//     announced base; until the announce is seen it waits (bounded by the watchdog). Each record and each beat is
//     also bounded by the path's own capacity of the region, counted from the ANNOUNCED base;
//   - the writer's decisions are made twice, rail a and rail b, from operands kept apart (w_base, w_cap, w_addr,
//     w_lane each with a complement copy; the table read twice, rail a through the registers that made the
//     write-address query and rail b through the sealer's own command; the record index twice, rail a with the
//     job's glob bit and rail b with the announced one). The record's verdict is held as a pair of 8-bit tokens
//     (YES_A on rail a, YES_B on rail b, anything else no) while its beats go out; a beat is issued only while both
//     tokens and both per-beat verdicts say yes, and any other state of the pair is a fault;
//   - the row release across the lanes is agreed twice: two decodes of walker C's row, of the bypass condition and
//     of every lane's verdict (rail a: the opener's row_valid and row_label_ok; rail b: its row_rel_n), registered
//     as a token pair (go_a, go_b) in place of the one flop. The transfer needs both tokens; walker C marks the
//     staging slot full only if both rails still agree and every kept lane really released its row in the transfer
//     clock (seen twice); a disagreement of the rails, of the tokens or of a lane's two verdicts is a fault. The
//     two-clock handshake and its clock count are unchanged.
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
//   ergo_kv_ctx derives in its own kv_record_kdf (rotated on !live or on a K/V fault);
//   it never leaves that module. ergo_controls' copy of the KDF is then unused:
//   leave its two outputs open (or have its owner remove the instance).
// here -> ergo_controls:  kv_fault to class D and kv_logic_fault and attn_err to class L; erase_done[1:0] into the erase AND (the attention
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
//                (layer, user, pos). reg_base is the region's first beat address. It is recorded at the region's
//                first announce and must be the same at every later one; the writer requires wq_base to equal it.
//                It must not change while the K/V context is live.
//   q_*, kv_ok   kv_ok is high when the K/V region at the consumer's head (q_role 1, 2, 9, 10; q_layer, q_user,
//                q_pos) is the next region this path expects beats of.
//   kv_beat_*    kv_beat_ready: this path can take one record beat of every lane now. kv_beat_valid: the consumer
//                takes it in this clock (the core raises it only with kv_beat_ready). beats = every lane's head
//                beat. 5 beats per row, rows 0 .. ceil(len / N_LANES) - 1 of the region, every lane, in order.
//   wq_*         combinational: the beat address of record row 0 of (wq_layer, wq_kind, wq_user). A record is
//                written only after its region was announced (reg_*), with wq_base equal to the announced reg_base.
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
// WR_TIMEOUT clocks on the memory (a beat not taken or no acknowledge); a verified row whose label is not the one expected; a bypass that does not match its region; a malformed
// announce; an overrun qk_valid; a beat taken while kv_beat_ready was low; an announce whose base or glob bit is not
// the one recorded for its region; an answered write base that is not the announced one, or a record whose region
// is not announced within WR_TIMEOUT clocks; a record or beat outside the path's own capacity of the announced
// region; any disagreement between the two rails of the writer or of the row release, or a kept lane that did not
// release its row in the transfer clock. On a fault every slot is unbound, the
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
                                                    // until the build gives the layout's window.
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
    output logic kv_fault,                       // aggregate K/V fault
    output logic kv_logic_fault,                 // internal disagreement, lifetime class L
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
    input  logic [31:0] qk_seq,
    input  logic qk_valid,
    input  logic [7:0] qk_layer, qk_user, input logic [19:0] qk_pos, input logic qk_glob,
    input  logic [2047:0] k_row, v_row,
    input  logic [8*2048-1:0] attn_q,
    output logic ao_valid,
    output logic ao_valid_n,                     // R12: the second rail of ao_valid (0 = an output)
    output logic [8*2048-1:0] ao,
    output logic [8*128-1:0] ao_parity,
    output logic [31:0] ao_seq,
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
    // parameter check: a bad set stops simulation ($fatal) and synthesis (the generate block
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
    logic seal_use, seal_room;                    // the working key's bound (ergo_kv_ctx G3)
    logic dg_fault_b;                             // side B of the digest's fault rails, into the key context (R4b)
    logic ctx_fault_in;
    logic pf_q;                                   // a fault found by this module's glue, one clock later
    assign ctx_fault_in = (|open_fault) || seal_fault || pf_q || dg_fault_b;
    wire [SLOTS-1:0] drop = kv_idle ? sess_end : '0;      // a release waits until nothing is in flight here
    ergo_kv_ctx #(.SLOTS(SLOTS)) ctx (.clk, .rst_n, .clear(wipe), .permit, .rank, .kv_entropy_seed_emulation,
        .bind_valid(sess_bind_valid), .bind_ready(sess_bind_ready), .bind_slot(sess_bind_user), .drop,
        .fault_in(ctx_fault_in), .seal_use, .seal_room, .live, .halt, .keys_ready, .round_keys,
        .h1, .h2, .h3, .h4, .m1, .m2, .m3, .m4, .slot_bound, .slot_generation, .bind_fire, .bind_fire_slot,
        .key_valid, .fault(ctx_fault));
    assign kv_fault = ctx_fault;
    assign sess_bound = slot_bound;
    // The glue runs while the context is live and not failed. Both are registered state, so no handshake of this
    // module depends on a fault of the same clock (the openers and the sealer gate themselves on their own).
    wire on = live && !halt;
    // a yes of rail a and a yes of rail b. Every other value of a token is a no.
    // Each rail's "no" is the complement of its "yes", so every bit of a token
    // flop changes with the verdict and none is a constant that synthesis removes (with NO 00, half the bits were).
    localparam logic [7:0] YES_A = 8'hA5, NO_A = 8'h5A, YES_B = 8'h3C, NO_B = 8'hC3;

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
    // The announced-base table: entry (layer, user, kind) holds the base and the glob bit the
    // region was first announced with. It is cleared when the path is not on. The check of a later announce is
    // not in reg_ready (that path is timing-critical in the core): the announce is taken and the fault follows.
    localparam int TN = LAYERS * SLOTS * 2;
    localparam int TW = $clog2(TN);
    logic [31:0] ab_base [TN];
    logic [TN-1:0] ab_valid, ab_glob;
    function automatic logic [TW-1:0] ab_ix(input logic [7:0] layer, input logic [7:0] user, input logic kind);
        return TW'((32'(layer) * SLOTS + 32'(user)) * 2 + 32'(kind));
    endfunction
    wire [TW-1:0] reg_ix = ab_ix(reg_layer, reg_user, reg_kind);       // in range when reg_take (reg_bad checks layer and user)
    wire ann_bad = reg_take && ab_valid[reg_ix] && (ab_base[reg_ix] != reg_base || ab_glob[reg_ix] != reg_glob);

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
    logic [N_LANES-1:0] or_rel_n;                  // each opener's second verdict, active low (rail b of the release)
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
            .row_label_ok(lab_ok[l]), .row_rel_n(or_rel_n[l]),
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
    logic [31:0] hold_seq, pend_seq, run_seq;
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
    logic hold_bad, slot_bad;
    wire s_append_valid = on && hold_valid && !hold_sealed && !hold_bad;
    wire s_append = s_append_valid && s_append_ready;
    ergo_kv_seal #(.SLOTS(SLOTS), .LAYERS(LAYERS), .FOLD(SEAL_FOLD)) seal (.clk, .live, .halt, .rank,
        .keys_ready, .round_keys, .h1, .h2, .h3, .h4, .m1, .m2, .m3, .m4, .slot_bound, .slot_generation, .bind_fire, .bind_fire_slot,
        .seal_room, .seal_use, .append_valid(s_append_valid), .append_ready(s_append_ready), .append_slot(hold_user), .append_layer(hold_layer),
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
    // rail b's operands: complement copies of the answered base and size, of the record's address and of
    // its lane; the announced base read twice (w_ann through the registers that made the query, w_ann_n through the
    // sealer's command, stored complemented) with each read's valid bit; the region's glob bit as it was announced.
    logic [31:0] w_base_n, w_addr_n, w_cap_n;
    logic [31:0] w_ann, w_ann_n;
    logic w_annv_a, w_annv_b, w_glob_b;
    logic [6:0] w_lane_n;
    // the record check's verdict, a token pair held while the record's beats go out.
    // Synthesis would merge each 8-bit token into one or two flops, so every bit is a flop of its own, in a
    // process with keep and dont_touch (Yosys then does not merge them), and "no" is the complement of "yes" (so no
    // bit is a constant that synthesis removes). The next
    // values are w_ok_a_d and w_ok_b_d below.
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] w_ok_a, w_ok_b;
    assign wq_layer = w_layer; assign wq_user = w_user; assign wq_kind = w_kind;
    // the path's own capacity of a region in beats: a ring of WIN records, or CTX_MAX records on a global layer
    localparam logic [31:0] CAP_S = 32'd5 * 32'((WIN + N_LANES - 1) / N_LANES);
    localparam logic [31:0] CAP_G = 32'd5 * 32'((CTX_MAX + N_LANES - 1) / N_LANES);
    // The assertion below observes the original query index.
    wire [TW-1:0] w_ix_a = ab_ix(w_layer, w_user, w_kind);
    wire [31:0] base_d, base_n_d, cap_d, cap_n_d, ann_d, ann_n_d;
    wire annv_a_d, annv_b_d, unused_glob_a, glob_b_d;
    ergo_kv_write_table_next #(.INV(0), .SLOTS(SLOTS), .LAYERS(LAYERS), .BASE(W_BASE)) table_a (
        .live, .halt, .wst, .layer(w_layer), .user_id(w_user), .kind(w_kind),
        .wq_base, .wq_beats, .base_q(w_base), .cap_q(w_cap), .ann_q(w_ann),
        .annv_q(w_annv_a), .glob_q(1'b0), .ab_base, .ab_valid, .ab_glob,
        .base_d, .cap_d, .ann_d, .annv_d(annv_a_d), .glob_d(unused_glob_a));
    ergo_kv_write_table_next #(.INV(1), .SLOTS(SLOTS), .LAYERS(LAYERS), .BASE(W_BASE)) table_b (
        .live, .halt, .wst, .layer(s_cmd_layer), .user_id(s_cmd_slot), .kind(s_cmd_kind),
        .wq_base, .wq_beats, .base_q(w_base_n), .cap_q(w_cap_n), .ann_q(w_ann_n),
        .annv_q(w_annv_b), .glob_q(w_glob_b), .ab_base, .ab_valid, .ab_glob,
        .base_d(base_n_d), .cap_d(cap_n_d), .ann_d(ann_n_d), .annv_d(annv_b_d), .glob_d(glob_b_d));
    always_ff @(posedge clk) begin
        w_base <= base_d; w_cap <= cap_d; w_ann <= ann_d; w_annv_a <= annv_a_d;
        w_base_n <= base_n_d; w_cap_n <= cap_n_d; w_ann_n <= ann_n_d; w_annv_b <= annv_b_d;
        w_glob_b <= glob_b_d;
    end

    // ---- rail a: the registers the write-address query was made with, the answered base, the job's glob bit
    // record index of the position: its ring place on a sliding layer
    wire [20:0] w_j = job_glob ? {1'b0, w_pos} : ({1'b0, w_pos} & WINM);
    wire [32:0] w_rec = 33'(w_base) + 33'(32'(w_j >> LW) * 32'd5);
    // The fence, twice: the whole record before its first beat, and each beat's own address when it is issued.
    (* keep *) wire rec_in_fence = w_rec >= 33'(KV_LO) && w_rec + 33'd5 <= 33'(KV_HI);
    // and inside its own region: the record's row ends within the region's size the core gave with the base,
    // and within the path's own capacity of the region
    (* keep *) wire rec_in_region = 33'(32'(w_j >> LW) * 32'd5) + 33'd5 <= 33'(w_cap);
    (* keep *) wire rec_in_cap = 33'(32'(w_j >> LW) * 32'd5) + 33'd5 <= 33'(job_glob ? CAP_G : CAP_S);
    // the answered base is the one the region was announced with
    (* keep *) wire base_ok = w_annv_a && w_base == w_ann;
    wire [31:0] w_beat_addr = w_addr + 32'(w_beat);
    (* keep *) wire beat_in_fence = w_beat_addr >= KV_LO && w_beat_addr < KV_HI;
    // each beat inside the announced region, by the path's own capacity
    (* keep *) wire beat_in_reg = w_beat_addr >= w_ann && w_beat_addr - w_ann < (job_glob ? CAP_G : CAP_S);
    wire w_cmd_match = s_cmd_slot == job_user && s_cmd_layer == job_layer && job_valid;
    // ---- rail b: the sealer's own command, the complement copies, the announced glob bit. Every compare is written
    // in the other polarity. Rail b also checks that the two rails mean the same record at the same address.
    wire [31:0] w_base_b = ~w_base_n, w_cap_b = ~w_cap_n, w_ann_b = ~w_ann_n, w_addr_b = ~w_addr_n;
    (* keep *) wire [20:0] w_j_b = w_glob_b ? {1'b0, s_cmd_position} : ({1'b0, s_cmd_position} & WINM);
    (* keep *) wire [32:0] w_rec_b = 33'(w_base_b) + 33'(32'(w_j_b >> LW) * 32'd5);
    (* keep *) wire rec_in_fence_b = !(w_rec_b < 33'(KV_LO) || w_rec_b + 33'd5 > 33'(KV_HI));
    (* keep *) wire rec_in_region_b = !(33'(32'(w_j_b >> LW) * 32'd5) + 33'd5 > 33'(w_cap_b));
    (* keep *) wire rec_in_cap_b = !(33'(32'(w_j_b >> LW) * 32'd5) + 33'd5 > 33'(w_glob_b ? CAP_G : CAP_S));
    (* keep *) wire base_ok_b = w_annv_b && !(w_base_b != w_ann_b);
    (* keep *) wire w_same_b = !(s_cmd_slot != w_user || s_cmd_layer != w_layer || s_cmd_kind != w_kind || s_cmd_position != w_pos ||
                                 s_cmd_slot != job_user || s_cmd_layer != job_layer || w_glob_b != job_glob || w_rec_b != w_rec) && job_valid;
    (* keep *) wire [31:0] w_beat_addr_b = w_addr_b + 32'(w_beat);
    (* keep *) wire beat_in_fence_b = !(w_beat_addr_b < KV_LO || w_beat_addr_b >= KV_HI);
    (* keep *) wire beat_in_reg_b = !(w_beat_addr_b < w_ann_b || w_beat_addr_b - w_ann_b >= (w_glob_b ? CAP_G : CAP_S));
    (* keep *) wire beat_same_b = !(w_beat_addr_b != w_beat_addr || w_lane != ~w_lane_n);
    // ---- the record's verdict (W_CHECK) and each beat's (W_BODY), as tokens
    wire [7:0] chk_a = (rec_in_fence && rec_in_region && rec_in_cap && base_ok && w_cmd_match) ? YES_A : NO_A;
    wire [7:0] chk_b = (rec_in_fence_b && rec_in_region_b && rec_in_cap_b && base_ok_b && w_same_b) ? YES_B : NO_B;
    wire [7:0] bt_a = (w_ok_a == YES_A && beat_in_fence && beat_in_reg && w_beat <= 3'd4) ? YES_A : NO_A;
    wire [7:0] bt_b = (w_ok_b == YES_B && beat_in_fence_b && beat_in_reg_b && beat_same_b && !(w_beat > 3'd4)) ? YES_B : NO_B;
    // The region is not announced yet (neither read found it): the writer reads again. One read without the other
    // is a disagreement, so it is a fault like any verdict that is not yes on both rails.
    wire w_ann_none = !w_annv_a && !w_annv_b;
    wire w_chk_yes = chk_a == YES_A && chk_b == YES_B;
    wire w_pass = w_chk_yes && s_cmd_valid;       // a check without the sealer's command is refused
    wire w_beat_ok = bt_a == YES_A && bt_b == YES_B;
    wire w_check_bad = on && wst == W_CHECK && !w_ann_none && !w_pass;
    wire w_body_bad = on && wst == W_BODY && !w_beat_ok;
    assign s_cmd_ready = on && wst == W_CHECK && !w_ann_none && w_chk_yes;
    // the writer's watchdog: a record whose body and
    // acknowledge take WR_TIMEOUT clocks in all is a fault, however the memory spreads its beats (a memory that takes
    // one beat every WR_TIMEOUT - 8 clocks would never trip a per-beat bound). The untrusted memory cannot stop the
    // die, or hold one record for more than WR_TIMEOUT clocks, without a fault.
    localparam int WDW = $clog2(WR_TIMEOUT + 1);
    logic [WDW-1:0] w_wd;
    // the same counter also bounds the wait for the region's announce (W_BASE and W_CHECK). It starts again
    // from zero when the check is decided, so a record's body and acknowledge have the WR_TIMEOUT clocks they had.
    wire w_pre = wst == W_BASE || wst == W_CHECK;
    wire w_decided = wst == W_CHECK && !w_ann_none;
    wire w_wait = wst == W_BODY || wst == W_ACK;
    wire w_done = s_ack_valid && s_ack_ready;     // the record's acknowledge: its wait ends
    wire w_stall_bad = on && (w_wait || w_pre) && !w_done && w_wd == WDW'(WR_TIMEOUT - 1);
    assign kv_wr_valid = on && wst == W_BODY && s_write_valid && w_beat_ok;
    assign s_write_ready = on && wst == W_BODY && kv_wr_ready && w_beat_ok;
    assign kv_wr_lane = kv_wr_valid ? w_lane : '0;
    assign kv_wr_addr = kv_wr_valid ? w_beat_addr : '0;
    assign kv_wr_data = kv_wr_valid ? s_write_data : '0;
    assign kv_wr_last = kv_wr_valid && s_write_last;
    assign s_ack_valid = on && wst == W_ACK && kv_wr_ack_valid;
    assign kv_wr_ack_ready = on && wst == W_ACK && s_ack_ready;
    assign kv_wr_idle = !(hold_valid && !hold_sealed) && !pend_valid && !job_valid && !seal_busy && wst == W_IDLE;
`ifndef SYNTHESIS
    // CONTROLS.md section 5, as assertions on the write bus.
    //  1. every K/V write lands inside the K/V region of its (layer, kind, user): the base the core gave for
    //     it, and the region's capacity (a ring of WIN records, or CTX_MAX records on a global layer);
    //  2. no K/V write leaves the build-time K/V window, so none reaches a weight region;
    //  3. every K/V write lands inside the region as it was ANNOUNCED: the base recorded for its
    //     (layer, user, kind) at reg_take, which the answered base must equal, and the same capacity.
    wire [31:0] cap_beats = 32'd5 * (((job_glob ? CTX_MAX : WIN) + N_LANES - 1) / N_LANES);
    kv_write_in_region: assert property (@(posedge clk) disable iff (!rst_n)
        kv_wr_valid |-> (kv_wr_addr >= w_base && kv_wr_addr - w_base < cap_beats))
        else $error("KV-ASSERT-1 K/V write outside its region: lane %0d addr %08x base %08x cap %0d", kv_wr_lane, kv_wr_addr, w_base, cap_beats);
    kv_write_in_window: assert property (@(posedge clk) disable iff (!rst_n)
        kv_wr_valid |-> (kv_wr_addr >= KV_LO && kv_wr_addr < KV_HI))
        else $error("KV-ASSERT-2 K/V write outside the K/V window: lane %0d addr %08x", kv_wr_lane, kv_wr_addr);
    kv_write_in_announced: assert property (@(posedge clk) disable iff (!rst_n)
        kv_wr_valid |-> (ab_valid[w_ix_a] && w_base == ab_base[w_ix_a] && kv_wr_addr >= ab_base[w_ix_a] && kv_wr_addr - ab_base[w_ix_a] < cap_beats))
        else $error("KV-ASSERT-3 K/V write outside its announced region: lane %0d addr %08x answered base %08x announced %08x (valid %0d)",
                    kv_wr_lane, kv_wr_addr, w_base, ab_base[w_ix_a], ab_valid[w_ix_a]);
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
    // So c_take, or_ready and lab_bad are the same in every clock, without the compare waiting for row_valid.
    wire lab_bad = on && c_have && (c_keep & or_valid & ~lab_ok) != '0;          // a verified row with another label
    wire hold_match = hold_valid && hold_user == c_user && hold_layer == c_layer && hold_pos == c_posn && hold_glob == c_glob;
    // the bypass rows of this region are in the hold registers and not used yet
    wire byp_have = c_kind ? (hold_match && hold_kused && !hold_vused) : (hold_match && !hold_kused);
    // an unused newest record that is not this region's: the order of qk_valid and the regions is broken
    wire byp_bad = on && c_have && hold_valid &&
                   ((byp_row && (c_kind ? !hold_vused : !hold_kused) && !byp_have) ||
                    (!c_kind && c_row == 21'd0 && !c_started && !hold_started && !hold_match));
    wire byp_row = c_byp != '0;
    // rail b of the release: a second decode of walker C's row in the other polarity (which lanes are
    // NOT kept, which lane holds the newest record), of the bypass condition, and each lane's second verdict.
    logic [N_LANES-1:0] c_drop_b, c_byp_b;
    ergo_kv_drop_flags #(.N_LANES(N_LANES), .WIN(WIN)) flags_b (
        .glob(c_glob), .pos(c_posn), .len(c_len), .row(c_row), .drop(c_drop_b), .bypass(c_byp_b));
    (* keep *) wire [N_LANES-1:0] rdy_a = or_valid & lab_ok;      // lane l shows a verified row with walker C's label: rail a
    (* keep *) wire [N_LANES-1:0] rdy_b = ~or_rel_n;              // the same from the opener's second verdict: rail b
    logic a_start_ready, a_k_ready, a_v_ready, a_out_valid, a_out_error;
    logic [8*2048-1:0] a_out;
    wire a_start_valid = on && c_have && !c_kind && c_row == 21'd0 && !c_started && hold_match && !hold_kused && !hold_started;
    wire a_start = a_start_valid && a_start_ready;
    // The row release is a two-clock handshake. In the agree clock
    // walker C and every kept lane show the row (c_cond) and the go tokens are registered; nothing is released. In the next
    // clock, the transfer clock, every kept lane's row_ready is c_xfer, from registers only, and each opener releases
    // (and erases) its row on that edge only if its own row_valid, with the K5 and K14 checks, still holds for the
    // buffer it showed in the agree clock (nothing is released between the two clocks, so it is the same buffer).
    // A fault of the K/V path (abort_q), a wipe or a loss of permission (!on) in the agree clock cancels the
    // transfer in every lane. Walker C accepts the row (c_take) only if c_cond still holds in the transfer clock;
    // where it does not (a lane's fault or the slot's release in that clock), the slot written in that clock is
    // zeroed in the next one (c_rej_q) and walker C does not move. The cross-lane join (rows_ready) doesn't
    // reach any opener in the clock it is computed; it ends at the go tokens and at walker C's own registers.
    // the join is decided twice (c_cond on rail a, c_cond_b on rail b) and registered as a token pair
    // (go_a, go_b) in place of the one flop c_go. The transfer needs both tokens. In the transfer clock walker C
    // accepts the row only if both rails still hold and every kept lane really released: its row was valid while
    // its row_ready was high, seen through row_valid (rel_all_a) and through the second verdict (rel_all_b). The
    // rails, the tokens, each lane's two verdicts and the row_ready lines are compared in every clock.
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [7:0] go_a, go_b;   // one flop per bit (below)
    logic c_rej_q;
    logic abort_q;                                 // !on or a K/V fault in the previous clock
    wire go_y_a = go_a == YES_A, go_y_b = go_b == YES_B;
    (* keep *) wire c_cond, c_cond_b;
    wire [7:0] go_a_d, go_b_d;
    ergo_kv_go_next #(.N_LANES(N_LANES), .QW(QW), .YES(YES_A), .NO(NO_A)) join_a (
        .on, .c_kind, .c_started, .fill_w, .c_p, .rq_w, .slot_full,
        .use_lane(c_keep), .row_valid(or_valid), .label_ok(lab_ok), .bypass(c_byp),
        .hold_valid, .hold_kused, .hold_vused,
        .held_label({hold_user, hold_layer, hold_pos, hold_glob}),
        .wanted_label({c_user, c_layer, c_posn, c_glob}),
        .go_q(go_a), .cond(c_cond), .go_d(go_a_d));
    ergo_kv_go_next #(.N_LANES(N_LANES), .QW(QW), .YES(YES_B), .NO(NO_B)) join_b (
        .on, .c_kind, .c_started, .fill_w, .c_p, .rq_w, .slot_full,
        .use_lane(~c_drop_b), .row_valid(rdy_b), .label_ok('1), .bypass(c_byp_b),
        .hold_valid, .hold_kused, .hold_vused,
        .held_label({hold_user, hold_layer, hold_pos, hold_glob}),
        .wanted_label({c_user, c_layer, c_posn, c_glob}),
        .go_q(go_b), .cond(c_cond_b), .go_d(go_b_d));
    wire c_xfer = go_y_a && go_y_b && on && !abort_q;
    assign or_ready = c_xfer ? c_keep : '0;
    (* keep *) wire rel_all_a = (c_keep & ~(or_valid & or_ready)) == '0;
    (* keep *) wire rel_all_b = (~c_drop_b & ~(rdy_b & or_ready)) == '0;
    wire c_take = c_xfer && c_cond && c_cond_b && rel_all_a && rel_all_b && !hold_bad;
    // the faults of the release (one clock to the context, as every glue fault)
    wire go_bad = on && ((go_a != YES_A && go_a != NO_A) || (go_b != YES_B && go_b != NO_B) || go_y_a != go_y_b);   // the token pair
    wire join_bad = on && c_cond != c_cond_b;                                     // the two rails of the join
    wire rdy_bad = on && rdy_a != rdy_b;                                          // a lane's two verdicts
    wire rel_bad = on && c_xfer && c_cond && c_cond_b && !(rel_all_a && rel_all_b);   // the slot would be marked full without every release
    wire ordy_bad = on && (or_ready & (c_xfer ? c_drop_b : '1)) != '0;            // a row_ready outside an agreed transfer or on a lane not kept
    wire c_last_row = c_row + 21'd1 == rows_of(c_len);
    logic [AP*2048-1:0] a_kv;
    always_comb for (int p = 0; p < AP; p++) a_kv[2048*p +: 2048] = slot[rd_s][32'(rd_g) * AP + p];
    wire a_k_valid = on && slot_full[rd_s] && !slot_v[rd_s] && !slot_bad;
    wire a_v_valid = on && slot_full[rd_s] && slot_v[rd_s] && !slot_bad;
    wire a_take = (a_k_valid && a_k_ready) || (a_v_valid && a_v_ready);
    wire drain = a_take && 32'(rd_g) + 1 >= 32'(slot_ng[rd_s]);

    // History excludes the row first used in this scan. Tag each transfer from
    // rail B independently of the row data and parity written using rail A.
    logic [LW-1:0] byp_lane;
    logic [1:0] newest_present;
    logic [LW-1:0] newest_lane [0:1];
    always_comb begin
        byp_lane = '0;
        for (int l = 0; l < N_LANES; l++)
            if (c_byp_b[l]) byp_lane |= LW'(l);
    end
    for (genvar s = 0; s < 2; s++) begin : newest_tag
        always_ff @(posedge clk) begin
            if (!on || (drain && rd_s == 1'(s))) begin
                newest_present[s] <= 1'b0; newest_lane[s] <= '0;
            end else if (c_xfer && fill_w == 1'(s)) begin
                newest_present[s] <= |c_byp_b; newest_lane[s] <= byp_lane;
            end else if (c_rej_q && fill_w == 1'(s)) begin
                newest_present[s] <= 1'b0; newest_lane[s] <= '0;
            end
        end
    end
    wire [AP-1:0] tag_new, digest_new;
    for (genvar p = 0; p < AP; p++) begin : newest_check
        assign tag_new[p] = newest_present[rd_s] && 32'(newest_lane[rd_s]) == 32'(rd_g) * AP + p;
    end
    wire newest_bad = a_take && tag_new != digest_new;

    ergo_kv_row_check #(.N_LANES(N_LANES), .AP(AP)) row_check (
        .clk, .on, .qk_take, .hold_valid, .hold_free, .pend_valid, .k_row, .v_row, .hold_k, .hold_v,
        .c_take, .c_kind, .fill_w, .rd_s, .drain, .c_byp, .slot_full, .rd_g, .a_kv, .hold_bad, .slot_bad);
    // An attention output is released only after the K and V records of its own position are sealed, written
    // inside the fence and acknowledged by the memory. Runs and sealing jobs are both in qk_valid order, one of
    // each per newest record, so a count of finished jobs whose output is not yet released is enough. A refused
    // write, an acknowledge error or a sealer fault therefore stops the output of that position too.
    // ---- K/V digest (KV.md)
    logic dg_k_first, dg_v_first;                  // the next K (V) group handed to the attention unit is group 0 of its scan
    logic run_glob;                                // the run's layer kind and position, for the digest's scan header
    logic [19:0] run_pos;
    logic dg_busy, dg_fault;                       // dg_fault: side A of the fault rails, into the glue fault (dg_fault_b: R4b)
    logic dg_rel_t, dg_rel_f;                      // the release token pair: open only at (1, 0)
    logic [SLOTS-1:0] dg_clear;                    // a slot is bound or released: its roots start again from zero
    logic s_out_ok;                                // R9: the schedule's out phase (ergo_kv_sched), a term of a_out_ready
    logic [1:0] wr_owed;
    wire job_done = on && seal_done;                 // the sealer's pulse after the V record's acknowledge (K was acknowledged before it)
    logic dg_open_hs, dg_open_o;                  // the two ANDs of the release pair (R2)
    (* keep, dont_touch = "true" *) ergo_kv_rel_and_hs dg_and_hs (.rel_t(dg_rel_t), .rel_f(dg_rel_f), .open_hs(dg_open_hs));
    (* keep, dont_touch = "true" *) ergo_kv_rel_and_ao dg_and_ao (.rel_t(dg_rel_t), .rel_f(dg_rel_f), .open_ao(dg_open_o));
    wire a_out_ready = on && (wr_owed != 2'd0 || job_done) && dg_open_hs && s_out_ok;
    (* keep *) wire a_out_fire = a_out_valid && a_out_ready;
    wire owed_bad = job_done && !a_out_fire && wr_owed == 2'd3;       // cannot happen: at most two jobs run ahead of the outputs
    logic a_ctl_bad, dg_logic_fault;
    logic [8*128-1:0] a_parity;
    ergo_attention #(.HQ(8), .P(AP), .MAXCTX(MAXCTX), .CH(ACH), .EXP_ROM_FILE(EXP_ROM_FILE), .SWEEP_BUDGET(SWEEP_BUDGET)) attn (
        .clk, .rst_n, .clear(wipe), .abort(abort_q), .start_valid(a_start_valid), .start_ready(a_start_ready), .length(c_len), .q(attn_q),
        .k_valid(a_k_valid), .k_ready(a_k_ready), .k_data(a_kv), .v_valid(a_v_valid), .v_ready(a_v_ready), .v_data(a_kv),
        .out_valid(a_out_valid), .out_ready(a_out_ready), .out_data(a_out), .out_parity(a_parity), .out_error(a_out_error), .erase_done, .phase(attn_phase), .ctl_bad(a_ctl_bad));
    logic run_busy;                                // an attention run is between its start and its output
    logic [7:0] run_layer, run_user;
    always_comb for (int s = 0; s < SLOTS; s++) dg_clear[s] = drop[s] || (bind_fire && bind_fire_slot == 8'(s));
    /* verilator lint_off PINCONNECTEMPTY */
    ergo_kv_digest #(.AP(AP), .WIN(WIN), .CTX_MAX(CTX_MAX), .SLOTS(SLOTS), .LAYERS(LAYERS)) digest (.clk, .on, .sess_clear(dg_clear),
        .grp_valid(a_take), .grp_first(slot_v[rd_s] ? dg_v_first : dg_k_first), .grp_user(run_user), .grp_layer(run_layer),
        .grp_kind(slot_v[rd_s]), .grp_glob(run_glob), .grp_pos(run_pos), .grp_data(a_kv), .f_new(digest_new),
        .ok_valid(), .ok_user(), .ok_layer(), .ok_kind(), .rel_wait(a_out_valid), .rel_take(a_out_fire),
        .rel_t(dg_rel_t), .rel_f(dg_rel_f), .busy(dg_busy), .fault(dg_fault), .fault_b(dg_fault_b),
        .logic_fault(dg_logic_fault));
    /* verilator lint_on PINCONNECTEMPTY */
    assign kv_idle = !d_have && !b_have && !c_have && !hold_valid && !pend_valid && !job_valid && !seal_busy && wst == W_IDLE &&
                     slot_full == 2'b00 && !run_busy && !dg_busy && !ao_valid && ao_valid_n;

    // ---------------------------------------------------------------- glue faults, one clock to the context
    // ---- R9, R10, R12 and R13
    logic ph_sched, dl_sched;
    ergo_kv_sched #(.AP(AP), .MAXCTX(MAXCTX), .WR_TIMEOUT(WR_TIMEOUT)) sched (.clk, .rst_n, .wipe, .abort(abort_q), .on, .erase_done,
        .start_valid(a_start_valid), .length(c_len), .k_valid(a_k_valid), .v_valid(a_v_valid), .out_ready(a_out_ready),
        .out_fire(a_out_fire), .start_ready(a_start_ready), .k_ready(a_k_ready), .v_ready(a_v_ready), .out_valid(a_out_valid), .phase(attn_phase),
        .ph_bad(ph_sched), .dl_bad(dl_sched), .out_ok(s_out_ok));
    (* keep = "true" *) wire ph_bad = ph_sched;      // R9: the unit's handshake differs from the schedule
    (* keep = "true" *) wire dl_bad = dl_sched;      // R13: the run passed its deadline
    (* keep = "true", dont_touch = "true" *) logic ao_v_a, ao_v_n;   // R10: the output's valid flag on two flops, the second inverted
    logic [19:0] ao_pos;                           // the released run's position (with ao_layer and ao_user)
    localparam int XQ = 4;                         // requests in flight: at most a run released, one started, one held
    logic [XQ*36-1:0] xq;                          // labels {user, layer, position} of the requests taken, oldest first
    logic [2:0] xq_w, xq_r;
    wire [2:0] xq_n = xq_w - xq_r;
    wire [35:0] xq_head = xq[36*xq_r[1:0] +: 36];
    wire [35:0] ao_label = {ao_user, ao_layer, ao_pos};
    wire ao_lab_ok = xq_n != 3'd0 && xq_head == ao_label;
    wire xq_pop = ao_v_a || !ao_v_n || ao_valid || !ao_valid_n || (a_out_fire && dg_open_o && a_out_error);   // an error output carries no data
    wire xq_bad = on && (ao_v_a == ao_v_n || ((ao_v_a || !ao_v_n) && !ao_lab_ok) || (qk_take && xq_n == 3'(XQ)) ||
                         (xq_pop && xq_n == 3'd0) || xq_n > 3'(XQ));
    ergo_kv_port_rail_a port_a (.v(ao_v_a), .have(xq_n != 3'd0), .head(xq_head), .label(ao_label), .valid(ao_valid));     // R12
    ergo_kv_port_rail_n port_n (.v_n(ao_v_n), .have(xq_n != 3'd0), .head(xq_head), .label(ao_label), .valid_n(ao_valid_n));
    wire port_bad = on && ao_valid == ao_valid_n;  // the path reads both port nets back
    // ---- R11: abort_q and wr_owed each with an inverted copy
    (* keep = "true", dont_touch = "true" *) logic abort_n;
    (* keep = "true", dont_touch = "true" *) logic [1:0] wr_owed_n;
    wire dup_bad = on && (abort_q == abort_n || (wr_owed ^ wr_owed_n) != 2'b11);
    wire beat_bad = kv_beat_valid && !kv_beat_ready && on;            // the core took a beat this path was not ready for
    wire job_bad = on && s_cmd_valid && wst == W_IDLE && !job_valid;  // a sealer command that this module did not start
    // Match the class to the cycle of the corresponding K/V fault. The
    // digest's B rail enters the context directly. The rest go through pf_q.
    wire internal_bad = hold_bad || slot_bad || newest_bad || ph_bad || a_ctl_bad || dup_bad || port_bad || ao_v_a == ao_v_n ||
                        (a_out_fire && !dg_open_o);
    logic internal_q;
    always_ff @(posedge clk)
        if (!rst_n || wipe) internal_q <= 1'b0;
        else if (on && (internal_bad || dg_logic_fault)) internal_q <= 1'b1;
    assign kv_logic_fault = internal_q || dg_logic_fault;

    wire p_fault = dg_fault || internal_bad || dl_bad || xq_bad ||
                   reg_bad || qk_bad || lab_bad || byp_bad || w_check_bad || w_body_bad || w_stall_bad || beat_bad || job_bad || owed_bad ||
                   ann_bad || go_bad || join_bad || rdy_bad || rel_bad || ordy_bad;

    // ---- the four tokens, one flop per bit. The next values: no while !on; the writer's: no in
    // W_BASE, the check's verdict on a pass in W_CHECK, no after the record's last beat; the release join's: yes on
    // agreement (c_cond holds only while on), else no.
    wire [7:0] w_ok_a_d, w_ok_b_d;
    wire [31:0] addr_d, addr_n_d;
    wire [6:0] lane_d, lane_n_d;
    ergo_kv_write_ok_next #(.INV(0), .N_LANES(N_LANES), .WIN(WIN), .CTX_MAX(CTX_MAX),
        .KV_LO(KV_LO), .KV_HI(KV_HI), .BASE(W_BASE), .CHECK(W_CHECK), .BODY(W_BODY),
        .TOKEN_A(YES_A), .TOKEN_B(YES_B)) writer_a (
        .live, .halt, .s_cmd_valid, .s_cmd_kind, .job_valid, .job_glob, .w_kind, .w_glob_b,
        .wst, .s_cmd_slot, .s_cmd_layer, .w_user, .w_layer, .job_user, .job_layer,
        .s_cmd_position, .w_pos, .w_base, .w_base_n, .w_cap, .w_cap_n, .w_ann, .w_ann_n,
        .w_addr, .w_addr_n, .w_annv_a, .w_annv_b, .w_lane, .w_lane_n, .w_ok_a, .w_ok_b,
        .w_beat, .s_write_valid, .kv_wr_ready, .s_write_last,
        .addr_d, .lane_d, .ok_d(w_ok_a_d));
    ergo_kv_write_ok_next #(.INV(1), .N_LANES(N_LANES), .WIN(WIN), .CTX_MAX(CTX_MAX),
        .KV_LO(KV_LO), .KV_HI(KV_HI), .BASE(W_BASE), .CHECK(W_CHECK), .BODY(W_BODY),
        .TOKEN_A(YES_A), .TOKEN_B(YES_B)) writer_b (
        .live, .halt, .s_cmd_valid, .s_cmd_kind, .job_valid, .job_glob, .w_kind, .w_glob_b,
        .wst, .s_cmd_slot, .s_cmd_layer, .w_user, .w_layer, .job_user, .job_layer,
        .s_cmd_position, .w_pos, .w_base, .w_base_n, .w_cap, .w_cap_n, .w_ann, .w_ann_n,
        .w_addr, .w_addr_n, .w_annv_a, .w_annv_b, .w_lane, .w_lane_n, .w_ok_a, .w_ok_b,
        .w_beat, .s_write_valid, .kv_wr_ready, .s_write_last,
        .addr_d(addr_n_d), .lane_d(lane_n_d), .ok_d(w_ok_b_d));
    always_ff @(posedge clk) begin
        w_addr <= addr_d; w_lane <= lane_d;
        w_addr_n <= addr_n_d; w_lane_n <= lane_n_d;
    end
    for (genvar i = 0; i < 8; i++) begin : tok
        (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic q_go_a, q_go_b, q_ok_a, q_ok_b;
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) q_go_a <= go_a_d[i];
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) q_go_b <= go_b_d[i];
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) q_ok_a <= w_ok_a_d[i];
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) q_ok_b <= w_ok_b_d[i];
        assign go_a[i] = q_go_a; assign go_b[i] = q_go_b; assign w_ok_a[i] = q_ok_a; assign w_ok_b[i] = q_ok_b;
    end
    // Only capture a completed, checked run. Keep each valid rail in
    // its own clocked process. The second uses the independent handshake.
    wire release_ok = !a_out_error && !internal_bad && !dl_bad && !dg_fault && !dg_fault_b;
    wire valid_d, valid_n_d, abort_d, abort_n_d;
    ergo_kv_release_next #(.INV(0), .N_LANES(N_LANES), .AP(AP)) capture_a (
        .live, .halt, .ctx_fault, .seal_done, .dg_open_hs, .s_out_ok, .dg_open_o,
        .wr_owed, .wr_owed_n, .abort_q, .abort_n, .ao_v_a, .ao_v_n, .ao_valid, .ao_valid_n,
        .hold_bad, .slot_bad, .ph_sched, .a_ctl_bad, .slot_full, .slot_v, .newest_present,
        .rd_s, .a_k_ready, .a_v_ready, .rd_g, .lane0(newest_lane[0]), .lane1(newest_lane[1]), .digest_new,
        .a_out_valid, .a_out_error, .dl_bad, .dg_fault, .dg_fault_b,
        .valid_d, .abort_d);
    ergo_kv_release_next #(.INV(1), .N_LANES(N_LANES), .AP(AP)) capture_b (
        .live, .halt, .ctx_fault, .seal_done, .dg_open_hs, .s_out_ok, .dg_open_o,
        .wr_owed, .wr_owed_n, .abort_q, .abort_n, .ao_v_a, .ao_v_n, .ao_valid, .ao_valid_n,
        .hold_bad, .slot_bad, .ph_sched, .a_ctl_bad, .slot_full, .slot_v, .newest_present,
        .rd_s, .a_k_ready, .a_v_ready, .rd_g, .lane0(newest_lane[0]), .lane1(newest_lane[1]), .digest_new,
        .a_out_valid, .a_out_error, .dl_bad, .dg_fault, .dg_fault_b,
        .valid_d(valid_n_d), .abort_d(abort_n_d));
    (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) ao_v_a <= valid_d;
    (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) ao_v_n <= valid_n_d;
    always_ff @(posedge clk) abort_n <= abort_n_d;

    wire [1:0] owed_d, owed_n_d;
    ergo_kv_owed_next #(.INV(0)) credit_a (
        .live, .halt, .seal_done, .dg_open_hs, .s_out_ok, .a_out_valid, .owed_q(wr_owed), .owed_d);
    ergo_kv_owed_next #(.INV(1)) credit_b (
        .live, .halt, .seal_done, .dg_open_hs, .s_out_ok, .a_out_valid, .owed_q(wr_owed_n), .owed_d(owed_n_d));
    always_ff @(posedge clk) wr_owed <= owed_d;
    always_ff @(posedge clk) wr_owed_n <= owed_n_d;

    always_ff @(posedge clk) begin
        abort_q <= abort_d;
        pf_q <= on && p_fault;
        if (!rst_n || wipe) attn_err <= 1'b0;
        else if (a_out_fire && dg_open_o && a_out_error) attn_err <= 1'b1;
        if (!on) begin
            // Reset, wipe, permit loss or a K/V fault: every register of the glue that can hold a K or V row is zeroed.
            rq_w <= '0; d_p <= '0; b_p <= '0; c_p <= '0; d_row <= '0; b_row <= '0; c_row <= '0; b_beat <= '0; d_sent <= '0;
            kv_seen <= 1'b0; last_layer <= '0; last_user <= '0; last_pos <= '0; last_glob <= 1'b0;
            hold_valid <= 1'b0; hold_glob <= 1'b0; hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
            hold_user <= '0; hold_layer <= '0; hold_pos <= '0; hold_seq <= '0; pend_seq <= '0; run_seq <= '0; ao_seq <= '0; hold_k <= '0; hold_v <= '0;
            pend_valid <= 1'b0; pend_glob <= 1'b0; pend_user <= '0; pend_layer <= '0; pend_pos <= '0;
            job_valid <= 1'b0; job_glob <= 1'b0; job_user <= '0; job_layer <= '0;
            wst <= W_IDLE; w_user <= '0; w_layer <= '0; w_kind <= 1'b0; w_pos <= '0; w_beat <= '0;
            w_wd <= '0;
            ab_valid <= '0; ab_glob <= '0;
            for (int e = 0; e < TN; e++) ab_base[e] <= '0;
            slot_full <= 2'b00; slot_v <= 2'b00; slot_ng[0] <= '0; slot_ng[1] <= '0; fill_w <= 1'b0; rd_s <= 1'b0; rd_g <= '0;
            c_started <= 1'b0; run_busy <= 1'b0; run_layer <= '0; run_user <= '0; run_glob <= 1'b0; run_pos <= '0; dg_k_first <= 1'b0; dg_v_first <= 1'b0; c_rej_q <= 1'b0;
            for (int l = 0; l < N_LANES; l++) begin slot[0][l] <= '0; slot[1][l] <= '0; end
            kv_ctx_full <= '0;
            ao <= '0; ao_layer <= '0; ao_user <= '0; ao_pos <= '0; xq <= '0; xq_w <= '0; xq_r <= '0; ao_parity <= '0;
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
                if (!ab_valid[reg_ix]) begin       // the region's first announce: its base and glob bit are recorded
                    ab_valid[reg_ix] <= 1'b1; ab_base[reg_ix] <= reg_base; ab_glob[reg_ix] <= reg_glob;
                end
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
                    hold_valid <= 1'b1; hold_user <= qk_user; hold_layer <= qk_layer; hold_pos <= qk_pos; hold_seq <= qk_seq; hold_glob <= qk_glob;
                    hold_k <= k_row; hold_v <= v_row;
                    hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
                end else begin
                    pend_valid <= 1'b1; pend_user <= qk_user; pend_layer <= qk_layer; pend_pos <= qk_pos; pend_seq <= qk_seq; pend_glob <= qk_glob;
                end
            end else if (pend_valid && !hold_valid) begin
                // the rows of the pending qk_valid are still on the bus (held until the next qk_valid)
                hold_valid <= 1'b1; hold_user <= pend_user; hold_layer <= pend_layer; hold_pos <= pend_pos; hold_seq <= pend_seq; hold_glob <= pend_glob;
                hold_k <= k_row; hold_v <= v_row;
                hold_started <= 1'b0; hold_kused <= 1'b0; hold_vused <= 1'b0; hold_sealed <= 1'b0;
                pend_valid <= 1'b0;
            end
            // ---- writer
            case (wst)
                W_IDLE: if (s_cmd_valid && job_valid) begin
                    w_user <= s_cmd_slot; w_layer <= s_cmd_layer; w_kind <= s_cmd_kind; w_pos <= s_cmd_position; wst <= W_BASE;
                end
                W_BASE: wst <= W_CHECK;
                W_CHECK: if (w_ann_none) wst <= W_BASE;       // not announced yet: ask and read again (the watchdog bounds the wait)
                         else if (w_pass) begin
                    w_beat <= 3'd0; wst <= W_BODY;
                end else wst <= W_STOP;
                W_BODY: if (!w_beat_ok) wst <= W_STOP;
                        else if (kv_wr_valid && kv_wr_ready) begin
                            w_beat <= w_beat + 3'd1;
                            if (s_write_last) wst <= W_ACK;
                        end
                W_ACK: if (s_ack_valid && s_ack_ready) wst <= W_IDLE;
                default: ;                         // W_STOP: a refused write; the fault wipes the path
            endcase
            // per record: from the query to the check's decision, then again from W_BODY to the acknowledge
            w_wd <= ((w_wait || w_pre) && !w_done && !w_decided && w_wd != WDW'(WR_TIMEOUT - 1)) ? w_wd + 1'b1 : '0;
            // ---- walker C and the staging
            if (a_start) begin
                c_started <= 1'b1; hold_started <= 1'b1; run_seq <= hold_seq; run_busy <= 1'b1; run_layer <= c_layer; run_user <= c_user;
                run_glob <= c_glob; run_pos <= c_posn; dg_k_first <= 1'b1; dg_v_first <= 1'b1;
            end
            c_rej_q <= c_xfer && !c_take;
            if (c_rej_q)                               // a transfer walker C did not accept: the slot it wrote is zeroed
                for (int l = 0; l < N_LANES; l++) slot[fill_w][l] <= '0;
            if (c_xfer)                                // enabled from registers; slot[fill_w] is empty (c_cond held)
                for (int l = 0; l < N_LANES; l++)
                    slot[fill_w][l] <= c_keep[l] ? or_data[l] : c_byp[l] ? (c_kind ? hold_v : hold_k) : '0;
            if (c_take) begin
                begin : fill
                    // The attention unit takes ceil(n / AP) groups of a region, so the region's last row gives
                    // ceil(its records / AP) groups, which can be fewer than NG.
                    logic [31:0] left;
                    left = 32'(c_len) - (32'(c_row) << LW);
                    slot_ng[fill_w] <= (left >= N_LANES) ? NGW'(NG) : NGW'((left + AP - 1) / AP);
                end
                slot_full[fill_w] <= 1'b1; slot_v[fill_w] <= c_kind; fill_w <= !fill_w;
                if (byp_row) begin if (c_kind) hold_vused <= 1'b1; else hold_kused <= 1'b1; end
                if (c_last_row) begin c_row <= '0; c_p <= c_p + 1'b1; c_started <= 1'b0; end else c_row <= c_row + 21'd1;
            end
            if (a_take) begin
                if (slot_v[rd_s]) dg_v_first <= 1'b0; else dg_k_first <= 1'b0;
                if (drain) begin
                    rd_g <= '0; slot_full[rd_s] <= 1'b0; rd_s <= !rd_s;
                    for (int l = 0; l < N_LANES; l++) slot[rd_s][l] <= '0;       // a staged row is zeroed when it has been read
                end else rd_g <= rd_g + 1'b1;
            end
            if (a_out_fire) begin
                run_busy <= 1'b0;
                if (dg_open_o && release_ok) begin
                    ao_pos <= run_pos; ao_layer <= run_layer; ao_user <= run_user; ao_seq <= run_seq;
                    ao <= a_out; ao_parity <= a_parity;
                end
            end
            if (qk_take) begin xq[36*xq_w[1:0] +: 36] <= {qk_user, qk_layer, qk_pos}; xq_w <= xq_w + 3'd1; end   // R10
            if (xq_pop) xq_r <= xq_r + 3'd1;
        end
    end
    wire unused_ok = &{1'b0, key_valid, keys_ready};
endmodule

// Rail B decodes the original row separately from lane_info. Keep this
// instance through synthesis so that it also supplies the independent tag.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_drop_flags #(
    parameter int N_LANES = 128, WIN = 512,
    localparam int LW = $clog2(N_LANES)
) (
    input logic glob,
    input logic [19:0] pos,
    input logic [20:0] len, row,
    output logic [N_LANES-1:0] drop, bypass
);
    wire [20:0] jn = glob ? {1'b0, pos} : ({1'b0, pos} & 21'(WIN-1));
    for (genvar l = 0; l < N_LANES; l++) begin : lane
        wire [20:0] j = 21'((32'(row) << LW) + l);
        assign drop[l] = !(j < len) || j == jn;
        assign bypass[l] = !(j >= len) && !(j != jn);
    end
endmodule

// Both instances compare the held label locally. A sees the separate
// row-valid and label rails. B sees the opener's combined second verdict.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_go_next #(
    parameter int N_LANES = 128, QW = 2,
    parameter logic [7:0] YES = 8'hA5, NO = 8'h5A
) (
    input logic on, c_kind, c_started, fill_w,
    input logic [QW:0] c_p, rq_w,
    input logic [1:0] slot_full,
    input logic [N_LANES-1:0] use_lane, row_valid, label_ok, bypass,
    input logic hold_valid, hold_kused, hold_vused,
    input logic [36:0] held_label, wanted_label,
    input logic [7:0] go_q,
    output logic cond,
    output logic [7:0] go_d
);
    wire match_held = hold_valid && held_label == wanted_label;
    wire have_row = match_held && (c_kind ? hold_kused && !hold_vused : !hold_kused);
    assign cond = on && c_p != rq_w && (c_kind || c_started) &&
                  (use_lane & ~row_valid) == '0 && (use_lane & ~label_ok) == '0 &&
                  (bypass == '0 || have_row) && !slot_full[fill_w];
    assign go_d = go_q != YES && cond ? YES : NO;
endmodule

// The query and the sealer address the same announcement storage. Neither
// the address decode nor the decision to load is shared by the copies.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_write_table_next #(
    parameter bit INV=0, parameter int SLOTS=1, LAYERS=64,
    parameter logic [2:0] BASE=1, localparam int TN=LAYERS*SLOTS*2, TW=$clog2(TN)
) (
    input logic live, halt, kind,
    input logic [2:0] wst,
    input logic [7:0] layer, user_id,
    input logic [31:0] wq_base, wq_beats, base_q, cap_q, ann_q,
    input logic annv_q, glob_q,
    input logic [31:0] ab_base [TN],
    input logic [TN-1:0] ab_valid, ab_glob,
    output logic [31:0] base_d, cap_d, ann_d,
    output logic annv_d, glob_d
);
    wire [TW-1:0] ix = TW'((32'(layer)*SLOTS + 32'(user_id))*2 + 32'(kind));
    wire in_range = 32'(layer) < LAYERS && 32'(user_id) < SLOTS;
    always_comb begin
        base_d=base_q; cap_d=cap_q; ann_d=ann_q; annv_d=annv_q; glob_d=glob_q;
        if (!live || halt) begin
            base_d={32{INV}}; cap_d={32{INV}}; ann_d={32{INV}}; annv_d=0; glob_d=0;
        end else if (wst == BASE) begin
            base_d=INV ? ~wq_base : wq_base;
            cap_d=INV ? ~wq_beats : wq_beats;
            ann_d=INV ? ~ab_base[ix] : ab_base[ix];
            annv_d=in_range && ab_valid[ix];
            glob_d=ab_glob[ix];
        end
    end
endmodule

// One address and lane update per writer side. Both record verdicts are
// computed here from their operands. Only this side's token update uses
// these two results. No decision crosses from one copy to the other.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_write_pos_next #(
    parameter bit INV=0, parameter int N_LANES=128, WIN=512, CTX_MAX=131072,
    parameter logic [31:0] KV_LO=0, KV_HI=0,
    parameter logic [2:0] CHECK=2,
    localparam int LW=$clog2(N_LANES)
) (
    input logic live, halt, s_cmd_valid, s_cmd_kind, job_valid, job_glob, w_kind, w_glob_b,
    input logic [2:0] wst,
    input logic [7:0] s_cmd_slot, s_cmd_layer, w_user, w_layer, job_user, job_layer,
    input logic [19:0] s_cmd_position, w_pos,
    input logic [31:0] w_base, w_base_n, w_cap, w_cap_n, w_ann, w_ann_n, w_addr, w_addr_n,
    input logic w_annv_a, w_annv_b,
    input logic [6:0] w_lane, w_lane_n,
    output logic check_a, check_b,
    output logic [31:0] addr_d,
    output logic [6:0] lane_d
);
    localparam logic [20:0] MASK=21'(WIN-1);
    localparam logic [31:0] SHORT=32'd5*32'((WIN+N_LANES-1)/N_LANES);
    localparam logic [31:0] FULL=32'd5*32'((CTX_MAX+N_LANES-1)/N_LANES);
    wire [20:0] j_a={1'b0,w_pos} & (job_glob ? '1 : MASK);
    wire [20:0] j_b={1'b0,s_cmd_position} & (w_glob_b ? '1 : MASK);
    wire [32:0] off_a=33'(32'(j_a >> LW)*32'd5);
    wire [32:0] off_b=33'(32'(j_b >> LW)*32'd5);
    wire [32:0] rec_a=33'(w_base)+off_a;
    wire [31:0] base_b=~w_base_n, cap_b=~w_cap_n;
    wire [32:0] rec_b=33'(base_b)+off_b;
    wire match_job=job_valid && s_cmd_slot == job_user && s_cmd_layer == job_layer;
    wire match_copy=s_cmd_slot == w_user && s_cmd_layer == w_layer && s_cmd_kind == w_kind &&
                    s_cmd_position == w_pos && w_glob_b == job_glob && rec_b == rec_a;
    assign check_a=match_job && w_annv_a && w_base == w_ann &&
                   rec_a >= 33'(KV_LO) && rec_a+33'd5 <= 33'(KV_HI) &&
                   off_a+33'd5 <= 33'(w_cap) && off_a+33'd5 <= 33'(job_glob ? FULL : SHORT);
    assign check_b=match_job && match_copy && w_annv_b && w_base_n == w_ann_n &&
                   rec_b >= 33'(KV_LO) && rec_b+33'd5 <= 33'(KV_HI) &&
                   off_b+33'd5 <= 33'(cap_b) && off_b+33'd5 <= 33'(w_glob_b ? FULL : SHORT);

    always_comb begin
        addr_d=INV ? w_addr_n : w_addr;
        lane_d=INV ? w_lane_n : w_lane;
        if (!live || halt) begin
            addr_d={32{INV}};
            lane_d={7{INV}};
        end else if (wst == CHECK && s_cmd_valid && check_a && check_b) begin
            addr_d=INV ? ~rec_b[31:0] : rec_a[31:0];
            lane_d=INV ? ~7'(j_b[LW-1:0]) : 7'(j_a[LW-1:0]);
        end
    end
endmodule

// Separate register update for each writer code. Its own position
// instance supplies both comparisons. Recompute the beat permission
// locally from both prior tokens, addresses, lane and bus signals.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_write_ok_next #(
    parameter bit INV=0, parameter int N_LANES=128, WIN=512, CTX_MAX=131072,
    parameter logic [31:0] KV_LO=0, KV_HI=0,
    parameter logic [2:0] BASE=1, CHECK=2, BODY=3,
    parameter logic [7:0] TOKEN_A=8'ha5, TOKEN_B=8'h3c
) (
    input logic live, halt, s_cmd_valid, s_cmd_kind, job_valid, job_glob, w_kind, w_glob_b,
    input logic [2:0] wst,
    input logic [7:0] s_cmd_slot, s_cmd_layer, w_user, w_layer, job_user, job_layer,
    input logic [19:0] s_cmd_position, w_pos,
    input logic [31:0] w_base, w_base_n, w_cap, w_cap_n, w_ann, w_ann_n, w_addr, w_addr_n,
    input logic w_annv_a, w_annv_b,
    input logic [6:0] w_lane, w_lane_n,
    input logic [7:0] w_ok_a, w_ok_b,
    input logic [2:0] w_beat,
    input logic s_write_valid, kv_wr_ready, s_write_last,
    output logic [31:0] addr_d,
    output logic [6:0] lane_d,
    output logic [7:0] ok_d
);
    wire check_a, check_b;
    ergo_kv_write_pos_next #(.INV(INV), .N_LANES(N_LANES), .WIN(WIN), .CTX_MAX(CTX_MAX),
        .KV_LO(KV_LO), .KV_HI(KV_HI), .CHECK(CHECK)) position (.*);
    localparam logic [7:0] YES=INV ? TOKEN_B : TOKEN_A;
    localparam logic [31:0] SHORT=32'd5*32'((WIN+N_LANES-1)/N_LANES);
    localparam logic [31:0] FULL=32'd5*32'((CTX_MAX+N_LANES-1)/N_LANES);
    wire [31:0] beat_a=w_addr+32'(w_beat), beat_b=(~w_addr_n)+32'(w_beat);
    wire [31:0] ann_b=~w_ann_n;
    wire first_ok=w_ok_a == TOKEN_A && beat_a >= KV_LO && beat_a < KV_HI &&
                  beat_a >= w_ann && beat_a-w_ann < (job_glob ? FULL : SHORT);
    wire second_ok=w_ok_b == TOKEN_B && beat_b >= KV_LO && beat_b < KV_HI &&
                   beat_b >= ann_b && beat_b-ann_b < (w_glob_b ? FULL : SHORT) &&
                   beat_a == beat_b && w_lane == ~w_lane_n;
    always_comb begin
        ok_d=INV ? w_ok_b : w_ok_a;
        if (!live || halt || wst == BASE) ok_d=~YES;
        else if (wst == CHECK && s_cmd_valid && check_a && check_b) ok_d=YES;
        else if (wst == BODY && first_ok && second_ok && w_beat <= 3'd4 &&
                 s_write_valid && kv_wr_ready && s_write_last) ok_d=~YES;
    end
endmodule

// Each counter takes the shared raw handshake inputs and its own stored
// credit. Count consumption and completion together on the same edge.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_owed_next #(parameter bit INV=0) (
    input logic live, halt, seal_done, dg_open_hs, s_out_ok, a_out_valid,
    input logic [1:0] owed_q,
    output logic [1:0] owed_d
);
    wire on = live && !halt;
    wire complete = on && seal_done;
    wire credit = INV ? owed_q != 2'b11 : owed_q != 2'b00;
    wire consume = on && a_out_valid && (credit || complete) && dg_open_hs && s_out_ok;
    always_comb begin
        if (!on) owed_d = {2{INV}};
        else if (INV) owed_d = owed_q - 2'(complete) + 2'(consume);
        else owed_d = owed_q + 2'(complete) - 2'(consume);
    end
endmodule

// Both captures form the stop decision from the two encodings, current
// port levels, slot metadata and unit status. The data path and common
// fault reporting retain their original comparators outside these copies.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_release_next #(
    parameter bit INV = 0, parameter int N_LANES = 128, AP = 16,
    localparam int LW = $clog2(N_LANES), NGW = $clog2(N_LANES/AP+1)
) (
    input logic live, halt, ctx_fault, seal_done, dg_open_hs, s_out_ok, dg_open_o,
    input logic [1:0] wr_owed, wr_owed_n,
    input logic abort_q, abort_n, ao_v_a, ao_v_n, ao_valid, ao_valid_n,
    input logic hold_bad, slot_bad, ph_sched, a_ctl_bad,
    input logic [1:0] slot_full, slot_v, newest_present,
    input logic rd_s, a_k_ready, a_v_ready,
    input logic [NGW-1:0] rd_g,
    input logic [LW-1:0] lane0, lane1,
    input logic [AP-1:0] digest_new,
    input logic a_out_valid, a_out_error, dl_bad, dg_fault, dg_fault_b,
    output logic valid_d, abort_d
);
    wire on = live && !halt;
    wire [1:0] credit = INV ? ~wr_owed_n : wr_owed;
    wire ready = on && (credit != 2'd0 || seal_done) && dg_open_hs && s_out_ok;
    wire fire = a_out_valid && ready;
    wire have_group = on && slot_full[rd_s] && !slot_bad;
    wire take = have_group && (slot_v[rd_s] ? a_v_ready : a_k_ready);
    wire [LW-1:0] lane = rd_s ? lane1 : lane0;
    wire [AP-1:0] tag;
    for (genvar p=0; p<AP; p++) begin : local_tag
        assign tag[p] = newest_present[rd_s] && 32'(lane) == 32'(rd_g)*AP + p;
    end
    wire mismatch = on && (abort_q == abort_n || wr_owed != ~wr_owed_n || ao_valid == ao_valid_n);
    wire stop = hold_bad || slot_bad || (take && tag != digest_new) || ph_sched || a_ctl_bad ||
                mismatch || ao_v_a == ao_v_n || (fire && !dg_open_o);
    wire accept = fire && dg_open_o && !a_out_error && !stop && !dl_bad && !dg_fault && !dg_fault_b;
    assign valid_d = INV ? !accept : accept;
    assign abort_d = INV ? on && !ctx_fault : !on || ctx_fault;
endmodule

// One original parity bit per BF16 word, captured at request acceptance.
// Each slot holds at most one newest lane. Keep its code and a checked
// lane mask instead of allocating codes for all 128 lanes in each slot.
module ergo_kv_row_check #(
    parameter int N_LANES = 128, AP = 16,
    localparam int NGW = $clog2(N_LANES / AP + 1)
) (
    input logic clk, on, qk_take, hold_valid, hold_free, pend_valid,
    input logic [2047:0] k_row, v_row, hold_k, hold_v,
    input logic c_take, c_kind, fill_w, rd_s, drain,
    input logic [N_LANES-1:0] c_byp,
    input logic [1:0] slot_full,
    input logic [NGW-1:0] rd_g,
    input logic [AP*2048-1:0] a_kv,
    output logic hold_bad, slot_bad
);
    function automatic logic [127:0] parity16(input logic [2047:0] row);
        for (int i = 0; i < 128; i++) parity16[i] = ^row[16*i +: 16];
    endfunction

    logic [127:0] pk, pv, hk, hv;
    logic [127:0] code [0:1];
    logic [N_LANES-1:0] lanes [0:1];
    logic [1:0] lane_check;
    wire [127:0] kin = parity16(k_row), vin = parity16(v_row);
    always_ff @(posedge clk) begin
        if (!on) begin
            pk <= '0; pv <= '0; hk <= '0; hv <= '0;
        end else begin
            // A pending request leaves its words on the vector bus. The
            // reference must come from the original request even in that case.
            if (qk_take && hold_valid) begin pk <= kin; pv <= vin; end
            else if (pend_valid && !hold_valid) begin pk <= '0; pv <= '0; end
            if (hold_free) begin hk <= '0; hv <= '0; end
            else if (!hold_valid && (qk_take || pend_valid)) begin
                hk <= qk_take ? kin : pk;
                hv <= qk_take ? vin : pv;
            end
        end
    end
    assign hold_bad = on && hold_valid && (parity16(hold_k) != hk || parity16(hold_v) != hv);

    for (genvar s = 0; s < 2; s++) begin : bank
        always_ff @(posedge clk) begin
            if (!on || (drain && rd_s == 1'(s))) begin
                code[s] <= '0; lanes[s] <= '0; lane_check[s] <= 1'b0;
            end else if (c_take && fill_w == 1'(s)) begin
                code[s] <= (|c_byp) ? (c_kind ? hv : hk) : '0;
                lanes[s] <= c_byp;
                lane_check[s] <= ^c_byp;
            end
        end
    end

    wire [N_LANES-1:0] active_lanes = lanes[rd_s];
    wire [AP-1:0] bypass = active_lanes[32'(rd_g)*AP +: AP];
    wire [AP-1:0] mismatch;
    for (genvar p = 0; p < AP; p++) begin : lane
        assign mismatch[p] = bypass[p] && parity16(a_kv[2048*p +: 2048]) != code[rd_s];
    end
    assign slot_bad = on && slot_full[rd_s] && ((^active_lanes) != lane_check[rd_s] || |mismatch);
endmodule
