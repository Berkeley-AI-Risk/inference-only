// ergo_kv_digest: the die's own integrity state over the K/V records it wrote (KV.md).
//
// WHAT IT IS. One SHA3-256 hash tree per (user, layer, kind) over that stream's records, and ONLY THE ROOT of each
// tree kept on the die (256 bits per stream). There is no key and no secret in this unit. On every attention scan the
// unit hashes the rows that go to the attention unit, at the scan rate, rebuilds the root and compares it with the
// stored one. The design assumes SHA3-256 collision and second-preimage resistance.
// The two kept ergo_kvd_side instances build the comparison, release,
// count and fault decisions separately. Each takes the other side's
// start, commit and release only for its own disagreement check.
// The watchdog uses one shared wd_q. Each side decodes its timeout.
// THE TREE. Fixed depth, arity 4. Leaf j of a stream is the record at record index j of its region (the ring place
// on a sliding layer, the position on a global layer; ergo_kv_path's "record j").
//   leaf  = SHA3-256( 0x00 | user | layer | kind | position (3 bytes, little-endian) | row (256 bytes) )   263 bytes
//   node  = SHA3-256( 0x01 | level | child0 | child1 | child2 | child3 )                                    130 bytes
//   A leaf with no record is 256 zero bits. A node whose four children are all zero is 256 zero bits (not hashed).
//   So the root of a stream with no record is zero, which is the state after reset, wipe, fault and session bind.
//   Sliding layers use LVS = ceil(log4 WIN) levels, global layers LVG = ceil(log4 CTX_MAX).
//
// WHAT THE STORED ROOT COVERS. Before the scan at position i the stored root is the root over exactly the records
// that scan will read from memory: every record of the region except index jn, the place of position i's own
// record (not in memory yet; on a full ring it still holds position i - WIN, which is never read again). During
// the scan the unit builds two roots from the same leaf hashes:
//   compare root  memory rows at every index but jn; zero at jn.                    Must equal the stored root.
//   next root     memory rows at every index but jn and vic; the NEW row at jn (it is in the feed: the bypass
//                 row); zero at vic = the place position i + 1 will overwrite (a full ring only).
// If the compare root equals the stored root (two decisions in two clocks on two operand copies), the next root
// replaces it. Otherwise `fault` rises and stays; the stored roots are zeroed.
//
// INTERFACE (narrow; no record format, no key, no memory address).
//   on          level. Low = reset, wipe, permit loss or K/V fault (ergo_kv_path's `on`): every register here,
//               the roots included, is zero one clock later.
//   sess_clear  one bit per user slot, a pulse when that slot is bound or released: its roots go to zero.
//   grp_valid   one clock per group of AP rows handed to the attention unit (ergo_kv_path's a_take), K pass and
//               V pass alike, in record order: group g holds records g*AP .. g*AP+AP-1 of the region. Rows at an
//               index >= the region's length are ignored. No back-pressure: the unit takes a group in every clock.
//   grp_first   with grp_valid: this is group 0 of a scan. grp_user, grp_layer, grp_kind (0 K, 1 V), grp_glob and
//               grp_pos (the position being decoded) are read in that clock only. The length is derived here:
//               pos + 1 on a global layer, min(pos + 1, WIN) on a sliding one, as ergo_kv_path checks it.
//   grp_data    row t of the group at bits [2048 t +: 2048], the plaintext the attention unit receives.
//   ok_valid    one clock: the scan of (ok_user, ok_layer, ok_kind) compared equal and its root advanced.
//   rel_wait    level: the attention output is waiting at the gate (ergo_kv_path's a_out_valid).
//   rel_take    one clock: the gate released the output (a_out_fire). It must come only while the pair is open.
//   rel_t/rel_f the release token pair. OPEN ONLY AT (1, 0): since the last rel_take a K scan and a V scan have
//               compared equal, no scan is in flight, and neither fault rail is set.
//   busy        level: at least one scan has started and has not yet compared equal, or the unit has faulted (kept
//               for the `nogate` control; the gate itself uses the pair).
//   fault,      two rails, each a level until `on` falls: a compare failed, the feed broke the protocol (below), the
//   fault_b     two sides disagree, the output was taken while the pair was closed, or the output waited too long.
//
// HOW IT JOINS ergo_kv_path (KV.md): feed a_take/a_kv; give it a_out_valid and
// a_out_fire; hold the attention output, the attn_err latch and the layer's ao_valid until (rel_t, rel_f) = (1, 0),
// with the AND built separately at each consumer; OR `fault` into the path's glue fault and `fault_b` into the
// key context's fault input. NOTHING DATA-DEPENDENT MAY LEAVE THE DIE UNTIL THE PAIR IS OPEN.
//
// HARDENING. These are RTL boundaries. Check the kept instances and their
// register bindings on the target map. Separate storage alone does not establish separate next-state gates.
//   compare     tok_a_q / s2a (side A) and tok_b_q / s2b (side B): two kept instances each compute both decisions
//               (== and a reduction of the XOR); the root advances only if both sides commit.
//   counter     nb_a_q counts started scans up, nb_c_q is its complement updated by side B; they must agree.
//   run flags   kc/vc per side: positive evidence that this run's K and V scans compared equal.
//   rails       rel_true from side A's flops, rel_false from side B's; equal rails are a fault.
//   fault       fault_a_q and fault_b_q, each set by its own cone and by the other rail.
//   watchdog    wd_q: an output that waits 2 * LAT_MAX + 64 clocks faults (a lost scan does not hang the die).
// Not covered here: the pipeline's own valid bit and id (a_v, b_id) and the hash datapath are single-rail; an upset
// there makes a compare fail (fault), drops a compare (no release, then the watchdog) or misfiles the run flag of
// one kind (no release). The consumer's own AND gates in ergo_kv_path are each single, so each is built twice.
//
// Protocol faults: a group that is not first while no scan is open; a first group while a scan is still open; a
// user >= SLOTS, a layer >= LAYERS or a position >= CTX_MAX; more than FIFO_D scans in flight; a sliding and a
// global scan in flight together (their roots leave the tree at different levels; ergo_kv_path never does this,
// because the next run starts only after the previous output was released).
//
// Latency from a scan's last group to ok_valid: (2 + levels) * 24 / RPC + 3 clocks, where levels is LVS or LVG
// and RPC is the Keccak rounds per clock (default 3): 59 clocks at WIN = 512, 91 at CTX_MAX = 131,072 (87 and 135
// at RPC = 2; 45 and 69 at RPC = 4). It does not depend on the rows.
//
// DESIGN FOR TEST: root_q, the two fault rails, the coded counter, the run flags, tok_a_q/tok_b_q and the compare
// operand registers must not be on a scan chain (or must be zeroed, with the die faulted, on entry to scan mode).
// A scan chain through root_q would be a host write path to the history.

package ergo_kvd_pkg;
    typedef logic [24:0][63:0] kst_t;                    // Keccak state: lane (x, y) at index x + 5 y (FIPS 202)
    localparam int unsigned ROT [25] = '{0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
    function automatic logic [63:0] rc_of(input logic [4:0] r);
        case (r)
            5'd0:  rc_of = 64'h0000000000000001; 5'd1:  rc_of = 64'h0000000000008082;
            5'd2:  rc_of = 64'h800000000000808a; 5'd3:  rc_of = 64'h8000000080008000;
            5'd4:  rc_of = 64'h000000000000808b; 5'd5:  rc_of = 64'h0000000080000001;
            5'd6:  rc_of = 64'h8000000080008081; 5'd7:  rc_of = 64'h8000000000008009;
            5'd8:  rc_of = 64'h000000000000008a; 5'd9:  rc_of = 64'h0000000000000088;
            5'd10: rc_of = 64'h0000000080008009; 5'd11: rc_of = 64'h000000008000000a;
            5'd12: rc_of = 64'h000000008000808b; 5'd13: rc_of = 64'h800000000000008b;
            5'd14: rc_of = 64'h8000000000008089; 5'd15: rc_of = 64'h8000000000008003;
            5'd16: rc_of = 64'h8000000000008002; 5'd17: rc_of = 64'h8000000000000080;
            5'd18: rc_of = 64'h000000000000800a; 5'd19: rc_of = 64'h800000008000000a;
            5'd20: rc_of = 64'h8000000080008081; 5'd21: rc_of = 64'h8000000000008080;
            5'd22: rc_of = 64'h0000000080000001; 5'd23: rc_of = 64'h8000000080008008;
            default: rc_of = 64'd0;
        endcase
    endfunction
    // one round of Keccak-f[1600]: theta, rho, pi, chi, iota
    function automatic kst_t kround(input kst_t a, input logic [63:0] rc);
        logic [4:0][63:0] c, d;
        kst_t b, e;
        logic [63:0] t;
        for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ {c[(x + 1) % 5][62:0], c[(x + 1) % 5][63]};
        b = '0;
        for (int y = 0; y < 5; y++)
            for (int x = 0; x < 5; x++) begin
                t = a[x + 5 * y] ^ d[x];
                b[y + 5 * ((2 * x + 3 * y) % 5)] = (t << ROT[x + 5 * y]) | (t >> (64 - ROT[x + 5 * y]));
            end
        for (int y = 0; y < 5; y++)
            for (int x = 0; x < 5; x++)
                e[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        e[0] = e[0] ^ rc;
        return e;
    endfunction
    function automatic int clog4(input int n);           // smallest d with 4^d >= n
        int d, c;
        d = 0; c = 1;
        while (c < n) begin c = c * 4; d = d + 1; end
        return d;
    endfunction
endpackage

// Keccak-f[1600], 24 rounds as a pipeline of 24 / RPC stages with RPC rounds in each. A stage register is zero
// unless a valid block is in it, and `zero` clears the whole pipeline in one clock.
module ergo_kvd_perm import ergo_kvd_pkg::*; #(
    parameter int RPC = 3,                               // rounds per clock: 1, 2, 3, 4, 6, 8, 12 or 24
    parameter int MW  = 1                                // side bits carried with the block
)(
    input  logic clk, zero,
    input  logic in_valid,
    input  logic [1599:0] in_state,
    input  logic [MW-1:0] in_meta,
    output logic out_valid,
    output logic [1599:0] out_state,
    output logic [MW-1:0] out_meta
);
    localparam int NS = 24 / RPC;
    logic [1599:0] st [NS];
    logic [MW-1:0] mt [NS];
    logic [NS-1:0] vl;
    for (genvar s = 0; s < NS; s++) begin : stage
        logic [1599:0] x;
        kst_t y;
        logic xv;
        logic [MW-1:0] xm;
        if (s == 0) begin : first
            assign x = in_state; assign xv = in_valid; assign xm = in_meta;
        end else begin : later
            assign x = st[s-1]; assign xv = vl[s-1]; assign xm = mt[s-1];
        end
        always_comb begin
            y = kst_t'(x);
            for (int r = 0; r < RPC; r++) y = kround(y, rc_of(5'(s * RPC + r)));
        end
        always_ff @(posedge clk) begin
            if (zero || !xv) begin st[s] <= '0; mt[s] <= '0; vl[s] <= 1'b0; end
            else begin st[s] <= 1600'(y); mt[s] <= xm; vl[s] <= 1'b1; end
        end
    end
    assign out_valid = vl[NS-1];
    assign out_state = st[NS-1];
    assign out_meta  = mt[NS-1];
endmodule

// One leaf: SHA3-256 of the 263-byte leaf message, two rate blocks, 2 * 24 / RPC clocks. `in_hash` low (no record
// at this index) gives a zero digest; the row is then not put into the pipeline.
module ergo_kvd_leaf #(
    parameter int RPC = 3,
    parameter int MW  = 1
)(
    input  logic clk, zero,
    input  logic in_valid, in_hash,
    input  logic [7:0] in_user, in_layer,
    input  logic in_kind,
    input  logic [19:0] in_pos,
    input  logic [2047:0] in_row,
    input  logic [MW-1:0] in_meta,
    output logic out_valid,
    output logic [255:0] out_dig,
    output logic [MW-1:0] out_meta
);
    // bytes 0..271: 0x00, user, layer, kind, position (3), row (256), 0x06, zeros, 0x80. Byte k at bits [8k +: 8].
    wire [2175:0] msg = {8'h80, 56'd0, 8'h06, in_row, 4'd0, in_pos, 7'd0, in_kind, in_layer, in_user, 8'h00};
    wire go = in_valid && in_hash;
    logic v1, h1, v2, h2;
    logic [1599:0] s1, s2;
    logic [1015:0] tail;                                 // row bits 2047..1032: the data part of the second block
    logic [MW-1:0] m1, m2;
    ergo_kvd_perm #(.RPC(RPC), .MW(1 + 1016 + MW)) p1 (.clk, .zero, .in_valid,
        .in_state(go ? {512'd0, msg[1087:0]} : 1600'd0), .in_meta({in_hash, go ? msg[2103:1088] : 1016'd0, in_meta}),
        .out_valid(v1), .out_state(s1), .out_meta({h1, tail, m1}));
    ergo_kvd_perm #(.RPC(RPC), .MW(1 + MW)) p2 (.clk, .zero, .in_valid(v1),
        .in_state(h1 ? s1 ^ {512'd0, 8'h80, 56'd0, 8'h06, tail} : 1600'd0), .in_meta({h1, m1}),
        .out_valid(v2), .out_state(s2), .out_meta({h2, m2}));
    assign out_valid = v2;
    assign out_dig   = (v2 && h2) ? s2[255:0] : 256'd0;
    assign out_meta  = m2;
endmodule

// One node: SHA3-256 of the 130-byte node message, one rate block, 24 / RPC clocks. Four zero children give zero.
module ergo_kvd_node #(
    parameter int RPC   = 3,
    parameter int LEVEL = 1,
    parameter int MW    = 1
)(
    input  logic clk, zero,
    input  logic in_valid,
    input  logic [1023:0] in_c,                          // child c at bits [256 c +: 256]
    input  logic [MW-1:0] in_meta,
    output logic out_valid,
    output logic [255:0] out_dig,
    output logic [MW-1:0] out_meta
);
    wire some = in_c != 1024'd0;
    logic v, h;
    logic [1599:0] s;
    // bytes 0..135: 0x01, level, four children (128), 0x06, zeros, 0x80
    ergo_kvd_perm #(.RPC(RPC), .MW(1 + MW)) p (.clk, .zero, .in_valid,
        .in_state(in_valid ? {512'd0, 8'h80, 32'd0, 8'h06, in_c, 8'(LEVEL), 8'h01} : 1600'd0),
        .in_meta({some, in_meta}), .out_valid(v), .out_state(s), .out_meta({h, out_meta}));
    assign out_valid = v;
    assign out_dig   = (v && h) ? s[255:0] : 256'd0;
endmodule

// One tree: AP leaf digests per group in, the root out. Level l takes AP / 4^(l-1) digests per group while that
// is 4 or more (AP / 4^l node engines side by side); above that a level collects four children, one per event,
// and has one engine. A scan's last event (`last`) flushes a partly filled node at every level, so the root is
// the level's output that carries `last`. A sliding scan stops at level LVS, a global one at level LV.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kvd_tree import ergo_kvd_pkg::*; #(
    parameter int AP  = 16,                              // a power of 4
    parameter int LV  = 9,                               // levels of a global scan
    parameter int LVS = 5,                               // levels of a sliding scan (<= LV)
    parameter int RPC = 3
)(
    input  logic clk, zero,
    input  logic in_valid, in_last, in_glob,
    input  logic [AP*256-1:0] in_dig,
    output logic root_valid,                             // one clock per scan
    output logic [255:0] root
);
    logic [LV:0] lv_valid, lv_last, lv_glob;
    logic [AP*256-1:0] lv_dig [LV+1];
    assign lv_valid[0] = in_valid; assign lv_last[0] = in_last; assign lv_glob[0] = in_glob; assign lv_dig[0] = in_dig;
    for (genvar l = 1; l <= LV; l++) begin : level
        localparam int W = (AP >> (2 * (l - 1))) >= 1 ? (AP >> (2 * (l - 1))) : 1;     // digests per event into this level
        // a sliding scan does not enter a level above LVS
        wire ev = lv_valid[l-1] && (l <= LVS || lv_glob[l-1]);
        if (W >= 4) begin : par
            logic [W/4-1:0] ov;
            logic [1:0] om [W/4];
            for (genvar e = 0; e < W / 4; e++) begin : eng
                ergo_kvd_node #(.RPC(RPC), .LEVEL(l), .MW(2)) node (.clk, .zero, .in_valid(ev),
                    .in_c(lv_dig[l-1][1024*e +: 1024]), .in_meta({lv_last[l-1], lv_glob[l-1]}),
                    .out_valid(ov[e]), .out_dig(lv_dig[l][256*e +: 256]), .out_meta(om[e]));
            end
            assign lv_valid[l] = ov[0]; assign lv_last[l] = om[0][1]; assign lv_glob[l] = om[0][0];
            if (AP > W / 4) begin : hi
                assign lv_dig[l][AP*256-1 : (W/4)*256] = '0;
            end
        end else begin : ser
            logic [767:0] held;                          // children 0..2 of the node being filled
            logic [1:0] cnt;
            wire launch = ev && (cnt == 2'd3 || lv_last[l-1]);
            logic [1023:0] kids;
            always_comb begin
                kids = {256'd0, held};
                kids[256*cnt +: 256] = lv_dig[l-1][255:0];
            end
            always_ff @(posedge clk) begin
                if (zero || launch) begin held <= '0; cnt <= 2'd0; end
                else if (ev) begin held[256*cnt +: 256] <= lv_dig[l-1][255:0]; cnt <= cnt + 2'd1; end
            end
            logic ov;
            logic [1:0] om;
            ergo_kvd_node #(.RPC(RPC), .LEVEL(l), .MW(2)) node (.clk, .zero, .in_valid(launch),
                .in_c(kids), .in_meta({lv_last[l-1], lv_glob[l-1]}),
                .out_valid(ov), .out_dig(lv_dig[l][255:0]), .out_meta(om));
            assign lv_valid[l] = ov; assign lv_last[l] = om[1]; assign lv_glob[l] = om[0];
            assign lv_dig[l][AP*256-1:256] = '0;
        end
    end
    wire s_hit = lv_valid[LVS] && lv_last[LVS] && !lv_glob[LVS];
    wire g_hit = lv_valid[LV] && lv_last[LV] && lv_glob[LV];
    assign root_valid = s_hit || g_hit;
    assign root = g_hit ? lv_dig[LV][255:0] : s_hit ? lv_dig[LVS][255:0] : 256'd0;
endmodule

// One copy per decision rail. INV selects the B encoding. The partner's
// live decisions enter only the disagreement check. Rebuild the feed,
// timeout and tree predicates from raw inputs on each side.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kvd_side #(
    parameter bit INV = 0,
    parameter int SLOTS = 1, LAYERS = 64, CTX_MAX = 131072, FIFO_D = 4, WD_LIMIT = 246,
    localparam int FW = $clog2(FIFO_D), WDW = $clog2(WD_LIMIT+1)
) (
    input logic on, grp_valid, grp_first, grp_glob, cur_open,
    input logic [7:0] grp_user, grp_layer,
    input logic [19:0] grp_pos,
    input logic [FW:0] f_w, f_r,
    input logic [FIFO_D-1:0] fifo_glob,
    input logic c_valid, n_valid, a_v, kind, rel_take,
    input logic [255:0] a_calc, a_stored, b_calc_n, b_stored_n,
    input logic [WDW-1:0] wd_q,
    input logic fault_q, bv_q, kc_q, vc_q,
    input logic [7:0] tok_q,
    input logic [FW:0] count_q,
    input logic other_fault, other_bv, other_kc, other_vc,
    input logic [7:0] other_tok,
    input logic [FW:0] other_count,
    input logic other_start, other_commit, other_rel,
    output logic start, s1, s2, commit, rel, disagreement,
    output logic fault_d, bv_d, kc_d, vc_d,
    output logic [7:0] tok_d,
    output logic [FW:0] count_d
);
    localparam logic [7:0] YES = INV ? 8'h5A : 8'hA5;
    wire active = on && !fault_q && !other_fault;
    wire empty = f_w == f_r;
    wire full = (FW+1)'(f_w - f_r) == (FW+1)'(FIFO_D);
    wire last_glob = fifo_glob[FW'(f_w - 1'b1)];
    wire feed_error = grp_valid && active && (grp_first ?
        (cur_open || full || (!empty && last_glob != grp_glob) ||
         32'(grp_user) >= SLOTS || 32'(grp_layer) >= LAYERS || 32'(grp_pos) >= CTX_MAX) : !cur_open);
    wire tree_error = active && (c_valid != n_valid || (c_valid && empty));
    wire timeout = wd_q == WDW'(WD_LIMIT);

    assign start = active && grp_valid && grp_first && !feed_error;
    assign s1 = INV ? ~|(a_calc ^ a_stored) : a_calc == a_stored;
    assign s2 = INV ? ~|(b_calc_n ^ b_stored_n) : b_calc_n == b_stored_n;
    assign bv_d = INV ^ (active && a_v);
    assign tok_d = active && a_v && s1 ? YES : ~YES;
    wire valid = bv_q ^ INV;
    assign commit = valid && tok_q == YES && s2;
    assign rel = INV ^ (kc_q != INV && vc_q != INV && count_q == {(FW+1){INV}} && !fault_q);

    assign disagreement = rel == other_rel || count_q != ~other_count ||
                          kc_q == other_kc || vc_q == other_vc || bv_q == other_bv ||
                          (tok_q != YES && tok_q != ~YES) || (other_tok != ~YES && other_tok != YES) ||
                          (tok_q == YES) != (other_tok == ~YES) || commit != other_commit ||
                          (active && start != other_start) || (rel_take && !((rel ^ INV) && other_rel == INV));

    always_comb begin
        fault_d = fault_q;
        count_d = count_q;
        kc_d = kc_q;
        vc_d = vc_q;
        if (!on) begin
            fault_d = 1'b0;
            count_d = {(FW+1){INV}};
            kc_d = INV;
            vc_d = INV;
        end else begin
            if (feed_error || (valid && !commit) || tree_error || disagreement || timeout || other_fault)
                fault_d = 1'b1;
            if (INV) count_d = count_q - (FW+1)'(start) + (FW+1)'(commit);
            else count_d = count_q + (FW+1)'(start) - (FW+1)'(commit);
            if (rel_take) begin kc_d = INV; vc_d = INV; end
            else if (commit) begin
                if (kind) vc_d = !INV;
                else kc_d = !INV;
            end
        end
    end
endmodule

module ergo_kv_digest import ergo_kvd_pkg::*; #(
    parameter int AP      = 16,                          // rows per group (the attention width); a power of 4
    parameter int WIN     = 512,                         // sliding ring length, a power of two
    parameter int CTX_MAX = 131072,                      // the context limit
    parameter int SLOTS   = 1,                           // user slots
    parameter int LAYERS  = 64,
    parameter int RPC     = 3,                           // Keccak rounds per clock
    parameter int FIFO_D  = 4                            // scans in flight (a power of two)
)(
    input  logic clk,
    input  logic on,
    input  logic [SLOTS-1:0] sess_clear,
    input  logic grp_valid, grp_first,
    input  logic [7:0] grp_user, grp_layer,
    input  logic grp_kind, grp_glob,
    input  logic [19:0] grp_pos,
    input  logic [AP*2048-1:0] grp_data,
    output logic [AP-1:0] f_new,                       // expected newest row in the group being taken
    output logic ok_valid,
    output logic [7:0] ok_user, ok_layer,
    output logic ok_kind,
    input  logic rel_wait,                               // the attention output is waiting at the gate (a_out_valid)
    input  logic rel_take,                               // the gate released it this clock (a_out_fire)
    output logic rel_t, rel_f,                           // the release token pair: open only at (1, 0)
    output logic busy,
    output logic logic_fault,                        // disagreement internal to this unit (class L)
    output logic fault, fault_b                          // two fault rails, each sticky until `on` falls
);
    localparam int LVS = clog4(WIN);
    localparam int LVG = clog4(CTX_MAX);
    localparam int LV  = LVG > LVS ? LVG : LVS;
    localparam int APW = $clog2(AP);
    localparam int FW  = $clog2(FIFO_D);
    localparam int NR  = SLOTS * LAYERS * 2;             // stored roots
    localparam int RW  = $clog2(NR);
    localparam logic [20:0] WINM = 21'(WIN - 1);
    if (AP < 4 || (1 << (2 * clog4(AP))) != AP || WIN < 2 || (WIN & (WIN - 1)) != 0 || CTX_MAX < 1 || CTX_MAX > 1048576 ||
        SLOTS < 1 || SLOTS > 256 || LAYERS < 1 || LAYERS > 256 || 24 % RPC != 0 || FIFO_D < 2 || (FIFO_D & (FIFO_D - 1)) != 0)
        begin : bad_parameters
`ifndef SYNTHESIS
            $fatal(1, "ergo_kv_digest: bad parameters (AP a power of 4, WIN a power of two, CTX_MAX <= 1048576, RPC divides 24)");
`else
            ergo_kv_digest_BAD_PARAMETERS stop_synthesis ();
`endif
        end

    // the two fault rails: side A and side B, each set by its own cone and by the
    // other rail, so one upset that clears one rail is undone in the next clock; both stay set until `on` falls.
    (* keep = "true", dont_touch = "true" *) logic fault_a_q, fault_b_q;
    assign fault = fault_a_q;
    assign fault_b = fault_b_q;
    wire zero = !on || fault_a_q || fault_b_q;

    // ---------------------------------------------------------------- the scan being fed, and the group register
    logic cur_open;                                      // a scan has started and has groups to come
    logic [7:0] cur_user, cur_layer;
    logic cur_kind, cur_glob;
    logic [19:0] cur_pos;
    logic [20:0] cur_g;                                  // the next group's number
    wire [7:0]  f_user  = grp_first ? grp_user  : cur_user;
    wire [7:0]  f_layer = grp_first ? grp_layer : cur_layer;
    wire        f_kind  = grp_first ? grp_kind  : cur_kind;
    wire        f_glob  = grp_first ? grp_glob  : cur_glob;
    wire [19:0] f_pos   = grp_first ? grp_pos   : cur_pos;
    wire [20:0] f_g     = grp_first ? 21'd0     : cur_g;
    function automatic logic [20:0] len_of(input logic glob, input logic [19:0] pos);
        return glob ? 21'(pos) + 21'd1 : (21'(pos) + 21'd1 < 21'(WIN)) ? 21'(pos) + 21'd1 : 21'(WIN);
    endfunction
    wire [20:0] f_len    = len_of(f_glob, f_pos);
    wire [20:0] f_groups = 21'((32'(f_len) + AP - 1) >> APW);
    wire        f_last   = f_g + 21'd1 == f_groups;

    logic r_valid, r_last;                               // the group register (one clock before the leaf pipelines)
    logic [7:0] r_user, r_layer;
    logic r_kind, r_glob;
    logic [AP*2048-1:0] r_data;
    logic [AP-1:0] r_here, r_new, r_vic;                 // per row: a record of the region; the newest; the one overwritten next
    logic [19:0] r_p [AP];                               // per row: its record's position
    wire [20:0] f_jn   = f_glob ? {1'b0, f_pos} : ({1'b0, f_pos} & WINM);         // the newest record's index
    wire        f_full = !f_glob && 21'(f_pos) + 21'd1 >= 21'(WIN);               // position i + 1 overwrites a record
    wire [20:0] f_vic  = (21'(f_pos) + 21'd1) & WINM;
    wire [20:0] f_base = {1'b0, f_pos} & ~WINM;
    logic [AP-1:0] f_here, f_isvic;
    logic [19:0] f_p [AP];
    always_comb for (int t = 0; t < AP; t++) begin
        logic [20:0] j, p;
        j = 21'((32'(f_g) << APW) + t);
        p = f_glob ? j : (j <= f_jn) ? f_base + j : f_base + j - 21'(WIN);
        f_here[t] = j < f_len; f_new[t] = j < f_len && j == f_jn; f_isvic[t] = j < f_len && f_full && j == f_vic;
        f_p[t] = p[19:0];
    end

    // scans in flight, in start order: {user, layer, kind, glob}
    logic [17:0] fifo [FIFO_D];
    logic [FW:0] f_w, f_r;                               // push at a first group, pop when the roots arrive
    // scans started and not yet compared equal: a coded counter, side A counts up, side B is its complement
    (* keep = "true", dont_touch = "true" *) logic [FW:0] nb_a_q, nb_c_q;
    wire fifo_empty = f_w == f_r;
    wire fifo_full  = (FW+1)'(f_w - f_r) == (FW+1)'(FIFO_D);
    wire [17:0] newest = fifo[FW'(f_w - 1'b1)];
    assign busy = nb_a_q != '0 || fault_a_q || fault_b_q;   // after a fault busy stays high (used by the nogate control)

    wire take = grp_valid && !zero;
    // a scan starts: two separately built start lines, one per counter side
    (* keep *) wire start_a, start_b;
    wire bad_feed = take && (grp_first ? (cur_open || fifo_full || (!fifo_empty && newest[0] != grp_glob) ||
                                          32'(grp_user) >= SLOTS || 32'(grp_layer) >= LAYERS || 32'(grp_pos) >= CTX_MAX)
                                       : !cur_open);

    // ---------------------------------------------------------------- leaves: AP SHA3-256 pipelines
    logic [AP-1:0] l_valid;
    logic [AP*256-1:0] l_dig;
    logic [3:0] l_meta [AP];                             // {new, vic, last, glob}
    for (genvar t = 0; t < AP; t++) begin : leaf
        ergo_kvd_leaf #(.RPC(RPC), .MW(4)) h (.clk, .zero, .in_valid(r_valid), .in_hash(r_here[t]),
            .in_user(r_user), .in_layer(r_layer), .in_kind(r_kind), .in_pos(r_p[t]), .in_row(r_data[2048*t +: 2048]),
            .in_meta({r_new[t], r_vic[t], r_last, r_glob}),
            .out_valid(l_valid[t]), .out_dig(l_dig[256*t +: 256]), .out_meta(l_meta[t]));
    end
    logic [AP*256-1:0] cmp_leaf, next_leaf;
    always_comb for (int t = 0; t < AP; t++) begin
        cmp_leaf[256*t +: 256]  = l_meta[t][3] ? 256'd0 : l_dig[256*t +: 256];    // nothing at the newest record's place
        next_leaf[256*t +: 256] = l_meta[t][2] ? 256'd0 : l_dig[256*t +: 256];    // nothing at the place written next
    end

    // ---------------------------------------------------------------- the two trees
    logic c_valid, n_valid;
    logic [255:0] c_root, n_root;
    ergo_kvd_tree #(.AP(AP), .LV(LV), .LVS(LVS), .RPC(RPC)) cmp_tree (.clk, .zero, .in_valid(l_valid[0]),
        .in_last(l_meta[0][1]), .in_glob(l_meta[0][0]), .in_dig(cmp_leaf), .root_valid(c_valid), .root(c_root));
    ergo_kvd_tree #(.AP(AP), .LV(LV), .LVS(LVS), .RPC(RPC)) next_tree (.clk, .zero, .in_valid(l_valid[0]),
        .in_last(l_meta[0][1]), .in_glob(l_meta[0][0]), .in_dig(next_leaf), .root_valid(n_valid), .root(n_root));

    // ---------------------------------------------------------------- stored roots and the compare
    logic [255:0] root_q [NR];                           // one per (user, layer, kind)
    function automatic logic [RW-1:0] ridx(input logic [7:0] user, layer, input logic kind);
        return RW'((32'(user) * LAYERS + 32'(layer)) * 2 + 32'(kind));
    endfunction
    // Three clocks. A: the operands are registered. B: decision 1 on them; their complements and a token per side are
    // registered. C: decision 2 on the complements; side A commits with its token and its decision 2, side B with its
    // own token and its own decision 2 (one kept instance per side). The root
    // advances only if both sides commit; a side that commits alone is a pair fault.
    wire [17:0] head = fifo[f_r[FW-1:0]];
    logic a_v;
    logic [16:0] a_id, b_id;                             // {user, layer, kind}
    (* keep = "true", dont_touch = "true" *) logic [255:0] a_calc, a_stored, a_next;
    (* keep = "true", dont_touch = "true" *) logic [255:0] b_calc_n, b_stored_n, b_next;
    // These are codewords, never state indices. Preserve each bit across
    // FSM extraction and identical-flop removal.
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) wire [7:0] tok_a_q, tok_b_q;
    (* keep = "true", dont_touch = "true" *) logic bv_a_q, bv_b_n;
    (* keep *) wire s1a, s1b, s2a, s2b, commit_a, commit_b;
    // The structural check reads these four observations at the parent.
    // The token and commit logic consume them inside their own instances.
    wire unused_compare = &{1'b0, s1a, s1b, s2a, s2b};
    wire bad_tree = !zero && ((c_valid != n_valid) || (c_valid && fifo_empty));    // a root with no scan in flight

    // ---------------------------------------------------------------- the release token pair
    // Release needs POSITIVE evidence for the run: since the last release, a K scan and a V scan have each compared
    // equal (kc, vc), no scan is in flight (the coded counter) and no fault. Side A builds the true rail from its own
    // flops, side B the false rail from its own. The consumer opens only at (rel_t, rel_f) = (1, 0); any other
    // reading keeps it closed, and two equal rails are a fault from the next clock. A scan the unit never saw (its
    // groups lost) leaves kc or vc unset: nothing is released and the watchdog below faults.
    (* keep = "true", dont_touch = "true" *) logic kc_a_q, vc_a_q, kc_b_n, vc_b_n;
    (* keep *) wire rel_true, rel_false;
    assign rel_t = rel_true;
    assign rel_f = rel_false;
    // watchdog: the attention output waits longer than any honest compare can take
    localparam int LAT_MAX = (2 + LV) * (24 / RPC) + 3;
    localparam int WD_LIMIT = 2 * LAT_MAX + 64;
    localparam int WDW = $clog2(WD_LIMIT + 1);
    (* keep = "true", dont_touch = "true" *) logic [WDW-1:0] wd_q;
    wire starve = wd_q == WDW'(WD_LIMIT);
    wire [FIFO_D-1:0] fifo_glob;
    for (genvar fi = 0; fi < FIFO_D; fi++) begin : stream_kind
        assign fifo_glob[fi] = fifo[fi][0];
    end
    wire [FW:0] nb_a_d, nb_c_d;
    wire [7:0] tok_a_d, tok_b_d;
    wire fault_a_d, fault_b_d, bv_a_d, bv_b_d, kc_a_d, kc_b_d, vc_a_d, vc_b_d;
    wire pair_bad_a, pair_bad_b;
    ergo_kvd_side #(.INV(0), .SLOTS(SLOTS), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX),
                    .FIFO_D(FIFO_D), .WD_LIMIT(WD_LIMIT)) side_a (
        .on, .grp_valid, .grp_first, .grp_glob, .cur_open, .grp_user, .grp_layer, .grp_pos,
        .f_w, .f_r, .fifo_glob, .c_valid, .n_valid, .a_v, .kind(b_id[0]), .rel_take,
        .a_calc, .a_stored, .b_calc_n, .b_stored_n, .wd_q,
        .fault_q(fault_a_q), .bv_q(bv_a_q), .kc_q(kc_a_q), .vc_q(vc_a_q),
        .tok_q(tok_a_q), .count_q(nb_a_q),
        .other_fault(fault_b_q), .other_bv(bv_b_n), .other_kc(kc_b_n), .other_vc(vc_b_n),
        .other_tok(tok_b_q), .other_count(nb_c_q),
        .other_start(start_b), .other_commit(commit_b), .other_rel(rel_false),
        .start(start_a), .s1(s1a), .s2(s2a), .commit(commit_a), .rel(rel_true),
        .disagreement(pair_bad_a), .fault_d(fault_a_d), .bv_d(bv_a_d),
        .kc_d(kc_a_d), .vc_d(vc_a_d), .tok_d(tok_a_d), .count_d(nb_a_d));
    ergo_kvd_side #(.INV(1), .SLOTS(SLOTS), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX),
                    .FIFO_D(FIFO_D), .WD_LIMIT(WD_LIMIT)) side_b (
        .on, .grp_valid, .grp_first, .grp_glob, .cur_open, .grp_user, .grp_layer, .grp_pos,
        .f_w, .f_r, .fifo_glob, .c_valid, .n_valid, .a_v, .kind(b_id[0]), .rel_take,
        .a_calc, .a_stored, .b_calc_n, .b_stored_n, .wd_q,
        .fault_q(fault_b_q), .bv_q(bv_b_n), .kc_q(kc_b_n), .vc_q(vc_b_n),
        .tok_q(tok_b_q), .count_q(nb_c_q),
        .other_fault(fault_a_q), .other_bv(bv_a_q), .other_kc(kc_a_q), .other_vc(vc_a_q),
        .other_tok(tok_a_q), .other_count(nb_a_q),
        .other_start(start_a), .other_commit(commit_a), .other_rel(rel_true),
        .start(start_b), .s1(s1b), .s2(s2b), .commit(commit_b), .rel(rel_false),
        .disagreement(pair_bad_b), .fault_d(fault_b_d), .bv_d(bv_b_d),
        .kc_d(kc_b_d), .vc_d(vc_b_d), .tok_d(tok_b_d), .count_d(nb_c_d));

    // The class-L report combines both local comparisons. Neither fault
    // update consumes this combined report.
    (* keep *) wire pair_bad = pair_bad_a || pair_bad_b;
    always_ff @(posedge clk)
        if (!on) logic_fault <= 1'b0;
        else if (pair_bad || bad_tree || fault_a_q != fault_b_q) logic_fault <= 1'b1;

    always_ff @(posedge clk) begin
        fault_a_q <= fault_a_d;
        nb_a_q <= nb_a_d;
        kc_a_q <= kc_a_d;
        vc_a_q <= vc_a_d;
        bv_a_q <= bv_a_d;
    end
    always_ff @(posedge clk) begin
        fault_b_q <= fault_b_d;
        nb_c_q <= nb_c_d;
        kc_b_n <= kc_b_d;
        vc_b_n <= vc_b_d;
        bv_b_n <= bv_b_d;
    end
    for (genvar bit_no = 0; bit_no < 8; bit_no++) begin : token
        (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic a_q, b_q;
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) a_q <= tok_a_d[bit_no];
        (* keep = "true", dont_touch = "true" *) always_ff @(posedge clk) b_q <= tok_b_d[bit_no];
        assign tok_a_q[bit_no] = a_q;
        assign tok_b_q[bit_no] = b_q;
    end

    always_ff @(posedge clk) begin
        ok_valid <= 1'b0;
        if (!on || !rel_wait || (rel_true && !rel_false)) wd_q <= '0;
        else if (!starve) wd_q <= wd_q + 1'b1;
        if (zero) begin
            cur_open <= 1'b0; cur_user <= '0; cur_layer <= '0; cur_kind <= 1'b0; cur_glob <= 1'b0; cur_pos <= '0; cur_g <= '0;
            r_valid <= 1'b0; r_last <= 1'b0; r_user <= '0; r_layer <= '0; r_kind <= 1'b0; r_glob <= 1'b0;
            r_data <= '0; r_here <= '0; r_new <= '0; r_vic <= '0;
            for (int t = 0; t < AP; t++) r_p[t] <= '0;
            f_w <= '0; f_r <= '0;
            for (int i = 0; i < FIFO_D; i++) fifo[i] <= '0;
            a_v <= 1'b0; a_id <= '0; b_id <= '0;
            a_calc <= '0; a_stored <= '0; a_next <= '0; b_calc_n <= '0; b_stored_n <= '0; b_next <= '0;
            for (int i = 0; i < NR; i++) root_q[i] <= '0;
            ok_user <= '0; ok_layer <= '0; ok_kind <= 1'b0;
        end else begin
            // ---- the feed
            r_valid <= take && !bad_feed;
            if (take && !bad_feed) begin
                r_data <= grp_data; r_last <= f_last;
                r_user <= f_user; r_layer <= f_layer; r_kind <= f_kind; r_glob <= f_glob;
                r_here <= f_here; r_new <= f_new; r_vic <= f_isvic;
                for (int t = 0; t < AP; t++) r_p[t] <= f_p[t];
                cur_user <= f_user; cur_layer <= f_layer; cur_kind <= f_kind; cur_glob <= f_glob; cur_pos <= f_pos;
                cur_g <= f_g + 21'd1; cur_open <= !f_last;
                if (grp_first) begin fifo[f_w[FW-1:0]] <= {grp_user, grp_layer, grp_kind, grp_glob}; f_w <= f_w + 1'b1; end
            end else begin
                r_data <= '0; r_last <= 1'b0; r_here <= '0; r_new <= '0; r_vic <= '0;   // a row stays here for one clock
            end
            // ---- compare, clock A
            a_v <= c_valid && n_valid && !fifo_empty;
            if (c_valid && n_valid && !fifo_empty) begin
                a_id <= head[17:1]; a_calc <= c_root; a_next <= n_root;
                a_stored <= root_q[ridx(head[17:10], head[9:2], head[1])];
                f_r <= f_r + 1'b1;
            end else begin a_id <= '0; a_calc <= '0; a_next <= '0; a_stored <= '0; end
            // ---- clock B
            b_id <= a_id;
            b_calc_n <= ~a_calc; b_stored_n <= ~a_stored; b_next <= a_next;
            // ---- clock C
            if (commit_a && commit_b) begin
                root_q[ridx(b_id[16:9], b_id[8:1], b_id[0])] <= b_next;
                ok_valid <= 1'b1; ok_user <= b_id[16:9]; ok_layer <= b_id[8:1]; ok_kind <= b_id[0];
            end
            // ---- a session bind or release: that user's roots start again from the empty tree
            for (int s = 0; s < SLOTS; s++)
                if (sess_clear[s]) for (int i = 0; i < LAYERS * 2; i++) root_q[s * LAYERS * 2 + i] <= '0;
        end
    end
endmodule

// Handshake and capture each decode the pair in a separate kept instance.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_rel_and_hs (input logic rel_t, input logic rel_f, output logic open_hs);
    assign open_hs = rel_t & ~rel_f;
endmodule

(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_rel_and_ao (input logic rel_t, input logic rel_f, output logic open_ao);
    assign open_ao = ~(~rel_t | rel_f);
endmodule

// ---- Two kept modules used by the K/V path
// (R9 and R12 to R13).
//
// ergo_kv_sched: the attention unit's handshake checked against an independent schedule, and a run deadline.
// The attention unit's timing is fixed once its inputs are known (rtl/ergo_attention.sv): it starts in S_IDLE on
// start_valid; asks for K groups (k_ready) until it has taken G = ceil(length / AP); is in S_EXP, S_SUM and S_RECIP
// for exactly G + 65 + log2(AP) clocks after the clock of its last K take (score pipeline 21 + 1, exponential
// pipeline G + 14, sum tree log2(AP) + 2, constant-time divider 28); asks for V groups (v_ready) until it has taken
// G; shows out_valid exactly 14 + 2 log2(AP) clocks after the clock of its last V take (product and tree 5 + 3 +
// 2 log2(AP), FIN 5); and leaves S_OUT on out_ready. This module keeps its OWN copy of that schedule: a one-hot phase
// register (the unit's state is a binary enum), its own group counts and its own phase timer, advanced only by the
// K/V path's signals (start_valid, the length, k_valid and v_valid with the schedule's own ready, out_ready) and
// never by the unit's state or outputs. In every clock the unit's four handshake outputs (start_ready, k_ready,
// v_ready, out_valid) and the path's out_fire must equal the schedule's, and so must the unit's state itself (its
// `phase` port, which is its state register): in every clock the schedule says which state the unit must be in
// (S_QK for the 21 clocks of the score pipeline after the last K take, S_EXP for G + 14, S_SUM for log2(AP) + 2,
// S_RECIP for 28; S_PV until 5 clocks before the output, then S_FIN), and any difference is ph_bad. So any flip of
// the unit's state bits faults in the clock after it, including the flips that change no handshake: one such flip
// (S_PV to S_FIN at the one clock where the shortened run still shows out_valid on time) would give an all-zero output
// under the right label.
// The release also waits for the schedule: out_ok (the
// schedule's out phase) is a term of the path's a_out_ready, a precaution that costs no clock.
// The deadline: from the clock a run starts the module counts every clock, whatever the unit's or the path's state,
// until the path's own output handshake (out_fire); RUN_BASE + RUN_PER_G x G clocks without it is dl_bad. RUN_BASE
// (4 WR_TIMEOUT + 512) covers the two sealed records the output may wait for (each bounded by the writer's
// WR_TIMEOUT) and the digest's compare; RUN_PER_G (16) covers the memory's delivery of the run's 2G groups. A memory
// slower than that faults the die (availability, not secrecy). The module is kept as its own instance
// (keep_hierarchy, dont_touch) so that synthesis cannot fold the comparison into the unit's own logic, as it could
// if out_valid were compared with the state it is computed from.
// In the RTL the schedule's flops are on the die's one clock; a separate clock-tree branch for them is a physical
// design constraint (KV.md), not something this RTL or its tests show.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_sched #(
    parameter int AP = 16,
    parameter int MAXCTX = 131072,
    parameter int WR_TIMEOUT = 65536
)(
    input  logic clk, rst_n, wipe, abort, on,
    input  logic [1:0] erase_done,
    input  logic start_valid,
    input  logic [20:0] length,
    input  logic k_valid, v_valid, out_ready, out_fire,
    input  logic start_ready, k_ready, v_ready, out_valid,    // the attention unit's outputs, compared only
    input  logic [3:0] phase,                                // the attention unit's state (its phase port), compared only
    output logic ph_bad,                                     // a handshake output of the unit differs from the schedule
    output logic dl_bad,                                     // the run passed its deadline
    output logic out_ok                                      // the schedule's out phase: the release may happen
);
    localparam int LP = $clog2(AP);
    localparam int GW = $clog2(MAXCTX / AP + 1);
    localparam int TW = GW + 8;
    localparam int D1 = 65 + LP;                 // clocks after the last K take's clock, beyond G, until v_ready
    localparam int D2 = 14 + 2 * LP;             // clocks after the last V take's clock until out_valid
    localparam logic [31:0] RUN_BASE = 32'(4 * WR_TIMEOUT + 512);
    localparam logic [31:0] RUN_PER_G = 32'd16;
    // one-hot: 0 scrub, 1 idle, 2 K pass, 3 exp/sum/recip, 4 V pass, 5 V pipeline and fin, 6 out
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) logic [6:0] sp;
    (* keep = "true", dont_touch = "true" *) logic [GW-1:0] s_g, s_kc, s_vc;
    (* keep = "true", dont_touch = "true" *) logic [TW-1:0] s_tm;
    (* keep = "true", dont_touch = "true" *) logic dl_on;
    (* keep = "true", dont_touch = "true" *) logic [31:0] dl;
    wire alive = rst_n && !wipe && !abort;
    wire e_start = alive && sp[1];
    wire e_k = alive && sp[2] && s_kc < s_g;
    wire e_v = alive && sp[4] && s_vc < s_g;
    wire e_out = alive && sp[6];
    wire e_fire = e_out && out_ready;
    // the unit's state the schedule expects (ergo_attention's st_t: 0 S_SCRUB, 1 S_IDLE, 2 S_QK, 3 S_EXP, 4 S_SUM,
    // 5 S_RECIP, 6 S_PV, 7 S_FIN, 8 S_OUT); in phase 3 the timer runs from G + 65 + log2(AP) down to 1, in phase 5 from
    // 14 + 2 log2(AP) down to 1
    wire [3:0] e_st = sp[0] ? 4'd0 : sp[1] ? 4'd1 : sp[2] ? 4'd2 :
                      sp[3] ? (s_tm > TW'(s_g) + TW'(44 + LP) ? 4'd2 : s_tm > TW'(30 + LP) ? 4'd3 : s_tm > TW'(28) ? 4'd4 : 4'd5) :
                      sp[4] ? 4'd6 : sp[5] ? (s_tm > TW'(5) ? 4'd6 : 4'd7) : 4'd8;
    wire len_bad = length == 21'd0 || 32'(length) > 32'(MAXCTX);
    wire [GW-1:0] g_new = GW'((32'(length) + 32'(AP) - 1) >> LP);
    assign ph_bad = on && (start_ready != e_start || k_ready != e_k || v_ready != e_v || out_valid != e_out || out_fire != e_fire ||
                           (alive && phase != e_st) ||
                           !(sp == 7'b0000001 || sp == 7'b0000010 || sp == 7'b0000100 || sp == 7'b0001000 || sp == 7'b0010000 ||
                             sp == 7'b0100000 || sp == 7'b1000000));
    assign dl_bad = on && dl_on && dl == 32'd0;
    assign out_ok = e_out;
    always_ff @(posedge clk) begin
        if (!alive) begin
            sp <= 7'b0000001; s_g <= '0; s_kc <= '0; s_vc <= '0; s_tm <= '0; dl_on <= 1'b0; dl <= '0;
        end else begin
            if (sp[0] && &erase_done) sp <= 7'b0000010;
            if (sp[1] && start_valid) begin
                s_g <= g_new; s_kc <= '0; s_vc <= '0;
                sp <= len_bad ? 7'b1000000 : 7'b0000100;
            end
            if (sp[2] && k_valid && e_k) begin
                s_kc <= s_kc + 1'b1;
                if (s_kc + 1'b1 == s_g) begin sp <= 7'b0001000; s_tm <= TW'(D1) + TW'(s_g); end
            end
            if (sp[3]) begin if (s_tm == TW'(1)) sp <= 7'b0010000; else s_tm <= s_tm - 1'b1; end
            if (sp[4] && v_valid && e_v) begin
                s_vc <= s_vc + 1'b1;
                if (s_vc + 1'b1 == s_g) begin sp <= 7'b0100000; s_tm <= TW'(D2); end
            end
            if (sp[5]) begin if (s_tm == TW'(1)) sp <= 7'b1000000; else s_tm <= s_tm - 1'b1; end
            if (sp[6] && out_ready) sp <= 7'b0000010;
            // the deadline: set at the run's start, counted every clock, ended only by the path's output handshake
            if (sp[1] && start_valid) begin dl_on <= 1'b1; dl <= RUN_BASE + RUN_PER_G * 32'(g_new); end
            else if (out_fire) dl_on <= 1'b0;
            else if (dl_on && dl != 32'd0) dl <= dl - 1'b1;
        end
    end
endmodule

// ergo_kv_port_rail_a, ergo_kv_port_rail_n: the output's valid as two rails up to and across the K/V path's port
// (edit R12). Rail a is ao_valid (1 = an output), rail n is ao_valid_n (0 = an output); each is computed in its own
// kept instance from its own valid flop (ao_v_a, ao_v_n) and its own compare of the output's label with the oldest
// request's. The consumer (ergo_vec) must take an output only when ao_valid && !ao_valid_n, and treat
// ao_valid == ao_valid_n as a fault; the K/V path reads both port nets back and faults on that too.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_port_rail_a (input logic v, input logic have, input logic [35:0] head, input logic [35:0] label, output logic valid);
    assign valid = v & have & (head == label);
endmodule

(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_port_rail_n (input logic v_n, input logic have, input logic [35:0] head, input logic [35:0] label, output logic valid_n);
    assign valid_n = v_n | ~have | (|(head ^ label));
endmodule

// R14. The phase schedule sees accepted groups, but an upset of
// issued can change the internal score/exp address without moving a handshake.
// Use separate inverted registers with their own next-state logic. A mismatch must hit the
// sticky K/V fault even if the original count is overwritten at this edge.
// This checks control storage. Both machines use the same clock and events.
(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_attn_guard #(
    parameter int P = 16,
    parameter int MAXCTX = 131072,
    localparam int GW = $clog2(MAXCTX / P + 1)
)(
    input logic clk, alive, erased, start_valid,
    input logic [20:0] length,
    input logic k_take, qk_out, ex_out, sum_done, recip_done, v_take, acc_v, out_ready,
    input logic [3:0] phase,
    input logic [20:0] n,
    input logic [GW-1:0] G, issued, landed,
    input logic [2:0] fin_cnt,
    output logic bad
);
    // Preserve the standalone R14 interface and the length observation.
    wire [20:0] n_n;
    wire [3:0] unused_phase_n;
    ergo_kv_attn_guard_state #(.P(P), .MAXCTX(MAXCTX)) state_check (.length_n(n_n), .phase_n(unused_phase_n), .*);
endmodule

(* keep_hierarchy = "yes", dont_touch = "true" *)
module ergo_kv_attn_guard_state #(
    parameter int P = 16,
    parameter int MAXCTX = 131072,
    localparam int GW = $clog2(MAXCTX / P + 1)
)(
    input logic clk, alive, erased, start_valid,
    input logic [20:0] length,
    input logic k_take, qk_out, ex_out, sum_done, recip_done, v_take, acc_v, out_ready,
    input logic [3:0] phase,
    input logic [20:0] n,
    input logic [GW-1:0] G, issued, landed,
    input logic [2:0] fin_cnt,
    output logic bad,
    output logic [20:0] length_n,
    output logic [3:0] phase_n
);
    typedef enum logic [3:0] {S_SCRUB, S_IDLE, S_QK, S_EXP, S_SUM, S_RECIP, S_PV, S_FIN, S_OUT} st_t;
    (* keep = "true", dont_touch = "true" *) logic [3:0] st_n;
    (* keep = "true", dont_touch = "true" *) logic [20:0] n_n;
    (* keep = "true", dont_touch = "true" *) logic [GW-1:0] g_n, issued_n, landed_n;
    (* keep = "true", dont_touch = "true" *) logic [2:0] fin_cnt_n;

    assign length_n = n_n;
    assign phase_n = st_n;
    assign bad = alive && (phase != ~st_n || G != ~g_n || n != ~n_n || issued != ~issued_n ||
                           landed != ~landed_n || fin_cnt != ~fin_cnt_n ||
                           (phase == S_FIN && (landed != G || issued != G)));
    always_ff @(posedge clk) begin
        if (!alive) begin
            st_n <= ~S_SCRUB;
            n_n <= '1;
            g_n <= '1;
            issued_n <= '1;
            landed_n <= '1;
            fin_cnt_n <= '1;
        end else case (~st_n)
            S_SCRUB: if (erased) st_n <= ~S_IDLE;
            S_IDLE: if (start_valid) begin
                n_n <= ~length;
                g_n <= ~GW'((32'(length) + P - 1) / P);
                issued_n <= '1;
                landed_n <= '1;
                st_n <= (length == 0 || 32'(length) > MAXCTX) ? ~S_OUT : ~S_QK;
            end
            S_QK, S_EXP: begin
                if ((~st_n == S_QK) ? k_take : issued_n > g_n)
                    issued_n <= issued_n - 1'b1;
                if ((~st_n == S_QK) ? qk_out : ex_out) begin
                    if (landed_n - 1'b1 == g_n) begin
                        st_n <= (~st_n == S_QK) ? ~S_EXP : ~S_SUM;
                        issued_n <= '1;
                        landed_n <= '1;
                    end else landed_n <= landed_n - 1'b1;
                end
            end
            S_SUM: if (sum_done) st_n <= ~S_RECIP;
            S_RECIP: if (recip_done) st_n <= ~S_PV;
            S_PV: begin
                if (v_take) issued_n <= issued_n - 1'b1;
                if (acc_v) begin
                    landed_n <= landed_n - 1'b1;
                    if (landed_n - 1'b1 == g_n) begin
                        st_n <= ~S_FIN;
                        fin_cnt_n <= '1;
                    end
                end
            end
            S_FIN: begin
                fin_cnt_n <= fin_cnt_n - 1'b1;
                if (fin_cnt_n == ~3'd4) st_n <= ~S_OUT;
            end
            S_OUT: if (out_ready) st_n <= ~S_IDLE;
            default: st_n <= ~S_SCRUB;
        endcase
    end
endmodule
