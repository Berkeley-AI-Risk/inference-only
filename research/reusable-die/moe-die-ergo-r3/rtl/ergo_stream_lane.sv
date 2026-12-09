// ergo_stream_lane, revision 3 (revision 3). Changes against revision 2 (below):
//   a. MAC. ergo_lane_mac replaces revision 1's moe_lane_mac. New ports: kind (3 bits, replaces int8_mode),
//      blk_mode, int_lsb, bf_lsb, x (was act), xe, xetok, bad_weight; walk_kind is 3 bits (DESIGN.md section 5:
//      0 INT8, 1 FP4, 2 data, 3 K/V record, 4 INT16, 5 BF16). ACC_BITS defaults to 48.
//   b. K/V record regions (walk_kind == 3) are a plain pass-through: no tag beat, no fold, no check, no MAC.
//      ergo_kv_open verifies the records downstream. A record beat is released VERIFY_LAT clocks after it
//      arrives, the page check's latency, so that the ring releases in arrival order (a page that arrived
//      earlier is released, or has faulted the lane, before any later beat). Nothing in a record beat can raise
//      this lane's fault. Revision 2's item 2 below (the harness fold per 5-beat record) is gone.
//   c. No divider and no modulo in the request and receive paths (review of the design review, A3): see the issue side.
//      The tag request of a weight region comes one clock later than in revision 2.
//   NOT in this file: the opener lane's item c (responses tied to requests, valid tests on the queues, a typed
//   ring; die-top review H-T1, M-T1, M-T2). This lane is the test harness's stand-in (the fold is no security
//   control); an unrequested beat can still shift its queues.
//
// ergo_stream_lane: revision 2 of moe_stream_lane (revision 2).
// Copied from ../moe-die-ergo/rtl/moe_stream_lane.sv (earlier RTL). Two changes:
//   1. head_beat: the released beat at the read pointer is an output, so the die top can hand K/V and
//      embedding beats to the attention unit and the residual store.
//   2. K/V record regions (walk_kind == 3). A K or V row is a 5-beat record (256 B of BF16 + a 64 B
//      tag/nonce share, the memory architecture D9), checked per record, not per weight page: no tag beats are issued for
//      such a region, and each record's 5 beats are released VERIFY_LAT clocks after its last beat if
//      its check passes. The check is the harness fold (beat 4's low 128 bits = XOR fold of beats
//      0-3), standing in for the K/V record opener as the page fold stands in for the page opener.
//      This lets each user's K/V be its own region without padding it to 34-beat pages. The receive
//      side follows region boundaries with a queue of the regions it has issued (kind, length).
// Everything else (ring, page fold check, verify-before-release, D6 consume check, MAC) is unchanged.
//
// moe_stream_lane: one HBM3E pseudo-channel's share of the Ergo MoE die (the first revision, the design team).
//
// Derived from the memory architecture's hbm_stream_lane.sv (copied/hbm_stream_lane.sv, commit earlier RTL). What changed:
//   1. Issue. the memory architecture's lane streams one fixed sequence of beats. Here the lane walks a list of regions
//      (descriptors) that the die's expert sequencer appends to: the layer's fixed regions (attention,
//      router, shared expert) at once, and the routed experts' regions only when the router has decided.
//      A region is a whole number of pages at an arbitrary beat address. The lane still issues as far
//      ahead as its ring allows, but never past the last appended region (desc_count).
//   2. Tags. One tag beat precedes every group of up to 4 pages of a region (a region's last group may
//      be short); the tag request address carries the group's first page and its page count.
//   3. MAC. moe_lane_mac (FP4 or INT8 rows, scale beats) replaces the 64 int8 x int16 MACs.
// Unchanged: the ring, the page fold check and its release latency, verify-before-release, and the
// D6 per-lane consume check (a consume strobe without a released beat faults and masks the MAC).
//
// THE TAG CHECK IS the memory architecture's HARNESS INTEGRITY FOLD, NOT CRYPTOGRAPHY (the memory architecture item 2 measured the real
// AES-256-GCM opener in the same position: no added clocks in steady state).
module ergo_stream_lane #(
    parameter int BUF_BEATS   = 2048,
    parameter int PAGE_BEATS  = 68,       // 4,352 B: an FP4 expert region per lane is exactly 4 pages (revision 3 C1: 34 had 1.5% opener margin)
    parameter int VERIFY_LAT  = 40,
    parameter int ACC_BITS    = 48,
    parameter bit HAS_INT8    = 1,        // r3: ergo_lane_mac's build options, passed through
    parameter bit HAS_INT16   = 1,
    parameter bit HAS_BLK     = 1,
    parameter bit HAS_BF16    = 1,
    parameter int BF_FORM     = 2,        // r3: BF16 rounding form of the MAC: 0 floor, 1 rhu, 2 rhu2 (DESIGN.md section 3)
    parameter logic [31:0] IDX0 = 0       // test only: reset value of the region index
)(
    input  logic clk, rst_n, go,
    // region list (die-level table, read combinationally at this lane's walk index)
    input  logic [31:0]   desc_count,     // regions appended so far
    output logic [31:0]   walk_idx,
    input  logic [31:0]   walk_base, walk_beats,
    input  logic [2:0]    walk_kind,      // r3: region kind (DESIGN.md section 5); 3 = K/V record region (pass-through)
    // pseudo-channel
    output logic        req_valid,
    output logic        req_tag,
    output logic [31:0] req_addr,         // payload: beat address; tag: {first page (beat addr / PAGE_BEATS), pages - 1 (2 bits)}
    input  logic        rsp_valid,
    input  logic        rsp_tag,
    input  logic [511:0] rsp_data,
    // lockstep consumer
    output logic        beat_avail,
    output logic [511:0] head_beat,       // r2: the released beat at the read pointer
    input  logic        consume,          // advance the read pointer
    input  logic        mac_en,           // multiply the beat at the read pointer (group 0's pass)
    input  logic        is_scale, first, last,
    input  logic [2:0]  kind,             // r3: region kind of the beat at the read pointer (0 INT8, 1 FP4, 4 INT16, 5 BF16 are MAC kinds)
    input  logic        blk_mode,         // r3: 1 = one activation exponent per 32-element block (xe), 0 = per token
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic signed [5:0] int_lsb,    // r3: INT8/INT16 rows: accumulator LSB in code x weight units
    input  logic signed [10:0] bf_lsb,    // r3: BF16 rows: region bound MSB - ACC_BITS (fx_bf16 header "mat")
    input  logic [2047:0] x,              // r3 (was act): 128 int16 activation codes, code i in x[16i +: 16]
    input  logic [31:0] xe,               // r3: BF16 exponent fields of the beat's activation blocks, block b in xe[8b +: 8]
    input  logic [7:0]  xetok,            // r3: the token's largest block exponent field
    output logic        row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8,
    output logic        bad_weight,       // r3: sticky until reset: a BF16 MAC beat held an Inf/NaN weight (exponent field 255). Not part of `fault`.
    output logic [31:0] occupancy,
    output logic        fault,
    output logic        fault_rx           // observation: the page check failed (else: a consume without a beat)
);
    localparam int AW = $clog2(BUF_BEATS);
    logic rx_fault, consume_bad;

    // ---------------- issue side: walk the regions ----------------
    logic [31:0] off;             // beat offset in the current region
    logic        tag_sent;        // the tag beat of the current group is out
    logic [31:0] issued, consumed;
    // r3 (review of the design review, A3): no divider and no modulo in the request path. The offset in the tag group and the
    // group's page offset in the region are counters; the pages left are compared with constants; the one division
    // by PAGE_BEATS that remains, walk_base / PAGE_BEATS, is a multiplication by a constant (exact for every 32-bit
    // base: DM = floor(2^DK / PAGE_BEATS) + 1, DK = 32 + clog2(PAGE_BEATS)) into a register, one clock after the
    // region comes to the head of the walk. Only a tag request waits for it, so a weight region's first request
    // is one clock later than in revision 2; nothing else changes.
    localparam int GB = $clog2(4 * PAGE_BEATS);
    localparam int DK = 32 + $clog2(PAGE_BEATS);
    localparam logic [63:0] DM = (64'd1 << DK) / 64'(PAGE_BEATS) + 64'd1;
    logic [GB-1:0] goff;          // beat offset in the current tag group, 0 .. 4 PAGE_BEATS - 1
    logic [31:0]   gpage;         // page offset of the current tag group in the region
    logic [31:0]   bp_q;          // walk_base / PAGE_BEATS of the region at walk_idx, valid when bp_ok
    logic          bp_ok;
    /* verilator lint_off UNUSEDSIGNAL */
    wire  [95:0] bp_prod = 96'(walk_base) * 96'(DM);
    /* verilator lint_on UNUSEDSIGNAL */
    wire         at_group = goff == '0;
    wire  [31:0] beats_left = walk_beats - off;
    // min(4, pages left) - 1; a region shorter than a page gives 3, as revision 2's 2'(0 - 1) did (weight regions are whole pages)
    wire  [1:0]  gpages_m1 = beats_left >= 32'(4 * PAGE_BEATS) ? 2'd3 : beats_left >= 32'(3 * PAGE_BEATS) ? 2'd2
                           : beats_left >= 32'(2 * PAGE_BEATS) ? 2'd1 : beats_left >= 32'(PAGE_BEATS) ? 2'd0 : 2'd3;
    wire         have = walk_idx != desc_count;     // the index wraps: equality, not order (review of the design review, D6)
    wire         room = (issued - consumed) < BUF_BEATS;
    wire         is_rec = walk_kind == 3'd3;
    wire         need_tag = at_group && !tag_sent && !is_rec;
    // group sizes, in tag order, for the receive side
    logic [2:0]  gq [0:127];
    logic [6:0]  gq_w, gq_r;
    /* verilator lint_off UNUSEDSIGNAL */
    wire  [31:0] first_page = bp_q + gpage;       // = (walk_base + off) / PAGE_BEATS at a group start (30 bits go into req_addr)
    /* verilator lint_on UNUSEDSIGNAL */
    assign req_valid = rst_n && go && have && (need_tag ? bp_ok : room);
    assign req_tag   = need_tag;
    assign req_addr  = need_tag ? {30'(first_page), gpages_m1} : walk_base + off;
    assign occupancy = issued - consumed;
    // r2: regions in issue order, for the receive side
    logic [31:0] rq_beats [0:127];
    logic        rq_rec   [0:127];
    logic [6:0]  rq_w, rq_r;
    always_ff @(posedge clk) begin
        if (!rst_n) rq_w <= 0;
        else if (req_valid && !need_tag && off == 0) begin rq_beats[rq_w] <= walk_beats; rq_rec[rq_w] <= is_rec; rq_w <= rq_w + 1; end
    end
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            walk_idx <= IDX0; off <= 0; tag_sent <= 0; issued <= 0; gq_w <= 0;
            goff <= '0; gpage <= 0; bp_ok <= 0;
        end else begin
          if (have && !bp_ok) begin bp_q <= 32'(bp_prod >> DK); bp_ok <= 1; end
          if (req_valid) begin
            if (need_tag) begin
                tag_sent <= 1;
                gq[gq_w] <= 3'(gpages_m1) + 3'd1; gq_w <= gq_w + 1;
            end else begin
                issued <= issued + 1;
                if (off + 1 == walk_beats) begin
                    off <= 0; walk_idx <= walk_idx + 1; tag_sent <= 0; goff <= '0; gpage <= 0; bp_ok <= 0;
                end else begin
                    off <= off + 1;
                    if (goff == GB'(4 * PAGE_BEATS - 1)) begin goff <= '0; gpage <= gpage + 32'd4; tag_sent <= 0; end
                    else goff <= goff + 1'b1;
                end
            end
          end
        end
    end

    // ---------------- receive side: fold check per page (as the memory architecture), tags from a queue ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [127:0] tagq [0:31];
    logic [4:0]   tq_w, tq_r;
    logic [31:0]  written, released;
    logic [127:0] fold;
    wire [127:0] beat_fold = rsp_data[127:0] ^ rsp_data[255:128] ^ rsp_data[383:256] ^ rsp_data[511:384];
    localparam int PBW = $clog2(PAGE_BEATS);
    logic [PBW-1:0] rx_pb;                  // r3 (A3): beat in the page being received (was rx_off % PAGE_BEATS)
    wire page_end = rsp_valid && !rsp_tag && !rq_rec[rq_r] && (rx_pb == PBW'(PAGE_BEATS - 1));
    wire tag_ready = tq_w != tq_r;
    wire page_bad = page_end && (!tag_ready || ((fold ^ beat_fold) != tagq[tq_r]));
    logic [VERIFY_LAT-1:0] verify_pipe;
    logic [VERIFY_LAT-1:0] verify_rec;      // r3: one bit per K/V record beat, released VERIFY_LAT clocks after it arrives
    logic [31:0] rx_off;                    // r2: beat offset in the region being received
    wire rx_rec = rq_rec[rq_r];
    wire rec_beat = rsp_valid && !rsp_tag && rx_rec;
    always_ff @(posedge clk) begin
        if (!rst_n) begin rx_off <= 0; rq_r <= 0; verify_rec <= '0; rx_pb <= '0; end
        else begin
            if (rsp_valid && !rsp_tag) begin
                if (rx_off + 1 == rq_beats[rq_r]) begin rx_off <= 0; rq_r <= rq_r + 1; rx_pb <= '0; end
                else begin rx_off <= rx_off + 1; rx_pb <= (rx_pb == PBW'(PAGE_BEATS - 1)) ? '0 : rx_pb + 1'b1; end
            end
            verify_rec <= {verify_rec[VERIFY_LAT-2:0], rec_beat};
        end
    end
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            written <= 0; fold <= '0; verify_pipe <= '0; released <= 0; rx_fault <= 0; tq_w <= 0; tq_r <= 0; gq_r <= 0;
        end else begin
            if (rsp_valid && rsp_tag) begin
                for (int p = 0; p < 4; p++) if (p < int'(gq[gq_r])) tagq[5'(tq_w + 5'(p))] <= rsp_data[128*p +: 128];
                tq_w <= tq_w + 5'(gq[gq_r]);
                gq_r <= gq_r + 1;
            end
            if (rsp_valid && !rsp_tag) begin
                ring[AW'(written)] <= rsp_data;
                written <= written + 1;
                if (!rx_rec) fold <= page_end ? '0 : (fold ^ beat_fold);
                if (page_end) tq_r <= tq_r + 1;
            end
            if (page_bad) rx_fault <= 1;
            verify_pipe <= {verify_pipe[VERIFY_LAT-2:0], page_end && !page_bad};
            released <= released + (verify_pipe[VERIFY_LAT-1] ? PAGE_BEATS : 0) + (verify_rec[VERIFY_LAT-1] ? 1 : 0);
        end
    end

    // ---------------- MAC side ----------------
    assign beat_avail = !fault && (released != consumed);
    assign head_beat = ring[AW'(consumed)];
    always_ff @(posedge clk)
        if (!rst_n) consume_bad <= 0;
        else if ((consume || mac_en) && !beat_avail) consume_bad <= 1;
    assign fault = rx_fault || consume_bad;
    assign fault_rx = rx_fault;
    always_ff @(posedge clk)
        if (!rst_n) consumed <= 0;
        else if (consume && beat_avail) consumed <= consumed + 1;
    // r3: ergo_lane_mac (FP4 / INT8 / INT16 / BF16, per-token or per-block activation scales). The MAC runs only on
    // beats of a MAC kind; data (2) and K/V record (3) beats pass to head_beat and are never multiplied.
    wire [1:0] mac_fmt  = kind == 3'd1 ? 2'd0 : kind == 3'd0 ? 2'd1 : kind == 3'd4 ? 2'd2 : 2'd3;
    wire       mac_kind = kind == 3'd0 || kind == 3'd1 || kind == 3'd4 || kind == 3'd5;
    logic      mac_bad;
    ergo_lane_mac #(.ACC_BITS(ACC_BITS), .HAS_INT8(HAS_INT8), .HAS_INT16(HAS_INT16), .HAS_BLK(HAS_BLK), .HAS_BF16(HAS_BF16),
                    .BF_FORM(BF_FORM)) mac (.clk, .rst_n(rst_n), .en(mac_en && beat_avail && mac_kind), .is_scale, .first, .last,
        .fmt(mac_fmt), .blk_mode, .beat_idx, .cmw, .int_lsb, .bf_lsb, .w(ring[AW'(consumed)]), .x, .xe, .xetok,
        .row_valid, .row_sum, .row_lsb8, .bad_weight(mac_bad));
    always_ff @(posedge clk)
        if (!rst_n) bad_weight <= 0;
        else if (mac_bad) bad_weight <= 1;
endmodule
