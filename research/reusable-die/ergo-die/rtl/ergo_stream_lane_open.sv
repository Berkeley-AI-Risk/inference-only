// ergo_stream_lane_open. The parts:
//   a. MAC. ergo_lane_mac, with the ports kind,
//      blk_mode, int_lsb, bf_lsb, x, xe, xetok, bad_weight; walk_kind is 3 bits (DESIGN.md section 5:
//      0 INT8, 1 FP4, 2 data, 3 K/V record, 4 INT16, 5 BF16). ACC_BITS defaults to 48.
//   b. K/V record regions (walk_kind == 3) are a plain pass-through: no tag beat, no fold, no check, no MAC.
//      ergo_kv_open verifies the records downstream. A record beat is written to the ring only when no page is
//      in the opener (item 4 below), so every earlier page has been released or has faulted the lane; the
//      beat is released as it is written. Nothing in a record beat can raise this lane's fault (the queue
//      overflow check and the D6 consume check are about the lane's own flow control, for every kind).
//      VERIFY_LAT isn't used here (it is a parameter of ergo_stream_lane too).
//   c. Responses are tied to requests so that an unrequested or
//      misplaced beat cannot shift a queue:
//        c1. Every request leaves its kind (tag or data) in a queue (ek). Requests are answered in order, so a
//            response must be of the kind at the head of that queue. A response with no request outstanding, or
//            of the other kind, is a lane fault and is not queued (rsp_unsol, rsp_miskind). A response must come
//            at least one clock after its request. Responses that arrive during reset or wipe are dropped, as
//            before; one that arrives after the wipe meets an empty queue and faults.
//        c2. Every queue has a valid test on its read side and a full test on its write side, from pointers one
//            bit wider than the index (group queue gq, region queue rq, tag store). The pointers are reset by
//            reset and wipe, so an entry written in an earlier session is never read: the arrays themselves need
//            no clearing. A tag beat at the head with no group outstanding (tag_orphan), a data beat at the head
//            with no region outstanding (data_orphan), a tag beat that does not fit the tag store (tag_over), and
//            a request that does not fit its queue (gq_over, rq_over, ek_over) are lane faults. With c1 in place
//            none of these can be reached from rsp_*: they are a second line.
//        c3. The region queue holds the region's kind (3 bits) and the ring holds the kind of every beat (rkind).
//            The consumer's `kind` must equal the kind of the beat at the read pointer on every consume and every
//            mac_en; if not, the MAC does not take the beat and the lane faults (kind_bad). So `kind` must be the
//            region kind for data (2) and K/V record (3) beats too, not only for MAC beats.
//      All of these are in `fault` and `fault_rx` (kind_bad: `fault` only, with the D6 consume check). The ports
//      did not change.
//   d. No divider and no modulo in the request path: see the issue side. The tag request
//      of a weight region comes one clock after the first request could go.
//
// ergo_stream_lane_open: ergo_stream_lane with the real weight-page opener.
//
// Copied from rtl/ergo_stream_lane.sv. The issue side, the K/V record check
// (still the harness fold, standing in for the K/V record opener), the D6 consume check and the MAC are that file's.
// The ports are ergo_stream_lane's plus the opener's key and session inputs, the page number base, the zeroize
// sweep (wipe in, erase_done out) and one observation output. What changed:
//
//   1. Weight pages are opened by ergo_page_open: the hardened set's qwen_weight_page_open (AES-256-GCM, 4 AES
//      lanes, G1-G4 hardening, MODEL and LAYOUT as build-time parameters, PAGE_COUNT bound) with only the page
//      length made a parameter (rtl/ergo_page_open.diff). It stands where ergo_stream_lane has its page fold check. The structure follows
//      the hardened set's HBM lane receiver (receive queue, tag store, one opener, plaintext into the ring, release on the
//      page's last word), with two differences:
//        a. Tags are a queue, as in ergo_stream_lane: a tag beat carries the tags of 1-4 pages (a region's last
//           group may be short), and the issue side records each group's first page number and page count.
//        b. VERIFY_BUFFER selects the opener's arm. 1 (the hardened die's choice): words leave the
//           opener as they are decrypted and only the page's last word waits for the tag; the ring holds them
//           unreleased until that word is written. 0 (the opener's quarantine arm): the whole page's ciphertext
//           is authenticated before any word is decrypted; the ring only ever holds verified plaintext.
//   2. Page numbers. The opener's page number (in the GCM IV and the AAD) is page_base + the page's index in
//      this lane's address space. The die top must make page_base unique per (die rank, lane) (CONTROLS.md
//      section 3): two lanes or two dies must never open pages under the same number with one key.
//   3. Flow control. The pseudo-channel cannot be back-pressured, and the opener takes at most one beat per
//      clock and pauses between pages. The issue side keeps (requests issued - beats taken from the queue)
//      below RXQ, so the receive queue cannot overflow (overflow is still checked and is a lane fault).
//   4. Records and pages share the ring in arrival order. A K/V record beat is written only when no page is
//      in the opener, and a page starts only when no record is waiting for its release.
//   5. Zeroize. qwen_zeroize_sweep_checked (hardened tree, unchanged) writes zeros over the ring while `wipe`
//      is high and reports its two erase-complete lines; `wipe` also clears the lane's pointers. The opener's
//      own state is erased by its session_n (asynchronous clear, hardened behaviour).
//   6. Fault. Lane fault = queue overflow, an opener fault (latched here: the opener drops its own fault when
//      its session ends), or the D6 consume check. Also
//      the checks of item c above.
module ergo_stream_lane_open #(
    parameter int BUF_BEATS   = 2048,
    parameter int PAGE_BEATS  = 68,       // 4,352 B: an FP4 expert region per lane is exactly 4 pages
    /* verilator lint_off UNUSEDPARAM */
    parameter int VERIFY_LAT  = 40,       // unused (K/V record beats are released as they are written)
    /* verilator lint_on UNUSEDPARAM */
    parameter int ACC_BITS    = 48,
    parameter bit HAS_INT8    = 1,        // ergo_lane_mac's build options, passed through
    parameter bit HAS_INT16   = 1,
    parameter bit HAS_BLK     = 1,
    parameter bit HAS_BF16    = 1,
    parameter int BF_FORM     = 2,        // BF16 rounding form of the MAC: 0 floor, 1 rhu, 2 rhu2 (DESIGN.md section 3)
    parameter int RXQ         = 128,      // receive queue (beats): at least rate x latency (0.586 x 120 = 70) plus slack
    parameter bit VERIFY_BUFFER = 1,      // opener arm (see 1b)
    parameter int ZEROIZE_CLOCKS = 8194,  // the die's erase hold; bounds the ring sweep
    // Unbound until the build supplies the Ergo model and layout commitments.
    parameter logic [255:0] MODEL  = 256'b0,
    parameter logic [255:0] LAYOUT = 256'b0,
    parameter int unsigned PAGE_COUNT = 32'hFFFF_FFFF,
    // 1 = a weight page is released only when its tag has verified AND the die's page check
    // (rtl/ergo_page_audit.sv, ergo_page_check) has granted it against the admitted roots. 0 = the tag alone, as
    // before, clock for clock: a lane on its own has no checker, so 0 is the default HERE; ergo_die sets 1.
    parameter bit ROOT_CHECK = 0
)(
    input  logic clk, rst_n, go,
    // region list (die-level table, read combinationally at this lane's walk index)
    input  logic [31:0]   desc_count,
    output logic [31:0]   walk_idx,
    // High in a clock in which walk_idx steps to walk_idx + 1 (the region's last request).
    // ergo_die keeps the table entries at walk_idx and walk_idx + 1 in registers with it (ergo_walk_read), so
    // walk_base, walk_beats and walk_kind come from registers.
    output logic          walk_adv,
    input  logic [31:0]   walk_base, walk_beats,
    input  logic [2:0]    walk_kind,      // region kind (DESIGN.md section 5); 3 = K/V record region (pass-through)
    // pseudo-channel
    output logic        req_valid,
    output logic        req_tag,
    output logic [31:0] req_addr,
    input  logic        rsp_valid,
    input  logic        rsp_tag,
    input  logic [511:0] rsp_data,
    // lockstep consumer
    output logic        beat_avail,
    output logic [511:0] head_beat,
    input  logic        consume,
    input  logic        mac_en,
    input  logic        is_scale, first, last,
    input  logic [2:0]  kind,             // region kind of the beat at the read pointer (0 INT8, 1 FP4, 4 INT16, 5 BF16 are MAC kinds)
    input  logic        blk_mode,         // 1 = one activation exponent per 32-element block (xe), 0 = per token
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic signed [5:0] int_lsb,    // INT8/INT16 rows: accumulator LSB in code x weight units
    input  logic signed [10:0] bf_lsb,    // BF16 rows: region bound MSB - ACC_BITS (fx_bf16 header "mat")
    input  logic [2047:0] x,              // 128 int16 activation codes, code i in x[16i +: 16]
    input  logic [31:0] xe,               // BF16 exponent fields of the beat's activation blocks, block b in xe[8b +: 8]
    input  logic [7:0]  xetok,            // the token's largest block exponent field
    output logic        row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8,
    output logic        bad_weight,       // sticky until reset: a BF16 MAC beat held an Inf/NaN weight (exponent field 255). Not part of `fault`.
    output logic [31:0] occupancy,
    output logic        fault,
    output logic        fault_rx,
    // controls (ergo_controls)
    input  logic        session_n,        // opener session: ergo_controls lane_session_n
    input  logic        key_valid,        // ergo_controls lane_key_valid (the weight-key gate's take)
    output logic        key_ready,        // to ergo_controls lane_key_ready (all lanes ANDed)
    input  logic [255:0] private_key,     // ergo_controls lane_key
    input  logic [31:0] page_base,        // unique per (rank, lane); see 2
    input  logic        wipe,             // ergo_controls zeroize
    output logic [1:0]  erase_done,       // ring sweep complete (two independent lines)
    output logic        open_fault,       // observation: the opener faulted (tag, MODEL, LAYOUT, page number, ...)
    // the page check, ROOT_CHECK = 1 (outputs are 0 and inputs unused when it is 0): the opened beats to the page check,
    // its permission to start a page (a free hash slot) and its grants, one per page in page order.
    output logic        rc_start,         // a page is given to the opener this clock
    output logic        rc_plain_valid,   // an opened beat (before its page's tag is verified: it is only hashed)
    output logic        rc_plain_first,   // it is its page's beat 0
    output logic [511:0] rc_plain_data,
    output logic [31:0] rc_plain_page,    // the page number the opener bound into the IV and AAD
    input  logic        rc_room,
    input  logic        rc_grant
);
    localparam int AW = $clog2(BUF_BEATS);
    localparam int QW = $clog2(RXQ);
    localparam int PB = $clog2(PAGE_BEATS);
    wire lrst = rst_n && !wipe;           // functional reset: reset or zeroize
    logic rx_fault, consume_bad, kind_bad, iq_fault, rc_bad;

    // ---------------- issue side: walk the regions (ergo_stream_lane, plus the queue credit and page numbers) ----------------
    logic [31:0] off;
    // off + 1 in a register: it steps from its own value whenever off changes (to 1 when off goes to 0), so it
    // equals off + 1 in every clock after the first with lrst low, and the region-end compare reads registers only.
    // In synthesis the 32-bit off + 1 can map as a ripple in front of that compare.
    logic [31:0] off_p1_q;
    logic        tag_sent;
    logic [31:0] issued, consumed;
    logic [31:0] reqs, pops;              // 3: every request (tag or payload) and every queue pop
    // no divider and no modulo in the request path. The offset in the tag group and the
    // group's page offset in the region are counters; the pages left are compared with constants; the one division
    // by PAGE_BEATS that remains, walk_base / PAGE_BEATS, is a multiplication by a constant (exact for every 32-bit
    // base: DM = floor(2^DK / PAGE_BEATS) + 1, DK = 32 + clog2(PAGE_BEATS)) into a register, one clock after the
    // region comes to the head of the walk. Only a tag request waits for it, so a weight region's first request
    // is one clock after the first request could go.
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
    // min(4, pages left) - 1; a region shorter than a page gives 3 (weight regions are whole pages)
    wire  [1:0]  gpages_m1 = beats_left >= 32'(4 * PAGE_BEATS) ? 2'd3 : beats_left >= 32'(3 * PAGE_BEATS) ? 2'd2
                           : beats_left >= 32'(2 * PAGE_BEATS) ? 2'd1 : beats_left >= 32'(PAGE_BEATS) ? 2'd0 : 2'd3;
    wire         have = walk_idx != desc_count;     // the index wraps: equality, not order
    wire         room = (issued - consumed) < BUF_BEATS;
    wire         credit = (reqs - pops) < RXQ;
    wire         is_rec = walk_kind == 3'd3;
    wire         need_tag = at_group && !tag_sent && !is_rec;
    wire  [31:0] first_page = bp_q + gpage;       // = (walk_base + off) / PAGE_BEATS at a group start
    logic [2:0]  gq [0:127];
    logic [31:0] gq_page [0:127];
    logic [7:0]  gq_w, gq_r;              // c2: one bit wider than the index; entries gq_r .. gq_w - 1 are valid
    wire         gq_empty = gq_w == gq_r;
    wire         gq_full  = (gq_w - gq_r) == 8'd128;
    assign req_valid = lrst && go && have && credit && (need_tag ? bp_ok : room);
    assign req_tag   = need_tag;
    assign req_addr  = need_tag ? {30'(first_page), gpages_m1} : walk_base + off;
    assign occupancy = issued - consumed;
    logic [31:0] rq_beats [0:127];
    logic [2:0]  rq_kind  [0:127];        // c3: the region's kind (was: one bit, record or not)
    logic [7:0]  rq_w, rq_r;              // c2: entries rq_r .. rq_w - 1 are valid
    wire         rq_full = (rq_w - rq_r) == 8'd128;
    // c1: the kind (1 = tag) of every request not yet answered, in request order. At most RXQ requests are
    // outstanding (the credit above counts them until their beat leaves the receive queue).
    logic        ek [0:RXQ-1];
    logic [QW:0] ek_w, ek_r;
    wire         ek_empty = ek_w == ek_r;
    wire         ek_full  = (ek_w - ek_r) == (QW+1)'(RXQ);
    wire         new_region = req_valid && !need_tag && off == 0;
    // The incrementers of walk_idx, issued, reqs and off_p1_q are kept
    // wires. In synthesis
    // abc treats a kept wire as a port and cannot fold a late select into its carry chain (it mapped off -> gpage's
    // +4 as a ripple behind the region-end select). gpage's +4 stays inline, because
    // sim/check_no_weight_write.py (W3) reads the page counters' assignments as text; with off_p1_q the region-end
    // select comes from registers.
    wire [31:0] off_p1 = off_p1_q;                 // = off + 1
    (* keep *) wire [31:0] off_p2 = off_p1_q + 32'd1;
    (* keep *) wire [31:0] wi_p1 = walk_idx + 32'd1;
    (* keep *) wire [31:0] issued_p1 = issued + 32'd1;
    (* keep *) wire [31:0] reqs_p1 = reqs + 32'd1;
    assign walk_adv = req_valid && !need_tag && off_p1 == walk_beats;   // the step of walk_idx below (lrst is in req_valid)
    wire         gq_over = req_valid && need_tag && gq_full;
    wire         rq_over = new_region && rq_full;
    wire         ek_over = req_valid && ek_full;
    always_ff @(posedge clk) begin
        if (!lrst) rq_w <= 0;
        else if (new_region) begin rq_beats[rq_w[6:0]] <= walk_beats; rq_kind[rq_w[6:0]] <= walk_kind; rq_w <= rq_w + 1; end
    end
    always_ff @(posedge clk) begin
        if (!lrst) begin
            walk_idx <= 0; off <= 0; off_p1_q <= 32'd1; tag_sent <= 0; issued <= 0; gq_w <= 0; reqs <= 0; ek_w <= 0; iq_fault <= 0;
            goff <= '0; gpage <= 0; bp_ok <= 0;
        end else begin
          if (have && !bp_ok) begin bp_q <= 32'(bp_prod >> DK); bp_ok <= 1; end
          if (req_valid) begin
            reqs <= reqs_p1;
            ek[ek_w[QW-1:0]] <= need_tag; ek_w <= ek_w + 1;
            if (gq_over || rq_over || ek_over) iq_fault <= 1;
            if (need_tag) begin
                tag_sent <= 1;
                gq[gq_w[6:0]] <= 3'(gpages_m1) + 3'd1; gq_page[gq_w[6:0]] <= first_page; gq_w <= gq_w + 1;
            end else begin
                issued <= issued_p1;
                if (off_p1 == walk_beats) begin
                    off <= 0; off_p1_q <= 32'd1; walk_idx <= wi_p1; tag_sent <= 0; goff <= '0; gpage <= 0; bp_ok <= 0;
                end else begin
                    off <= off_p1; off_p1_q <= off_p2;
                    if (goff == GB'(4 * PAGE_BEATS - 1)) begin goff <= '0; gpage <= gpage + 32'd4; tag_sent <= 0; end
                    else goff <= goff + 1'b1;
                end
            end
          end
        end
    end

    // ---------------- receive queue ----------------
    logic [512:0] q [0:RXQ-1];
    logic [QW:0]  qh, qt;
    logic         overflow;
    wire          q_empty = qh == qt;
    wire          q_full = (qt - qh) == (QW+1)'(RXQ);
    wire [512:0]  head = q[qh[QW-1:0]];
    wire          head_tag = !q_empty && head[512];
    wire          head_data = !q_empty && !head[512];

    // ---------------- tag store: one entry per page, in page order ----------------
    logic [127:0] tagq [0:31];
    logic [31:0]  tpage [0:31];
    logic [5:0]   tq_w, tq_r;             // c2: entries tq_r .. tq_w - 1 are valid (at most 32)
    wire          tag_ready = tq_w != tq_r;

    // ---------------- opener ----------------
    logic         page_ready, beat_ready, plain_valid, o_fault;
    logic [511:0] plaintext;
    /* verilator lint_off UNUSEDSIGNAL */ logic [31:0] plain_page; /* verilator lint_on UNUSEDSIGNAL */
    logic [PB-1:0] plain_index;
    logic         in_page;
    logic [PB-1:0] beat_no;
    logic [31:0]  pages_started, pages_done;
    logic [31:0]  rx_off;                 // beat offset in the region at the head of the queue
    wire          rx_have = rq_w != rq_r;                       // c2: a region is outstanding for the data beat at the head
    wire  [2:0]   rx_kind = rq_kind[rq_r[6:0]];
    wire          rx_rec  = rx_have && rx_kind == 3'd3;
    wire          rx_page = rx_have && rx_kind != 3'd3;
    wire          open_quiet = !in_page && pages_started == pages_done;
    wire          start_page = head_data && rx_page && !in_page && page_ready && tag_ready && (!ROOT_CHECK || rc_room);
    wire          feed = head_data && rx_page && in_page;
    wire          take = feed && beat_ready;
    wire          rec_take = head_data && rx_rec && open_quiet;
    // c1: the response against the oldest outstanding request
    wire          rsp_unsol   = rsp_valid && ek_empty;
    wire          rsp_miskind = rsp_valid && !ek_empty && (rsp_tag != ek[ek_r[QW-1:0]]);
    // c2: the beat at the head of the receive queue against the lane's own queues
    wire          tag_orphan  = head_tag && gq_empty;
    wire          tag_over    = head_tag && !gq_empty && (6'(tq_w - tq_r) + 6'(gq[gq_r[6:0]]) > 6'd32);
    wire          data_orphan = head_data && !rx_have;
    wire          page_done = plain_valid && plain_index == PB'(PAGE_BEATS - 1);
    ergo_page_open #(.PAGE_BEATS(PAGE_BEATS), .MODEL(MODEL), .LAYOUT(LAYOUT), .PAGE_COUNT(PAGE_COUNT),
                     .PRIVATE_VERIFY_BUFFER(VERIFY_BUFFER), .AES_LANES(4)) open (
        .clk, .session_n,
        .key_valid, .key_ready, .private_key,
        .page_valid(start_page), .page_ready, .requested_page(page_base + tpage[tq_r[4:0]]),
        .expected_tag(tagq[tq_r[4:0]]),
        .beat_valid(feed), .beat_ready, .ciphertext(head[511:0]), .beat_last(beat_no == PB'(PAGE_BEATS - 1)),
        .plain_valid, .plain_ready(1'b1), .plaintext, .plain_page, .plain_index, .fault(o_fault));
    assign open_fault = o_fault;

    // ---------------- receive side ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [2:0]   rkind [0:BUF_BEATS-1];  // c3: the region kind of every ring beat
    logic [2:0]   pkind [0:3];            // c3: the kind of each page in the opener (started but not yet done)
    logic [31:0]  written, released;
    // the page check (ROOT_CHECK = 1): release by grant; the logic is after the receive side below
    logic [31:0] pages_rel, pages_granted;
    logic [31:0] rec_after [0:63];        // record beats written after page k (mod 64) and before the next page
    wire  [31:0] last_started = pages_started - 32'd1;
    wire         rc_pend  = ROOT_CHECK && pages_started != pages_rel;
    wire         rel_page = ROOT_CHECK && pages_rel != pages_done && pages_rel != pages_granted;
    wire         rec_with = rec_take && rel_page && pages_rel == last_started;     // released with its page, this clock
    // ring write port: the zeroize sweep, else opened plaintext, else a K/V record beat (never both: open_quiet)
    logic         sweep_write;
    logic [AW-1:0] sweep_address;
    qwen_zeroize_sweep_checked #(.DEPTH(BUF_BEATS), .BUDGET(ZEROIZE_CLOCKS)) ring_sweep (
        .clk, .rst_n, .wipe, .sweep_write, .sweep_address, .erase_done);
    wire          ring_we = sweep_write || (lrst && (plain_valid || rec_take));
    wire [AW-1:0] ring_wa = sweep_write ? sweep_address : AW'(written);
    wire [511:0]  ring_wd = sweep_write ? 512'd0 : plain_valid ? plaintext : head[511:0];
    always_ff @(posedge clk) if (ring_we) ring[ring_wa] <= ring_wd;
    always_ff @(posedge clk) if (ring_we) rkind[ring_wa] <= sweep_write ? 3'd0 : plain_valid ? pkind[pages_done[1:0]] : rx_kind;
    always_ff @(posedge clk) begin
        if (!lrst) begin
            qh <= 0; qt <= 0; overflow <= 0; tq_w <= 0; tq_r <= 0; gq_r <= 0; rq_r <= 0; rx_off <= 0; pops <= 0;
            in_page <= 0; beat_no <= 0; pages_started <= 0; pages_done <= 0; written <= 0; released <= 0;
            rx_fault <= 0; ek_r <= 0;
        end else begin
            if (rsp_valid) begin
                if (rsp_unsol || rsp_miskind) rx_fault <= 1;             // c1: not queued
                else begin
                    ek_r <= ek_r + 1;
                    if (q_full) overflow <= 1;
                    else begin q[qt[QW-1:0]] <= {rsp_tag, rsp_data}; qt <= qt + 1; end
                end
            end
            if (tag_orphan || tag_over || data_orphan) rx_fault <= 1;    // c2: the beat stays at the head; the lane is faulted
            if (head_tag && !tag_orphan && !tag_over) begin
                for (int p = 0; p < 4; p++) if (p < int'(gq[gq_r[6:0]])) begin
                    tagq[5'(tq_w[4:0] + 5'(p))]  <= head[128*p +: 128];
                    tpage[5'(tq_w[4:0] + 5'(p))] <= gq_page[gq_r[6:0]] + 32'(p);
                end
                tq_w <= tq_w + 6'(gq[gq_r[6:0]]);
                gq_r <= gq_r + 1;
                qh <= qh + 1; pops <= pops + 1;
            end else if (take || rec_take) begin
                qh <= qh + 1; pops <= pops + 1;
                if (rx_off + 1 == rq_beats[rq_r[6:0]]) begin rx_off <= 0; rq_r <= rq_r + 1; end
                else rx_off <= rx_off + 1;
            end
            if (start_page) begin
                in_page <= 1; beat_no <= 0; tq_r <= tq_r + 1; pages_started <= pages_started + 1;
                pkind[pages_started[1:0]] <= rx_kind;
            end
            if (take) begin
                if (beat_no == PB'(PAGE_BEATS - 1)) in_page <= 0;
                beat_no <= beat_no + 1;
            end
            if (plain_valid || rec_take) written <= written + 1;
            if (page_done) pages_done <= pages_done + 1;
            released <= released + (page_done ? PAGE_BEATS : 0) + (rec_take ? 1 : 0);   // never both: open_quiet
            if (overflow || o_fault) rx_fault <= 1;
            // the page check, ROOT_CHECK = 1: the release above is replaced. A page is released when its tag has verified
            // (pages_done counts it) and the page check has granted it; K/V record beats written behind a page not
            // yet released are released with that page (rec_after), so the ring's order is kept.
            if (ROOT_CHECK) released <= released + (rel_page ? 32'(PAGE_BEATS) + rec_after[pages_rel[5:0]] + 32'(rec_with) : 32'd0)
                                                 + 32'(rec_take && !rc_pend);
        end
    end
    // ---------------- release by grant ----------------
    always_ff @(posedge clk)
        if (!lrst) begin pages_rel <= 0; pages_granted <= 0; rc_bad <= 0; end
        else if (ROOT_CHECK) begin
            if (rel_page) pages_rel <= pages_rel + 1;
            if (rc_grant) pages_granted <= pages_granted + 1;
            if (start_page) rec_after[pages_started[5:0]] <= 32'd0;
            else if (rec_take && rc_pend && !rec_with) rec_after[last_started[5:0]] <= rec_after[last_started[5:0]] + 32'd1;
            // a grant for a page not started, or more than 64 pages between start and release (rec_after's depth)
            if ((rc_grant && pages_granted == pages_started) || (pages_started - pages_rel) > 32'd64) rc_bad <= 1;
        end
    assign rc_start       = ROOT_CHECK && start_page;
    assign rc_plain_valid = ROOT_CHECK && lrst && plain_valid;
    assign rc_plain_first = plain_index == '0;
    assign rc_plain_data  = ROOT_CHECK ? plaintext : 512'd0;
    assign rc_plain_page  = ROOT_CHECK ? plain_page : 32'd0;
    wire unused_rc = ^{rc_room, rc_grant};

    // ---------------- MAC side (ergo_stream_lane, plus the kind check of item c3) ----------------
    assign beat_avail = !fault && (released != consumed);
    assign head_beat = ring[AW'(consumed)];
    wire [2:0] head_kind = rkind[AW'(consumed)];
    wire       kind_ok = kind == head_kind;                   // c3: the consumer reads the beat as what it was requested as
    always_ff @(posedge clk)
        if (!lrst) begin consume_bad <= 0; kind_bad <= 0; end
        else begin
            if ((consume || mac_en) && !beat_avail) consume_bad <= 1;
            if ((consume || mac_en) && beat_avail && !kind_ok) kind_bad <= 1;
        end
    assign fault = rx_fault || o_fault || overflow || iq_fault || consume_bad || kind_bad || rc_bad;
    assign fault_rx = rx_fault || o_fault || overflow || iq_fault;
    always_ff @(posedge clk)
        if (!lrst) consumed <= 0;
        else if (consume && beat_avail) consumed <= consumed + 1;
    // ergo_lane_mac (FP4 / INT8 / INT16 / BF16, per-token or per-block activation scales). The MAC runs only on
    // beats of a MAC kind; data (2) and K/V record (3) beats pass to head_beat and are never multiplied.
    wire [1:0] mac_fmt  = kind == 3'd1 ? 2'd0 : kind == 3'd0 ? 2'd1 : kind == 3'd4 ? 2'd2 : 2'd3;
    wire       mac_kind = kind == 3'd0 || kind == 3'd1 || kind == 3'd4 || kind == 3'd5;
    logic      mac_bad;
    ergo_lane_mac #(.ACC_BITS(ACC_BITS), .HAS_INT8(HAS_INT8), .HAS_INT16(HAS_INT16), .HAS_BLK(HAS_BLK), .HAS_BF16(HAS_BF16),
                    .BF_FORM(BF_FORM)) mac (.clk, .rst_n(lrst), .en(mac_en && beat_avail && mac_kind && kind_ok), .is_scale, .first, .last,
        .fmt(mac_fmt), .blk_mode, .beat_idx, .cmw, .int_lsb, .bf_lsb, .w(ring[AW'(consumed)]), .x, .xe, .xetok,
        .row_valid, .row_sum, .row_lsb8, .bad_weight(mac_bad));
    always_ff @(posedge clk)
        if (!lrst) bad_weight <= 0;
        else if (mac_bad) bad_weight <= 1;
endmodule
