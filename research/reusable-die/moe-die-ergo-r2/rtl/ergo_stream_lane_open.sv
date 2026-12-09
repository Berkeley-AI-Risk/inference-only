// ergo_stream_lane_open: ergo_stream_lane with the real weight-page opener (revision 2).
//
// Copied from rtl/ergo_stream_lane.sv (revision 2, as of 2026-12-05 16:14Z). The issue side, the K/V record check
// (still the harness fold, standing in for the K/V record opener), the D6 consume check and the MAC are that file's.
// The ports are ergo_stream_lane's plus the opener's key and session inputs, the page number base, the zeroize
// sweep (wipe in, erase_done out) and one observation output. What changed:
//
//   1. Weight pages are opened by ergo_page_open: the hardened tree's qwen_weight_page_open (AES-256-GCM, 4 AES
//      lanes, G1-G4 hardening, MODEL and LAYOUT as build-time parameters, PAGE_COUNT bound) with only the page
//      length made a parameter (rtl/ergo_page_open.diff). It replaces the page fold check. The structure follows
//      the memory architecture's hbm_lane_rx_gcm (receive queue, tag store, one opener, plaintext into the ring, release on the
//      page's last word), with two differences:
//        a. Tags are a queue, as in ergo_stream_lane: a tag beat carries the tags of 1-4 pages (a region's last
//           group may be short), and the issue side records each group's first page number and page count.
//        b. VERIFY_BUFFER selects the opener's arm. 1 (the hardened die's choice, the memory architecture's): words leave the
//           opener as they are decrypted and only the page's last word waits for the tag; the ring holds them
//           unreleased until that word is written. 0 (the opener's quarantine arm): the whole page's ciphertext
//           is authenticated before any word is decrypted; the ring only ever holds verified plaintext.
//   2. Page numbers. The opener's page number (in the GCM IV and the AAD) is page_base + the page's index in
//      this lane's address space. The die top must make page_base unique per (die rank, lane) (CONTROLS.md
//      delta C3): two lanes or two dies must never open pages under the same number with one key.
//   3. Flow control. The pseudo-channel cannot be back-pressured, and the opener takes at most one beat per
//      clock and pauses between pages. The issue side keeps (requests issued - beats taken from the queue)
//      below RXQ, so the receive queue cannot overflow (overflow is still checked and is a lane fault).
//   4. Records and pages share the ring in arrival order. A K/V record beat is written only when no page is
//      in the opener, and a page starts only when no record is waiting for its release.
//   5. Zeroize. qwen_zeroize_sweep_checked (hardened tree, unchanged) writes zeros over the ring while `wipe`
//      is high and reports its two erase-complete lines; `wipe` also clears the lane's pointers. The opener's
//      own state is erased by its session_n (asynchronous clear, hardened behaviour).
//   6. Fault. Lane fault = queue overflow, an opener fault (latched here: the opener drops its own fault when
//      its session ends), a bad K/V record, or the D6 consume check.
module ergo_stream_lane_open #(
    parameter int BUF_BEATS   = 2048,
    parameter int PAGE_BEATS  = 34,       // 2,176 B: an FP4 expert region per lane is exactly 8 pages
    parameter int VERIFY_LAT  = 40,       // K/V record stand-in only
    parameter int ACC_BITS    = 40,
    parameter int RXQ         = 128,      // receive queue (beats): at least rate x latency (0.586 x 120 = 70) plus slack
    parameter bit VERIFY_BUFFER = 1,      // opener arm (see 1b)
    parameter int ZEROIZE_CLOCKS = 8194,  // the die's erase hold (qwen_compute_die D1); bounds the ring sweep
    parameter logic [255:0] MODEL  = 256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT = 256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int unsigned PAGE_COUNT = 32'hFFFF_FFFF
)(
    input  logic clk, rst_n, go,
    // region list (die-level table, read combinationally at this lane's walk index)
    input  logic [31:0]   desc_count,
    output logic [31:0]   walk_idx,
    input  logic [31:0]   walk_base, walk_beats,
    input  logic [1:0]    walk_kind,      // 3 = K/V record region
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
    input  logic        is_scale, first, last, int8_mode,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic [2047:0] act,
    output logic        row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8,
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
    output logic        open_fault        // observation: the opener faulted (tag, MODEL, LAYOUT, page number, ...)
);
    localparam int AW = $clog2(BUF_BEATS);
    localparam int QW = $clog2(RXQ);
    localparam int PB = $clog2(PAGE_BEATS);
    wire lrst = rst_n && !wipe;           // functional reset: reset or zeroize
    logic rx_fault, consume_bad;

    // ---------------- issue side: walk the regions (ergo_stream_lane, plus the queue credit and page numbers) ----------------
    logic [31:0] off;
    logic        tag_sent;
    logic [31:0] issued, consumed;
    logic [31:0] reqs, pops;              // 3: every request (tag or payload) and every queue pop
    wire         at_group = (off % (4 * PAGE_BEATS)) == 0;
    wire  [31:0] pages_left = (walk_beats - off) / PAGE_BEATS;
    wire  [1:0]  gpages_m1 = 2'((pages_left >= 4 ? 4 : pages_left) - 1);
    wire         have = walk_idx != desc_count;     // the index wraps: equality, not order (review of the design review, D6)
    wire         room = (issued - consumed) < BUF_BEATS;
    wire         credit = (reqs - pops) < RXQ;
    wire         is_rec = walk_kind == 2'd3;
    wire         need_tag = at_group && !tag_sent && !is_rec;
    wire  [31:0] first_page = (walk_base + off) / PAGE_BEATS;
    logic [2:0]  gq [0:127];
    logic [31:0] gq_page [0:127];
    logic [6:0]  gq_w, gq_r;
    assign req_valid = lrst && go && have && credit && (need_tag || room);
    assign req_tag   = need_tag;
    assign req_addr  = need_tag ? {30'(first_page), gpages_m1} : walk_base + off;
    assign occupancy = issued - consumed;
    logic [31:0] rq_beats [0:127];
    logic        rq_rec   [0:127];
    logic [6:0]  rq_w, rq_r;
    always_ff @(posedge clk) begin
        if (!lrst) rq_w <= 0;
        else if (req_valid && !need_tag && off == 0) begin rq_beats[rq_w] <= walk_beats; rq_rec[rq_w] <= is_rec; rq_w <= rq_w + 1; end
    end
    always_ff @(posedge clk) begin
        if (!lrst) begin walk_idx <= 0; off <= 0; tag_sent <= 0; issued <= 0; gq_w <= 0; reqs <= 0; end
        else if (req_valid) begin
            reqs <= reqs + 1;
            if (need_tag) begin
                tag_sent <= 1;
                gq[gq_w] <= 3'(gpages_m1) + 3'd1; gq_page[gq_w] <= first_page; gq_w <= gq_w + 1;
            end else begin
                issued <= issued + 1;
                if (off + 1 == walk_beats) begin off <= 0; walk_idx <= walk_idx + 1; tag_sent <= 0; end
                else begin
                    off <= off + 1;
                    if (((off + 1) % (4 * PAGE_BEATS)) == 0) tag_sent <= 0;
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
    logic [4:0]   tq_w, tq_r;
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
    wire          rx_rec = rq_rec[rq_r];
    logic [VERIFY_LAT-1:0] verify_rec;
    wire          open_quiet = !in_page && pages_started == pages_done;
    wire          start_page = head_data && !rx_rec && !in_page && page_ready && tag_ready && verify_rec == '0;
    wire          feed = head_data && !rx_rec && in_page;
    wire          take = feed && beat_ready;
    wire          rec_take = head_data && rx_rec && open_quiet;
    wire          page_done = plain_valid && plain_index == PB'(PAGE_BEATS - 1);
    ergo_page_open #(.PAGE_BEATS(PAGE_BEATS), .MODEL(MODEL), .LAYOUT(LAYOUT), .PAGE_COUNT(PAGE_COUNT),
                     .PRIVATE_VERIFY_BUFFER(VERIFY_BUFFER), .AES_LANES(4)) open (
        .clk, .session_n,
        .key_valid, .key_ready, .private_key,
        .page_valid(start_page), .page_ready, .requested_page(page_base + tpage[tq_r]),
        .expected_tag(tagq[tq_r]),
        .beat_valid(feed), .beat_ready, .ciphertext(head[511:0]), .beat_last(beat_no == PB'(PAGE_BEATS - 1)),
        .plain_valid, .plain_ready(1'b1), .plaintext, .plain_page, .plain_index, .fault(o_fault));
    assign open_fault = o_fault;

    // ---------------- receive side ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [31:0]  written, released;
    logic [127:0] rfold;
    wire [127:0]  beat_fold = head[127:0] ^ head[255:128] ^ head[383:256] ^ head[511:384];
    wire          rec_end = rec_take && (rx_off % 5) == 4;
    wire          rec_bad = rec_end && (head[127:0] != rfold);
    // ring write port: the zeroize sweep, else opened plaintext, else a K/V record beat (never both: open_quiet)
    logic         sweep_write;
    logic [AW-1:0] sweep_address;
    qwen_zeroize_sweep_checked #(.DEPTH(BUF_BEATS), .BUDGET(ZEROIZE_CLOCKS)) ring_sweep (
        .clk, .rst_n, .wipe, .sweep_write, .sweep_address, .erase_done);
    wire          ring_we = sweep_write || (lrst && (plain_valid || rec_take));
    wire [AW-1:0] ring_wa = sweep_write ? sweep_address : AW'(written);
    wire [511:0]  ring_wd = sweep_write ? 512'd0 : plain_valid ? plaintext : head[511:0];
    always_ff @(posedge clk) if (ring_we) ring[ring_wa] <= ring_wd;
    always_ff @(posedge clk) begin
        if (!lrst) begin
            qh <= 0; qt <= 0; overflow <= 0; tq_w <= 0; tq_r <= 0; gq_r <= 0; rq_r <= 0; rx_off <= 0; pops <= 0;
            in_page <= 0; beat_no <= 0; pages_started <= 0; pages_done <= 0; written <= 0; released <= 0;
            rfold <= '0; verify_rec <= '0; rx_fault <= 0;
        end else begin
            if (rsp_valid) begin
                if (q_full) overflow <= 1;
                else begin q[qt[QW-1:0]] <= {rsp_tag, rsp_data}; qt <= qt + 1; end
            end
            if (head_tag) begin
                for (int p = 0; p < 4; p++) if (p < int'(gq[gq_r])) begin
                    tagq[5'(tq_w + 5'(p))]  <= head[128*p +: 128];
                    tpage[5'(tq_w + 5'(p))] <= gq_page[gq_r] + 32'(p);
                end
                tq_w <= tq_w + 5'(gq[gq_r]);
                gq_r <= gq_r + 1;
                qh <= qh + 1; pops <= pops + 1;
            end else if (take || rec_take) begin
                qh <= qh + 1; pops <= pops + 1;
                if (rx_off + 1 == rq_beats[rq_r]) begin rx_off <= 0; rq_r <= rq_r + 1; end
                else rx_off <= rx_off + 1;
            end
            if (start_page) begin in_page <= 1; beat_no <= 0; tq_r <= tq_r + 1; pages_started <= pages_started + 1; end
            if (take) begin
                if (beat_no == PB'(PAGE_BEATS - 1)) in_page <= 0;
                beat_no <= beat_no + 1;
            end
            if (plain_valid || rec_take) written <= written + 1;
            if (rec_take) rfold <= rec_end ? '0 : (rfold ^ beat_fold);
            verify_rec <= {verify_rec[VERIFY_LAT-2:0], rec_end && !rec_bad};
            if (page_done) pages_done <= pages_done + 1;
            released <= released + (page_done ? PAGE_BEATS : 0) + (verify_rec[VERIFY_LAT-1] ? 5 : 0);
            if (overflow || o_fault || rec_bad) rx_fault <= 1;
        end
    end

    // ---------------- MAC side (ergo_stream_lane, unchanged) ----------------
    assign beat_avail = !fault && (released != consumed);
    assign head_beat = ring[AW'(consumed)];
    always_ff @(posedge clk)
        if (!lrst) consume_bad <= 0;
        else if ((consume || mac_en) && !beat_avail) consume_bad <= 1;
    assign fault = rx_fault || o_fault || overflow || consume_bad;
    assign fault_rx = rx_fault || o_fault || overflow;
    always_ff @(posedge clk)
        if (!lrst) consumed <= 0;
        else if (consume && beat_avail) consumed <= consumed + 1;
    moe_lane_mac #(.ACC_BITS(ACC_BITS)) mac (.clk, .rst_n(lrst), .en(mac_en && beat_avail), .is_scale, .first, .last,
        .int8_mode, .beat_idx, .cmw, .w(ring[AW'(consumed)]), .x(act), .row_valid, .row_sum, .row_lsb8);
endmodule
