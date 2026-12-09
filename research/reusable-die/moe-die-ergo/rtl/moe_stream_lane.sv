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
module moe_stream_lane #(
    parameter int BUF_BEATS   = 2048,
    parameter int PAGE_BEATS  = 34,       // 2,176 B: an FP4 expert region per lane is exactly 8 pages
    parameter int VERIFY_LAT  = 40,
    parameter int ACC_BITS    = 40
)(
    input  logic clk, rst_n, go,
    // region list (die-level table, read combinationally at this lane's walk index)
    input  logic [31:0]   desc_count,     // regions appended so far
    output logic [31:0]   walk_idx,
    input  logic [31:0]   walk_base, walk_beats,
    // pseudo-channel
    output logic        req_valid,
    output logic        req_tag,
    output logic [31:0] req_addr,         // payload: beat address; tag: {first page (beat addr / PAGE_BEATS), pages - 1 (2 bits)}
    input  logic        rsp_valid,
    input  logic        rsp_tag,
    input  logic [511:0] rsp_data,
    // lockstep consumer
    output logic        beat_avail,
    input  logic        consume,          // advance the read pointer
    input  logic        mac_en,           // multiply the beat at the read pointer (group 0's pass)
    input  logic        is_scale, first, last, int8_mode,
    input  logic [7:0]  beat_idx,
    input  logic signed [7:0] cmw,
    input  logic [2047:0] act,
    output logic        row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    output logic signed [9:0] row_lsb8,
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
    wire         at_group = (off % (4 * PAGE_BEATS)) == 0;
    wire  [31:0] pages_left = (walk_beats - off) / PAGE_BEATS;
    wire  [1:0]  gpages_m1 = 2'((pages_left >= 4 ? 4 : pages_left) - 1);
    wire         have = walk_idx < desc_count;
    wire         room = (issued - consumed) < BUF_BEATS;
    wire         need_tag = at_group && !tag_sent;
    // group sizes, in tag order, for the receive side
    logic [2:0]  gq [0:127];
    logic [6:0]  gq_w, gq_r;
    assign req_valid = rst_n && go && have && (need_tag || room);
    assign req_tag   = need_tag;
    assign req_addr  = need_tag ? {30'((walk_base + off) / PAGE_BEATS), gpages_m1} : walk_base + off;
    assign occupancy = issued - consumed;
    always_ff @(posedge clk) begin
        if (!rst_n) begin walk_idx <= 0; off <= 0; tag_sent <= 0; issued <= 0; gq_w <= 0; end
        else if (req_valid) begin
            if (need_tag) begin
                tag_sent <= 1;
                gq[gq_w] <= 3'(gpages_m1) + 3'd1; gq_w <= gq_w + 1;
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

    // ---------------- receive side: fold check per page (as the memory architecture), tags from a queue ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [127:0] tagq [0:31];
    logic [4:0]   tq_w, tq_r;
    logic [31:0]  written, released;
    logic [127:0] fold;
    wire [127:0] beat_fold = rsp_data[127:0] ^ rsp_data[255:128] ^ rsp_data[383:256] ^ rsp_data[511:384];
    wire page_end = rsp_valid && !rsp_tag && ((written % PAGE_BEATS) == PAGE_BEATS - 1);
    wire tag_ready = tq_w != tq_r;
    wire page_bad = page_end && (!tag_ready || ((fold ^ beat_fold) != tagq[tq_r]));
    logic [VERIFY_LAT-1:0] verify_pipe;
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
                fold <= page_end ? '0 : (fold ^ beat_fold);
                if (page_end) tq_r <= tq_r + 1;
            end
            if (page_bad) rx_fault <= 1;
            verify_pipe <= {verify_pipe[VERIFY_LAT-2:0], page_end && !page_bad};
            if (verify_pipe[VERIFY_LAT-1]) released <= released + PAGE_BEATS;
        end
    end

    // ---------------- MAC side ----------------
    assign beat_avail = !fault && (released != consumed);
    always_ff @(posedge clk)
        if (!rst_n) consume_bad <= 0;
        else if ((consume || mac_en) && !beat_avail) consume_bad <= 1;
    assign fault = rx_fault || consume_bad;
    assign fault_rx = rx_fault;
    always_ff @(posedge clk)
        if (!rst_n) consumed <= 0;
        else if (consume && beat_avail) consumed <= consumed + 1;
    moe_lane_mac #(.ACC_BITS(ACC_BITS)) mac (.clk, .rst_n, .en(mac_en && beat_avail), .is_scale, .first, .last,
        .int8_mode, .beat_idx, .cmw, .w(ring[AW'(consumed)]), .x(act), .row_valid, .row_sum, .row_lsb8);
endmodule
