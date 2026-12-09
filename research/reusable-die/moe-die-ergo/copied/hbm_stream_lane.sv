// hbm_stream_lane: one HBM3E pseudo-channel's share of the the memory architecture die datapath.
//
// the memory architecture. New RTL (no file of the frozen dies is edited).
//
// The lane's weight stream is a fixed, data-independent sequence of 64-byte beats (the
// layer schedule's rows for this lane, in order, padded to whole pages). The lane
//   1. issues reads for that sequence as far ahead as its ring buffer allows (decoupled
//      access: the address stream never waits for an activation);
//   2. reads one tag beat (four 128-bit page tags) before each group of four pages;
//   3. writes payload beats into the ring and releases a page to the MACs only after
//      the whole page has arrived, its tag check has passed and VERIFY_LAT clocks have
//      elapsed (verify-before-release, as the frozen die's page buffer);
//   4. multiplies the released beat at the read pointer, when the die's lockstep
//      consumer says so, with the broadcast activation chunk: 64 int8 weights x 64 int16
//      codes into a 40-bit row accumulator, and reports the finished row sum.
//
// THE TAG CHECK HERE IS A HARNESS INTEGRITY FOLD, NOT CRYPTOGRAPHY: tag = XOR of the four
// 128-bit quarters of every beat of the page. It stands in for the AES-GCM open of
// item 2 with the same position in the pipeline (whole page, then a fixed latency). The
// real lane width and tag pipeline are sized and measured separately (DESIGN.md, item 2).
//
// The ring is read asynchronously here for simulation speed. An ASIC SRAM macro reads
// one clock after the address; a two-entry first-word-fall-through skid in front of the
// MACs keeps the same throughput (one beat per clock) and adds one clock of latency.
module hbm_stream_lane #(
    parameter int BUF_BEATS   = 2048,   // ring depth in 64-byte beats (2048 = 128 KiB)
    parameter int PAGE_BEATS  = 64,     // 4 KiB page
    parameter int TAG_GROUP   = 4,      // pages per tag beat (4 x 128-bit tags in 64 B)
    parameter int VERIFY_LAT  = 40,     // clocks from a page's last beat to its release
    parameter int ACC_BITS    = 40,
    parameter bit REAL_GCM    = 0       // 1: real AES-256-GCM open (hbm_lane_rx_gcm) instead of the fold
)(
    input  logic clk, rst_n,
    input  logic [31:0] total_beats,    // payload beats in the whole run (page multiple)
    input  logic        go,
    input  logic [255:0] key, model_id, layout_id,   // REAL_GCM only
    input  logic [31:0] page_base,                    // REAL_GCM only: first GCM page number of this lane
    // read request to this lane's pseudo-channel (in-order responses)
    output logic        req_valid,
    output logic        req_tag,        // 1: tag beat for page group req_addr
    output logic [31:0] req_addr,       // payload beat index, or tag-group index
    // response from the pseudo-channel
    input  logic        rsp_valid,
    input  logic        rsp_tag,
    input  logic [511:0] rsp_data,
    // lockstep consumer
    output logic        beat_avail,     // a released beat is at the read pointer
    input  logic        consume,
    input  logic        first_chunk,    // first beat of a row: restart the accumulator
    input  logic        last_chunk,     // last beat of a row: report the row sum
    input  logic [1023:0] act,          // 64 int16 codes, code i in act[16*i+:16]
    output logic        row_valid,
    output logic signed [ACC_BITS-1:0] row_sum,
    // observation
    output logic [31:0] occupancy,      // payload beats requested and not yet consumed
    output logic        fault
);
    // Fault hardening (the memory architecture security delta D6): the consume strobe is one die-wide signal. A lane
    // that is told to consume without a released beat of its own would hand an unverified ring word
    // to its MACs, so it faults instead and masks the MAC update (the frozen die's P3 rule: the
    // release is decided again in the clock the beat is used).
    logic rx_fault, consume_bad;
    localparam int AW = $clog2(BUF_BEATS);
    localparam int GROUP_BEATS = PAGE_BEATS * TAG_GROUP;
    localparam int TAG_SLOTS = BUF_BEATS / GROUP_BEATS + 2;
    localparam int TW = $clog2(TAG_SLOTS);

    // ---------------- issue side ----------------
    logic [31:0] issued;          // payload beats requested
    logic [31:0] tag_groups;      // tag beats requested
    logic [31:0] consumed;        // payload beats consumed
    wire [31:0] want_group = issued / GROUP_BEATS;
    wire need_tag = (issued % GROUP_BEATS) == 0 && tag_groups == want_group;
    wire room = (issued - consumed) < BUF_BEATS;
    wire more = issued < total_beats;
    assign req_valid = rst_n && go && more && room;
    assign req_tag   = need_tag;
    assign req_addr  = need_tag ? want_group : issued;
    assign occupancy = issued - consumed;
    always_ff @(posedge clk) begin
        if (!rst_n) begin issued <= 0; tag_groups <= 0; end
        else if (req_valid) begin
            if (need_tag) tag_groups <= tag_groups + 1;
            else issued <= issued + 1;
        end
    end

    // ---------------- receive side ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [31:0] released;        // payload beats released (page multiple)
    if (REAL_GCM) begin : gcm
        logic wr_valid, page_done;
        logic [511:0] wr_data;
        logic [31:0] written;
        hbm_lane_rx_gcm #(.PAGE_BEATS(PAGE_BEATS), .TAG_GROUP(TAG_GROUP), .TAG_SLOTS(TAG_SLOTS)) rx (
            .clk, .rst_n, .key, .model_id, .layout_id, .page_base, .rsp_valid, .rsp_tag, .rsp_data,
            .wr_valid, .wr_data, .page_done, .fault(rx_fault));
        always_ff @(posedge clk) begin
            if (!rst_n) begin written <= 0; released <= 0; end
            else begin
                if (wr_valid) begin ring[AW'(written)] <= wr_data; written <= written + 1; end
                if (page_done) released <= released + PAGE_BEATS;
            end
        end
    end else begin : fold_check
    logic [511:0] tags [0:TAG_SLOTS-1];
    logic [31:0] written, tags_in;
    logic [127:0] fold;
    wire [127:0] beat_fold = rsp_data[127:0] ^ rsp_data[255:128] ^ rsp_data[383:256] ^ rsp_data[511:384];
    wire [31:0] page_of = written / PAGE_BEATS;
    wire [31:0] grp_of  = written / GROUP_BEATS;
    wire [1:0]  sub_of  = 2'(page_of % TAG_GROUP);
    wire [511:0] tag_beat = tags[TW'(grp_of % TAG_SLOTS)];
    wire [127:0] expect_tag = tag_beat[128*sub_of +: 128];
    wire page_end = rsp_valid && !rsp_tag && ((written % PAGE_BEATS) == PAGE_BEATS-1);
    wire page_bad = page_end && (((fold ^ beat_fold) != expect_tag) || tags_in <= grp_of);
    logic [VERIFY_LAT-1:0] verify_pipe;
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            written <= 0; tags_in <= 0; fold <= '0; verify_pipe <= '0; released <= 0; rx_fault <= 0;
        end else begin
            if (rsp_valid && rsp_tag) begin
                tags[TW'(tags_in % TAG_SLOTS)] <= rsp_data;
                tags_in <= tags_in + 1;
            end
            if (rsp_valid && !rsp_tag) begin
                ring[AW'(written)] <= rsp_data;
                written <= written + 1;
                fold <= page_end ? '0 : (fold ^ beat_fold);
            end
            if (page_bad) rx_fault <= 1;
            verify_pipe <= {verify_pipe[VERIFY_LAT-2:0], page_end && !page_bad};
            if (verify_pipe[VERIFY_LAT-1]) released <= released + PAGE_BEATS;
        end
    end
    end

    // ---------------- MAC side ----------------
    assign beat_avail = !fault && (released != consumed);
    wire use_beat = consume && beat_avail;
    always_ff @(posedge clk)
        if (!rst_n) consume_bad <= 0;
        else if (consume && !beat_avail) consume_bad <= 1;
    assign fault = rx_fault || consume_bad;
    wire [511:0] w = ring[AW'(consumed)];
    logic signed [ACC_BITS-1:0] acc;
    logic signed [ACC_BITS-1:0] dot;
    always_comb begin
        dot = '0;
        for (int i = 0; i < 64; i++)
            dot = dot + ACC_BITS'($signed(w[8*i +: 8]) * $signed(act[16*i +: 16]));
    end
    wire signed [ACC_BITS-1:0] acc_next = (first_chunk ? '0 : acc) + dot;
    always_ff @(posedge clk) begin
        if (!rst_n) begin consumed <= 0; acc <= '0; row_valid <= 0; row_sum <= '0; end
        else begin
            row_valid <= 0;
            if (use_beat) begin
                consumed <= consumed + 1;
                acc <= acc_next;
                if (last_chunk) begin row_valid <= 1; row_sum <= acc_next; end
            end
        end
    end
endmodule
