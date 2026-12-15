module hbm_stream_lane #(
    parameter int RANK=0, LANE=0,
    parameter int BUF_BEATS   = 4096,   // 64 verified pages, 256 KiB per weight lane
    parameter int PAGE_BEATS  = 64,     // 4 KiB page
    parameter int TAG_GROUP   = 4,      // pages per tag beat (4 x 128-bit tags in 64 B)
    parameter int VERIFY_LAT  = 40,     // clocks from a page's last beat to its release
    parameter int ACC_BITS = 40
)(
    input  logic clk, rst_n,
    input  logic [31:0] total_beats,    // payload beats in the whole run (page multiple)
    input  logic        go,
    input  logic [255:0] key, model_id, layout_id,   // REAL_GCM only
    input  logic [31:0] page_base,                    // REAL_GCM only: first GCM page number of this lane
    // read request to this lane's pseudo-channel (in-order responses)
    input logic req_ready, input logic [$clog2(BUF_BEATS)-1:0] erase_idx,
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
    // Fault hardening: the consume strobe is one die-wide signal. A lane
    // that is told to consume without a released beat of its own would hand an unverified ring word
    // to its MACs, so it faults instead and masks the MAC update (the frozen die's P3 rule: the
    // release is decided again in the clock the beat is used).
    logic rx_fault, consume_bad, digest_fault;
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
        else if (req_valid && req_ready) begin
            if (need_tag) tag_groups <= tag_groups + 1;
            else issued <= issued + 1;
        end
    end

    // ---------------- receive side ----------------
    logic [511:0] ring [0:BUF_BEATS-1];
    logic [31:0] released;        // payload beats released (page multiple)
    if (1) begin : gcm
        logic wr_valid, page_done;
        logic [511:0] wr_data;
        logic [31:0] written;
        // Rank and stream select a fixed ROM bank at elaboration.
        logic [255:0] roots[0:3608];
        localparam ROOT_FILE=$sformatf("w%0d_%0d.hex", RANK, LANE);
        initial $readmemh(ROOT_FILE, roots);
        wire [AW-1:0] verify_addr;
        wire [11:0] verify_page;
        wire release_page;
        logic [255:0] expected;
        always_ff @(posedge clk)
            expected <= verify_page<3609 ? roots[verify_page] : '0;
        w4_digest #(.PAGE_BITS(AW-6)) verify_image(.clk, .live(rst_n), .page_done,
            .check_addr(verify_addr), .check_word(ring[verify_addr]),
            .expect_index(verify_page), .approved(expected),
            .grant(release_page), .fault(digest_fault));

        hbm_lane_rx_gcm #(.PAGE_BEATS(PAGE_BEATS), .TAG_GROUP(TAG_GROUP), .TAG_SLOTS(TAG_SLOTS)) rx (
            .clk, .rst_n, .key, .model_id, .layout_id, .page_base, .rsp_valid, .rsp_tag, .rsp_data,
            .wr_valid, .wr_data, .page_done, .fault(rx_fault));
        always_ff @(posedge clk) begin
            if (!rst_n) begin written <= 0; released <= 0; ring[erase_idx] <= '0; end
            else begin
                if (wr_valid) begin ring[AW'(written)] <= wr_data; written <= written + 1; end
                if (release_page) released <= released + PAGE_BEATS;
            end
        end
    end
    // ---------------- MAC side ----------------
    assign beat_avail = !fault && (released != consumed);
    wire use_beat = consume && beat_avail;
    always_ff @(posedge clk)
        if (!rst_n) consume_bad <= 0;
        else if (consume && !beat_avail) consume_bad <= 1;
    assign fault = rx_fault || consume_bad || digest_fault;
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
