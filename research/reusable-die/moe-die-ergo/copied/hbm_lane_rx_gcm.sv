// hbm_lane_rx_gcm: the receive path of one the memory architecture lane with real AES-256-GCM (the memory architecture, the design team).
//
// Pseudo-channel responses (tag beats and ciphertext beats, in request order) enter a receive
// queue that the PHY cannot back-pressure. Tag beats fill a small tag store (four 128-bit page
// tags per beat). Ciphertext beats go through one hbm_page_open (the frozen die's opener: four
// pipelined AES-256 lanes, 64 B per clock, GHASH over four blocks per clock, the last word of a
// page held until the tag matches). Plaintext words are written in order into the lane's ring;
// a page is released to the MACs when its last word, which leaves only after the tag check, is
// written. A queue overflow or any opener fault is a lane fault.
module hbm_lane_rx_gcm #(
    parameter int PAGE_BEATS = 64,
    parameter int TAG_GROUP  = 4,
    parameter int TAG_SLOTS  = 10,
    parameter int RXQ        = 64
)(
    input  logic clk, rst_n,
    input  logic [255:0] key, model_id, layout_id,
    input  logic [31:0] page_base,      // this lane's first page number (unique GCM IVs per key)
    input  logic rsp_valid, rsp_tag,
    input  logic [511:0] rsp_data,
    output logic wr_valid,
    output logic [511:0] wr_data,
    output logic page_done,             // the page's last (tag-gated) word is written this clock
    output logic fault
);
    localparam int QW = $clog2(RXQ);
    localparam int TW = $clog2(TAG_SLOTS);
    localparam int PB = $clog2(PAGE_BEATS);
    // ---- receive queue ----
    logic [512:0] q [0:RXQ-1];
    logic [QW:0] qh, qt;
    wire q_empty = qh == qt;
    wire q_full = (qt - qh) == (QW+1)'(RXQ);
    wire [512:0] head = q[qh[QW-1:0]];
    logic overflow;
    // ---- tag store ----
    logic [511:0] tags [0:TAG_SLOTS-1];
    logic [31:0] tags_in, page_no;
    logic [PB-1:0] beat_no;
    logic in_page;
    wire head_tag = !q_empty && head[512];
    wire [31:0] grp = page_no / TAG_GROUP;
    wire [511:0] tb = tags[TW'(grp % TAG_SLOTS)];
    wire [1:0] sub = 2'(page_no % TAG_GROUP);
    // ---- opener ----
    logic key_ready, page_ready, beat_ready, plain_valid, open_fault, key_sent;
    logic [511:0] plaintext;
    logic [31:0] plain_page;
    logic [PB-1:0] plain_index;
    wire start_page = !in_page && key_sent && page_ready && tags_in > grp;
    wire feed = in_page && !q_empty && !head[512];
    wire take = feed && beat_ready;
    hbm_page_open #(.PAGE_BEATS(PAGE_BEATS), .PAGE_COUNT(32'hFFFF_FFFF), .PRIVATE_VERIFY_BUFFER(1), .AES_LANES(4)) open (
        .clk, .session_n(rst_n), .MODEL(model_id), .LAYOUT(layout_id),
        .key_valid(rst_n && !key_sent), .key_ready, .private_key(key),
        .page_valid(start_page), .page_ready, .requested_page(page_base + page_no),
        .expected_tag(tb[128*sub +: 128]),
        .beat_valid(feed), .beat_ready, .ciphertext(head[511:0]), .beat_last(&beat_no),
        .plain_valid, .plain_ready(1'b1), .plaintext, .plain_page, .plain_index, .fault(open_fault));
    assign wr_valid = plain_valid;
    assign wr_data = plaintext;
    assign page_done = plain_valid && (&plain_index);
    assign fault = overflow || open_fault;
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            qh <= 0; qt <= 0; overflow <= 0; tags_in <= 0; page_no <= 0; beat_no <= 0; in_page <= 0; key_sent <= 0;
        end else begin
            if (key_ready) key_sent <= 1;
            if (rsp_valid) begin
                if (q_full) overflow <= 1;
                else begin q[qt[QW-1:0]] <= {rsp_tag, rsp_data}; qt <= qt + 1; end
            end
            if (head_tag) begin
                tags[TW'(tags_in % TAG_SLOTS)] <= head[511:0];
                tags_in <= tags_in + 1;
                qh <= qh + 1;
            end else if (take) begin
                qh <= qh + 1;
                beat_no <= beat_no + 1;
                if (&beat_no) begin in_page <= 0; page_no <= page_no + 1; end
            end
            if (start_page) in_page <= 1;
        end
    end
endmodule
