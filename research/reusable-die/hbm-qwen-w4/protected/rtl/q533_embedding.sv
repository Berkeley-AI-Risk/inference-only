// First client of weight lane 0. Two adjacent token shards share a 4 KiB
// page, sealed under the rank's key in a separate IV range. The page check
// may deliver provisional plaintext internally. Hold both halves
// until the tag and independent content checks agree.
module q533_embedding #(parameter int RANK=0) (
    input logic clk, rst_n, wipe, enable, start,
    input logic [255:0] key, model_id, layout_id,
    input logic [17:0] token,
    output logic req_valid, req_tag,
    output logic [31:0] req_addr,
    input logic req_ready, rsp_valid, rsp_tag,
    input logic [511:0] rsp_data,
    output logic [16383:0] shard,
    output logic done, busy, fault
);
    logic [17:0] selected;
    logic [6:0] issued, received;
    logic [5:0] written;
    logic committed;
    wire [31:0] page = {15'd0,selected[17:1]};
    wire [31:0] group = 32'd903 + page;
    wire active = rst_n && !wipe && enable && busy && !fault;
    wire [511:0] plain;
    wire plain_valid, page_done, rx_fault;
    wire bad_reply = rsp_valid && (!busy || received >= issued ||
                                    (rsp_tag != (received == 0)));
    wire bad_start = start && (busy || !enable || token >= 18'd151936);
    wire bad_open = busy && (rx_fault || !enable ||
        (plain_valid && (page_done != (&written))) ||
        (page_done && (!plain_valid || received != 7'd65)));
    logic [511:0] quarantine [0:63];
    logic [255:0] roots [0:75967];
    localparam ROOT_FILE=$sformatf("e%0d.hex", RANK);
    initial $readmemh(ROOT_FILE, roots);
    wire [10:0] verify_addr;
    wire [11:0] verify_page;
    wire release_page, digest_fault;
    logic [255:0] expected;
    always_ff @(posedge clk)
        expected <= page<75968 ? roots[page[16:0]] : '0;
    w4_digest verify_image(.clk, .live(active), .page_done,
        .check_addr(verify_addr), .check_word(quarantine[verify_addr[5:0]]),
        .expect_index(verify_page), .approved(expected),
        .grant(release_page), .fault(digest_fault));
    wire reject = bad_reply || bad_start || bad_open || digest_fault;

    // Request generation has no combinational path from the response.
    // A malformed response invalidates the session on this edge; the adapter
    // drops any concurrently accepted read when its owner leaves the state.
    assign req_valid = active && issued < 7'd65 && !bad_start;
    assign req_tag = req_valid && issued == 0;
    assign req_addr = !req_valid ? 32'd0 :
                      (req_tag ? group : (group << 8) + {25'd0,issued} - 32'd1);
    for (genvar i = 0; i < 32; ++i)
        assign shard[512*i+:512] = (rst_n && !wipe && !fault && committed)
                                    ? quarantine[32*int'(selected[0])+i] : 512'b0;

    hbm_lane_rx_gcm #(.PAGE_BEATS(64), .TAG_GROUP(4), .TAG_SLOTS(10)) opener (
        .clk, .rst_n(active), .key, .model_id, .layout_id,
        .page_base(32'h80000000 + page),
        .rsp_valid(active && rsp_valid && !bad_reply), .rsp_tag, .rsp_data,
        .wr_valid(plain_valid), .wr_data(plain), .page_done, .fault(rx_fault)
    );

    always_ff @(posedge clk) begin
        done <= 1'b0;
        if (!rst_n || wipe || fault || reject) begin
            fault <= rst_n && !wipe && (fault || reject);
            busy <= 1'b0;
            committed <= 1'b0;
            selected <= '0;
            issued <= '0;
            received <= '0;
            written <= '0;
            for (int i = 0; i < 64; ++i) quarantine[i] <= '0;
        end else if (start) begin
            busy <= 1'b1;
            committed <= 1'b0;
            selected <= token;
            issued <= '0;
            received <= '0;
            written <= '0;
            for (int i = 0; i < 64; ++i) quarantine[i] <= '0;
        end else if (busy) begin
            if (req_valid && req_ready) issued <= issued + 1'b1;
            if (rsp_valid) received <= received + 1'b1;
            if (plain_valid) begin
                quarantine[written] <= plain;
                written <= written + 1'b1;
            end
            if (release_page) begin
                busy <= 1'b0;
                committed <= 1'b1;
                done <= 1'b1;
            end
        end
    end
endmodule
