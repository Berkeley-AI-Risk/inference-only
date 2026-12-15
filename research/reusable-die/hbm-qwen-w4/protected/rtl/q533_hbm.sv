// Qwen W4 memory boundary. Weight and record addresses use disjoint typed
// ports. There is intentionally no write operation on the weight port.
// Each memory response echoes the request identity. Its encrypted payload
// must still pass the appropriate authenticated opener before use.
module q533_hbm_guard #(
    parameter integer DEPTH = 256,
    localparam integer PTR = $clog2(DEPTH)
) (
    input wire clk, clear,
    input wire push, pop,
    input wire [32:0] request,
    input wire [32:0] reply,
    output wire full, empty, mismatch
);
    // Power-of-two circular queue. Do not reset the identity memory, which
    // holds public addresses only. Clearing both pointers invalidates it.
    reg [32:0] ids [0:DEPTH-1];
    reg [PTR:0] rd, wr;
    assign empty = rd == wr;
    assign full = (wr - rd) == (PTR+1)'(DEPTH);
    assign mismatch = empty || ids[rd[PTR-1:0]] != reply;
    always @(posedge clk) begin
        if (clear) begin
            rd <= '0;
            wr <= '0;
        end else begin
            if (push) begin
                ids[wr[PTR-1:0]] <= request;
                wr <= wr + 1'b1;
            end
            if (pop) rd <= rd + 1'b1;
        end
    end
endmodule

module q533_hbm #(
    parameter integer N_LANES = 128,
    parameter integer WEIGHT_BEATS = 36 * 5888 + 297 * 64,
    parameter integer LAYERS = 36,
    parameter integer LAYER_BEATS = 5888,
    parameter integer RESIDENT_BEATS = 1308,
    parameter integer DEPTH = 256
)(
    input  wire clk, rst_n, live,
    input  wire [N_LANES-1:0] req_valid, req_tag,
    input  wire [32*N_LANES-1:0] req_addr,
    output wire [N_LANES-1:0] req_ready, rsp_valid, rsp_tag,
    output wire [512*N_LANES-1:0] rsp_data,

    // One atomic pair of independently authenticated 320-byte records.
    // Address always names the even stream. Its partner has bit 12 set.
    // One response echoes the pair address and operation. A write ack
    // follows both transfers. The two payloads have distinct record IDs.
    input  wire kv_valid, kv_write,
    input  wire [31:0] kv_addr,
    input  wire [5119:0] kv_wdata,
    output wire kv_ready, kv_rsp_valid,
    output wire [5119:0] kv_rdata,
    input  wire kv_rsp_ready,
    output reg  fault,
    output wire idle,

    // Typed memory-controller frontend. Local ciphertext and HBM share
    // a single in-order return port on each weight lane.
    output wire h_live,
    output wire [N_LANES-1:0] h_req_valid, h_req_tag, h_req_local,
    output wire [32*N_LANES-1:0] h_req_addr,
    input  wire [N_LANES-1:0] h_req_ready, h_rsp_valid, h_rsp_tag, h_rsp_err,
    input  wire [32*N_LANES-1:0] h_rsp_addr,
    input  wire [512*N_LANES-1:0] h_rsp_data,
    output wire h_kv_valid, h_kv_write,
    output wire [31:0] h_kv_addr,
    output wire [5119:0] h_kv_wdata,
    input  wire h_kv_ready, h_kv_rsp_valid, h_kv_rsp_write, h_kv_rsp_err,
    input  wire [31:0] h_kv_rsp_addr,
    input  wire [5119:0] h_kv_rdata,
    output wire h_kv_rsp_ready
);
    localparam integer TAG_BEATS = (WEIGHT_BEATS + 255) / 256;
    localparam integer KV_RECORDS = LAYERS * 4 * 4096;

    // Invalid geometries are elaboration errors, never a disabled check.
    if (N_LANES < 1 || DEPTH < 2 || ((DEPTH & (DEPTH-1)) != 0) ||
            LAYERS < 1 || LAYERS > 36 || LAYER_BEATS < 1 ||
            WEIGHT_BEATS < LAYERS * LAYER_BEATS ||
            RESIDENT_BEATS < 0 || RESIDENT_BEATS > LAYER_BEATS) begin : invalid_geometry
        initial $fatal(1, "unsupported memory layout");
    end


    function automatic resident(input logic [31:0] beat);
        reg [LAYERS-1:0] hit;
        integer k;
        begin
            for (k = 0; k < LAYERS; k = k + 1)
                hit[k] = beat >= k*LAYER_BEATS && beat < k*LAYER_BEATS + RESIDENT_BEATS;
            resident = |hit;
        end
    endfunction
    wire [N_LANES-1:0] bad, empty;
    wire k_full, k_empty, k_mismatch;
    wire k_bad = (kv_valid && (kv_addr[12] || kv_addr >= KV_RECORDS)) ||
                 (h_kv_rsp_valid && (h_kv_rsp_err || k_mismatch));
    wire reject = (|bad) || k_bad;
    assign h_live = rst_n && live && !fault;
    wire active = h_live && !reject;
    assign idle = (&empty) && k_empty;
    always @(posedge clk) begin
        if (!rst_n) fault <= 1'b0;
        else if (h_live && reject) fault <= 1'b1;
    end

    for (genvar i = 0; i < N_LANES; i = i + 1) begin : channel
        wire [31:0] addr = req_addr[32*i+:32];
        wire full, mismatch;
        wire range_ok = req_tag[i] ? (addr < TAG_BEATS) : (addr < WEIGHT_BEATS);
        assign bad[i] = (req_valid[i] && !range_ok) ||
                        (h_rsp_valid[i] && (h_rsp_err[i] || mismatch));
        assign req_ready[i] = active && !full && h_req_ready[i];
        assign h_req_valid[i] = active && !full && req_valid[i];
        assign h_req_tag[i] = h_req_valid[i] && req_tag[i];
        assign h_req_addr[32*i+:32] = h_req_valid[i] ? addr : 32'b0;
        assign h_req_local[i] = h_req_valid[i] && !req_tag[i] &&
            resident(addr);
        assign rsp_valid[i] = active && h_rsp_valid[i];
        assign rsp_tag[i] = rsp_valid[i] && h_rsp_tag[i];
        assign rsp_data[512*i+:512] = rsp_valid[i] ? h_rsp_data[512*i+:512] : 512'b0;
        q533_hbm_guard #(.DEPTH(DEPTH)) guard (
            .clk(clk), .clear(!active),
            .push(h_req_valid[i] && h_req_ready[i]), .pop(rsp_valid[i]),
            .request({req_tag[i],addr}),
            .reply({h_rsp_tag[i],h_rsp_addr[32*i+:32]}),
            .full(full), .empty(empty[i]), .mismatch(mismatch));
    end

    assign kv_ready = active && !k_full && h_kv_ready;
    assign h_kv_valid = active && !k_full && kv_valid;
    assign h_kv_write = h_kv_valid && kv_write;
    assign h_kv_addr = h_kv_valid ? kv_addr : 32'b0;
    assign h_kv_wdata = h_kv_write ? kv_wdata : 5120'b0;
    assign h_kv_rsp_ready = active && kv_rsp_ready;
    assign kv_rsp_valid = active && h_kv_rsp_valid;
    assign kv_rdata = kv_rsp_valid && !h_kv_rsp_write ? h_kv_rdata : 5120'b0;
    q533_hbm_guard #(.DEPTH(DEPTH)) record_guard (
        .clk(clk), .clear(!active),
        .push(h_kv_valid && h_kv_ready), .pop(kv_rsp_valid && kv_rsp_ready),
        .request({kv_write,kv_addr}), .reply({h_kv_rsp_write,h_kv_rsp_addr}),
        .full(k_full), .empty(k_empty), .mismatch(k_mismatch));
endmodule
