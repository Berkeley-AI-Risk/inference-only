// One independent memory port of the proposed tile. The test sequencer supplies
// fixed page descriptors and activation codes. Both roots and payloads pass
// through the original Qwen RTL before a verified operand can enter a MAC.
module raw_bank #(parameter bit STALL_WEIGHT_INPUT = 0, parameter int EARLY_ROOT = 0,
    // SHARED_ROOTS (candidate): the rank owns one root cache for its eight banks. This bank then
    // has no cache, no root hasher and no metadata traffic; it asks the rank for each page root.
    parameter bit SHARED_ROOTS = 0)(
    input logic clk, rst_n,
    input logic page_req, input logic [17:0] page, output logic page_grant,
    input logic warm_root, input logic [17:0] warm_page,
    output logic root_request, output logic [17:0] root_request_page,
    input logic shared_grant, input logic [255:0] shared_root, input logic shared_fault,
    input logic raw_valid, input logic [2047:0] raw_data, input logic raw_last,
    output logic raw_ready,
    output logic meta_req, input logic meta_accept, output logic [31:0] meta_block,
    input logic meta_valid, input logic [511:0] meta_data, input logic meta_last,
    output logic meta_ready, input logic meta_idle,
    output logic out_valid, out_ready, out_last, output logic [17:0] out_page,
    output logic [2047:0] out_data,
    input logic weight_mode, first_group, last_group, input logic [127:0] codes,
    input logic weight_ready,
    output logic mac_valid, sums_valid, output logic [1:0] quarter,
    output logic [319:0] sums, output logic fault
);
    localparam logic [255:0] MODEL_TAG = 256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f;
    logic [255:0] fixed_root, initial_state, digest;
    logic [511:0] block_data;
    logic [15:0] in_tag, out_tag;
    logic job, job_ready, reply, reply_ready, root_fault, page_fault, can_load, root_grant;
    // An address from the fixed layer sequencer may prepare a root while its
    // payload is waiting for storage. Only a real demand can occupy a payload slot.
    wire demand_root = page_req && can_load;
    logic warmed;
    logic [7:0] warmed_block;
    // Mode 2 leaves the bus to the current weight stream until its last beat.
    // The physical payload port accepts one stream at a time.
    logic streaming;
    if (EARLY_ROOT == 2) begin : protect_payload
        always_ff @(posedge clk) begin
            if (!rst_n) streaming <= 0;
            else if (page_grant) streaming <= 1;
            else if (raw_valid && raw_ready && raw_last) streaming <= 0;
        end
    end else assign streaming = 0;
    wire warm = EARLY_ROOT != 0 && !streaming && warm_root && !demand_root &&
                (!warmed || warm_page[17:10] != warmed_block);
    wire [17:0] root_page = warm ? warm_page : page;
    if (EARLY_ROOT != 0) begin : track_warm
        always_ff @(posedge clk) begin
            if (!rst_n || !warm_root) warmed <= 0;
            else if (warm && root_grant) begin
                warmed <= 1;
                warmed_block <= warm_page[17:10];
            end
        end
    end else begin
        assign warmed=0;
        assign warmed_block=0;
    end
    assign root_request = SHARED_ROOTS && (demand_root || warm);
    assign root_request_page = SHARED_ROOTS ? root_page : 18'd0;
    if (SHARED_ROOTS) begin : shared_roots
        assign root_grant = shared_grant;
        assign fixed_root = shared_root;
        assign root_fault = shared_fault;
        assign meta_req = 1'b0;
        assign meta_block = 32'd0;
        assign meta_ready = 1'b0;
    end else begin : own_roots
    awic_root_cache #(.STREAMS(1), .CACHE_BLOCKS(8), .PREFETCH(0), .MODEL_TAG(MODEL_TAG)) roots(
        .clk, .rst_n, .clear(1'b0), .request(demand_root || warm), .page(root_page),
        .grant(root_grant), .fixed_root_read(fixed_root), .error(root_fault), .busy(), .quiescent(),
        .raw_request_valid(meta_req), .raw_request_ready(meta_accept), .raw_block(meta_block),
        .raw_data_valid(meta_valid), .raw_data_ready(meta_ready), .raw_data(meta_data),
        .raw_last(meta_last), .raw_error(1'b0), .raw_abort(), .raw_quiescent(meta_idle),
        .sha_request_valid(job), .sha_request_ready(job_ready), .sha_block(block_data),
        .sha_initial(initial_state), .sha_tag(in_tag), .sha_response_valid(reply),
        .sha_response_ready(reply_ready), .sha_digest(digest), .sha_response_tag(out_tag));
    qwen_sha256_pipeline root_sha(.clk, .rst_n, .clear(1'b0), .in_valid(job),
        .in_ready(job_ready), .block_data, .initial_state, .in_tag, .out_valid(reply),
        .out_ready(reply_ready), .final_state(digest), .out_tag, .busy());
    end
    assign page_grant = root_grant && demand_root;
    qwen_model_page_auth_shared_worker #(.SLOTS(8), .MODEL_TAG(MODEL_TAG)) payload(
        .clk, .rst_n, .clear(1'b0), .fixed_root_read(fixed_root), .load_valid(page_req && root_grant),
        .load_ready(can_load), .load_page(page), .load_data_valid(raw_valid),
        .load_data_ready(raw_ready), .load_data(raw_data), .load_last(raw_last), .load_error(1'b0),
        .out_valid, .out_ready, .out_data, .out_page, .out_last,
        .diagnostic_eligible(), .error(page_fault), .busy());
    assign fault = root_fault || page_fault;

    // One physical set of 64 multipliers services four groups of eight rows.
    logic [2047:0] weights_q;
    logic [127:0] codes_q;
    logic first_q, last_q;
    assign out_ready = !weight_mode || ((!STALL_WEIGHT_INPUT || weight_ready) &&
                                        (!mac_valid || quarter == 3));
    assign sums_valid = mac_valid && last_q;
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            quarter <= 0;
            mac_valid <= 0;
            // Zeroize (analysis/zeroize/DESIGN.md, Z12): plaintext weight beat and codes.
            weights_q <= '0;
            codes_q <= '0;
        end else begin
            if (mac_valid) begin
                quarter <= quarter + 1'b1;
                if (quarter == 3) mac_valid <= 0;
            end
            if (out_ready && out_valid && weight_mode) begin
                quarter <= 0;
                mac_valid <= 1;
                weights_q <= out_data;
                codes_q <= codes;
                first_q <= first_group;
                last_q <= last_group;
            end
        end
    end
    for (genvar row=0; row<8; row++) begin
        logic signed [39:0] accum[0:3];
        wire signed [39:0] partial[0:8];
        assign partial[0] = first_q ? 40'sd0 : accum[quarter];
        for (genvar lane=0; lane<8; lane++) begin
            wire signed [7:0] w = weights_q[512*quarter+64*row+8*lane+:8];
            wire signed [15:0] a = codes_q[16*lane+:16];
            wire signed [23:0] product = w*a;
            assign partial[lane+1] = partial[lane] + {{16{product[23]}},product};
        end
        always_ff @(posedge clk)
            if (!rst_n) for (int q=0; q<4; q++) accum[q] <= '0;
            else if (mac_valid) accum[quarter] <= partial[8];
        assign sums[40*row+:40] = partial[8];
    end
endmodule
