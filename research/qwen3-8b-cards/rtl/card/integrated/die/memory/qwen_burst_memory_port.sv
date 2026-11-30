// One independent read port. The PHY packs eight consecutive data transfers
// into each core-clock beat, with the earliest byte in the low bits. Region
// 0 addresses the trained image; region 1 addresses the padded root table.
module qwen_burst_memory_port #(parameter integer DQ_BITS=64)(
    input logic clk, rst_n, clear, cancel, group_fence,
    output logic idle, payload_slot, meta_idle, meta_accept, fault,
    input logic payload_request, input logic [31:0] payload_page,
    input logic meta_req, input logic [31:0] meta_block,
    output logic raw_valid, raw_last, output logic [2047:0] raw_data, input logic raw_ready,
    output logic meta_valid, meta_last, output logic [511:0] meta_data, input logic meta_ready,
    output logic cmd_valid, input logic cmd_ready, output logic [1:0] cmd_id,
    output logic cmd_metadata, output logic [47:0] cmd_address,
    input logic rsp_valid, output logic rsp_ready, input logic [1:0] rsp_id,
    input logic [8*DQ_BITS-1:0] rsp_data, input logic rsp_last, rsp_error, phy_idle
);
    localparam integer BEAT_BITS=8*DQ_BITS;
    localparam integer BEATS=4096/BEAT_BITS;
    localparam integer RAW_BEATS=2048/BEAT_BITS;
    localparam integer META_BEATS=512/BEAT_BITS;
    localparam integer INDEX_BITS=$clog2(BEATS);
    localparam integer COUNT_BITS=$clog2(BEATS+1);
    typedef logic [COUNT_BITS-1:0] count_t;
    if (DQ_BITS!=32 && DQ_BITS!=64) begin : invalid_configuration
        initial $fatal(1,"DQ_BITS must be 32 or 64");
    end

    logic quarantine, failed;
    logic [1:0] active;
    logic [31:0] base_page[2];
    logic [7:0] next_issue[2], next_retire[2];
    logic [3:0] owned, issued, metadata, awaiting_return;
    logic [7:0] ordinal[4];
    count_t received[4], consumed[4];
    logic [BEAT_BITS-1:0] buffer[4][BEATS];
    logic pending;
    logic [1:0] pending_id;
    wire draining = quarantine || clear || cancel || failed;
    // The memory controller has at least one registered clock of response latency.
    wire malformed = rsp_valid && (!awaiting_return[rsp_id] ||
                        rsp_error || rsp_last!=(received[rsp_id]==count_t'(BEATS-1)));
    // An explicit clear acknowledges a fault. Ordinary cancellation fences a
    // session without erasing the diagnostic. Both must drain the physical port.
    assign fault = rst_n && !clear && (failed || (!quarantine && malformed && !cancel));
    wire run = rst_n && !draining && !malformed && !group_fence;
    assign rsp_ready = rst_n;
    assign idle = rst_n && !quarantine && !failed && !pending && !(|owned) &&
                  !(|active) && !(|awaiting_return) && phy_idle && !rsp_valid;
    assign meta_idle = rst_n && !quarantine && !failed && !active[1];
    assign payload_slot = run && !active[0];
    assign meta_accept = run && !active[1];

    wire [1:0] free_id = !owned[0] ? 2'd0 : !owned[1] ? 2'd1 : !owned[2] ? 2'd2 : 2'd3;
    wire need_payload = active[0] && next_issue[0]<8'd128;
    wire need_metadata = active[1] && next_issue[1]<8'd64;
    wire select_metadata = need_metadata;
    assign cmd_valid = run && pending;
    assign cmd_id = cmd_valid ? pending_id : '0;
    assign cmd_metadata = cmd_valid && metadata[pending_id];
    assign cmd_address = cmd_valid ? {base_page[metadata[pending_id]],ordinal[pending_id][6:0],9'b0} : '0;

    logic [1:0] available;
    logic [1:0] selected[2];
    always_comb begin
        available='0;
        selected[0]='0;
        selected[1]='0;
        for (int i=0; i<4; i++) begin
            if (issued[i] && ordinal[i]==next_retire[metadata[i]] &&
                received[i]-consumed[i] >= (metadata[i] ? count_t'(META_BEATS) : count_t'(RAW_BEATS))) begin
                available[metadata[i]]=1'b1;
                selected[metadata[i]]=2'(i);
            end
        end
    end
    wire [1:0] r=selected[0], m=selected[1];
    assign raw_valid = run && active[0] && available[0];
    assign meta_valid = run && active[1] && available[1];
    assign raw_last = raw_valid && next_retire[0]==127 && consumed[r]==count_t'(BEATS-RAW_BEATS);
    assign meta_last = meta_valid && next_retire[1]==63 && consumed[m]==count_t'(BEATS-META_BEATS);
    for (genvar i=0; i<RAW_BEATS; i++) begin : pack_payload
        assign raw_data[i*BEAT_BITS+:BEAT_BITS]=raw_valid ?
               buffer[r][INDEX_BITS'(consumed[r]+count_t'(i))] : '0;
    end
    for (genvar i=0; i<64; i++) begin : pack_metadata
        localparam integer CHUNK=i/(BEAT_BITS/8);
        localparam integer BYTE_INDEX=i%(BEAT_BITS/8);
        assign meta_data[(63-i)*8+:8]=meta_valid ?
               buffer[m][INDEX_BITS'(consumed[m]+count_t'(CHUNK))][BYTE_INDEX*8+:8] : '0;
    end

    // Once a command crosses this boundary, only its actual return beats
    // clear its debt. Session cancellation discards buffered bytes but keeps
    // every accepted tag unavailable, even if idle is reported prematurely.
    always_ff @(posedge clk) begin
        if (!rst_n) awaiting_return<='0;
        else begin
            if (cmd_valid && cmd_ready) begin
                awaiting_return[pending_id]<=1;
                received[pending_id]<='0;
            end
            if (rsp_valid && awaiting_return[rsp_id]) begin
                received[rsp_id]<=received[rsp_id]+1'b1;
                if (received[rsp_id]==count_t'(BEATS-1)) awaiting_return[rsp_id]<=0;
            end
        end
    end

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            quarantine<=1; failed<=0; active<='0; owned<='0; issued<='0; pending<=0;
        end else if (draining || malformed || group_fence) begin
            if (clear) failed<=0;
            else if (!quarantine && !cancel && malformed) failed<=1;
            // Cold reset additionally requires a quiescent PHY. A warm
            // clear or withdrawal also waits for locally recorded commands.
            quarantine<=!phy_idle || rsp_valid || (|awaiting_return);
            active<='0; owned<='0; issued<='0; pending<=0;
        end else begin
            if (payload_slot && payload_request) begin
                active[0]<=1; base_page[0]<=payload_page; next_issue[0]<=0; next_retire[0]<=0;
            end
            if (meta_accept && meta_req) begin
                active[1]<=1; base_page[1]<=meta_block; next_issue[1]<=0; next_retire[1]<=0;
            end
            if (!pending && !(&owned) && (need_metadata || need_payload)) begin
                pending<=1;
                pending_id<=free_id;
                owned[free_id]<=1;
                metadata[free_id]<=select_metadata;
                ordinal[free_id]<=next_issue[select_metadata];
                consumed[free_id]<='0;
                next_issue[select_metadata]<=next_issue[select_metadata]+1'b1;
            end
            if (cmd_valid && cmd_ready) begin
                issued[pending_id]<=1;
                pending<=0;
            end
            if (rsp_valid) begin
                buffer[rsp_id][INDEX_BITS'(received[rsp_id])]<=rsp_data;
            end
            if (raw_valid && raw_ready) begin
                if (consumed[r]==count_t'(BEATS-RAW_BEATS)) begin
                    owned[r]<=0; issued[r]<=0;
                    next_retire[0]<=next_retire[0]+1'b1;
                    if (raw_last) active[0]<=0;
                end else consumed[r]<=consumed[r]+count_t'(RAW_BEATS);
            end
            if (meta_valid && meta_ready) begin
                if (consumed[m]==count_t'(BEATS-META_BEATS)) begin
                    owned[m]<=0; issued[m]<=0;
                    next_retire[1]<=next_retire[1]+1'b1;
                    if (meta_last) active[1]<=0;
                end else consumed[m]<=consumed[m]+count_t'(META_BEATS);
            end
        end
    end
endmodule
