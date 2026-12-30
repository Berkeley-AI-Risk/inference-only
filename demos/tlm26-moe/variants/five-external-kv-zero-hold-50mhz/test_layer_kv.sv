// Exercise the routed cache at its decoder and DDR ports. Two positions,
// all five layers, four groups per layer, eight lanes per key or value.
module test_layer_kv;
    bit clk, rst_n, capture, value_lane, append, fetch, commit_token, altered;
    bit [4:0] lane;
    bit [31:0] data_in;
    bit [2:0] layer;
    bit [8:0] position;
    bit [1:0] grp;
    bit [7:0] read_position;
    bit read_v;
    bit [2:0] read_lane;
    wire [31:0] operand;
    wire head_ready, done, failed, idle, req, wr;
    wire [21:0] addr;
    wire [255:0] wdata;
    bit returned, changed;
    bit [255:0] rdata;

    tlm_layer_kv #(.EXTERNAL_LAYERS(5)) cache (
        .clk(clk), .rst_n(rst_n), .clear_i(1'b0), .abort_i(1'b0),
        .capture_i(capture), .capture_v_i(value_lane), .capture_lane_i(lane),
        .capture_data_i(data_in), .layer_i(layer), .append_i(append),
        .fetch_i(fetch), .commit_i(commit_token), .pos_i(position),
        .query_group_i(grp), .read_pos_i(read_position), .read_v_i(read_v),
        .read_lane_i(read_lane), .operand_o(operand), .head_ready_o(head_ready),
        .done_o(done), .failed_o(failed), .available_o(idle),
        .req_o(req), .write_o(wr), .ready_i(1'b1), .addr_o(addr),
        .wdata_o(wdata), .ret_i(returned), .rdata_i(rdata)
    );

    always #1 clk = !clk;
    initial begin
        repeat (40000) @(posedge clk);
        $fatal(1, "Cache timeout");
    end

    // Return only data written by this DUT. Each slot has a header and room
    // for 256 K/V pairs. Only its first two pairs are needed in this test.
    localparam int BASE = 'h300000, STRIDE = 32 + 256 * 64;
    bit [255:0] memory [0:99];
    bit written [0:99];
    always @(posedge clk) begin
        integer offset, index;
        returned <= 0;
        if (req) begin
            offset = int'(addr) - BASE;
            if (offset < 0 || offset >= 20 * STRIDE || offset % 32 != 0 ||
                offset % STRIDE >= 5 * 32)
                $fatal(1, "Unexpected address %h", addr);
            index = (offset / STRIDE) * 5 + (offset % STRIDE) / 32;
            if (wr) begin
                memory[index] <= wdata;
                written[index] <= 1;
            end else begin
                if (!written[index]) $fatal(1, "Read before write");
                returned <= 1;
                // For position 1, change one bit of a previously committed K.
                // Keep the header, the new pair and all other beats intact.
                if (altered && position == 1 && index == 19 * 5 + 1) begin
                    if (changed) $fatal(1, "Repeated injection");
                    changed <= 1;
                    rdata <= memory[index] ^ 256'd1;
                end else rdata <= memory[index];
            end
        end
    end

    function automatic [31:0] sample(input bit pos, input bit is_v, input bit [4:0] i);
        sample = {22'h12345, pos, layer, is_v, i};
    endfunction

    task automatic wait_ack;
        while (!done) begin
            if (failed || head_ready || operand !== 0)
                $fatal(1, "Unexpected response to append or commit");
            @(negedge clk);
        end
        @(negedge clk);
        if (!idle || failed) $fatal(1, "Cache did not return to idle");
    endtask

    task automatic check_group;
        fetch = 1;
        @(negedge clk);
        fetch = 0;
        while (!failed) begin
            if (changed && (head_ready || done || operand !== 0))
                $fatal(1, "ALTERED_RECORD_EXPOSED");
            if (done) break;
            if (head_ready || operand !== 0) $fatal(1, "Operand exposed before verification");
            @(negedge clk);
        end
        if (failed) begin
            if (!changed || head_ready || done || operand !== 0)
                $fatal(1, "Unexpected failure or operand");
            repeat (4) begin
                @(negedge clk);
                if (!failed || head_ready || done || idle || operand !== 0)
                    $fatal(1, "Failure did not stay closed");
            end
            $display("PASS altered record refused before use");
            $finish;
            return;
        end
        if (!head_ready) $fatal(1, "No verified head");
        for (int p = 0; p <= int'(position); p++) begin
            for (int i = 0; i < 16; i++) begin
                read_position = p[7:0];
                read_v = i[3];
                read_lane = i[2:0];
                @(negedge clk);
                if (failed || !head_ready ||
                    operand !== sample(p[0], read_v, {grp, read_lane}))
                    $fatal(1, "Genuine operand mismatch");
            end
        end
    endtask

    initial begin
        altered = $test$plusargs("alter");
        repeat (3) @(negedge clk);
        rst_n = 1;
        for (int p = 0; p < 2; p++) begin
            position = p[8:0];
            for (int l = 0; l < 5; l++) begin
                layer = l[2:0];
                for (int i = 0; i < 64; i++) begin
                    capture = 1;
                    value_lane = i[5];
                    lane = i[4:0];
                    data_in = sample(p[0], value_lane, lane);
                    @(negedge clk);
                end
                capture = 0;
                append = 1;
                @(negedge clk);
                append = 0;
                wait_ack();
                for (int g = 0; g < 4; g++) begin
                    grp = g[1:0];
                    check_group();
                end
            end
            commit_token = 1;
            @(negedge clk);
            commit_token = 0;
            wait_ack();
        end
        if (altered || changed) $fatal(1, "Missing rejection");
        $display("PASS 40 genuine groups, 960 K/V operands, 2 commits");
        $finish;
    end
endmodule
