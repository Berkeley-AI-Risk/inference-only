module test_page;
    bit clk, reset_n, request, returned, altered;
    wire valid, fault, read_page, outstanding;
    wire [21:0] address;
    wire signed [15:0] word;
    bit [255:0] page [0:127];
    bit [255:0] data;
    int beats;

    authenticated_weight_page dut (
        .clk(clk), .rst_n(reset_n), .clear_i(1'b0), .req_i(request), .word_addr_i(21'd0),
        .valid_o(valid), .error_o(fault), .word_o(word), .mem_req_o(read_page),
        .mem_ready_i(1'b1), .mem_addr_o(address), .mem_valid_i(returned),
        .mem_data_i(data), .outstanding_o(outstanding)
    );

    always #1 clk = !clk;
    always @(posedge clk) begin
        returned <= read_page;
        if (read_page) begin
            if (beats >= 128 || int'(address) != 32 * beats || outstanding)
                $fatal(1, "Unexpected page read");
            // The requested word is at the beginning. Change only the last beat.
            data <= page[beats] ^ ((altered && beats == 127) ? 256'd1 : 256'd0);
            beats <= beats + 1;
        end
    end

    initial begin
        repeat (8000) @(posedge clk);
        $fatal(1, "Page timeout");
    end

    initial begin
        altered = $test$plusargs("alter");
        $readmemh("page.hex", page);
        repeat (3) @(negedge clk);
        reset_n = 1;
        request = 1;
        @(negedge clk);
        request = 0;
        while (!valid && !fault) begin
            if (word !== 0) $fatal(1, "Unverified word");
            @(negedge clk);
        end
        if (beats != 128 || outstanding) $fatal(1, "Incomplete page");
        if (altered) begin
            if (valid) $fatal(1, "PAGE_ACCEPTED_ALTERED");
            if (!fault || word !== 0) $fatal(1, "Page fault missing");
            $display("PASS page refused changed final beat");
        end else begin
            if (!valid || fault || word !== page[0][15:0]) $fatal(1, "Genuine page rejected");
            $display("PASS page returned word zero");
        end
        $finish;
    end
endmodule
