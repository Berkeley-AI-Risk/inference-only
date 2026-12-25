// ergo_vec has one request in flight. QK and AO are consecutive
// program steps. The registered qk_valid pulse is seen in the first AO cycle.
// Reject stale or unsolicited data before it can enter the vector registers.
// WAIT_LIMIT is an availability bound from that pulse, including any memory
// stalls before the K/V path starts attention. The path's R13 starts later.
module ergo_kv_ao_guard #(
    parameter int WAIT_LIMIT = 16777216,
    localparam int AW = WAIT_LIMIT > 1 ? $clog2(WAIT_LIMIT) : 1
)(
    input logic clk, rst_n, await_ao,
    input logic qk_valid,
    input logic [7:0] qk_layer, qk_user,
    output logic [31:0] qk_seq,
    input logic ao_valid, ao_valid_n,
    input logic [7:0] ao_layer, ao_user,
    input logic [31:0] ao_seq,
    input logic data_bad,
    output logic ao_take, protocol_fault, logic_fault
);
    if (WAIT_LIMIT < 1) begin : invalid_limit
        $fatal(1, "ergo_kv_ao_guard requires a positive WAIT_LIMIT");
    end
    logic waiting;
    logic [47:0] expected;
    logic [AW-1:0] age;
    wire response = ao_valid && !ao_valid_n;
    wire match_label = expected == {ao_layer, ao_user, ao_seq};

    // Only checks of redundant on-die state use the lifetime counter.
    // A response that never comes, arrives out of order or carries the
    // wrong tuple is a protocol event, even when the deadline also expires.
    wire bad_l = ao_valid == ao_valid_n || (response && data_bad);
    wire bad_d = await_ao != (waiting || qk_valid) || (waiting && qk_valid) ||
                 (response && (!waiting || !match_label)) ||
                 (waiting && !response && age == AW'(WAIT_LIMIT - 1));
    wire failed = logic_fault || protocol_fault;
    assign ao_take = rst_n && response && !failed && !bad_l && !bad_d;

    always_ff @(posedge clk)
        if (!rst_n) logic_fault <= 1'b0;
        else if (!failed && bad_l) logic_fault <= 1'b1;
    always_ff @(posedge clk)
        if (!rst_n) protocol_fault <= 1'b0;
        else if (!failed && !bad_l && bad_d) protocol_fault <= 1'b1;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            waiting <= 1'b0;
            qk_seq <= 32'd1;
            expected <= '0;
            age <= '0;
        end else if (!failed && !bad_l && !bad_d) begin
            if (qk_valid) begin
                waiting <= 1'b1;
                expected <= {qk_layer, qk_user, qk_seq};
                qk_seq <= qk_seq + 1'b1;
                age <= '0;
            end else if (ao_take) waiting <= 1'b0;
            else if (waiting) age <= age + 1'b1;
        end
    end
endmodule
