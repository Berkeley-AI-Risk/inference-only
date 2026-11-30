// One reused BF16 adder per die. The attention residual is saved concurrently
// with the upstream normalized vector. Only a complete new result is readable.
module ffn_residual(
    input logic clk,rst_n,clear,begin_job,
    input logic save, input logic [127:0] original,
    input logic in_valid, output logic in_ready,input logic [127:0] down,input logic in_last,
    output logic complete,fault, input logic [8:0] read_index,output logic [127:0] read_data
);
    logic [9:0] saved,loaded;
    logic [12:0] stored;
    logic issuing,failed;
    logic [2:0] lane;
    logic [127:0] old_line,down_line;
    logic [127:0] residual_mem[0:511];
    wire live=rst_n && !clear;
    logic add_ready,add_valid,add_error;
    logic [15:0] sum;
    assign fault=live && (failed || (add_valid && add_error) || (save && saved==512) ||
        (in_valid && loaded<512 && in_last!=(loaded==511)));
    assign complete=live && !fault && stored==4096;
    assign in_ready=live && !fault && saved==512 && loaded<512 && !issuing;
    always_ff @(posedge clk) begin
        if (live && save && saved<512) residual_mem[saved[8:0]]<=original;
        if (in_valid && in_ready) begin old_line<=residual_mem[loaded[8:0]]; down_line<=down; end
    end
    qwen_bf16_elementwise adder(.clk,.rst_n,.clear(clear || failed),
        .in_valid(issuing && live),.in_ready(add_ready),.multiply(1'b0),
        .a(old_line[16*lane+:16]),.b(down_line[16*lane+:16]),
        .out_valid(add_valid),.out_ready(1'b1),.result(sum),.out_error(add_error));
    for(genvar l=0;l<8;l++) begin: lanes
        logic [15:0] mem[0:511];
        always_ff @(posedge clk) begin
            if (live && add_valid && !add_error && !failed && stored<4096 && stored[2:0]==3'(l))
                mem[stored[11:3]]<=sum;
            read_data[16*l+:16]<=mem[read_index];
        end
    end
    always_ff @(posedge clk) begin
        if (!live || begin_job) begin saved<=0; loaded<=0; stored<=0; issuing<=0; lane<=0; failed<=0; end
        else if (fault) begin failed<=1; issuing<=0; end
        else begin
            if (save) saved<=saved+1'b1;
            if (in_valid && in_ready) begin loaded<=loaded+1'b1; issuing<=1; lane<=0; end
            if (issuing && add_ready) begin lane<=lane+1'b1; if (&lane) issuing<=0; end
            if (add_valid) stored<=stored+1'b1;
        end
    end
endmodule
