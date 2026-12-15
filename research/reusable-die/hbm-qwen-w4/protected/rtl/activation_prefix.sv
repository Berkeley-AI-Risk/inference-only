// A single ordered writer fills the current bank. A consumer may read only
// the contiguous prefix committed on earlier rising edges. No bypass.
module activation_prefix #(
    parameter integer DEPTH=1024
) (
    input wire clk, rst_n, live, bank,
    input wire [15:0] length, chunk,
    input wire act_we, act_bank, act_loaded,
    input wire [$clog2(DEPTH)-1:0] act_addr,
    input wire retire,
    output wire accept, ready, fault
);
    reg [15:0] written;
    reg failed;
    wire invalid=act_we && (!live || act_bank!=bank || length>DEPTH ||
                 written>=length || 16'(act_addr)!=written ||
                 act_loaded!=(written+16'd1==length));
    wire bad=invalid || (act_loaded && !act_we);
    assign fault=failed;
    assign accept=rst_n && act_we && !fault && !bad;
    assign ready=rst_n && live && !fault && !bad && chunk<written;
    always @(posedge clk) begin
        if(!rst_n) begin
            written<=0;
            failed<=0;
        end else begin
            if(bad) failed<=1;
            if(retire) written<=0;
            else if(accept) written<=written+16'd1;
        end
    end
endmodule
