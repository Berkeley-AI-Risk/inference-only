// The numerical command bridge holds draw_word/temperature through all rank
// launch acknowledgements. Only the public tape's result handshake rotates RNG.
module qwen_session_draw(
    input logic clk,session_n,bind_fire,launch,public_commit,
    input logic [63:0] seed_lo,seed_hi,input logic [1:0] bind_temperature,
    output logic [63:0] draw_word,output logic [1:0] temperature
);
    logic [63:0] lo,hi;
    wire [63:0] sum=lo+hi,mixed=lo^hi;
    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) begin lo<=0;hi<=0;draw_word<=0;temperature<=0;end
        else if(bind_fire) begin
            lo<=(seed_lo==0 && seed_hi==0) ? 64'd1 : seed_lo;
            hi<=seed_hi;temperature<=bind_temperature;draw_word<=0;
        end else begin
            if(launch) draw_word<={sum[46:0],sum[63:47]}+lo;
            if(public_commit && temperature!=0) begin
                lo<={lo[14:0],lo[63:15]}^mixed^(mixed<<21);
                hi<={mixed[35:0],mixed[63:36]};
            end
        end
    end
endmodule
