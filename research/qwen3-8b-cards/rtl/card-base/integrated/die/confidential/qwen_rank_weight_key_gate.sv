// A stale valid held across withdrawal cannot load a key into a fresh group.
// The trusted provisioner observes ready on this die and holds key/valid
// through a local clock edge. The private payload never enters the host tape.
module qwen_rank_weight_key_gate(
    input logic clk,session_n,all_banks_ready,provision_valid,
    output logic provision_ready,keyed
);
    logic saw_idle;
    assign provision_ready=session_n && saw_idle && !keyed && all_banks_ready;
    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) begin keyed<=0;saw_idle<=0;end
        else begin
            if(!provision_valid) saw_idle<=1;
            if(provision_valid && provision_ready) keyed<=1;
        end
    end
endmodule
