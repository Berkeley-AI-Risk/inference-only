// A stale valid held across withdrawal cannot load a key into a fresh group.
// The trusted provisioner observes ready on this die and holds key/valid
// through a local clock edge. The private payload never enters the host tape.
//
// Zeroize (DESIGN.md Z41; k3-lka1-z, zeroization worker, internal review, 2026-11-30): no weight key is accepted until the
// die's erasure has completed. `erased` is the die's own erase-complete output (qwen_compute_die: !flush, low from
// the entry of reset, CLEAR, permit loss or fault until its 4,096-clock hold has expired). While it is low,
// provision_ready is low, so neither the provisioner nor any bank's opener (key_valid = provision_valid &&
// provision_ready) can take a key, and saw_idle is cleared, so a key offer held through the hold is not taken
// when it ends: the provisioner must show valid low after erasure and then offer again (the fresh-valid rule).
// `erased` is a synchronous qualifier only; the asynchronous clear stays on session_n, whose drivers are a reset
// pin, the rank's live pin and the latched revocation flop.
module qwen_rank_weight_key_gate(
    input logic clk,session_n,erased,all_banks_ready,provision_valid,
    output logic provision_ready,keyed
);
    logic saw_idle;
    assign provision_ready=session_n && erased && saw_idle && !keyed && all_banks_ready;
    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) begin keyed<=0;saw_idle<=0;end
        else begin
            if(!erased) saw_idle<=0;
            else if(!provision_valid) saw_idle<=1;
            if(provision_valid && provision_ready) keyed<=1;
        end
    end
endmodule
