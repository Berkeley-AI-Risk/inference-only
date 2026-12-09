// A stale valid held across withdrawal cannot load a key into a fresh group.
// The trusted provisioner observes ready on this die and holds key/valid
// through a local clock edge. The private payload never enters the host tape.
//
// Zeroize (DESIGN.md Z41; k3-lka1-z, the design team, the design review, 2026-11-30): no weight key is accepted until the
// die's erasure has completed. `erased` is the die's own erase-complete output (qwen_compute_die: !flush, low from
// the entry of reset, CLEAR, permit loss or fault until its 4,096-clock hold has expired). While it is low,
// provision_ready is low, so neither the provisioner nor any bank's opener (key_valid = provision_valid &&
// provision_ready) can take a key, and saw_idle is cleared, so a key offer held through the hold is not taken
// when it ends: the provisioner must show valid low after erasure and then offer again (the fresh-valid rule).
// `erased` is a synchronous qualifier only; the asynchronous clear stays on session_n, whose drivers are a reset
// pin, the rank's live pin and the latched revocation flop.
//
// FAULT HARDENING (the design review, from frozen k3-lka1-z2s sha256
// 56acc1b9fee543bc0e025bfd875e64c8987dd97d1bf3507d81190a7f8f7b7991). Fault-free behaviour is unchanged (the
// two erase lines are high together when there is no fault); K4 adds one input port. Changes (README "qwen_rank_weight_key_gate"):
//  K1 `keyed` is four flops set together; any one set closes the gate and reports keyed (fail closed), so
//     one upset cannot reopen the gate for a second key in the same session.
//  K2 `saw_idle` is two flops; both must be set to open the gate, and both clear while not erased.
//  K3 The gate needs `erased` on this clock and on the previous one (erased_q).
//  K4 A second, independent erase-complete line from the die (`erased_b`, qwen_compute_die D3) is required
//     the same way, so a glitch on one line, even in the first clock of an erase, cannot open the gate.
//     This adds one input port; card_rank.sv and card/qwen_clocked_burst_group.sv connect it.
module qwen_rank_weight_key_gate(
    input logic clk,session_n,erased,erased_b,all_banks_ready,provision_valid,
    output logic provision_ready,keyed
);
    (* keep = "true", dont_touch = "true" *) logic [1:0] saw_idle;
    (* keep = "true", dont_touch = "true" *) logic [3:0] keyed_q;
    (* keep = "true", dont_touch = "true" *) logic erased_q,erased_b_q;
    assign keyed=|keyed_q;
    assign provision_ready=session_n && erased && erased_q && erased_b && erased_b_q && (&saw_idle) && !(|keyed_q) && all_banks_ready;
    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) begin keyed_q<=0;saw_idle<=0;erased_q<=0;erased_b_q<=0;end
        else begin
            erased_q<=erased;erased_b_q<=erased_b;
            if(!erased || !erased_b) saw_idle<=0;
            else if(!provision_valid) saw_idle<=2'b11;
            if(provision_valid && provision_ready) keyed_q<=4'hf;
        end
    end
endmodule
