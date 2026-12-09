// Per-rank weight-port revocation (the design review Item 3, P1-a; k2f3, the design team, 2026-11-30; k3: the
// the design team P2/P3 findings on the design review: a sticky error output, a defined reset, and the weight-key gate).
// One module shared by the card (qwen_clocked_burst_group, the ASIC design) and the FPGA board top
// (card_rank), so the two cannot drift apart.
//
// An arithmetic fault, the halt or any port error revokes the rank until CLEAR (session_n low):
//  - port_session_end ends every weight port's session (its clear and cancel). That erases the opener's
//    expanded key, GHASH keys and AES state and the port's plaintext packing register;
//  - permit stays down, so the die holds its Z11 wipe and nothing binds again on erased keys;
//  - group_fence keeps its earlier meaning (halt or a port error fences public transfers at once).
//  - error (k3) is the rank's sticky error: the cause pulses (a port's fault drops with its session) or the
//    latched revocation, so the board's errors[r] and the card control see it until CLEAR;
//  - halted and revoked are reset asynchronously by rst_n (k3): a reset is itself a key-rotation cause, and the
//    ASIC needs no boot-time CLEAR to define them. The ports and the weight-key gate are closed during reset by
//    their own rst_n and by session_n.
// Bus ownership (the encrypted port's tag_debt) is on the ports' rst_n only, so an outstanding tag
// burst still drains while revoked. Recovery is CLEAR (session_n low) and a new weight key; the weight-key gate
// takes port_session_end as well (k3), so rank_keyed is low while revoked and no key is accepted until CLEAR.
module qwen_rank_revocation #(parameter integer BANKS=8)(
    input logic clk,rst_n,session_n,arithmetic_error,
    input logic [BANKS-1:0] port_error,
    output logic halted,revoked,
    output logic port_session_end,group_fence,permit,error
);
    always_ff @(posedge clk or negedge rst_n) begin
        if(!rst_n) halted<=0;
        else if(!session_n) halted<=0;
        else if(arithmetic_error) halted<=1;
    end
    always_ff @(posedge clk or negedge rst_n) begin
        if(!rst_n) revoked<=0;
        else if(!session_n) revoked<=0;
        else if(arithmetic_error || halted || (|port_error)) revoked<=1;
    end
    assign port_session_end=!session_n || revoked;
    assign group_fence=halted || (|port_error);
    assign permit=session_n && !(|port_error) && !revoked;
    assign error=arithmetic_error || (|port_error) || revoked;
endmodule
