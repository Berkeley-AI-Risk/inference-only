// link_session_gen: the die's own source of the link's session generation.
//
// The link's traffic keys and frame nonces are functions of (link master, generation, position, layer, stage), and
// the collective sequencer refuses a request whose {generation, position, layer} is below the last one it accepted
// under the same link masters. The die counts the generation itself, so the board can't make it go back:
//   * 0 while the link masters do not exist (`linked` low), so every set of masters starts at generation 0;
//   * when the die's own vector path asks for a collective whose {position, layer} is BELOW the last one it asked
//     for (a new session of the same masters has started again from an earlier position), the generation of that
//     request and of every later one is one higher.
// So under one set of masters a (generation, position, layer) only ever moves forward, whatever the board does, and
// no frame key or nonce can be asked for twice. The eight dies run the same schedule, so they step together; a die
// that steps alone asks with a generation its neighbours do not hold and every one of them faults on the frame
// descriptor (fail closed). The share binding (link_share_bind.sv) also puts the generation in every commitment.
// At the top value the count stays, the request is below the last one, and the sequencer refuses it (a fault).
//
// `generation` is combinational in the request (the sequencer samples it in the clock it accepts the request);
// `take` is that clock (req_valid && req_ready). `order` is whatever the die's link schedule sorts
// by inside a generation (position, then layer, most significant first).
module link_session_gen #(
    parameter int GW = 27,                          // generation bits
    parameter int OW = 28                           // bits of the order key
)(
    input  logic clk, rst_n,
    input  logic linked,                            // the link masters exist
    input  logic take,                              // a request is accepted in this clock
    input  logic [OW-1:0] order,                    // the request's {position, layer}
    output logic [GW-1:0] generation
);
    logic [GW-1:0] gen_q;
    logic [OW-1:0] last_q;
    logic have_q;
    wire back = have_q && order < last_q;
    wire top = &gen_q;
    assign generation = back && !top ? gen_q + 1'b1 : gen_q;
    always_ff @(posedge clk) begin
        if (!rst_n || !linked) begin gen_q <= '0; last_q <= '0; have_q <= 1'b0; end
        else if (take) begin gen_q <= generation; last_q <= order; have_q <= 1'b1; end
    end
endmodule
