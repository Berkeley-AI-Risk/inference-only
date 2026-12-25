// link_pqc_test_top: two ergo_link_pqc (die 0 at rank 0, die 1 at rank 1) of a
// two-die ring (CARD_RANKS = 2), for tb_link_pqc.cpp. SIMULATION ONLY. Every lane, the entropy port and the identity
// of each die are ports of this top: the bench carries each flit from one die's tx lane to the other's rx lane
// (lane 0 of die d to lane 0 of die 1-d, lane 1 likewise), so it can change, drop or replay flits, and it answers
// the entropy commands with words it records (to compute the expected masters with OpenSSL).
// Build with -DLKA_TEST (residue, eng_residue).
module link_pqc_test_top (
    input  logic clk, rst_n,
    input  logic [1:0] clear, start,
    input  logic [1:0][7:0] otp_min_version,
    input  logic [1:0][63:0] die_id,
    input  logic [1:0][255:0] static_sk, static_pk,
    input  logic [1:0][1:0][63:0] peer_id,
    input  logic [1:0][1:0][255:0] peer_pk, psk,
    output logic [1:0] ent_valid, ent_gen,
    input  logic [1:0] ent_ready, ent_done, ent_fault,
    input  logic [1:0][255:0] ent_word,
    output logic [1:0][1:0] tx_valid, input logic [1:0][1:0] tx_ready, output logic [1:0][1:0][255:0] tx_data,
    input  logic [1:0][1:0] rx_valid, output logic [1:0][1:0] rx_ready, input logic [1:0][1:0][255:0] rx_data,
    output logic [1:0] linked, busy, fault, cast_pass, cast_fail, cast_busy, residue, eng_residue,
    output logic [1:0][1:0][255:0] tx_master, rx_master,
    output logic [1:0][7:0] tok, tokn
);
    for (genvar d = 0; d < 2; d++) begin: die
        ergo_link_pqc #(.CARD_RANKS(2)) u (.clk, .rst_n, .clear(clear[d]), .start(start[d]), .my_rank(1'(d)),
            .otp_min_version(otp_min_version[d]), .die_id(die_id[d]), .static_sk(static_sk[d]), .static_pk(static_pk[d]),
            .peer_id(peer_id[d]), .peer_pk(peer_pk[d]), .psk(psk[d]),
            .ent_valid(ent_valid[d]), .ent_gen(ent_gen[d]), .ent_ready(ent_ready[d]), .ent_done(ent_done[d]),
            .ent_fault(ent_fault[d]), .ent_word(ent_word[d]),
            .tx_valid(tx_valid[d]), .tx_ready(tx_ready[d]), .tx_data(tx_data[d]),
            .rx_valid(rx_valid[d]), .rx_ready(rx_ready[d]), .rx_data(rx_data[d]),
            .linked(linked[d]), .busy(busy[d]), .fault(fault[d]), .tx_master(tx_master[d]), .rx_master(rx_master[d]),
            .linked_token(tok[d]), .linked_token_n(tokn[d]),
            .cast_pass(cast_pass[d]), .cast_fail(cast_fail[d]), .cast_busy(cast_busy[d]));
        assign residue[d] = u.residue;
        assign eng_residue[d] = u.eng_residue;   // the die's two ML-KEM engines alone (meaningful during the CAST too)
    end
endmodule
