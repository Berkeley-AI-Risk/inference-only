// Contract abstraction. All four opener outputs vary independently every
// clock, including during reset, stalls and simultaneous control events.
module w4_record (
    input logic clk, rst_n, wipe, enable,
    input logic in_valid, output logic in_ready,
    input logic decrypt,
    input logic [255:0] key,
    input logic [31:0] session,
    input logic [1:0] src, dst,
    input logic [5:0] layer,
    input logic [3:0] kind,
    input logic [15:0] position, index,
    input logic [2559:0] in_data,
    output logic out_valid, input logic out_ready,
    output logic [2559:0] out_data,
    output logic fault
);
    (* anyseq *) logic ready, opened, failed;
    (* anyseq *) logic [2559:0] plain;
    assign in_ready = ready;
    assign out_valid = opened;
    assign out_data = plain;
    assign fault = failed;
endmodule
