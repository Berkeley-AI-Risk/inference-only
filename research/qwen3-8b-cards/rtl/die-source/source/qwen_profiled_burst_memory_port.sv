// The field build fixes ENCRYPTED_WEIGHTS at elaboration. Its provisional
// plaintext has exactly one sink, the private model-verification buffer.
module qwen_profiled_burst_memory_port #(parameter integer DQ_BITS=64,parameter bit ENCRYPTED_WEIGHTS=0, parameter integer AES_LANES=4)(
    input logic clk, rst_n, clear, cancel, group_fence,
    input logic key_valid,input logic [255:0] private_key,output logic key_ready,
    output logic idle, payload_slot, meta_idle, meta_accept, fault,
    input logic payload_request, input logic [31:0] payload_page,
    input logic meta_req, input logic [31:0] meta_block,
    output logic raw_valid, raw_last, output logic [2047:0] raw_data, input logic raw_ready,
    output logic meta_valid, meta_last, output logic [511:0] meta_data, input logic meta_ready,
    output logic cmd_valid, input logic cmd_ready, output logic [1:0] cmd_id,
    output logic cmd_metadata, output logic [47:0] cmd_address,
    input logic rsp_valid, output logic rsp_ready, input logic [1:0] rsp_id,
    input logic [8*DQ_BITS-1:0] rsp_data, input logic rsp_last, rsp_error, phy_idle
);
    if(ENCRYPTED_WEIGHTS) begin: encrypted
        if(DQ_BITS!=64) initial $fatal(1,"Encrypted port requires DQ64");
        qwen_encrypted_burst_port #(.PRIVATE_VERIFY_BUFFER(1),.AES_LANES(AES_LANES)) port(.session_n(!clear && !cancel),.*);
    end else begin: authenticated_plaintext
        assign key_ready=0;
        qwen_burst_memory_port #(.DQ_BITS(DQ_BITS)) port(.*);
    end
endmodule
