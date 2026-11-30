// ASIC reference top, with one common synchronous enforcement domain.
module authorized_qwen_group #(
    parameter int N=3, K=2,
    parameter logic [N-1:0][127:0] KEY_IDS='0,
    parameter logic [N-1:0][255:0] KEY_ROOTS='0,
    parameter logic [127:0] HOME_ID='0,
    parameter logic [255:0] HOME_ROOT='0,
    parameter int unsigned MAX_RUN_SECONDS=60, MAX_HOME_SECONDS=86400
)(
    input logic clk,rst_n,clear,production,tamper_trip,clock_good,manifest_intact,
    input logic [63:0] seconds_now, input logic [127:0] load_nonce,
    input logic [7:0] rank_online, withdraw,
    input logic nv_valid,nv_allow, input logic [63:0] nv_epoch,
    input logic [255:0] nv_model,nv_deployment,
    output logic write_request,write_allow,output logic [63:0] write_epoch,
    output logic [255:0] write_model,write_deployment,
    input logic treaty_byte_valid,treaty_last,input logic [7:0] treaty_byte,
    output logic treaty_byte_ready,treaty_processed,treaty_current,
    input logic home_byte_valid,home_last,input logic [7:0] home_byte,
    output logic home_byte_ready,home_processed,home_accepted,
    output logic [7:0] rank_permitted,output logic protected_use,
    input logic links_idle,
    input logic bind_valid,output logic bind_ready,input logic [31:0] bind_generation,
    input logic [2047:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,
    input logic [63:0] memory_idle,payload_slot,raw_valid,raw_last,output logic [63:0] payload_request,raw_ready,
    output logic [2047:0] payload_page,input logic [131071:0] raw_data,
    input logic [63:0] meta_accept,meta_valid,meta_last,meta_idle,input logic [32767:0] meta_data,
    output logic [63:0] meta_req,meta_ready,output logic [2047:0] meta_block,
    input logic [7:0] record_idle,output logic [7:0] cmd_valid,input logic [7:0] cmd_ready,output logic [7:0] cmd_write,
    output logic [271:0] cmd_address,output logic [7:0] write_valid,input logic [7:0] write_ready,
    output logic [2047:0] write_data,output logic [7:0] write_last,input logic [7:0] ack_valid,ack_error,output logic [7:0] ack_ready,
    input logic [7:0] read_valid,read_last,read_error,input logic [2047:0] read_data,output logic [7:0] read_ready,
    output logic abort_memory,output logic [15:0] tx_valid,input logic [15:0] tx_ready,output logic [4095:0] tx_data,
    input logic [15:0] rx_valid,output logic [15:0] rx_ready,input logic [4095:0] rx_data,
    output logic result_valid,input logic result_ready,output logic [17:0] result_token,output logic done,fault
);
    qwen_field_authority #(.N(N),.K(K),.KEY_IDS(KEY_IDS),.KEY_ROOTS(KEY_ROOTS),
        .HOME_ID(HOME_ID),.HOME_ROOT(HOME_ROOT),.MAX_RUN_SECONDS(MAX_RUN_SECONDS),
        .MAX_HOME_SECONDS(MAX_HOME_SECONDS)) authority(.*);
    qwen_compute_group compute(.bind_tape(1'b0),.job_tape(1'b0),.clear_tapes(2'b00),.result_tape(),
`ifdef FFN_TEST_PROBES
        .probe_vocabulary_start(),
`endif
        .prefix_only(1'b0),.prefix_valid(),.prefix_ready(1'b0),.permit(protected_use),.*);
endmodule
