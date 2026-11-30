// Production greedy service: the public client supplies only token commands.
// Key provisioning, field credentials and physical interfaces are separate.
module qwen_clocked_serving_group import qwen_card_shape::*; #(
    parameter integer DQ_BITS=64,parameter bit ENCRYPTED_WEIGHTS=0,
    parameter bit SKIP_PREFIX_HEAD=1,SAMPLED_HEAD=0,
    parameter int AES_LANES=4, EARLY_ROOT=0,
    parameter int N=3, K=2,
    parameter logic [N-1:0][127:0] KEY_IDS='0,
    parameter logic [N-1:0][255:0] KEY_ROOTS='0,
    parameter logic [127:0] HOME_ID='0,
    parameter logic [255:0] HOME_ROOT='0,
    parameter int unsigned MAX_RUN_SECONDS=60, MAX_HOME_SECONDS=86400
)(
    input logic clk,rst_n,clear,production,tamper_trip,clock_good,manifest_intact,
    input logic [63:0] seconds_now, input logic [127:0] load_nonce,
    input logic [CARD_RANKS-1:0] rank_online, withdraw,
    input logic nv_valid,nv_allow, input logic [63:0] nv_epoch,
    input logic [255:0] nv_model,nv_deployment,
    output logic write_request,write_allow,output logic [63:0] write_epoch,
    output logic [255:0] write_model,write_deployment,
    input logic treaty_byte_valid,treaty_last,input logic [7:0] treaty_byte,
    output logic treaty_byte_ready,treaty_processed,treaty_current,
    input logic home_byte_valid,home_last,input logic [7:0] home_byte,
    output logic home_byte_ready,home_processed,home_accepted,
    output logic [CARD_RANKS-1:0] rank_permitted,output logic protected_use,
    input logic [CARD_RANKS-1:0] rank_clk,input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic [63:0] sample_seed_lo,sample_seed_hi,input logic [1:0] sample_temperature,
    input logic command_valid,input logic [1:0] command,input logic [17:0] input_token,
    output logic command_ready,rejected,
    // Dedicated trusted provisioning endpoint on each local rank clock.
    input logic [CARD_RANKS-1:0] weight_key_valid,output logic [CARD_RANKS-1:0] weight_key_ready,
    input logic [256*CARD_RANKS-1:0] private_weight_keys,
    output logic [CARD_RANKS*CARD_BANKS-1:0] burst_valid, input logic [CARD_RANKS*CARD_BANKS-1:0] burst_ready,output logic [CARD_RANKS*CARD_BANKS-1:0][1:0] burst_id,
    output logic [CARD_RANKS*CARD_BANKS-1:0] burst_metadata,output logic [CARD_RANKS*CARD_BANKS-1:0][47:0] burst_address,
    input logic [CARD_RANKS*CARD_BANKS-1:0] rsp_valid,output logic [CARD_RANKS*CARD_BANKS-1:0] rsp_ready,input logic [CARD_RANKS*CARD_BANKS-1:0][1:0] rsp_id,
    input logic [CARD_RANKS*CARD_BANKS-1:0][8*DQ_BITS-1:0] rsp_data,input logic [CARD_RANKS*CARD_BANKS-1:0] rsp_last,rsp_error,phy_idle,
    input logic [CARD_RANKS-1:0] record_idle,output logic [CARD_RANKS-1:0] cmd_valid,input logic [CARD_RANKS-1:0] cmd_ready,output logic [CARD_RANKS-1:0] cmd_write,
    output logic [CARD_RANKS*KV_ADDRESS_BITS-1:0] cmd_address,output logic [CARD_RANKS-1:0] write_valid,input logic [CARD_RANKS-1:0] write_ready,
    output logic [256*CARD_RANKS-1:0] write_data,output logic [CARD_RANKS-1:0] write_last,input logic [CARD_RANKS-1:0] ack_valid,ack_error,output logic [CARD_RANKS-1:0] ack_ready,
    input logic [CARD_RANKS-1:0] read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic [CARD_RANKS-1:0] read_ready,
    output logic [CARD_RANKS-1:0] abort_rank,
    output logic result_valid,input logic result_ready,output logic [17:0] result_token,output logic done,fault
`ifdef FFN_TEST_PROBES
    ,output logic probe_prefix_retire, output logic [CARD_RANKS-1:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [CARD_RANKS-1:0][127:0] probe_operand,
    output logic [CARD_RANKS-1:0][5:0] probe_layer,output logic [2*CARD_RANKS-1:0] probe_sent,output logic [CARD_RANKS-1:0] probe_stage_commit,probe_live
`endif
);
`ifdef FFN_TEST_PROBES
    assign probe_prefix_retire=(prefix_valid && prefix_ready) ||
                               (core_result_valid && core_result_ready && !result_valid);
`endif
    initial if (SAMPLED_HEAD && !SKIP_PREFIX_HEAD)
        $fatal(1,"seeded execution requires prefix-only numerical retirement");
    logic session_clear,bind_valid,bind_ready,core_start,core_start_ready;
    logic prefix_only,prefix_valid,prefix_ready;
    logic core_result_valid,core_result_ready,core_fault;
    logic [31:0] bind_generation;
    logic [17:0] core_token,core_result_token;
    qwen_field_authority #(.N(N),.K(K),.KEY_IDS(KEY_IDS),.KEY_ROOTS(KEY_ROOTS),
        .HOME_ID(HOME_ID),.HOME_ROOT(HOME_ROOT),.MAX_RUN_SECONDS(MAX_RUN_SECONDS),
        .MAX_HOME_SECONDS(MAX_HOME_SECONDS)) authority(.*);
    // Extend even a sub-cycle policy loss through a management edge so the
    // tape discards the old generation together with the rank controllers.
    wire authority_n=protected_use && rst_n;
    logic tape_permit;
    always_ff @(posedge clk or negedge authority_n) begin
        if(!authority_n) tape_permit<=0; else tape_permit<=1;
    end
    qwen_token_tape #(.SKIP_PREFIX_HEAD(SKIP_PREFIX_HEAD)) tape(.permit(tape_permit),.*);
    qwen_clocked_burst_group #(.AES_LANES(AES_LANES),.EARLY_ROOT(EARLY_ROOT),.DQ_BITS(DQ_BITS),.ENCRYPTED_WEIGHTS(ENCRYPTED_WEIGHTS),.SAMPLED_HEAD(SAMPLED_HEAD)) compute(.permit(tape_permit),.clear(session_clear),
        .start(core_start),.start_ready(core_start_ready),.token(core_token),
        .result_valid(core_result_valid),.result_ready(core_result_ready),.result_token(core_result_token),
        .done(),.fault(core_fault),.*);
endmodule
