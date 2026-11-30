// CARD_RANKS numerical dies with CARD_BANKS local memory ports each (eight and eight by default).
// The memory and mutable record interfaces use the clock of the die owning the corresponding bank.
// Die r owns memory ports [CARD_BANKS*r +: CARD_BANKS], record port r, the record key
// bind_record_keys[256*r +: 256] and the weight key private_weight_keys[256*r +: 256].
// k2 release die (card integrator card run, 2026-11-30): the die has no record-key input; the per-rank
// 256-bit word bind_record_keys[256*r +: 256] now drives the die's kv_entropy_seed_emulation port, as
// qwen_compute_group.sv and card_rank.sv of the k2f2 tree do.
// k2f3 (card integrator, 2026-11-30): the weight ports are revoked through qwen_rank_revocation, the module
// card_rank.sv of the k2f3 tree also uses (internal review Item 3, P1-a). Use this file through make_tree.sh CARD_BURST_GROUP.
// internal review: LINK_EMULATION selects the labelled FPGA emulation identity and entropy (1) or the ASIC OTP and
// TRNG (0); die r takes physical ring position r.
module qwen_clocked_burst_group import qwen_card_shape::*; #(parameter integer DQ_BITS=64,parameter bit ENCRYPTED_WEIGHTS=0,SAMPLED_HEAD=0,parameter int AES_LANES=4,EARLY_ROOT=0,parameter int LINK_EMULATION=1)(
    input logic clk,rst_n,clear,permit, input logic [CARD_RANKS-1:0] rank_clk,
    input logic [63:0] sample_seed_lo,sample_seed_hi,input logic [1:0] sample_temperature,
    input logic bind_valid,output logic bind_ready,input logic [31:0] bind_generation,
    input logic [256*CARD_RANKS-1:0] bind_record_keys,input logic [255:0] bind_peer_key,
    input logic start,output logic start_ready,input logic [17:0] token,
    input logic prefix_only,output logic prefix_valid,input logic prefix_ready,
    // Dedicated trusted provisioning endpoint on each local rank clock.
    input logic [CARD_RANKS-1:0] weight_key_valid,output logic [CARD_RANKS-1:0] weight_key_ready,
    input logic [256*CARD_RANKS-1:0] private_weight_keys,
    output logic [CARD_RANKS*CARD_BANKS-1:0] burst_valid,input logic [CARD_RANKS*CARD_BANKS-1:0] burst_ready,output logic [CARD_RANKS*CARD_BANKS-1:0][1:0] burst_id,
    output logic [CARD_RANKS*CARD_BANKS-1:0] burst_metadata,output logic [CARD_RANKS*CARD_BANKS-1:0][47:0] burst_address,
    input logic [CARD_RANKS*CARD_BANKS-1:0] rsp_valid,output logic [CARD_RANKS*CARD_BANKS-1:0] rsp_ready,input logic [CARD_RANKS*CARD_BANKS-1:0][1:0] rsp_id,
    input logic [CARD_RANKS*CARD_BANKS-1:0][8*DQ_BITS-1:0] rsp_data,input logic [CARD_RANKS*CARD_BANKS-1:0] rsp_last,rsp_error,phy_idle,
    input logic [CARD_RANKS-1:0] record_idle,output logic [CARD_RANKS-1:0] cmd_valid,input logic [CARD_RANKS-1:0] cmd_ready,output logic [CARD_RANKS-1:0] cmd_write,
    output logic [CARD_RANKS*KV_ADDRESS_BITS-1:0] cmd_address,output logic [CARD_RANKS-1:0] write_valid,input logic [CARD_RANKS-1:0] write_ready,
    output logic [256*CARD_RANKS-1:0] write_data,output logic [CARD_RANKS-1:0] write_last,input logic [CARD_RANKS-1:0] ack_valid,ack_error,output logic [CARD_RANKS-1:0] ack_ready,
    input logic [CARD_RANKS-1:0] read_valid,read_last,read_error,input logic [256*CARD_RANKS-1:0] read_data,output logic [CARD_RANKS-1:0] read_ready,
    output logic [CARD_RANKS-1:0] abort_rank,output logic result_valid,input logic result_ready,
    output logic [17:0] result_token,output logic done,fault
`ifdef FFN_TEST_PROBES
    ,output logic [CARD_RANKS-1:0] probe_vocabulary_start,probe_embedding_fire,probe_local_fire,output logic [CARD_RANKS-1:0][127:0] probe_operand,
    output logic [CARD_RANKS-1:0][5:0] probe_layer,output logic [2*CARD_RANKS-1:0] probe_sent,output logic [CARD_RANKS-1:0] probe_stage_commit,probe_live
`endif
);
    logic closed,granted,transport_fault,control_fault,management_reset_n,requested;
    logic [CARD_RANKS-1:0] rank_live,rank_reset_n,ready_bind,ready_start,local_bind,local_start;
    logic [CARD_RANKS-1:0] embed_offer,embed_accept,prepared,stage_accept,errors,prefix_present,token_present,prefix_take,token_take;
    logic [56:0] stage_tag[CARD_RANKS],commit_tag;
    logic [17:0] choices[CARD_RANKS];
    logic [CARD_RANKS-1:0] rank_keyed;
    logic [31:0] generation;
    logic [256*CARD_RANKS-1:0] record_keys;
    logic [255:0] peer_key;
    logic [17:0] active_token;
    logic active_prefix;
    logic [2*CARD_RANKS-1:0] tx_valid,tx_ready,rx_valid,rx_ready;
    logic [512*CARD_RANKS-1:0] tx_data,rx_data;
    wire policy_live=rst_n && !clear && permit;
    // An asynchronous loss is held until management has observed full closure.
    always_ff @(posedge clk or negedge policy_live) begin
        if(!policy_live) requested<=0;
        else if(closed) requested<=1;
    end
    assign fault=policy_live && (transport_fault || control_fault);
    qwen_peer_cdc_ring ring(.management_clk(clk),.cold_reset_n(rst_n),.management_reset_n,
        .run_request(requested && !fault),.rank_clk,.closed,.granted,.fault(transport_fault),
        .rank_live,.rank_reset_n,.tx_valid,.tx_ready,.tx_data,.rx_valid,.rx_ready,.rx_data);
    logic [63:0] draw_word;
    logic [1:0] draw_temperature;
    if(SAMPLED_HEAD) begin: sampling
        qwen_session_draw rng(.clk,.session_n(management_reset_n && policy_live && requested),
            .bind_fire(bind_valid && bind_ready),.launch(start && start_ready),
            .public_commit(result_valid && result_ready),.seed_lo(sample_seed_lo),.seed_hi(sample_seed_hi),
            .bind_temperature(sample_temperature),.draw_word,.temperature(draw_temperature));
    end else begin
        assign draw_word=0;assign draw_temperature=0;
    end
    qwen_clocked_decode_control control(.clk,.management_reset_n,.requested,.granted(granted && !transport_fault),
        .rank_clk,.rank_live,.bind_valid,.bind_ready,.bind_generation,.bind_record_keys,.bind_peer_key,.start,.start_ready,
        .token,.prefix_only,.local_bind_ready(ready_bind & rank_keyed),.local_start_ready(ready_start),.errors,.local_bind,.local_start,
        .generation,.record_keys,.peer_key,.active_token,.active_prefix,.embedding_prepared(embed_offer),.stage_prepared(prepared),
        .stage_tag,.choices,.prefix_present,.token_present,.embedding_commit(embed_accept),.stage_commit(stage_accept),
        .stage_commit_tag(commit_tag),.local_prefix_take(prefix_take),.local_token_take(token_take),
        .prefix_valid,.prefix_ready,.result_valid,.result_ready,.result_token,.done,.fault(control_fault));
`ifdef FFN_TEST_PROBES
    assign probe_sent=tx_valid & tx_ready;
    assign probe_stage_commit=stage_accept;
    assign probe_live=rank_live;
`endif
    for(genvar r=0;r<CARD_RANKS;r++) begin: dies
        logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,payload_request,raw_ready;
        logic [CARD_BANKS*32-1:0] payload_page,meta_block;
        logic [CARD_BANKS*2048-1:0] raw_data;
        logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,meta_req,meta_ready,port_error;
        logic [CARD_BANKS*512-1:0] meta_data;
        logic arithmetic_error,halted;
        logic [CARD_BANKS-1:0] bank_key_ready;
        logic revoked,port_session_end,group_fence,local_permit,rank_error;
        logic die_erased;   // k3-lka1-z (Z41): the die's erase-complete output
        if(ENCRYPTED_WEIGHTS) begin: private_key_receiver
            // k3-lka1-z (Z41, internal review): keys wait for the die's erased; a reset also ends the provisioning session.
            qwen_rank_weight_key_gate key_gate(.clk(rank_clk[r]),.session_n(rank_reset_n[r] && !port_session_end),.erased(die_erased),
                .all_banks_ready(&bank_key_ready),.provision_valid(weight_key_valid[r]),
                .provision_ready(weight_key_ready[r]),.keyed(rank_keyed[r]));
        end else begin: plaintext_reference
            assign rank_keyed[r]=1;
            assign weight_key_ready[r]=0;
        end
        // k2f3 (internal review Item 3, P1-a; k3: sticky errors, rst_n reset, key gate): latched die-wide revocation of the weight ports. An arithmetic fault, the
        // halt or any port error ends every weight port's session (clear and cancel) and holds the die's permit
        // down until CLEAR. The FPGA board top card_rank.sv instantiates the same module, so the two cannot
        // drift apart; qwen_rank_revocation.sv has the contract.
        qwen_rank_revocation #(.BANKS(CARD_BANKS)) revocation(.clk(rank_clk[r]),.rst_n(rank_reset_n[r]),.session_n(rank_live[r]),
            .arithmetic_error,.port_error,.halted,.revoked,.port_session_end,.group_fence,.permit(local_permit),.error(rank_error));
        assign errors[r]=rank_error;   // k3: sticky until CLEAR (release reviewer P2, internal review)
        for(genvar b=0;b<CARD_BANKS;b++) begin: banks
            localparam integer P=CARD_BANKS*r+b;
            logic offer,metadata;
            logic [1:0] id;
            logic [47:0] address;
            assign burst_valid[P]=offer && !arithmetic_error;
            assign burst_metadata[P]=burst_valid[P] && metadata;
            assign burst_id[P]=burst_valid[P] ? id : '0;
            assign burst_address[P]=burst_valid[P] ? address : '0;
            qwen_profiled_burst_memory_port #(.AES_LANES(AES_LANES),.DQ_BITS(DQ_BITS),.ENCRYPTED_WEIGHTS(ENCRYPTED_WEIGHTS)) port(.clk(rank_clk[r]),
                .key_valid(weight_key_valid[r] && weight_key_ready[r]),.key_ready(bank_key_ready[b]),
                .private_key(private_weight_keys[256*r+:256]),.rst_n(rank_reset_n[r]),
                .clear(port_session_end),.cancel(port_session_end),.group_fence(group_fence),
                .idle(memory_idle[b]),.fault(port_error[b]),.payload_slot(payload_slot[b]),.payload_request(payload_request[b]),
                .payload_page(payload_page[32*b+:32]),.meta_idle(meta_idle[b]),.meta_accept(meta_accept[b]),.meta_req(meta_req[b]),
                .meta_block(meta_block[32*b+:32]),.raw_valid(raw_valid[b]),.raw_data(raw_data[2048*b+:2048]),
                .raw_last(raw_last[b]),.raw_ready(raw_ready[b]),.meta_valid(meta_valid[b]),.meta_data(meta_data[512*b+:512]),
                .meta_last(meta_last[b]),.meta_ready(meta_ready[b]),.cmd_valid(offer),.cmd_ready(burst_ready[P] && !arithmetic_error),
                .cmd_metadata(metadata),.cmd_address(address),.cmd_id(id),
                .rsp_valid(rsp_valid[P]),.rsp_ready(rsp_ready[P]),.rsp_id(rsp_id[P]),.rsp_data(rsp_data[P]),
                .rsp_last(rsp_last[P]),.rsp_error(rsp_error[P]),.phy_idle(phy_idle[P]));
        end
        qwen_compute_die #(.EARLY_ROOT(EARLY_ROOT),.SAMPLED_HEAD(SAMPLED_HEAD),.LINK_EMULATION(LINK_EMULATION),.LINK_POSITION(r)) die(.bind_tape(1'b0),.job_tape(1'b0),.clear_tapes(2'b00),.result_tape(),.sample_temperature(draw_temperature),.sample_draw(draw_word),.clk(rank_clk[r]),.rst_n(rank_reset_n[r]),.clear(!rank_live[r]),.permit(local_permit),.erased(die_erased),
            .bind_valid(local_bind[r]),.bind_ready(ready_bind[r]),.bind_rank(RANK_BITS'(r)),.bind_generation(generation),
            .kv_entropy_seed_emulation(record_keys[256*r+:256]),.bind_peer_key(peer_key),.start(local_start[r]),
            .start_ready(ready_start[r]),.token(active_token),.prefix_only(active_prefix),.prefix_valid(prefix_present[r]),
            .prefix_ready(prefix_take[r]),.embedding_prepared(embed_offer[r]),.embedding_commit(embed_accept[r]),
            .prepared(prepared[r]),.prepared_tag(stage_tag[r]),.commit(stage_accept[r]),.commit_tag,
            .tx_valid(tx_valid[2*r+:2]),.tx_ready(tx_ready[2*r+:2]),.tx_data(tx_data[512*r+:512]),
            .rx_valid(rx_valid[2*r+:2]),.rx_ready(rx_ready[2*r+:2]),.rx_data(rx_data[512*r+:512]),
            .memory_idle,.payload_slot,.raw_valid,.raw_last,.payload_request,.raw_ready,.payload_page,.raw_data,
            .meta_accept,.meta_valid,.meta_last,.meta_idle,.meta_data,.meta_req,.meta_ready,.meta_block,
            .record_idle(record_idle[r]),.cmd_valid(cmd_valid[r]),.cmd_ready(cmd_ready[r]),.cmd_write(cmd_write[r]),
            .cmd_address(cmd_address[KV_ADDRESS_BITS*r+:KV_ADDRESS_BITS]),.write_valid(write_valid[r]),.write_ready(write_ready[r]),
            .write_data(write_data[256*r+:256]),.write_last(write_last[r]),.ack_valid(ack_valid[r]),.ack_error(ack_error[r]),
            .ack_ready(ack_ready[r]),.read_valid(read_valid[r]),.read_last(read_last[r]),.read_error(read_error[r]),
            .read_data(read_data[256*r+:256]),.read_ready(read_ready[r]),.abort_memory(abort_rank[r]),
            .token_valid(token_present[r]),.token_ready(token_take[r]),.selected_token(choices[r]),.fault(arithmetic_error)
`ifdef FFN_TEST_PROBES
            ,.probe_vocabulary_start(probe_vocabulary_start[r]),.probe_embedding_fire(probe_embedding_fire[r]),
            .probe_local_fire(probe_local_fire[r]),.probe_operand(probe_operand[r]),.probe_layer(probe_layer[r])
`endif
        );
    end
endmodule
