// card_rank shaped by f2-fourbank-k3z2s/tools/shape_card_rank.py from the frozen k3-lka1-z2s card_rank.sv
// (94173fa7...); only the 8x8 shape literals became qwen_card_shape expressions.
// One die of the simulated card (Savio build 42238929 gen-8x8: tree src of card16x4-src-r3.tgz,
// qwen_clocked_burst_group dies[r] with r=0, CARD_BANKS=8) as a board-level top for the F2 split.
// Parameters as qwen_clocked_serving_group in that build: greedy head, four AES lanes, EARLY_ROOT 0.
// As in that group with SAMPLED_HEAD=0, the die's sample inputs are tied to zero; the draw pins stay
// on the board interface (unused) so the partition bench keeps its pin list.
// internal review: RANK is the die's bound rank and LINK_POSITION its physical ring position (the emulation
// identity it uses); LINK_EMULATION selects the labelled FPGA emulation (1) or the ASIC OTP and TRNG (0).
// The defaults reproduce the single-die kit (rank 0, position 0, emulation). An eight-rank card built from
// eight card_rank instances must set RANK=LINK_POSITION=r on each.
module card_rank import qwen_card_shape::*; #(parameter int RANK=0,parameter int LINK_POSITION=RANK,parameter int LINK_EMULATION=1) (
input wire [0:0] rank_clk, rank_live, rank_reset_n, weight_key_valid, local_bind, local_start,
// k2: record_keys removed; the K/V record key is generated on the die. kv_entropy_seed_emulation is an
// FPGA/SIMULATION EMULATION register (kv_entropy_source), not entropy; an ASIC has a TRNG instead.
input wire [255:0] private_weight_keys,kv_entropy_seed_emulation,peer_key,
input wire [31:0] generation,
input wire [17:0] active_token,
input wire active_prefix,
input wire [63:0] draw_word,
input wire [1:0] draw_temperature,
output wire [0:0] weight_key_ready,rank_keyed,ready_bind,ready_start,errors,prefix_present,embed_offer,prepared,token_present,
output wire [56:0] stage_tag [1],
input wire [56:0] commit_tag,
output wire [17:0] choices [1],
input wire [0:0] prefix_take,embed_accept,stage_accept,token_take,
output wire [1:0] tx_valid,rx_ready,
input wire [1:0] tx_ready,rx_valid,
output wire [511:0] tx_data,
input wire [511:0] rx_data,
output wire [CARD_BANKS-1:0] burst_valid,burst_metadata,rsp_ready,
input wire [CARD_BANKS-1:0] burst_ready,rsp_valid,rsp_last,rsp_error,phy_idle,
output wire [CARD_BANKS-1:0][1:0] burst_id,
input wire [CARD_BANKS-1:0][1:0] rsp_id,
output wire [CARD_BANKS-1:0][47:0] burst_address,
input wire [CARD_BANKS-1:0][511:0] rsp_data,
input wire [0:0] record_idle,cmd_ready,write_ready,ack_valid,ack_error,read_valid,read_last,read_error,
output wire [0:0] cmd_valid,cmd_write,write_valid,write_last,ack_ready,read_ready,abort_rank,
output wire [KV_ADDRESS_BITS-1:0] cmd_address,
output wire [255:0] write_data,
input wire [255:0] read_data
);
localparam integer r=0, DQ_BITS=64;
localparam bit ENCRYPTED_WEIGHTS=1, SAMPLED_HEAD=0; localparam integer AES_LANES=4, EARLY_ROOT=0;


        logic [CARD_BANKS-1:0] memory_idle,payload_slot,raw_valid,raw_last,payload_request,raw_ready;
        logic [32*CARD_BANKS-1:0] payload_page,meta_block;
        logic [2048*CARD_BANKS-1:0] raw_data;
        logic [CARD_BANKS-1:0] meta_accept,meta_valid,meta_last,meta_idle,meta_req,meta_ready,port_error;
        logic [512*CARD_BANKS-1:0] meta_data;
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
        // k2f3 (internal review Item 3, P1-a; k3: sticky errors, rst_n reset, key gate): latched die-wide revocation of the weight ports, in the module the card's
        // qwen_clocked_burst_group also instantiates (qwen_rank_revocation.sv has the contract).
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
        qwen_compute_die #(.EARLY_ROOT(EARLY_ROOT),.SAMPLED_HEAD(SAMPLED_HEAD),.LINK_EMULATION(LINK_EMULATION),.LINK_POSITION(LINK_POSITION)) die(.bind_tape(1'b0),.job_tape(1'b0),.clear_tapes(2'b00),.result_tape(),.sample_temperature(2'd0),.sample_draw(64'd0),.clk(rank_clk[r]),.rst_n(rank_reset_n[r]),.clear(!rank_live[r]),.permit(local_permit),.erased(die_erased),
            .bind_valid(local_bind[r]),.bind_ready(ready_bind[r]),.bind_rank(RANK_BITS'(RANK)),.bind_generation(generation),
            .kv_entropy_seed_emulation(kv_entropy_seed_emulation[256*r+:256]),.bind_peer_key(peer_key),.start(local_start[r]),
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

endmodule
