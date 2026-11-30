// Private rank datapath, one clock for eight model ports and one activation source.
// A projection becomes readable only after all banks have finished and accounted
// for every local row. No numerical output passes through the command interface.
module projection_rank import qwen_card_shape::*; #(parameter bit ALLOW_GATE_REUSE=0, NORMALIZE_GATE=0, QKV_FRONT=0, WITH_HEAD_LINE=0, NORMALIZE_HEAD=0,WITH_EMBEDDING=0,parameter int EARLY_ROOT=0,
    // SHARED_ROOTS (candidate): one root cache and one root hasher for the rank's eight banks.
    // All eight read the same weight matrix at the same time, so they need the same root blocks.
    parameter bit SHARED_ROOTS=1)(
    input logic clk, rst_n, clear, start, reuse_gate, output logic start_ready,
    input logic [RANK_BITS-1:0] rank, input logic [2:0] operation, input logic [5:0] layer,
    input logic activation_valid, output logic activation_ready, input logic [127:0] activation,
    input logic [CARD_BANKS-1:0] memory_idle, payload_slot, raw_valid, raw_last,
    output logic [CARD_BANKS-1:0] payload_request, raw_ready, output logic [CARD_BANKS*32-1:0] payload_page,
    input logic [CARD_BANKS*2048-1:0] raw_data,
    input logic [CARD_BANKS-1:0] meta_accept, meta_valid, meta_last, meta_idle,
    input logic [CARD_BANKS*512-1:0] meta_data,
    output logic [CARD_BANKS-1:0] meta_req, meta_ready, output logic [CARD_BANKS*32-1:0] meta_block,
    output logic out_valid, input logic out_ready, output logic [17:0] first_row,
    output logic [127:0] out_word, output logic out_last, done, fault,
    input logic head_block,output logic block_line_valid,output logic [4:0] block_line_index,
    output logic [2047:0] block_data,
    input logic head_request, input logic [33:0] head_address, input logic [15:0] head_generation,
    output logic head_request_ready,head_valid, input logic head_ready,
    output logic [33:0] head_return_address, output logic [15:0] head_return_generation,
    output logic [2047:0] head_data,
    // Internal observation points used by the simulator.
    output logic [CARD_BANKS-1:0] verified_beat, mac_group, code_fire, row_fire,
    output logic [127:0] observed_codes, output logic [31:0] observed_factor,
    output logic norm_fire,output logic [127:0] observed_norm
);
    typedef enum logic [1:0] {IDLE, RUN, PUBLISH, FAILED} state_t;
    state_t state;
    if (SHARED_ROOTS) begin : rank_roots
        // Same reset domain as the banks: the rank reset, CLEAR and the rank's failed state.
        wire roots_rst_n=rst_n && !(clear || state==FAILED);
        logic job, job_ready, reply, reply_ready, cache_meta_req, cache_meta_ready;
        logic [511:0] sha_block;
        logic [255:0] sha_initial, sha_digest;
        logic [15:0] sha_in_tag, sha_out_tag;
        logic [31:0] cache_meta_block;
        // The cache reads its root blocks through the metadata side of memory port 0.
        awic_root_cache #(.STREAMS(CARD_BANKS), .CACHE_BLOCKS(8), .PREFETCH(1)) roots(
            .clk, .rst_n(roots_rst_n), .clear(1'b0), .request(root_request), .page(root_request_page),
            .grant(shared_grant), .fixed_root_read(shared_root), .error(shared_fault), .busy(), .quiescent(),
            .raw_request_valid(cache_meta_req), .raw_request_ready(meta_accept[0]), .raw_block(cache_meta_block),
            .raw_data_valid(meta_valid[0]), .raw_data_ready(cache_meta_ready), .raw_data(meta_data[511:0]),
            .raw_last(meta_last[0]), .raw_error(1'b0), .raw_abort(), .raw_quiescent(meta_idle[0]),
            .sha_request_valid(job), .sha_request_ready(job_ready), .sha_block(sha_block),
            .sha_initial(sha_initial), .sha_tag(sha_in_tag), .sha_response_valid(reply),
            .sha_response_ready(reply_ready), .sha_digest(sha_digest), .sha_response_tag(sha_out_tag));
        qwen_sha256_iterative root_sha(.clk, .rst_n(roots_rst_n), .clear(1'b0), .in_valid(job),
            .in_ready(job_ready), .block_data(sha_block), .initial_state(sha_initial), .in_tag(sha_in_tag),
            .out_valid(reply), .out_ready(reply_ready), .final_state(sha_digest), .out_tag(sha_out_tag), .busy());
        assign meta_req={bank_meta_req[CARD_BANKS-1:1],cache_meta_req};
        assign meta_ready={bank_meta_ready[CARD_BANKS-1:1],cache_meta_ready};
        assign meta_block={bank_meta_block[CARD_BANKS*32-1:32],cache_meta_block};
    end else begin : bank_roots
        assign meta_req=bank_meta_req;
        assign meta_ready=bank_meta_ready;
        assign meta_block=bank_meta_block;
        assign shared_grant='0;
        assign shared_root=256'd0;
        assign shared_fault=1'b0;
    end
    wire live=rst_n && !clear;
    logic [CARD_BANKS-1:0] root_request, shared_grant, bank_meta_req, bank_meta_ready;
    logic [CARD_BANKS*18-1:0] root_request_page;
    logic [CARD_BANKS*32-1:0] bank_meta_block;
    logic [255:0] shared_root;
    logic shared_fault;
    wire clear_units=clear || state==FAILED;
    logic [RANK_BITS-1:0] rank_q;
    logic [2:0] op_q;
    logic [5:0] layer_q;
    logic [12:0] tiles, begin_tile, end_tile;
    always_comb case (operation)
        1,2: tiles=32;
        4,5: tiles=384;
        7: tiles=4748;
        default: tiles=128;
    endcase
    wire kv_matrix=operation==1 || operation==2;
    wire [12:0] lo=shard_first(rank,tiles,kv_matrix);
    wire [12:0] hi=shard_end(rank,tiles,kv_matrix);
    logic [CARD_BANKS-1:0] bank_ready, started, finished, bank_done, bank_fault, bad_row, bad_done;
    logic q_error, q_done, quantized, scale_valid;
    logic [CARD_BANKS-1:0] code_valid, code_ready;
    wire head_intent=WITH_HEAD_LINE && head_request;
    assign head_request_ready=WITH_HEAD_LINE && live && state==IDLE && !fault && bank_ready[0];
    assign start_ready=live && state==IDLE && !fault && (&bank_ready) && !head_intent;
    wire admit=start && start_ready;
    wire reuse_enabled=ALLOW_GATE_REUSE || QKV_FRONT;
    wire want_reuse=reuse_enabled && reuse_gate;
    logic reuse_q, codes_resident;
    wire reuse_pair=(ALLOW_GATE_REUSE && op_q==4 && operation==5) ||
                    (QKV_FRONT && ((op_q==0 && operation==1) || (op_q==1 && operation==2)));
    function automatic logic needs_norm(input logic [2:0] op);
        return (NORMALIZE_GATE && op==4) || (QKV_FRONT && op==0) || (NORMALIZE_HEAD && op==7);
    endfunction
    wire fetch_norm=admit && needs_norm(operation);
    wire normalizing=state==RUN && needs_norm(op_q);
    logic quant_input_ready,norm_input_ready,norm_output_valid,norm_fault;
    logic [CARD_BANKS-1:0] weight_write,weight_complete;
    logic [4:0] weight_line[CARD_BANKS];
    logic [2047:0] weight_data[CARD_BANKS];
    if (NORMALIZE_GATE || QKV_FRONT || NORMALIZE_HEAD) begin: normalized_gate
        ffn_normalize normalizer(.clk,.rst_n,.clear(clear_units),.start(fetch_norm),
            .weight_valid(weight_write[0]),.weight_complete(weight_complete[0]),.weight_index(weight_line[0]),
            .weight_data(weight_data[0]),.in_valid(activation_valid && normalizing),
            .in_ready(norm_input_ready),.residual(activation),.out_valid(norm_output_valid),
            .out_ready(quant_input_ready && normalizing),.normalized(observed_norm),.fault(norm_fault));
    end else begin
        assign {norm_input_ready,norm_output_valid,norm_fault,observed_norm}='0;
    end
    assign activation_ready=normalizing ? norm_input_ready : quant_input_ready;
    assign norm_fire=normalizing && norm_output_valid && quant_input_ready;
    rank_quantizer quantizer(.clk,.rst_n,.clear(clear_units),.start(admit && !want_reuse),.long_vector(operation==6),
        .in_valid(normalizing ? norm_output_valid : activation_valid),.in_ready(quant_input_ready),
        .in_word(normalizing ? observed_norm : activation),
        .scale_valid,.factor(observed_factor),.code_valid,.code_ready,.code_word(observed_codes),.done(q_done),.fault(q_error));
    assign code_fire=code_valid & code_ready;
    wire [CARD_BANKS-1:0] bank_start={CARD_BANKS{live && state==RUN && (scale_valid || (reuse_enabled && reuse_q))}} & ~started;
    logic [17:0] fetch_row, output_row;
    logic fetch_finished, pending;
    wire fetch=live && state==PUBLISH && !fetch_finished && (!pending || out_ready);
    logic [127:0] read_word[CARD_BANKS];
    // Zeroize (DESIGN.md Z26): the result lanes are swept while not live.
    logic zeroize_write; logic [8:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH(512)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    assign fault=live && (state==FAILED || q_error || norm_fault || (|bank_fault) ||
                          (state==RUN && ((|bad_row) || (|bad_done))));
    assign out_valid=live && state==PUBLISH && pending && !fault;
    assign first_row=out_valid ? output_row : '0;
    assign out_word=out_valid ? read_word[output_row[5+:BANK_BITS]] : '0;
    assign out_last=out_valid && (output_row+18'd8=={end_tile,5'b0});

    for (genvar b=0;b<CARD_BANKS;b++) begin: banks
        logic row_v;
        assign payload_page[32*b+18+:14]=0;
        logic [17:0] row;
        logic [15:0] value;
        logic [12:0] expected_tile;
        logic [4:0] expected_offset;
        wire [12:0] owned_first=lo+13'(BANK_BITS'(BANK_BITS'(b)-lo[BANK_BITS-1:0]));
        assign bad_row[b]=row_v && (row!={expected_tile,expected_offset} || expected_tile>=end_tile);
        assign bad_done[b]=bank_done[b] && (expected_tile<end_tile || expected_offset!=0);
        assign row_fire[b]=live && state==RUN && row_v;
        logic returned,line_valid;
        logic [4:0] line_index;
        logic [2047:0] line_data;
        logic [33:0] return_address;
        logic [15:0] return_generation;
        logic [2047:0] return_data;
        if (b==0) begin
            assign head_valid=returned;
            assign block_line_valid=line_valid;
            assign block_line_index=line_index;
            assign block_data=line_data;
            assign head_return_address=return_address;
            assign head_return_generation=return_generation;
            assign head_data=return_data;
        end
        projection_bank #(.SHARED_ROOTS(SHARED_ROOTS),.EARLY_ROOT(EARLY_ROOT),.ALLOW_GATE_REUSE(ALLOW_GATE_REUSE),.ALLOW_QKV_REUSE(QKV_FRONT),
                          .WITH_NORM_FETCH((NORMALIZE_GATE || QKV_FRONT || NORMALIZE_HEAD) && b==0),.WITH_HEAD_LINE(WITH_HEAD_LINE && b==0),.WITH_EMBEDDING(WITH_EMBEDDING && b==0))
            bank_path(.clk,.rst_n,.clear(clear_units),.memory_idle(memory_idle[b]),
            .root_request(root_request[b]),.root_request_page(root_request_page[18*b+:18]),
            .shared_grant(shared_grant[b]),.shared_root,.shared_fault,
            .fetch_norm(fetch_norm && b==0),
            .norm_operation(operation==0 ? 3'd0 : (operation==7 ? 3'd4 : 3'd3)),
            .norm_layer(layer),.norm_write(weight_write[b]),
            .norm_complete(weight_complete[b]),.norm_line(weight_line[b]),.norm_data(weight_data[b]),
            .head_block,.block_line_valid(line_valid),.block_line_index(line_index),.block_data(line_data),
            .head_request(b==0 && head_intent && state==IDLE),.head_address,.head_generation,
            .head_valid(returned),.head_ready,.head_return_address(return_address),
            .head_return_generation(return_generation),.head_data(return_data),
            .reuse_gate_codes(reuse_q),
            .start(bank_start[b]),.start_ready(bank_ready[b]),.rank(rank_q),.bank(BANK_BITS'(b)),.operation(op_q),.layer(layer_q),
            .vector_scale(observed_factor),.codes_valid(code_valid[b]),.codes_ready(code_ready[b]),.codes_word(observed_codes),
            .payload_slot(payload_slot[b]),.payload_request(payload_request[b]),.payload_page(payload_page[32*b+:18]),
            .raw_valid(raw_valid[b]),.raw_data(raw_data[2048*b+:2048]),.raw_last(raw_last[b]),.raw_ready(raw_ready[b]),
            .meta_req(bank_meta_req[b]),.meta_accept(meta_accept[b]),.meta_block(bank_meta_block[32*b+:32]),
            .meta_valid(meta_valid[b]),.meta_data(meta_data[512*b+:512]),.meta_last(meta_last[b]),.meta_ready(bank_meta_ready[b]),.meta_idle(meta_idle[b]),
            .row_valid(row_v),.row_ready(state==RUN),.row_id(row),.row_value(value),.done(bank_done[b]),.fault(bank_fault[b]),
            .observed_verified_beat(verified_beat[b]),.observed_mac_group(mac_group[b]));
        always_ff @(posedge clk) begin
            if (admit) begin expected_tile<=owned_first; expected_offset<=0; end
            else if (row_fire[b]) begin
                expected_offset<=expected_offset+1'b1;
                if (&expected_offset) expected_tile<=expected_tile+13'(CARD_BANKS);
            end
        end
        // Each bank emits one scalar per clock. The downstream tensor port reads
        // eight adjacent coordinates together after qualification. No SRAM reset.
        // A row is {tile[12:0],offset[4:0]}. The bank is tile mod CARD_BANKS, and a bank
        // owns at most 128 tiles of any matrix, so tile/CARD_BANKS mod 128 addresses its store.
        for (genvar i=0;i<8;i++) begin: result_lanes
            logic [15:0] mem[0:511];
            always_ff @(posedge clk) begin
                if (!live) begin
                    read_word[b][16*i+:16]<='0;
                    if (zeroize_write) mem[zeroize_address]<='0;
                end else begin
                    if (row_fire[b] && row[2:0]==3'(i)) mem[{row[5+BANK_BITS+:7],row[4:3]}]<=value;
                    if (fetch && fetch_row[5+:BANK_BITS]==BANK_BITS'(b)) read_word[b][16*i+:16]<=mem[{fetch_row[5+BANK_BITS+:7],fetch_row[4:3]}];
                end
            end
        end
    end

    always_ff @(posedge clk) begin
        done<=0;
        if (!live) begin state<=IDLE; pending<=0; codes_resident<=0; end
        else if (fault) begin state<=FAILED; pending<=0; codes_resident<=0; end
        else case (state)
            IDLE: if (admit) begin
                op_q<=operation; layer_q<=layer; rank_q<=rank;
                begin_tile<=lo; end_tile<=hi;
                started<=0; finished<=0; quantized<=want_reuse; reuse_q<=want_reuse;
                state<=want_reuse && !(codes_resident && reuse_pair &&
                                       rank_q==rank && layer_q==layer) ? FAILED : RUN;
                codes_resident<=0;
            end
            RUN: begin
                started<=started | (bank_start & bank_ready);
                finished<=finished | bank_done;
                quantized<=quantized || q_done;
                if ((quantized || q_done) && (&(finished | bank_done))) begin
                    fetch_row<={begin_tile,5'b0}; fetch_finished<=0; pending<=0; state<=PUBLISH;
                end
            end
            PUBLISH: begin
                if (fetch) begin
                    pending<=1; output_row<=fetch_row; fetch_row<=fetch_row+8;
                    if (fetch_row+8=={end_tile,5'b0}) fetch_finished<=1;
                end else if (out_ready) pending<=0;
                if (out_last && out_ready) begin
                    done<=1; state<=IDLE; codes_resident<=(ALLOW_GATE_REUSE && op_q==4) || (QKV_FRONT && op_q<2);
                end
            end
            default: ;
        endcase
    end
endmodule
