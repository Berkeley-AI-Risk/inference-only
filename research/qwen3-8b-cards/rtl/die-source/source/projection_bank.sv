// Private per-bank controller. The model address decoder is fixed to the trained
// image. Rank/bank are internal tile coordinates and are sampled at admission.
module projection_bank import qwen_card_shape::*; #(parameter bit ALLOW_GATE_REUSE=0, WITH_NORM_FETCH=0, ALLOW_QKV_REUSE=0, WITH_HEAD_LINE=0,WITH_EMBEDDING=0, parameter int EARLY_ROOT=0, parameter bit SHARED_ROOTS=0)(
    input logic clk, rst_n, clear, memory_idle,
    output logic root_request, output logic [17:0] root_request_page,
    input logic shared_grant, input logic [255:0] shared_root, input logic shared_fault,
    input logic start, reuse_gate_codes, output logic start_ready,
    input logic [RANK_BITS-1:0] rank, input logic [BANK_BITS-1:0] bank, input logic [2:0] operation, input logic [5:0] layer,
    input logic [31:0] vector_scale,
    input logic codes_valid, output logic codes_ready, input logic [127:0] codes_word,
    // Service offers a free payload slot. A request pulse reserves that slot.
    input logic payload_slot, output logic payload_request, output logic [17:0] payload_page,
    input logic raw_valid, input logic [2047:0] raw_data, input logic raw_last, output logic raw_ready,
    output logic meta_req, input logic meta_accept, output logic [31:0] meta_block,
    input logic meta_valid, input logic [511:0] meta_data, input logic meta_last,
    output logic meta_ready, input logic meta_idle,
    output logic row_valid, input logic row_ready,
    output logic [17:0] row_id, output logic [15:0] row_value,
    output logic done, fault,
    output logic observed_verified_beat, observed_mac_group,
    // An internal, fixed-address norm fetch shares the same
    // root cache, page authenticator and memory service as this bank's MAC.
    input logic fetch_norm, input logic [2:0] norm_operation, input logic [5:0] norm_layer,
    output logic norm_write,norm_complete, output logic [4:0] norm_line,
    output logic [2047:0] norm_data,
    // Private fixed-layout client supplies the address. A response is held
    // until the complete containing model page has cleared the bank.
    input logic head_block,output logic block_line_valid,output logic [4:0] block_line_index,
    output logic [2047:0] block_data,
    input logic head_request, input logic [33:0] head_address, input logic [15:0] head_generation,
    output logic head_valid, input logic head_ready, output logic [33:0] head_return_address,
    output logic [15:0] head_return_generation, output logic [2047:0] head_data
);
    typedef enum logic [3:0] {IDLE, CODE_ADDRESS, SCALE_ADDRESS, GET_SCALE_BASE,
        LOAD_CODES, SCALES, WEIGHTS, DRAIN, FAILED, NORM_ADDRESS, NORM_BASE, NORM_PAGES, HEAD_REPLY} state_t;
    state_t state;
    wire enabled = rst_n && !clear;
    // Zeroize (analysis/zeroize/DESIGN.md, Z7): activation (codes), scales (weight scales) and dots
    // are swept with one pass of 1536 clocks while the bank is disabled; scales and dots use the low
    // address bits. head_data_q (a norm-weight line) is cleared in one clock.
    logic sweep_write;
    logic [10:0] sweep_address;
    qwen_zeroize_sweep #(.DEPTH(1536)) bank_sweep(.clk,.wipe(!enabled),.sweep_write,.sweep_address);
    assign start_ready = enabled && state == IDLE && memory_idle;

    logic [5:0] layer_q;
    logic [2:0] op_q;
    logic [12:0] tile_count, first_tile, end_tile, issue_tile, read_tile, scale_tile, sum_tile;
    logic [31:0] factor_q;
    logic codes_resident, skip_codes;
    logic [2:0] norm_op_q;
    logic [RANK_BITS-1:0] rank_q;
    logic [BANK_BITS-1:0] bank_q;
    wire reuse_requested=(ALLOW_GATE_REUSE || ALLOW_QKV_REUSE) && reuse_gate_codes;
    wire reuse_pair=(ALLOW_GATE_REUSE && op_q==4 && operation==5) ||
                    (ALLOW_QKV_REUSE && ((op_q==0 && operation==1) || (op_q==1 && operation==2)));
    wire keep_codes=(ALLOW_GATE_REUSE && op_q==4) || (ALLOW_QKV_REUSE && op_q<2);
    logic [17:0] code_base, issue_scale_page, read_scale_page;
    logic [26:0] scale_base;
    logic [2:0] issue_part, read_part;
    logic [7:0] read_beat;
    logic [10:0] load_index;
    logic [127:0] activation [0:1535];
    // One scale line contains all 32 FP32 scales of one owned tile.
    logic [1023:0] scales [0:127];
    logic [39:0] dots [0:31];

    function automatic logic [12:0] tiles_for(input logic [2:0] op);
        case (op)
            1,2: tiles_for = 32;
            4,5: tiles_for = 384;
            7:   tiles_for = 4748;
            default: tiles_for = 128;
        endcase
    endfunction
    // The rank interval uses floor at both endpoints, also for uneven vocabulary shards.
    wire [12:0] nt = tiles_for(operation);
    // Key and Value are cut by key/value head (qwen_card_shape). Bank b owns tiles t with t mod CARD_BANKS == b.
    wire kv_matrix = operation==1 || operation==2;
    wire [12:0] begin_t = shard_first(rank,nt,kv_matrix);
    wire [12:0] end_t = shard_end(rank,nt,kv_matrix);
    wire [12:0] owned_first = begin_t + 13'(BANK_BITS'(bank-begin_t[BANK_BITS-1:0]));
    wire [12:0] last_tile = first_tile + ((end_tile-1'b1-first_tile) & ~13'(CARD_BANKS-1));
    wire [26:0] last_scale_half = scale_base + 27'(last_tile);
    wire [26:0] wanted_half = scale_base + 27'(scale_tile);
    wire [2:0] parts = op_q == 6 ? 6 : 2;

    logic addr_valid, addr_error;
    logic [33:0] addr;
    logic [18:0] addr_bytes;
    logic [25:0] norm_base_beat;
    logic [17:0] norm_read_page,norm_last_page;
    logic [18:0] norm_issue_page;
    logic single_line,block_q;
    logic [15:0] head_generation_q;
    logic [2047:0] head_data_q;
    wire fetching_norm=(WITH_NORM_FETCH || WITH_HEAD_LINE) && state==NORM_PAGES;
    wire head_read=WITH_HEAD_LINE && single_line;
    wire decoding_norm=WITH_NORM_FETCH && state==NORM_ADDRESS;
    qwen_model_address layout(.clk,.rst_n,.clear,
        .request_valid(state == CODE_ADDRESS || state == SCALE_ADDRESS || decoding_norm),.request_ready(),
        .request_region(decoding_norm ? 3'd2 : (state == SCALE_ADDRESS ? 3'd1 : 3'd0)),
        .request_operation(decoding_norm ? norm_op_q : op_q),.request_layer(layer_q),.request_index(18'd0),
        .result_valid(addr_valid),.result_ready(1'b1),.result_address(addr),
        .result_prefetch_end(),.result_bytes(addr_bytes),.result_error(addr_error));

    function automatic logic [17:0] code_page(input logic [12:0] tile, input logic [2:0] part);
        logic [17:0] slot;
        begin
            slot = 18'(tile >> 2) + 18'(tile[1:0]) * 18'(tile_count >> 2);
            code_page = code_base + (slot << 1) + (op_q == 6 ? slot << 2 : 18'd0) + 18'(part);
        end
    endfunction
    assign codes_ready = enabled && state == LOAD_CODES;
    wire weight_phase = state == WEIGHTS || state == DRAIN;
    wire issue = (state == SCALES && issue_scale_page <= last_scale_half[26:9]) ||
                 (state == WEIGHTS && issue_tile < end_tile) ||
                 (fetching_norm && norm_issue_page <= {1'b0,norm_last_page});
    assign payload_page = fetching_norm ? norm_issue_page[17:0] :
                          (state == SCALES ? issue_scale_page : code_page(issue_tile,issue_part));

    logic grant, verified, consume, verified_last, bank_fault, sums_valid;
    logic [17:0] verified_page;
    logic [2047:0] verified_word;
    logic [319:0] sums;
    logic [1:0] quarter;
    logic emit;
    logic [4:0] emit_row;
    wire final_group = read_part == parts-1'b1 && (&read_beat);
    wire permit = enabled && !fault && state != IDLE;
    // Lower faults can be combinational functions of request and address.
    // Present the intent independently, then gate the external side effect.
    wire request = issue && payload_slot && enabled;
    assign payload_request = request && grant && !fault;
    wire preparing_scale = state == LOAD_CODES && first_tile < end_tile;
    wire preparing_weights = state == SCALES && issue_scale_page > last_scale_half[26:9];
    wire warm_root = enabled && (preparing_scale || preparing_weights || (issue && !payload_slot));
    wire [17:0] warm_page = preparing_scale ? issue_scale_page :
                            preparing_weights ? code_page(first_tile,0) : payload_page;
    raw_bank #(.STALL_WEIGHT_INPUT(1),.EARLY_ROOT(EARLY_ROOT),.SHARED_ROOTS(SHARED_ROOTS)) bank_path(.clk,.rst_n(enabled),.page_req(request),
        .root_request,.root_request_page,.shared_grant,.shared_root,.shared_fault,
        .page(payload_page),.page_grant(grant),.warm_root,.warm_page,.raw_valid,.raw_data,.raw_last,.raw_ready,
        .meta_req,.meta_accept,.meta_block,.meta_valid,.meta_data,.meta_last,.meta_ready,.meta_idle,
        .out_valid(verified),.out_ready(consume),.out_last(verified_last),.out_page(verified_page),
        .out_data(verified_word),.weight_mode(weight_phase),
        .weight_ready(state == WEIGHTS && (!final_group || (!emit && !sums_valid))),
        .first_group(read_part == 0 && read_beat == 0),.last_group(final_group),
        .codes(activation[{read_part,read_beat}]),.mac_valid(observed_mac_group),.sums_valid,.quarter,.sums,.fault(bank_fault));
    wire accepted_word = permit && verified && consume;
    assign observed_verified_beat = accepted_word;
    wire [17:0] expected_page = fetching_norm ? norm_read_page :
                                (weight_phase ? code_page(read_tile,read_part) : read_scale_page);
    wire order_error = verified && (verified_page != expected_page || verified_last != (&read_beat)
                                      || !(fetching_norm || state == SCALES || state == WEIGHTS));
    wire [25:0] norm_offset={verified_page,read_beat}-norm_base_beat;
    assign norm_write=fetching_norm && !head_read && accepted_word && norm_offset<26'd32;
    assign norm_line=norm_offset[4:0];
    assign norm_data=verified_word;
    assign block_line_valid=WITH_EMBEDDING && fetching_norm && head_read && block_q && accepted_word && norm_offset<26'd32;
    assign block_line_index=norm_line;
    assign block_data=verified_word;
    wire final_norm_beat=fetching_norm && accepted_word && verified_last && verified_page==norm_last_page;
    assign norm_complete=final_norm_beat && !head_read;
    assign head_valid=WITH_HEAD_LINE && enabled && state==HEAD_REPLY && !fault;
    assign head_data=head_valid ? head_data_q : '0;
    assign head_return_address=head_valid ? {norm_base_beat,8'b0} : '0;
    assign head_return_generation=head_valid ? head_generation_q : '0;
    always_ff @(posedge clk)
        if (!enabled) head_data_q<='0;
        else if (fetching_norm && head_read && accepted_word && norm_offset==0) head_data_q<=verified_word;
    wire scale_here = scale_tile < end_tile && wanted_half[26:1] == {verified_page,read_beat};

    logic scale_ready, scaled_valid, scale_error;
    logic [15:0] scaled;
    logic [17:0] tags[0:5];
    wire scaler_accept = row_ready && !fault;
    // One RNE pipeline retires a tile during the next tile's long MAC interval.
    qwen_projection_scale scaler(.clk,.rst_n,.clear,.in_valid(emit && permit),
        .in_ready(scale_ready),.integer_sum(dots[emit_row]),
        .row_scale(scales[sum_tile[BANK_BITS+:7]][32*emit_row+:32]),.vector_scale(factor_q),
        .out_valid(scaled_valid),.out_ready(scaler_accept),.result(scaled),.out_error(scale_error));
    assign fault = enabled && (state == FAILED || bank_fault || order_error || (scaled_valid && scale_error));
    assign row_valid = enabled && weight_phase && scaled_valid && !fault;
    assign row_id = row_valid ? tags[5] : '0;
    assign row_value = row_valid ? scaled : '0;

    // k3-lka1-z2s (internal review): one write port, enabled first and the sweep second (k2f3 RAM tables: LUTRAM x3 / BRAM lost).
    wire activation_we = enabled ? (!fault && state == LOAD_CODES && codes_valid) : sweep_write;
    wire [10:0] activation_wa = enabled ? load_index : sweep_address;
    wire [127:0] activation_wd = enabled ? codes_word : 128'b0;
    always_ff @(posedge clk) if (activation_we) activation[activation_wa] <= activation_wd;
    // k3-lka1-z2s (internal review): one write port, enabled first and the sweep second (k2f3 RAM tables: LUTRAM x3 / BRAM lost).
    wire scales_we = enabled ? (!fault && state == SCALES && accepted_word && scale_here) : sweep_write;
    wire [6:0] scales_wa = enabled ? scale_tile[BANK_BITS+:7] : sweep_address[6:0];
    wire [1023:0] scales_wd = enabled ? (wanted_half[0] ? verified_word[2047:1024] : verified_word[1023:0]) : 1024'b0;
    always_ff @(posedge clk) if (scales_we) scales[scales_wa] <= scales_wd;
    always_ff @(posedge clk) begin
        done <= 0;
        if (!enabled) begin
            state <= IDLE;
            emit <= 0;
            codes_resident <= 0;
            factor_q <= '0; // zeroize (DESIGN.md Z36)
            if (sweep_write) begin
                dots[sweep_address[4:0]] <= '0;
            end
        end else if (fault) begin
            state <= FAILED;
            emit <= 0;
            codes_resident <= 0;
        end else begin
            if (scale_ready) begin
                tags[0] <= {sum_tile,emit_row};
                for (int i=1; i<6; i++) tags[i] <= tags[i-1];
            end
            case (state)
                IDLE: if (WITH_HEAD_LINE && head_request && start_ready) begin
                    single_line<=1;block_q<=WITH_EMBEDDING && head_block;
                    codes_resident<=0;
                    head_generation_q<=head_generation;
                    norm_base_beat<=head_address[33:8];
                    norm_read_page<=head_address[33:16];
                    norm_issue_page<={1'b0,head_address[33:16]};
                    norm_last_page<=head_address[33:16];
                    read_beat<=0;
                    if ((|head_address[7:0]) || (WITH_EMBEDDING && head_block && (|head_address[12:8])) || start || (WITH_NORM_FETCH && fetch_norm)) state<=FAILED;
                    else state<=NORM_PAGES;
                end else if (WITH_NORM_FETCH && fetch_norm && start_ready) begin
                    single_line<=0;
                    layer_q<=norm_layer;
                    norm_op_q<=norm_operation;
                    codes_resident<=0;
                    state<=NORM_ADDRESS;
                end else if (start && start_ready) begin
                    state <= CODE_ADDRESS;
                    layer_q <= layer;
                    op_q <= operation;
                    rank_q <= rank;
                    bank_q <= bank;
                    tile_count <= nt;
                    first_tile <= owned_first;
                    end_tile <= end_t;
                    skip_codes <= reuse_requested;
                    codes_resident <= 0;
                    if (reuse_requested) begin
                        if (!codes_resident || !reuse_pair || layer_q!=layer ||
                            rank_q!=rank || bank_q!=bank) state<=FAILED;
                    end else factor_q <= vector_scale;
                end
                NORM_ADDRESS: state<=NORM_BASE;
                NORM_BASE: begin
                    if (!addr_valid || addr_error || addr_bytes!=8192 || (|addr[7:0])) state<=FAILED;
                    else begin
                        norm_base_beat<=addr[33:8];
                        norm_read_page<=addr[33:16];
                        norm_issue_page<={1'b0,addr[33:16]};
                        norm_last_page<=addr[33:16]+18'(addr[15:8]>8'd224);
                        read_beat<=0;
                        state<=NORM_PAGES;
                    end
                end
                NORM_PAGES: begin
                    if (payload_request) norm_issue_page<=norm_issue_page+1'b1;
                    if (accepted_word) begin
                        read_beat<=read_beat+1'b1;
                        if (verified_last) begin
                            norm_read_page<=norm_read_page+1'b1;
                            if (final_norm_beat) state<=head_read ? HEAD_REPLY : IDLE;
                        end
                    end
                end
                HEAD_REPLY: if (head_ready) state<=IDLE;
                CODE_ADDRESS: state <= SCALE_ADDRESS;
                SCALE_ADDRESS: begin
                    if (!addr_valid || addr_error || |addr[15:0]) state <= FAILED;
                    else begin code_base <= addr[33:16]; state <= GET_SCALE_BASE; end
                end
                GET_SCALE_BASE: begin
                    if (!addr_valid || addr_error || |addr[6:0]) state <= FAILED;
                    else begin
                        scale_base <= addr[33:7];
                        issue_scale_page <= 18'((addr[33:7]+27'(first_tile)) >> 9);
                        read_scale_page <= 18'((addr[33:7]+27'(first_tile)) >> 9);
                        issue_tile <= first_tile;
                        read_tile <= first_tile;
                        scale_tile <= first_tile;
                        issue_part <= 0;
                        read_part <= 0;
                        read_beat <= 0;
                        load_index <= 0;
                        if (!skip_codes) state <= LOAD_CODES;
                        else if (first_tile < end_tile) state <= SCALES;
                        else begin
                            // Some K/V banks own no tile. Retain the input for
                            // the next projection without issuing a memory read.
                            done<=1; codes_resident<=keep_codes; state<=IDLE;
                        end
                    end
                end
                LOAD_CODES: if (codes_valid) begin
                    load_index <= load_index + 1'b1;
                    if (load_index == (op_q == 6 ? 1535 : 511)) begin
                        if (first_tile >= end_tile) begin done <= 1; codes_resident<=keep_codes; state <= IDLE; end
                        else state <= SCALES;
                    end
                end
                SCALES: begin
                    if (payload_request) issue_scale_page <= issue_scale_page + 1'b1;
                    if (accepted_word) begin
                        read_beat <= read_beat + 1'b1;
                        if (scale_here) begin
                            scale_tile <= scale_tile + 13'(CARD_BANKS);
                        end
                        if (verified_last) begin
                            read_scale_page <= read_scale_page + 1'b1;
                            if (read_scale_page == last_scale_half[26:9]) begin
                                if (scale_tile >= end_tile || (scale_here && scale_tile == last_tile)) state <= WEIGHTS;
                                else state <= FAILED;
                            end
                        end
                    end
                end
                WEIGHTS: begin
                    if (payload_request) begin
                        if (issue_part == parts-1'b1) begin issue_part <= 0; issue_tile <= issue_tile+13'(CARD_BANKS); end
                        else issue_part <= issue_part+1'b1;
                    end
                    if (accepted_word) begin
                        read_beat <= read_beat + 1'b1;
                        if (verified_last) begin
                            if (final_group) begin
                                sum_tile <= read_tile;
                                read_tile <= read_tile + 13'(CARD_BANKS);
                                read_part <= 0;
                                if (read_tile == last_tile) state <= DRAIN;
                            end else read_part <= read_part + 1'b1;
                        end
                    end
                end
                default: ;
            endcase
            if (sums_valid) begin
                for (int i=0; i<8; i++) dots[8*quarter+i] <= sums[40*i+:40];
                if (quarter == 3) begin emit <= 1; emit_row <= 0; end
            end
            if (emit && scale_ready) begin
                emit_row <= emit_row + 1'b1;
                if (&emit_row) emit <= 0;
            end
            if (row_valid && row_ready && row_id == {last_tile,5'd31}) begin
                state <= IDLE;
                done <= 1;
                codes_resident <= keep_codes;
            end
        end
    end
endmodule
