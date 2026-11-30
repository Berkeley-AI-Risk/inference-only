// Private sequencer for Gate, Up, SiLU, product and optional Down. The enclosing
// rank supplies the projection engine and owns its authenticated memory banks.
module ffn_sequence import qwen_card_shape::*; #(parameter bit WITH_DOWN=0)(
    input logic clk,rst_n,clear,start, output logic start_ready,
    input logic [RANK_BITS-1:0] rank, input logic [5:0] layer,
    input logic activation_valid, output logic activation_ready, input logic [127:0] activation,
    output logic out_valid, input logic out_ready, output logic [17:0] first_row,
    output logic [127:0] out_word, output logic out_last, done, fault,
    input logic down_input_valid, output logic down_input_ready, input logic [127:0] down_input,
    output logic down_valid, input logic down_ready, output logic [17:0] down_row,
    output logic [127:0] down_word, output logic down_last,down_done,
    output logic gate_fire, up_fire, output logic [17:0] observed_row, output logic [127:0] observed_projection,
    output logic silu_fire, output logic [15:0] observed_silu,
    output logic projection_clear,projection_start, input logic projection_ready, output logic [2:0] projection_op,
    output logic [RANK_BITS-1:0] projection_rank_id, output logic [5:0] projection_layer,
    output logic source_valid, input logic source_ready, output logic [127:0] source_data,
    input logic projection_valid, output logic projection_take, input logic [17:0] projection_row,
    input logic [127:0] projection_word, input logic projection_last,projection_done,projection_error
);
    typedef enum logic [2:0] {IDLE,GATE,ISSUE_UP,UP,OUTPUT_WORDS,FAILED,ISSUE_DOWN,DOWN} state_t;
    state_t state;
    wire live=rst_n && !clear;
    wire clear_units=clear || state==FAILED;
    logic [RANK_BITS-1:0] rank_q;
    logic [5:0] layer_q;
    wire is_gate=state==IDLE || state==GATE;
    wire doing_down=WITH_DOWN && (state==ISSUE_DOWN || state==DOWN);
    wire r_start=(state==IDLE && start) || state==ISSUE_UP || (WITH_DOWN && state==ISSUE_DOWN);
    assign activation_ready=source_ready && !doing_down;
    assign down_input_ready=source_ready && doing_down;
    assign down_valid=doing_down && projection_valid && !fault;
    assign down_row=down_valid ? projection_row : '0;
    assign down_word=down_valid ? projection_word : '0;
    assign down_last=down_valid && projection_last;
    assign down_done=doing_down && projection_done && !fault;
    // Store addresses narrow with the shard; the counters keep their eight-rank widths.
    localparam int GROUP_AW=$clog2(FFN_GROUPS), ROW_AW=$clog2(FFN_ROWS);
    logic [7:0] gate_words, up_words;
    wire [17:0] base_row=18'(rank_q)*18'(FFN_ROWS);
    assign projection_clear=clear_units;
    assign projection_start=r_start;
    assign projection_op=doing_down ? 3'd6 : (is_gate ? 3'd4 : 3'd5);
    assign projection_rank_id=state==IDLE ? rank : rank_q;
    assign projection_layer=state==IDLE ? layer : layer_q;
    assign source_valid=doing_down ? down_input_valid : activation_valid;
    assign source_data=doing_down ? down_input : activation;

    // One immutable SiLU ROM and one BF16 multiplier serve a whole shard.
    // Convert Gate while Up's authenticated weight pages are in flight.
    logic [127:0] gate_mem[0:FFN_GROUPS-1];
    logic [15:0] silu_mem[0:FFN_ROWS-1];
    logic [10:0] silu_issue, silu_write, up_issue, product_write;
    logic gate_complete, up_complete;
    logic [127:0] gate_line,up_line;
    logic [2:0] gate_lane;
    logic gate_pending, up_line_valid;
    wire gate_read=gate_complete && silu_issue<11'(FFN_ROWS) && live;
    // Zeroize (DESIGN.md Z25): one sweep over FFN_ROWS words covers gate_mem, silu_mem and the product lanes.
    logic zeroize_write; logic [ROW_AW-1:0] zeroize_address;
    qwen_zeroize_sweep #(.DEPTH(FFN_ROWS)) zeroize_sweep(.clk,.wipe(!live),.sweep_write(zeroize_write),.sweep_address(zeroize_address));
    // k3-lka1-ram (internal review): one write port, alive first and the sweep second, so the RAM maps to block RAM (k2f3-B Synth 8-6849).
    wire gate_we=live ? gate_fire : zeroize_write;
    wire [GROUP_AW-1:0] gate_wa=live ? GROUP_AW'(gate_words) : GROUP_AW'(zeroize_address);
    wire [127:0] gate_wd=live ? projection_word : 128'b0;
    always_ff @(posedge clk) begin
        if (gate_we) gate_mem[gate_wa]<=gate_wd;
        if (!live) begin
            gate_line<='0;
        end else begin
            if (gate_read) begin gate_line<=gate_mem[GROUP_AW'(silu_issue[10:3])]; gate_lane<=silu_issue[2:0]; end
        end
    end
    logic lut_ready,lut_valid,lut_error;
    qwen_silu_rom lut(.clk,.rst_n,.clear(clear_units),.in_valid(gate_pending),.in_ready(lut_ready),
        .activation(gate_line[16*gate_lane+:16]),.out_valid(lut_valid),.out_ready(1'b1),
        .result(observed_silu),.out_error(lut_error));
    assign silu_fire=live && gate_complete && lut_valid && !lut_error;
    wire silu_complete=silu_write==11'(FFN_ROWS);
    logic [15:0] silu_operand,up_operand;
    logic mul_pending,mul_ready,mul_valid,mul_error;
    logic [15:0] product;
    wire issue_mul=live && state==UP && up_line_valid;
    // k3-lka1-ram (internal review): one write port, alive first and the sweep second, so the RAM maps to block RAM (k2f3-B Synth 8-6849).
    wire silu_we=live ? silu_fire : zeroize_write;
    wire [ROW_AW-1:0] silu_wa=live ? ROW_AW'(silu_write) : ROW_AW'(zeroize_address);
    wire [15:0] silu_wd=live ? observed_silu : 16'b0;
    always_ff @(posedge clk) begin
        if (silu_we) silu_mem[silu_wa]<=silu_wd;
        if (!live) begin
            up_line<='0; silu_operand<='0; up_operand<='0;
        end else begin
            if (up_fire) up_line<=projection_word;
            if (issue_mul) begin
                silu_operand<=silu_mem[ROW_AW'(up_issue)];
                up_operand<=up_line[16*up_issue[2:0]+:16];
            end
        end
    end
    qwen_bf16_elementwise mul(.clk,.rst_n,.clear(clear_units),.in_valid(mul_pending),.in_ready(mul_ready),
        .multiply(1'b1),.a(silu_operand),.b(up_operand),.out_valid(mul_valid),.out_ready(1'b1),
        .result(product),.out_error(mul_error));

    assign projection_take=live && (state==GATE || (state==UP && silu_complete && !up_line_valid) ||
                            (doing_down && down_ready));
    assign gate_fire=projection_valid && projection_take && state==GATE;
    assign up_fire=projection_valid && projection_take && state==UP;
    assign observed_projection=projection_word;
    assign observed_row=projection_row;
    wire [7:0] group_index=state==GATE ? gate_words : up_words;
    wire bad_group=projection_valid && (state==GATE || state==UP) && (group_index>=8'(FFN_GROUPS) ||
        projection_row!=base_row+18'(group_index)*8 || projection_last!=(group_index==8'(FFN_GROUPS-1)));
    wire lane_error=(gate_pending && !lut_ready) || (lut_valid && lut_error) ||
        (mul_pending && !mul_ready) || (mul_valid && mul_error);
    assign fault=live && (state==FAILED || projection_error || bad_group || lane_error);
    assign start_ready=live && state==IDLE && projection_ready && !fault;
    logic [7:0] read_idx, presented;
    logic word_pending;
    wire fetch=live && state==OUTPUT_WORDS && read_idx<8'(FFN_GROUPS) && (!word_pending || out_ready);
    logic [127:0] fetched;
    for (genvar lane=0;lane<8;lane++) begin: product_lanes
        logic [15:0] mem[0:FFN_GROUPS-1];
        always_ff @(posedge clk) begin
            if (!live) begin
                fetched[16*lane+:16]<='0;
                if (zeroize_write) mem[GROUP_AW'(zeroize_address)]<='0;
            end else begin
                if (state==UP && mul_valid && !mul_error && product_write[2:0]==3'(lane))
                    mem[GROUP_AW'(product_write[10:3])]<=product;
                if (fetch) fetched[16*lane+:16]<=mem[GROUP_AW'(read_idx)];
            end
        end
    end
    assign out_valid=live && state==OUTPUT_WORDS && word_pending && !fault;
    assign first_row=out_valid ? base_row+18'(presented)*8 : '0;
    assign out_word=out_valid ? fetched : '0;
    assign out_last=out_valid && presented==8'(FFN_GROUPS-1);

    always_ff @(posedge clk) begin
        done<=0;
        if (!live || fault) begin
            state<=live ? FAILED : IDLE;
            gate_pending<=0; gate_complete<=0; mul_pending<=0; up_line_valid<=0; word_pending<=0;
        end else begin
            gate_pending<=gate_read; mul_pending<=issue_mul;
            if (gate_read) silu_issue<=silu_issue+1'b1;
            if (silu_fire) silu_write<=silu_write+1'b1;
            if (up_fire) begin up_line_valid<=1; up_words<=up_words+1'b1; end
            if (issue_mul) begin
                up_issue<=up_issue+1'b1;
                if (&up_issue[2:0]) up_line_valid<=0;
            end
            if (mul_valid && state==UP) product_write<=product_write+1'b1;
            case (state)
                IDLE: if (start && start_ready) begin
                    rank_q<=rank; layer_q<=layer;
                    gate_words<=0; up_words<=0; silu_issue<=0; silu_write<=0;
                    gate_complete<=0; up_complete<=0; up_issue<=0; product_write<=0;
                    state<=GATE;
                end
                GATE: begin
                    if (gate_fire) gate_words<=gate_words+1'b1;
                    if (projection_done) begin
                        if (gate_words!=8'(FFN_GROUPS)) state<=FAILED;
                        else begin gate_complete<=1; state<=ISSUE_UP; end
                    end
                end
                ISSUE_UP: if (projection_ready) state<=UP;
                UP: begin
                    if (projection_done) up_complete<=1;
                    if (up_complete && product_write==11'(FFN_ROWS)) begin
                        read_idx<=0; word_pending<=0; state<=OUTPUT_WORDS;
                    end
                end
                OUTPUT_WORDS: begin
                    if (fetch) begin presented<=read_idx; read_idx<=read_idx+1'b1; word_pending<=1; end
                    else if (out_ready) word_pending<=0;
                    if (out_last && out_ready) begin done<=1; state<=WITH_DOWN ? ISSUE_DOWN : IDLE; end
                end
                ISSUE_DOWN: if (projection_ready) state<=DOWN;
                DOWN: if (projection_done) state<=IDLE;
                default: ;
            endcase
        end
    end
endmodule
