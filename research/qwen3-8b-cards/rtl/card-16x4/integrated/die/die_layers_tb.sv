module die_layers_tb import qwen_card_shape::*; (
    input logic [CARD_RANKS-1:0] winner_valid,output logic [CARD_RANKS-1:0] winner_ready,
    input logic [CARD_RANKS-1:0][17:0] winner_token,input logic [CARD_RANKS-1:0][15:0] winner_score,
    input logic clk,rst_n,clear,start,prefix_only,phy_idle,
    output logic peer_idle,
    output logic prefix_complete, all_winners_valid, input logic prefix_ready,
    input logic more_layers,next_layer_ready,output logic next_layer_valid,local_input,
    output logic [CARD_RANKS-1:0] local_valid,output logic [CARD_RANKS-1:0][127:0] local_words,
    input logic [31:0] generation,input logic [14:0] position,input logic [5:0] layer,
    input logic [255:0] peer_key,
    input logic [CARD_RANKS-1:0] original_fire,input logic [128*CARD_RANKS-1:0] original,
    input logic [CARD_RANKS-1:0] heads_valid,output logic [CARD_RANKS-1:0] heads_ready,
    input logic [CARD_RANKS-1:0][17:0] heads_row,input logic [CARD_RANKS-1:0][127:0] heads_data,input logic [CARD_RANKS-1:0] heads_last,
    output logic [CARD_RANKS-1:0] matrix_start,input logic [CARD_RANKS-1:0] matrix_ready,output logic [CARD_RANKS-1:0][2:0] matrix_op,
    output logic [CARD_RANKS-1:0] matrix_in_valid,input logic [CARD_RANKS-1:0] matrix_in_ready,output logic [CARD_RANKS-1:0][127:0] matrix_input,
    input logic [CARD_RANKS-1:0] matrix_valid,output logic [CARD_RANKS-1:0] matrix_take,input logic [CARD_RANKS-1:0][17:0] matrix_row,
    input logic [CARD_RANKS-1:0][127:0] matrix_word,input logic [CARD_RANKS-1:0] matrix_last,matrix_done,
    output logic [2*CARD_RANKS-1:0] tx_valid,input logic [2*CARD_RANKS-1:0] tx_ready,output logic [512*CARD_RANKS-1:0] tx_data,
    input logic [2*CARD_RANKS-1:0] rx_valid,output logic [2*CARD_RANKS-1:0] rx_ready,input logic [512*CARD_RANKS-1:0] rx_data,
    output logic [CARD_RANKS-1:0] out_valid,input logic [CARD_RANKS-1:0] out_ready,output logic [CARD_RANKS-1:0][127:0] out_data,
    output logic out_last,done,fault
);
    logic [CARD_RANKS-1:0] prepared,errors,restart,publication;
    logic [CARD_RANKS-1:0][56:0] tags;
    logic [CARD_RANKS-1:0][17:0] tokens;
    logic [CARD_RANKS-1:0] acknowledged;
    logic announced;
    logic [CARD_RANKS-1:0] prefix_present;
    assign all_winners_valid=rst_n && !clear && !fault && (&publication);
    assign prefix_complete=rst_n && !clear && !fault && (&prefix_present);
    logic [CARD_RANKS-1:0] bad_tag,bad_word;
    logic [2*CARD_RANKS-1:0] core_tx_valid,core_tx_ready,core_rx_valid,core_rx_ready;
    logic [512*CARD_RANKS-1:0] core_tx_data,core_rx_data;
    logic peer_fault;
    qwen_peer_link_guard peers(.clk,.rst_n,.clear,.cancel(1'b0),.group_fence(1'b0),.phy_idle,
        .idle(peer_idle),.fault(peer_fault),.core_tx_valid,.core_tx_ready,.core_tx_data,
        .core_rx_valid,.core_rx_ready,.core_rx_data,.tx_valid,.tx_ready,.tx_data,.rx_valid,.rx_ready,.rx_data);
    wire start_accepted=start && peer_idle;
    wire launch=start_accepted || (next_layer_valid && next_layer_ready);
    wire all_prepared=&prepared;
    wire commit=all_prepared && !(|bad_tag);
    assign fault=peer_fault || (|errors) || (all_prepared && (|bad_tag)) || ((&publication) && (|bad_word));
    assign next_layer_valid=&restart;
    assign out_valid={CARD_RANKS{announced && !fault}} & ~acknowledged;
    assign out_last=|out_valid;
    for(genvar r=0;r<CARD_RANKS;r++)begin: dies
        logic last;
        assign bad_tag[r]=tags[r]!=tags[0];
        assign bad_word[r]=tokens[r]!=tokens[0];
        assign out_data[r]=out_valid[r] ? 128'(tokens[r]) : '0;
        die_layer controller(.tape(1'b0),.sample_temperature(2'd0),.sample_draw(64'd0),.prefix_only,.prefix_valid(prefix_present[r]),.prefix_ready(prefix_complete && prefix_ready),.clk,.rst_n,.clear,.begin_layer(launch),
            .first_layer(!local_input),.final_layer(!more_layers),.rank_id(RANK_BITS'(r)),.layer,.position,.generation,.peer_key,
            .original_fire(original_fire[r]),.original(original[128*r+:128]),
            .replay_valid(local_valid[r]),.replay_word(local_words[r]),
            .head_valid(heads_valid[r]),.head_ready(heads_ready[r]),.head_word(heads_data[r]),.head_last(last),
            .matrix_start(matrix_start[r]),.matrix_ready(matrix_ready[r]),.matrix_op(matrix_op[r]),
            .matrix_in_valid(matrix_in_valid[r]),.matrix_in_ready(matrix_in_ready[r]),.matrix_input(matrix_input[r]),
            .matrix_valid(matrix_valid[r]),.matrix_take(matrix_take[r]),.matrix_row(matrix_row[r]),.matrix_word(matrix_word[r]),
            .matrix_last(matrix_last[r]),.matrix_done(matrix_done[r]),.winner_valid(winner_valid[r]),
            .winner_ready(winner_ready[r]),.winner_token(winner_token[r]),.winner_score(winner_score[r]),
            .prepared(prepared[r]),.prepared_tag(tags[r]),.commit,.commit_tag(tags[0]),
            .tx_valid(core_tx_valid[2*r+:2]),.tx_ready(core_tx_ready[2*r+:2]),.tx_data(core_tx_data[512*r+:512]),
            .rx_valid(core_rx_valid[2*r+:2]),.rx_ready(core_rx_ready[2*r+:2]),.rx_data(core_rx_data[512*r+:512]),
            .next_layer(restart[r]),.token_valid(publication[r]),.token_ready(out_valid[r] && out_ready[r]),
            .token(tokens[r]),.fault(errors[r]));
    end
    always_ff @(posedge clk) begin
        done<=0;
        if(!rst_n || clear || start_accepted)begin acknowledged<=0;announced<=0;local_input<=0;end
        else begin
            if(launch) local_input<=1;
            if(&publication) announced<=1;
            acknowledged<=acknowledged|(out_valid&out_ready);
            if(announced && (&(acknowledged|out_ready)))begin announced<=0;done<=1;end
        end
    end
endmodule
