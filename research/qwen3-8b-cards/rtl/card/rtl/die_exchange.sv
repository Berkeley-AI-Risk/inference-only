// One reusable die and two immediate neighbors. A trusted controller admits the
// rank identity and stage. Only the stage-commit barrier spans all eight dies.
module die_exchange import qwen_card_shape::*; #(parameter bit SAMPLING_STAGES=0, TWO_TAPES=0)(
    input logic clk,rst_n,clear,enable,
    input logic begin_valid, output logic begin_ready,
    input logic [RANK_BITS-1:0] rank_id, input logic [2:0] stage_id, input logic [5:0] layer,
    input logic [31:0] generation, input logic [15:0] position,
    input logic [1:0][255:0] tx_master, rx_master,   // per lane, from link_key_agreement (internal review)
    input logic [31:0] link_sequence,
    input logic src_valid, output logic src_ready, input logic [17:0] src_row,
    input logic [127:0] src_data, input logic src_last,
    output logic [1:0] tx_valid, input logic [1:0] tx_ready, output logic [1:0][255:0] tx_data,
    input logic [1:0] rx_valid, output logic [1:0] rx_ready, input logic [1:0][255:0] rx_data,
    output logic prepared,output logic [56:0] prepared_tag,input logic commit_valid,input logic [56:0] commit_tag,
    output logic dst_valid, input logic dst_ready, output logic [127:0] dst_data, output logic dst_last,
    output logic retired, input logic retire, output logic fault
);
    typedef enum logic [3:0] {IDLE,LOAD,KICK,EXCHANGE,PREPARED,PUBLISH,RETIRED,FAILED} state_t;
    state_t state;
    logic [RANK_BITS-1:0] owner,phase,origin;
    logic [56:0] tag_q;
    logic [31:0] sequence_q;
    logic [1:0][255:0] tx_key_q, rx_key_q;
    logic [7:0] groups;
    logic [127:0] first;
    logic [5:0] index;
    logic direction,upper;
    wire [2:0] stage_q=tag_q[2:0];
    wire product=stage_q==2;
    wire winners=stage_q>=4;
    wire [6:0] half_words=winners ? 7'd1 : product ? 7'(FFN_GROUPS/4) : 7'(Q_GROUPS/4);
    wire [7:0] quantity=winners ? 8'd4 : product ? 8'(FFN_GROUPS) : 8'(Q_GROUPS);
    wire [17:0] base=winners ? 18'(owner)*18'd32 : product ? 18'(owner)*18'(FFN_ROWS) : 18'(owner)*18'(Q_ROWS);
    wire half_select=groups>=quantity/2;
    wire live=rst_n && !clear && enable;
    wire bad_start=state==IDLE && begin_valid && ((position[15] && !TWO_TAPES) || (!SAMPLING_STAGES && stage_id>4) || (stage_id>=4 ? layer!=36 : layer>=36));
    wire bad_source=state==LOAD && src_valid && groups<quantity &&
                    (src_row!=base+18'(groups)*8 || src_last!=(groups+1'b1==quantity));
    wire bad_commit=commit_valid && (state!=PREPARED || commit_tag!=tag_q);
    logic [1:0] loaded,load_ready,load_valid,phase_done,lane_fault,sent,rx_take;
    logic [1:0][255:0] received,load_data,tx_words;
    assign fault=live && (state==FAILED || (|lane_fault) || bad_start || bad_source || bad_commit);
    wire run=live && !fault;
    assign begin_ready=run && state==IDLE;
    assign prepared=live && state==PREPARED && !(|lane_fault);
    assign prepared_tag=prepared ? tag_q : '0;
    assign retired=run && state==RETIRED;
    assign tx_valid=run ? sent : '0;
    assign tx_data=run ? tx_words : '0;
    assign rx_ready=run ? rx_take : '0;
    assign src_ready=run && state==LOAD && groups<quantity && (!groups[0] || load_ready[half_select]);
    function automatic logic [255:0] swap_bytes(input logic [255:0] value);
        for(int i=0;i<32;i++) swap_bytes[8*i+:8]=value[255-8*i-:8];
    endfunction
    wire [255:0] outgoing=swap_bytes({src_data,first});
    for(genvar d=0;d<2;d++) begin
        assign load_valid[d]=run && state==LOAD && src_valid && groups<quantity && groups[0] && half_select==1'(d);
        assign load_data[d]=outgoing;
    end
    wire [255:0] native_word=swap_bytes(received[direction]);
    assign dst_valid=run && state==PUBLISH;
    assign dst_data=dst_valid ? (upper ? native_word[255:128] : native_word[127:0]) : '0;
    assign dst_last=dst_valid && int'(origin)==CARD_RANKS-1 && direction && index+7'd1==half_words && upper;
    gather_rank #(.SESSION_KEYS(1),.BOUND_RANK(1),.MAX_WORDS(FFN_GROUPS/4)) endpoint(
        .clk,.rst_n,.clear(clear || !enable || state==IDLE || state==FAILED || (state==RETIRED && retire)),
        .bound_rank(owner),.tx_master(tx_key_q),.rx_master(rx_key_q),.generation(tag_q[40:25]),.generation_high(tag_q[56:41]),
        .position(tag_q[24:9]),.link_sequence(sequence_q),.layer_id({2'b0,tag_q[8:3]}),.stage_id(STAGE_WIDTH_CODE|8'(stage_q)),
        .phase,.phase_start(state==KICK),.loading(state==LOAD),.output_enable(state==PUBLISH),.half_words,
        .local_valid(load_valid),.local_ready(load_ready),.local_data(load_data),.filled(loaded),
        .tx_valid(sent),.tx_ready,.tx_data(tx_words),.rx_valid,.rx_ready(rx_take),.rx_data,
        .phase_done,.fault(lane_fault),.read_origin(origin),.read_index(index),.result_data(received));
    always_ff @(posedge clk) begin
        if(!live) begin state<=IDLE; tx_key_q<='0; rx_key_q<='0; first<='0; end // zeroize (DESIGN.md Z21)
        else if(fault) begin state<=FAILED; tx_key_q<='0; rx_key_q<='0; first<='0; end
        else case(state)
            IDLE: if(begin_valid) begin
                owner<=rank_id;tag_q<={generation,position,layer,stage_id};tx_key_q<=tx_master;rx_key_q<=rx_master;sequence_q<=link_sequence;
                phase<=0;groups<=0;state<=LOAD;
            end
            LOAD: begin
                if(src_valid && src_ready) begin
                    if(!groups[0]) first<=src_data;
                    groups<=groups+1'b1;
                end
                if(&loaded) state<=KICK;
            end
            KICK: state<=EXCHANGE;
            EXCHANGE: if(&phase_done) begin
                if(int'(phase)==CARD_RANKS-2) state<=PREPARED;
                else begin phase<=phase+1'b1;state<=KICK;end
            end
            PREPARED: if(commit_valid) begin
                index<=0;origin<=0;direction<=0;upper<=0;state<=PUBLISH;
            end
            PUBLISH: if(dst_ready) begin
                if(dst_last) state<=RETIRED;
                upper<=!upper;
                if(upper) begin
                    if(index+7'd1==half_words) begin
                        index<=0;direction<=!direction;
                        if(direction) origin<=origin+1'b1;
                    end else index<=index+1'b1;
                end
            end
            RETIRED: if(retire) begin state<=IDLE; tx_key_q<='0; rx_key_q<='0; first<='0; end
            default: ;
        endcase
    end
endmodule
