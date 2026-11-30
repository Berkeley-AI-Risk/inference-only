// Numerical sampler and ordered records for one reusable die. The enclosing
// endpoint supplies a verified all-gather, including origin order and context.
module seeded_wire_rank #(parameter string EXP_TABLE="exp_neg_q30.memh")(
    input logic clk,rst_n,clear,permit,
    input logic start,output logic start_ready,input logic [2:0] bound_rank,
    input logic [1:0] temperature,input logic [63:0] draw_word,
    input logic accepted,last,completed,input logic [17:0] first_row,input logic [127:0] scores,
    output logic exchange_begin,input logic exchange_ready,output logic [2:0] exchange_stage,
    output logic source_valid,input logic source_ready,output logic source_last,
    output logic [17:0] source_row,output logic [127:0] source_word,
    input logic incoming,input logic [127:0] incoming_word,input logic incoming_last,
    output logic incoming_ready,input logic retired,output logic retire,
    output logic token_valid,input logic token_take,output logic [17:0] token,output logic fault
);
    import qwen_vocabulary_order::*;
    typedef enum logic [3:0] {IDLE,COLLECT,BEGIN_LINK,GATHER,INIT_SUM,SUM,SUM_WAIT,
        DRAW,INIT_SELECT,SELECT_WORD,SELECT_WAIT,OFFER,FAILED} state_t;
    state_t state;
    localparam logic [2:0] MAXIMA=5,MASSES=6,CHOICES=7;
    logic [2:0] rank_q,stage;
    logic [1:0] temp;
    logic [63:0] random_q;
    logic [14:0] offset;
    logic best_valid,source_fault,scan_done,local_hit;
    logic [15:0] local_score;
    logic [17:0] local_best,local_choice,answer;
    logic [47:0] local_sum,own_mass,total,before_rank,local_target;
    logic owns_target,saw_choice;
    logic [2:0] sent;
    logic [5:0] received;
    candidate_t maximum,entry,saved_best;
    wire live=rst_n && !clear && permit;
    wire [2:0] origin=received[4:2];
    wire [50:0] field=incoming_word[114:64];
    wire [17:0] first_of_origin=18'(32*(593*int'(origin)+int'(origin>>1)));
    wire [17:0] rows_of_origin=origin[0] ? 18'd19008 : 18'd18976;
    wire [47:0] limit_mass=48'(rows_of_origin)<<30;
    wire row_ok=field[17:0]>=first_of_origin && field[17:0]<first_of_origin+rows_of_origin;
    assign entry=field[33:0];
    // Send one typed 128-bit value and three canonical zero words. Both
    // directions retain identical framing and lengths for all sampled values.
    wire [7:0] kind={5'b10110,stage};
    wire [50:0] local_field=stage==MAXIMA ? {17'b0,saved_best} :
        stage==MASSES ? {3'b0,own_mass} : {32'b0,local_hit,local_hit ? local_choice : 18'b0};
    assign source_word=source_valid && sent==0 ? {kind,rank_q,temp,local_field,random_q} : '0;
    // Layout is [127:120] kind, [119:117] rank, [116:115] temperature,
    // [114:64] 51-bit body and [63:0] public deterministic draw.
    wire [111:0] product=random_q*total;
    wire [47:0] target=product[111:64];
    logic bad_body;
    always_comb begin
        case(stage)
            MAXIMA: bad_body=(|field[50:34]) || (&entry.score[14:7]) || !row_ok;
            MASSES: bad_body=(|field[50:48]) || field[47:0]>limit_mass;
            CHOICES: bad_body=(|field[50:19]) ||
                (field[18] ? (!row_ok || saw_choice) : field[17:0]!=0);
            default: bad_body=1;
        endcase
    end
    wire word_bad=incoming && state==GATHER && (received>=32 || incoming_last!=(received==31) ||
        (received[1:0]!=0 ? incoming_word!='0 :
        (incoming_word[127:120]!=kind || incoming_word[119:117]!=origin ||
         incoming_word[116:115]!=temp || incoming_word[63:0]!=random_q || (origin==rank_q && field!=local_field) || bad_body)));
    wire bad_end=state==GATHER && retired && (received!=32 || sent!=4 ||
        (stage==CHOICES && !saw_choice));
    assign fault=live && (state==FAILED || source_fault || word_bad || bad_end);
    assign start_ready=live && !fault && state==IDLE;
    assign exchange_begin=live && state==BEGIN_LINK;
    assign exchange_stage=stage;
    assign source_valid=live && state==GATHER && sent<4;
    assign source_last=source_valid && sent==3;
    assign source_row=(18'(rank_q)<<5)+(18'(sent)<<3);
    assign incoming_ready=live && state==GATHER && received<32;
    assign retire=live && state==GATHER && retired;
    assign token_valid=live && !fault && state==OFFER;
    assign token=token_valid ? answer : '0;
    seeded_rank #(.BOUND_RANK(1),.EXP_TABLE(EXP_TABLE)) numerical(
        .clk,.rst_n,.clear,.permit,.start(start && state==IDLE),.collect(state==COLLECT),
        .take_best(best_valid && state==COLLECT),.accepted,.last,.completed,.bound_rank(rank_q),
        .first_row,.scores,.best_valid,.fault(source_fault),.best_token(local_best),
        .best_score(local_score),.issue(state==SUM || state==SELECT_WORD),.scan_last(offset==19007),
        .scan_init(state==INIT_SUM || state==INIT_SELECT),.choose(state==SELECT_WORD || state==SELECT_WAIT),
        .offset,.global_max(maximum.score),.temperature(temp),.rank_target(local_target),
        .chosen_rank(owns_target),.scan_done,.subtotal(local_sum),.hit(local_hit),.selected(local_choice));
    always_ff @(posedge clk) begin
        if(!live) state<=IDLE;
        else if(fault) state<=FAILED;
        else case(state)
            IDLE: if(start) begin
                rank_q<=bound_rank;temp<=temperature;random_q<=draw_word;state<=COLLECT;
                before_rank<=0;total<=0;saw_choice<=0;
            end
            COLLECT: if(best_valid) begin saved_best<={local_score,local_best};stage<=MAXIMA;state<=BEGIN_LINK;end
            BEGIN_LINK: if(exchange_ready) begin sent<=0;received<=0;state<=GATHER;end
            GATHER: begin
                if(source_valid && source_ready) sent<=sent+1'b1;
                if(incoming && incoming_ready) begin
                    received<=received+1'b1;
                    if(received[1:0]==0) case(stage)
                        MAXIMA: maximum<=received==0 ? entry : better(maximum,entry);
                        MASSES: begin
                            total<=total+field[47:0];
                            if(origin<rank_q) before_rank<=before_rank+field[47:0];
                        end
                        CHOICES: if(field[18]) begin saw_choice<=1;answer<=field[17:0];end
                        default: state<=FAILED;
                    endcase
                end
                if(retired) case(stage)
                    MAXIMA: if(temp==0) begin answer<=maximum.token;state<=OFFER;end
                            else state<=INIT_SUM;
                    MASSES: state<=DRAW;
                    CHOICES: state<=OFFER;
                    default: state<=FAILED;
                endcase
            end
            INIT_SUM,INIT_SELECT: begin offset<=0;state<=state==INIT_SUM ? SUM : SELECT_WORD;end
            SUM,SELECT_WORD: if(offset==19007) state<=state==SUM ? SUM_WAIT : SELECT_WAIT;
                             else offset<=offset+1'b1;
            SUM_WAIT: if(scan_done) begin own_mass<=local_sum;stage<=MASSES;state<=BEGIN_LINK;end
            DRAW: if(total==0) state<=FAILED;
                  else begin
                      owns_target<=(before_rank<=target) && (target<before_rank+own_mass);
                      local_target<=target-before_rank;state<=INIT_SELECT;
                  end
            SELECT_WAIT: if(scan_done) begin
                if(owns_target!=local_hit || local_sum!=own_mass) state<=FAILED;
                else begin stage<=CHOICES;state<=BEGIN_LINK;end
            end
            OFFER: if(token_take) state<=IDLE;
            default: state<=FAILED;
        endcase
    end
endmodule
