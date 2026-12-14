// All application operands arise inside this die, from authenticated pages,
// protected peers or fixed ROM. The package ties rank_id to a constant.
module q533_die #(parameter int OPENERS=1) (
    input logic clk, rst_n, permit, start, retire,
    input logic [11:0] erase_idx, position,
    input logic [1:0] rank_id,
    input logic [31:0] session,
    input logic [17:0] token,
    output logic ready, complete, fault,
    output logic [17:0] prediction,
    output logic tx_valid, output logic [1:0] tx_dst, output logic [2559:0] tx_data,
    input logic tx_ready,rx_valid,input logic [2559:0] rx_data,output logic rx_ready,
    output logic h_live,
    output logic [127:0] h_req_valid,h_req_tag,h_req_local,
    output logic [4095:0] h_req_addr,
    input logic [127:0] h_req_ready,h_rsp_valid,h_rsp_tag,h_rsp_err,
    input logic [4095:0] h_rsp_addr,
    input logic [65535:0] h_rsp_data,
    output logic h_kv_valid,h_kv_write,
    output logic [31:0] h_kv_addr,
    output logic [2559:0] h_kv_wdata,
    input logic h_kv_ready,h_kv_rsp_valid,h_kv_rsp_write,h_kv_rsp_err,
    input logic [31:0] h_kv_rsp_addr,
    input logic [2559:0] h_kv_rdata,
    output logic h_kv_rsp_ready
);
    localparam logic [255:0] MODEL=256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df;
    localparam logic [255:0] LAYOUT=256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a;
    logic [255:0] keys[0:5];
    logic [1023:0] constants[0:13007]; // 36*132 + 64 + 4096*2 chunks
    logic [4095:0] scales0[0:3032],scales1[0:3032],scales2[0:3032],scales3[0:3032];
    initial begin
        $readmemh("keys.hex",keys);
        $readmemh("constants.hex",constants);
        $readmemh("scales0.hex",scales0);
        $readmemh("scales1.hex",scales1);
        $readmemh("scales2.hex",scales2);
        $readmemh("scales3.hex",scales3);
    end
    typedef enum logic [4:0] {IDLE,EMB,WAIT_EMB,EXCHANGE,WAIT_X,GATHER,NORM_WEIGHTS,
        QK_WEIGHTS,VSTART,VWAIT,CODES,PSTART,LOAD,ROWS,OUTPUTS,
        ATTN,WAIT_ATTN,COMMIT,FAILED} state_t;
    state_t state;
    logic failed;
    logic [11:0] pos;
    logic [17:0] tok;
    logic [5:0] layer;
    logic [2:0] stage;
    logic [3:0] kind;
    logic [7:0] idx;
    logic [34:0] best;
    logic [24575:0] qkv;
    logic [2047:0] shard[0:23];
    logic [2047:0] gathered[0:95];
    logic [1023:0] activation[0:191];
    logic [15:0] live_pos;
    wire live=rst_n && permit;
    wire active=live && state!=IDLE && state!=FAILED;
    wire embed_port=state==EMB || state==WAIT_EMB;
    wire projecting=active && !embed_port && state!=COMMIT;
    wire [255:0] weight_key=active ? keys[{1'b0,rank_id}] : 256'b0;
    wire [127:0] preq,ptag,req_ready,rsp_valid,rsp_tag;
    wire [4095:0] paddr;
    wire [65535:0] rsp_data;
    wire e_req,e_tag,e_done,e_fault;
    wire [31:0] e_addr;
    wire [16383:0] embedding;
    q533_embedding embedding_fetch(
        .clk,.rst_n,.wipe(!active),.enable(active),.start(state==EMB),.token(tok),
        .key(weight_key),.model_id(MODEL),.layout_id(LAYOUT),
        .req_valid(e_req),.req_tag(e_tag),.req_addr(e_addr),.req_ready(req_ready[0]),
        .rsp_valid(embed_port && rsp_valid[0]),.rsp_tag(rsp_tag[0]),.rsp_data(rsp_data[511:0]),
        .shard(embedding),.done(e_done),.busy(),.fault(e_fault));
    wire kv_valid,kv_write,kv_ready,kv_rsp_valid,kv_rsp_ready;
    wire [31:0] kv_addr;
    wire [2559:0] kv_wdata,kv_rdata;
    wire mem_fault,mem_idle;
    q533_hbm #(.WEIGHT_BEATS((903+75968)*256)) adapter(
        .clk,.rst_n(live),.live(active),
        .req_valid(embed_port ? {127'd0,e_req} : preq),.req_tag(embed_port ? {127'd0,e_tag} : ptag),
        .req_addr(embed_port ? {4064'd0,e_addr} : paddr),.req_ready,.rsp_valid,.rsp_tag,.rsp_data,
        .kv_valid,.kv_write,.kv_addr,.kv_wdata,.kv_ready,.kv_rsp_valid,.kv_rdata,.kv_rsp_ready,
        .fault(mem_fault),.idle(mem_idle),.h_live,.h_req_valid,.h_req_tag,.h_req_local,
        .h_req_addr,.h_req_ready,.h_rsp_valid,.h_rsp_tag,.h_rsp_err,.h_rsp_addr,.h_rsp_data,
        .h_kv_valid,.h_kv_write,.h_kv_addr,.h_kv_wdata,.h_kv_ready,.h_kv_rsp_valid,
        .h_kv_rsp_write,.h_kv_rsp_err,.h_kv_rsp_addr,.h_kv_rdata,.h_kv_rsp_ready);
    wire [5119:0] sums;
    wire [11:0] scale_idx;
    wire [5:0] row_layer;
    wire [2:0] row_op;
    wire row_valid,p_fault;
    q533_projection projector(.clk,.live(projecting),.erase_idx(erase_idx[10:0]),
        .key(weight_key),.model_id(MODEL),.layout_id(LAYOUT),
        .act_we(state==LOAD),.act_idx(idx),.act_data(activation[idx]),
        .req_valid(preq),.req_tag(ptag),.req_addr(paddr),.req_ready,
        .rsp_valid(embed_port ? 128'd0 : rsp_valid),.rsp_tag,.rsp_data,
        .row_valid,.sums,.scale_idx,.row_layer,.row_op,.fault(p_fault));
    wire [4095:0] scales=rank_id==0 ? scales0[scale_idx] : rank_id==1 ? scales1[scale_idx] :
                           rank_id==2 ? scales2[scale_idx] : scales3[scale_idx];
    wire a_done,a_fault;
    wire [16383:0] attention;
    q533_history #(.OPENERS(OPENERS)) history(.clk,.rst_n,.wipe(!live),.enable(active),
        .start(state==ATTN),.rank_id,.session,.key(keys[5]),.layer,.position(pos),.qkv,
        .kv_valid,.kv_write,.kv_addr,.kv_wdata,.kv_ready,.kv_rsp_valid,.kv_rdata,.kv_rsp_ready,
        .done(a_done),.fault(a_fault),.result(attention));

    // kind 2 and layer 0 agree the current input. Layer 36 carries the winner.
    wire [4:0] packets=kind==2 ? 1 : kind==6 ? 24 : 8;
    wire x_done,x_fault,x_wr;
    wire [4:0] x_rd,x_idx;
    wire [1:0] x_src;
    wire [2047:0] x_data;
    q533_exchange peer(.clk,.rst_n,.wipe(!active),.enable(active),
        .start(state==EXCHANGE),.rank_id,.key(keys[4]),.session,
        .layer(stage==4 && kind==2 ? 6'd36 : layer),.kind,.position({4'd0,pos}),
        .packets,.rd_index(x_rd),.rd_data(shard[x_rd]),.wr_valid(x_wr),
        .wr_rank(x_src),.wr_index(x_idx),.wr_data(x_data),.done(x_done),.busy(),
        .fault(x_fault),.tx_valid,.tx_dst,.tx_data,.tx_ready,.rx_valid,.rx_data,.rx_ready);
    wire [6:0] x_offset=7'(x_src)*7'(packets)+7'(x_idx);
    wire [7:0] own_base=8'(rank_id)*8'(packets);
    wire [7:0] packet=idx>>1;
    wire mine=packet>=own_base && packet<own_base+8'(packets);
    wire [4:0] own_index=5'(packet-own_base);
    wire [2047:0] selected=mine ? shard[own_index] : gathered[packet[6:0]];
    wire normal=stage==0 || stage==2 || stage==4;
    wire [3:0] op=state==PSTART ? 4'd4+4'(stage) :
                  normal ? (stage==0 && layer==0 ? 4'd0 : 4'd1) :
                  stage==1 ? 4'd2 : 4'd3;
    wire [13:0] norm_addr=stage==4 ? 14'd4752 : 14'(layer)*132+(stage==2 ? 68 : 0);
    wire [13:0] constant_addr=state==NORM_WEIGHTS ? norm_addr+14'(idx) :
                             idx<4 ? 14'(layer)*132+64+14'(idx) : 14'd4816+{1'b0,pos,idx[0]};
    wire [2:0] wr_bank=state==GATHER ? 0 : state==NORM_WEIGHTS ? 1 : 3'd2+3'(idx>>1);
    wire [7:0] wr_idx=state==QK_WEIGHTS ? {7'd0,idx[0]} : idx;
    wire [1023:0] vec_in=state==GATHER ? (idx[0] ? selected[2047:1024] : selected[1023:0]) :
                           constants[constant_addr];
    wire v_done,v_fault,rows_ready;
    wire [1023:0] vec_out;
    wire [17:0] win_token;
    wire [15:0] win_score;
    q533_vector vec(.clk,.rst_n,.clear(!live),.permit(live),.rank_id,
        .start(state==VSTART || state==PSTART),.op,.busy(),.done(v_done),.fault(v_fault),
        .wr_en(state==GATHER || state==NORM_WEIGHTS || state==QK_WEIGHTS),
        .wr_bank,.wr_idx,.wr_data(vec_in),.rows_valid(row_valid),.rows_ready,
        .row_sums(sums),.row_scales(scales),.rd_idx(idx),.rd_residual(1'b0),.rd_data(vec_out),
        .winner_token(win_token),.winner_score(win_score));
    function automatic logic [15:0] order_key(input logic [15:0] b);
        return b[14:0]==0 ? 16'h8000 : b[15] ? ~b : (b^16'h8000);
    endfunction
    wire [15:0] remote_score=x_data[33:18];
    wire [17:0] remote_token=x_data[17:0];
    wire better=order_key(remote_score)>order_key(best[33:18]) ||
        (order_key(remote_score)==order_key(best[33:18]) && remote_token<best[17:0]);
    wire malformed=x_wr && (state!=WAIT_X || x_src==rank_id || x_idx>=packets ||
        (kind==2 && (stage==4 ? ((|x_data[2047:34]) || (&remote_score[14:7]) ||
         remote_token<18'(x_src)*37984 || remote_token>=(19'(x_src)+1)*37984) :
         x_data!={2030'b0,tok})));
    wire invalid_row=row_valid && (!rows_ready || row_layer!=layer || row_op!=stage ||
                                   state!=ROWS || scale_idx>3032);
    assign fault=failed || mem_fault || v_fault || a_fault || p_fault || x_fault || e_fault;
    assign ready=live && !fault && state==IDLE;
    assign complete=active && state==COMMIT && !fault;
    assign prediction=complete ? best[17:0] : '0;
    always_ff @(posedge clk) begin
        if (!live) begin
            failed<=0; state<=IDLE; pos<=0; tok<=0; layer<=0;stage<=0;idx<=0;kind<=0;
            qkv<=0;best<=0;
            if (erase_idx<192) activation[erase_idx[7:0]]<=0;
            if (erase_idx<96) gathered[erase_idx[6:0]]<=0;
            if (erase_idx<24) shard[erase_idx[4:0]]<=0;
        end else if(fault || malformed || invalid_row || (start && (!ready || token>=151936))
                   || (retire && !complete)) begin
            failed<=1;state<=FAILED;best<=0;
        end else begin
            if(x_wr && kind!=2) gathered[x_offset]<=x_data;
            if(x_wr && kind==2 && stage==4 && better) best<={1'b1,x_data[33:0]};
            case(state)
                IDLE: if(start) begin
                    tok<=token;pos<=position;layer<=0;stage<=0;idx<=0;
                    kind<=2;state<=EMB;best<=0;
                end
                EMB: state<=WAIT_EMB;
                WAIT_EMB: if(e_done) begin shard[0]<={2030'b0,tok};state<=EXCHANGE;end
                EXCHANGE: state<=WAIT_X;
                WAIT_X: if(x_done) begin
                    idx<=0;
                    if(kind==2 && stage==4) begin
                        if(!mem_idle || !best[34] || best[17:0]>=151936) failed<=1;
                        else state<=COMMIT;
                    end else if(kind==2) begin
                        for(int j=0;j<8;j++) shard[j]<=embedding[2048*j+:2048];
                        kind<=3;state<=EXCHANGE;
                    end else begin
                        if(kind==7) begin
                            if(layer==35) stage<=4;
                            else begin stage<=0;layer<=layer+1'b1;end
                        end
                        state<=GATHER;
                    end
                end
                GATHER: if(idx==(stage==3 ? 191 : 63)) begin
                    idx<=0;state<=normal ? NORM_WEIGHTS : VSTART;
                end else idx<=idx+1'b1;
                NORM_WEIGHTS: if(idx==63) begin
                    idx<=0;state<=stage==0 ? QK_WEIGHTS : VSTART;
                end else idx<=idx+1'b1;
                QK_WEIGHTS: if(idx==5) begin idx<=0;state<=VSTART;end else idx<=idx+1'b1;
                VSTART: state<=VWAIT;
                VWAIT: if(v_done) begin idx<=0; state<=CODES;end
                CODES: begin
                    activation[idx]<=vec_out;
                    if(idx==(stage==3 ? 191 : 63)) begin idx<=0;state<=PSTART;end
                    else idx<=idx+1'b1;
                end
                PSTART: state<=LOAD;
                LOAD: if(idx==(stage==3 ? 191 : 63)) begin idx<=0;state<=ROWS;end else idx<=idx+1'b1;
                ROWS: if(v_done) begin
                    idx<=0;
                    if(stage==4) begin
                        shard[0]<={2014'b0,win_score,win_token};
                        best<={1'b1,win_score,win_token};kind<=2;state<=EXCHANGE;
                    end else state<=OUTPUTS;
                end
                OUTPUTS: begin
                    if(stage==0) qkv[idx*1024+:1024]<=vec_out;
                    else shard[idx[5:1]][idx[0]*1024+:1024]<=vec_out;
                    if(idx==(stage==0 ? 23 : stage==2 ? 47 : 15)) begin
                        idx<=0;
                        if(stage==0) state<=ATTN;
                        else begin
                            kind<=4'(stage)+4'd4;
                            if(stage!=3) stage<=stage+1'b1;
                            state<=EXCHANGE;
                        end
                    end else idx<=idx+1'b1;
                end
                ATTN: state<=WAIT_ATTN;
                WAIT_ATTN: if(a_done) begin
                    for(int j=0;j<8;j++) shard[j]<=attention[j*2048+:2048];
                    kind<=4;stage<=1;state<=EXCHANGE;
                end
                COMMIT: if(retire) state<=IDLE;
                default: failed<=1;
            endcase
        end
    end
endmodule
