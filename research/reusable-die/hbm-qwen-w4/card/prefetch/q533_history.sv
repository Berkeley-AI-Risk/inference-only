module q533_history #(parameter integer OPENERS=1) (
    input logic clk, rst_n, wipe, enable, start,
    input logic [1:0] rank_id,
    input logic [31:0] session,
    input logic [255:0] key,
    input logic [5:0] layer,
    input logic [11:0] position,
    input logic [24575:0] qkv,
    output logic kv_valid,kv_write,
    output logic [31:0] kv_addr,
    output logic [2559:0] kv_wdata,
    input logic kv_ready,kv_rsp_valid,
    input logic [2559:0] kv_rdata,
    output logic kv_rsp_ready,
    output logic done,fault,
    output logic [16383:0] result
);
    // Fetch only previously committed positions. The independent layer
    // counter advances after a successful attention result. It can lead the
    // die while the latter computes O, MLP, and the next layer's QKV.
    typedef enum logic [3:0] {IDLE,FILL,READY,SEAL,WRITE,DRAIN,VERIFY,QUERY,
                              LAUNCH,SEND,WAIT_AT,FINISHED,FAILED} ctrl_t;
    ctrl_t state;
    wire live=rst_n && !wipe && enable;
    wire [15:0] length={4'd0,position}+16'd1;
    logic bad,started;
    logic [5:0] work_layer;
    logic [1:0] wr;
    logic [2:0] ack;
    logic [14:0] requested,accepted,retired;
    logic [6:0] qi;
    wire writing=state==SEAL || state==WRITE || state==DRAIN;
    wire loading=state==FILL || state==VERIFY;
    wire [14:0] limit=state==VERIFY ? 15'd4 : {1'b0,position,2'd0};
    wire [11:0] issue_pos=state==VERIFY ? position : requested[13:2];
    wire [11:0] take_pos=state==VERIFY ? position : accepted[13:2];
    wire [11:0] put_pos=state==VERIFY ? position : retired[13:2];
    wire [OPENERS-1:0] in_ready,out_valid,fail;
    wire [2559:0] records [0:OPENERS-1];
    localparam int IW=OPENERS==1 ? 1 : $clog2(OPENERS);
    logic [IW-1:0] push,pop;
    wire [2047:0] fresh=qkv[16384+2048*int'(wr)+:2048];
    wire grant=live && loading && accepted<limit && accepted<requested;
    wire store=live && loading && out_valid[pop] && retired<accepted && retired<limit;
    assign kv_rsp_ready=live && (writing || (grant && in_ready[push]));
    assign kv_valid=live && ((state==WRITE && out_valid[0]) || (loading && requested<limit));
    assign kv_write=state==WRITE;
    assign kv_addr={12'd0,work_layer,(kv_write ? {wr,position} : {requested[1:0],issue_pos})};
    assign kv_wdata=kv_write && kv_valid ? records[0] : '0;
    for(genvar i=0;i<OPENERS;i++) begin : pipes
        w4_record engine(.clk,.rst_n,.wipe,.enable,
            .in_valid((state==SEAL && i==0) || (grant && kv_rsp_valid && push==i)),
            .in_ready(in_ready[i]),.decrypt(!writing),
            .key,.session,.src(rank_id),.dst(rank_id),.layer(work_layer),
            .kind({3'd0,writing ? wr[1] : accepted[1]}),
            .position({4'd0,writing ? position : take_pos}),
            .index({15'd0,writing ? wr[0] : accepted[0]}),
            .in_data(writing ? {512'd0,fresh} : kv_rdata),
            .out_valid(out_valid[i]),.out_data(records[i]),
            .out_ready((state==WRITE && i==0 && kv_ready) || (loading && pop==i)),
            .fault(fail[i]));
    end

    // Four streams, banked by even and odd position. Store exclusively
    // after the opener has checked the identity, tag and plaintext check.
    // The port does one read OR one write per bank in a clock.
    function automatic [63:0] parity(input logic [2047:0] data);
        for(int i=0;i<64;i++) parity[i]=^data[32*i+:32];
    endfunction
    wire [2047:0] opened=records[pop][2047:0];
    logic [10:0] sweep;
    always_ff @(posedge clk) begin
        if(!rst_n || !wipe) sweep<=0;
        else sweep<=sweep+1'b1;
    end
    logic current,send_values;
    logic [10:0] row;
    wire [12:0] past={1'b0,row,1'b0}+13'd2;
    wire [12:0] end_pos={1'b0,position};
    wire keys_done=current ? position==0 : past>=end_pos;
    wire last=send_values && past>end_pos;
    wire reading=state==SEND;
    wire [1:0] kready,vready;
    wire qready,aready,aborting,ovalid,oerror;
    wire [16383:0] att;
    wire [8191:0] pair;
    wire [3:0] damaged;
    wire transfer=reading && !(|damaged) && (send_values ? (&vready) : (&kready));
    wire fetch=(state==LAUNCH && aready) || (transfer && !last);
    wire next_values=state!=LAUNCH && (send_values || keys_done);
    wire [10:0] addr=state==LAUNCH ? position[11:1] :
            current || (keys_done && !send_values) ? 11'b0 : row+1'b1;
    logic [2111:0] returned[0:7];
    for(genvar i=0;i<8;i++) begin : bank
        logic [2111:0] mem[0:2047];
        always_ff @(posedge clk) begin
            if(wipe) mem[sweep]<='0;
            else if(store && {retired[1:0],put_pos[0]}==3'(i))
                mem[put_pos[11:1]]<={parity(opened),opened};
            if(!live) returned[i]<='0;
            else if(fetch && next_values==1'(i>>2)) returned[i]<=mem[addr];
        end
    end
    for(genvar i=0;i<4;i++) begin : output_words
        wire use_half=i%2==0 || (!current && (send_values ? past<=end_pos+1'b1 : past<=end_pos));
        wire [2:0] select={send_values,1'(i>>1),current ? position[0] : 1'(i)};
        wire [2111:0] data=returned[select];
        assign pair[2048*i+:2048]=use_half ? data[2047:0] : '0;
        assign damaged[i]=use_half && parity(data[2047:0])!=data[2111:2048];
    end
    wire [63:0] qlo,qhi;
    for(genvar i=0;i<4;i++) begin : query
        wire [2047:0] head=qi[6] ? qkv[i*4096+2048+:2048] : qkv[i*4096+:2048];
        assign qlo[16*i+:16]=head[16*int'(qi[5:0])+:16];
        assign qhi[16*i+:16]=head[1024+16*int'(qi[5:0])+:16];
    end
    rank_attention attention(.clk,.rst_n(rst_n && !wipe),.clear(!enable),
        .query_write(state==QUERY),.query_head(qi[6]),.query_index(qi[5:0]),
        .query_low(qlo),.query_high(qhi),.query_ready(qready),.length,
        .start(state==LAUNCH),.start_ready(aready),
        .key_valid({2{transfer && !send_values}}),.key_ready(kready),.keys(pair),
        .value_valid({2{transfer && send_values}}),.value_ready(vready),.values(pair),
        .memory_error(|fail),.memory_quiescent(!reading),.memory_abort(aborting),
        .out_valid(ovalid),.out_error(oerror),.out_ready(state==WAIT_AT),.results(att));
    wire start_error=start && (started || layer!=work_layer ||
                               !(state==IDLE || state==FILL || state==READY));
    assign fault=bad || (|fail) || (ovalid && oerror);
    always_ff @(posedge clk) begin
        done<=0;
        if(!live) begin
            state<=IDLE;work_layer<=0;started<=0;wr<=0;ack<=0;
            requested<=0;accepted<=0;retired<=0;push<=0;pop<=0;
            qi<=0;result<=0;send_values<=0;current<=0;row<=0;bad<=0;
        end else if(fault || start_error || (reading && (aborting || (|damaged)))) begin
            state<=FAILED;bad<=1;result<=0;
        end else begin
            if(start) started<=1;
            if(writing && kv_rsp_valid && kv_rsp_ready) ack<=ack+1'b1;
            if(loading && kv_ready && kv_valid) requested<=requested+1'b1;
            if(loading && kv_rsp_valid && kv_rsp_ready) begin
                accepted<=accepted+1'b1;
                push<=push==IW'(OPENERS-1) ? '0 : push+1'b1;
            end
            if(loading && out_valid[pop]) begin
                if(!store) bad<=1;
                retired<=retired+1'b1;
                pop<=pop==IW'(OPENERS-1) ? '0 : pop+1'b1;
            end
            case(state)
                IDLE: begin
                    state<=position==0 ? READY : FILL;
                    requested<=0;accepted<=0;retired<=0;push<=0;pop<=0;
                    qi<=0;wr<=0;ack<=0;
                end
                FILL,VERIFY: if(store && retired+1'b1==limit) begin
                    if(requested!=limit || accepted!=limit) bad<=1;
                    state<=state==FILL ? READY : QUERY;
                end
                READY: if(started || start) state<=SEAL;
                SEAL: if(in_ready[0]) state<=WRITE;
                WRITE: if(kv_valid && kv_ready) begin
                    if(wr==3) state<=DRAIN;
                    else begin wr<=wr+1'b1;state<=SEAL;end
                end
                DRAIN: if(ack==4) begin
                    state<=VERIFY;requested<=0;accepted<=0;retired<=0;push<=0;pop<=0;
                end
                QUERY: if(qready) begin
                    if(qi==127) state<=LAUNCH;
                    else qi<=qi+1'b1;
                end
                LAUNCH: if(aready) begin
                    state<=SEND;current<=1;send_values<=0;row<=addr;
                end
                SEND: if(transfer) begin
                    if(last) state<=WAIT_AT;
                    else begin current<=0;send_values<=next_values;row<=addr;end
                end
                WAIT_AT: if(ovalid) begin
                    if(layer!=work_layer || !started) bad<=1;
                    else begin
                        result<=att;done<=1;started<=0;
                        work_layer<=work_layer+1'b1;
                        state<=work_layer==35 ? FINISHED : IDLE;
                    end
                end
                FINISHED: begin end
                default: bad<=1;
            endcase
        end
    end
endmodule
