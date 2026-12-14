// Each new position is sealed once. Re-reading it through HBM exercises
// the same identity and tag checks as an older K/V record.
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
    typedef enum logic [3:0] {IDLE,SEAL,WRITE,DRAIN,QUERY,LAUNCH,READ,SEND,WAIT_AT,FAILED} ctrl_t;
    ctrl_t state;
    logic bad;
    wire live=rst_n && !wipe && enable;
    wire [15:0] length={4'd0,position}+16'd1;
    wire [14:0] limit={length[12:0],2'd0};
    logic [1:0] wr;
    logic [2:0] ack;
    logic [14:0] requested,accepted,retired;
    logic [6:0] qi;
    logic [8191:0] pair;
    logic send_values;
    // Two heads alternate. Key sequence is current then 0..position-1.
    // Value sequence is strictly chronological. seq is a record ordinal.
    function automatic [13:0] descriptor(input logic [14:0] seq, input logic [12:0] size);
        logic v;
        logic [12:0] off;
        begin
            v=seq[14:1]>=14'(size);
            off=seq[13:1]-(v ? size : 13'd0);
            descriptor={v,seq[0],12'(v ? off : off==0 ? size-1'b1 : off-1'b1)};
        end
    endfunction
    wire [13:0] issue_id=descriptor(requested,length[12:0]);
    wire [13:0] take_id=descriptor(accepted,length[12:0]);
    wire [13:0] put_id=descriptor(retired,length[12:0]);
    wire [11:0] p=put_id[11:0];
    wire value=put_id[13];
    wire high_half=p[0] && (value || p!=position);
    wire complete_pair=put_id[12] && (high_half || p==position || (!value && p+12'd1==position));
    wire writing=state==SEAL || state==WRITE || state==DRAIN;
    wire reading=state==READ || state==SEND;
    wire [OPENERS-1:0] in_ready,out_valid,fail;
    wire [2559:0] records [0:OPENERS-1];
    localparam int IW=OPENERS==1 ? 1 : $clog2(OPENERS);
    wire [IW-1:0] push=IW'(accepted%OPENERS), pop=IW'(retired%OPENERS);
    wire [2047:0] fresh=qkv[16384+2048*int'(wr)+:2048];
    wire grant=live && reading && accepted<limit && accepted<requested;
    assign kv_rsp_ready=live && (writing || (grant && in_ready[push]));
    assign kv_valid=live && ((state==WRITE && out_valid[0]) || (reading && requested<limit));
    assign kv_write=state==WRITE;
    assign kv_addr={12'd0,layer,(kv_write ? {wr,position} : issue_id)};
    assign kv_wdata=kv_write && kv_valid ? records[0] : '0;
    for(genvar i=0;i<OPENERS;i++) begin : pipes
        w4_record engine(.clk,.rst_n,.wipe,.enable,
            .in_valid((state==SEAL && i==0) || (grant && kv_rsp_valid && push==i)),
            .in_ready(in_ready[i]),.decrypt(!writing),
            .key,.session,.src(rank_id),.dst(rank_id),.layer,
            .kind({3'd0,writing ? wr[1] : take_id[13]}),
            .position({4'd0,writing ? position : take_id[11:0]}),
            .index({15'd0,writing ? wr[0] : take_id[12]}),
            .in_data(writing ? {512'd0,fresh} : kv_rdata),
            .out_valid(out_valid[i]),.out_data(records[i]),
            .out_ready((state==WRITE && i==0 && kv_ready) || (state==READ && pop==i)),
            .fault(fail[i]));
    end
    wire [1:0] kready,vready;
    wire qready,aready,aborting,ovalid,oerror;
    wire [16383:0] att;
    wire [63:0] qlo,qhi;
    for(genvar i=0;i<4;i++) begin : query
        wire [2047:0] head=qi[6] ? qkv[i*4096+2048+:2048] : qkv[i*4096+:2048];
        assign qlo[16*i+:16]=head[16*int'(qi[5:0])+:16];
        assign qhi[16*i+:16]=head[1024+16*int'(qi[5:0])+:16];
    end
    wire transfer=state==SEND && (send_values ? (&vready) : (&kready));
    rank_attention attention(.clk,.rst_n(rst_n && !wipe),.clear(!enable),
        .query_write(state==QUERY),.query_head(qi[6]),.query_index(qi[5:0]),
        .query_low(qlo),.query_high(qhi),.query_ready(qready),.length,
        .start(state==LAUNCH),.start_ready(aready),
        .key_valid({2{transfer && !send_values}}),.key_ready(kready),.keys(pair),
        .value_valid({2{transfer && send_values}}),.value_ready(vready),.values(pair),
        .memory_error(|fail),.memory_quiescent(!reading),.memory_abort(aborting),
        .out_valid(ovalid),.out_error(oerror),.out_ready(state==WAIT_AT),.results(att));
    assign fault=bad || (|fail) || (ovalid && oerror);
    always_ff @(posedge clk) begin
        done<=0;
        if(!live) begin
            state<=IDLE; wr<=0; ack<=0; requested<=0; accepted<=0; retired<=0;
            qi<=0; pair<=0; result<=0;send_values<=0;bad<=0;
        end else if(fault || (start && state!=IDLE) || (reading && aborting)) begin
            state<=FAILED; bad<=1;result<=0;pair<=0;
        end else begin
            if(writing && kv_rsp_valid && kv_rsp_ready) ack<=ack+1'b1;
            if(reading && kv_ready && kv_valid) requested<=requested+1'b1;
            if(reading && kv_rsp_valid && kv_rsp_ready) accepted<=accepted+1'b1;
            case(state)
                IDLE: if(start) begin
                    state<=SEAL;wr<=0;ack<=0;requested<=0;accepted<=0;retired<=0;
                    qi<=0;pair<=0;result<=0;
                end
                SEAL: if(in_ready[0]) state<=WRITE;
                WRITE: if(kv_valid && kv_ready) begin
                    if(wr==3) state<=DRAIN;
                    else begin wr<=wr+1'b1;state<=SEAL;end
                end
                DRAIN: if(ack==4) state<=QUERY;
                QUERY: if(qready) begin
                    if(qi==127) state<=LAUNCH;
                    else qi<=qi+1'b1;
                end
                LAUNCH: if(aready) state<=READ;
                READ: if(out_valid[pop]) begin
                    if(retired>=accepted || retired>=limit) bad<=1;
                    pair[2048*int'({put_id[12],high_half})+:2048]<=records[pop][2047:0];
                    retired<=retired+1'b1;
                    if(complete_pair) begin send_values<=value;state<=SEND;end
                end
                SEND: if(transfer) begin
                    pair<=0;state<=retired==limit ? WAIT_AT : READ;
                end
                WAIT_AT: if(ovalid) begin
                    if(requested!=limit || accepted!=limit || retired!=limit) bad<=1;
                    else begin result<=att; done<=1; state<=IDLE;end
                end
                default: bad<=1;
            endcase
        end
    end
endmodule
