// Runtime port uses aligned byte addresses. A write handshake enqueues a complete beat.
// The ordered two-clock transport acknowledges only reads. Accepted reads retain their owner.
module tlm_product #(parameter integer EXTERNAL_LAYERS=2,CLKS_PER_BIT=436,HOLD_CYCLES=1000000)(
 input wire clk,rst_n,uart_rx,output wire uart_tx,output wire req,write,input wire ready,
 output wire [21:0] address,output wire [255:0] wdata,input wire ret,input wire [255:0] rdata
);
 localparam [1:0] NONE=0,WEIGHT=1,KV=2,FENCE=3;
 localparam integer KV_LIMIT='h300000+EXTERNAL_LAYERS*65664;
 reg [1:0] owner;
 reg dirty,drain;
 wire clr,cv,cs,cr,rv,wreq,wvalid,wfail,owed;
 wire [1:0] kind; wire [8:0] ct,rt; wire [20:0] wa; wire signed [15:0] wd;
 wire wreq_raw,kreq,kwrite,kready,wready;
 wire [21:0] waddr,kaddr;
 wire [255:0] kwdata,delayed_data;
 wire delayed_valid;
 wire weight_requested=wreq_raw && waddr<22'h300000 && waddr[4:0]==0;
 wire kv_requested=kreq && kaddr>=22'h300000 && kaddr<22'(KV_LIMIT) && kaddr[4:0]==0;
 wire fence=drain && dirty;
 wire [1:0] selected=fence ? FENCE : weight_requested ? WEIGHT : KV;
 assign req=rst_n && !clr && owner==NONE &&
       (drain ? fence : (weight_requested || kv_requested));
 assign write=selected==KV && kwrite;
 assign address=selected==FENCE ? 22'h300000 : selected==WEIGHT ? waddr : kaddr;
 assign wdata=kwdata;
 wire take=req && ready;
 assign kready=take && selected==KV;
 assign wready=take && selected==WEIGHT;
 wire kret=ret && owner==KV && !drain && !clr;
 always @(posedge clk) begin
     if(!rst_n) begin owner<=NONE; dirty<=0; drain<=0; end
     else begin
         if(take && write) dirty<=1;
         if(take && !write) owner<=selected;
         if(ret && owner!=NONE) begin owner<=NONE; dirty<=0; drain<=0;end
         if(clr) drain<=(owner!=NONE || dirty) && !(ret && owner!=NONE);
     end
 end
 tlm_token_uart #(.CLKS_PER_BIT(CLKS_PER_BIT)) uart(clk,rst_n,uart_rx,uart_tx,
   clr,cv,cs,ct,cr,owed || drain || owner!=NONE,rv,kind,rt);
 tlm_decoder #(.EXTERNAL_LAYERS(EXTERNAL_LAYERS)) decoder(clk,rst_n,clr,cv,cs,ct,cr,rv,kind,rt,
   wreq,wa,wvalid,wfail,wd,kreq,kwrite,kready,kaddr,kwdata,kret,rdata,!drain && owner==NONE);
 tlm_first_return #(.HOLD_CYCLES(HOLD_CYCLES)) hold_first(clk,rst_n,cv && cr,
   ret && owner==WEIGHT,rdata,delayed_valid,delayed_data);
 authenticated_weight_page cache(clk,rst_n,clr,wreq,wa,wvalid,wfail,wd,
   wreq_raw,wready,waddr,delayed_valid,delayed_data,owed);
endmodule

module tlm_layer_kv #(parameter integer EXTERNAL_LAYERS=2)(
    input wire clk,rst_n,clear_i,abort_i,
    input wire capture_i,capture_v_i,input wire [4:0] capture_lane_i,input wire [31:0] capture_data_i,
    input wire [2:0] layer_i,input wire append_i,fetch_i,commit_i,input wire [8:0] pos_i,input wire [1:0] query_group_i,
    input wire [7:0] read_pos_i,input wire read_v_i,input wire [2:0] read_lane_i,
    output wire [31:0] operand_o,output wire head_ready_o,done_o,failed_o,available_o,
    output wire req_o,write_o,input wire ready_i,output wire [21:0] addr_o,
    output wire [255:0] wdata_o,input wire ret_i,input wire [255:0] rdata_i
);
    localparam integer PAGE_SHIFT=8, P=256, SLOT_BYTES=32+64*P, ROWS=4*EXTERNAL_LAYERS;
    localparam integer META_BITS=$clog2(2*ROWS);
    localparam [255:0] IV=256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    localparam [255:0] MODEL=256'h221d412a48f1809d6b9cc46ab9f8d572c37af226d07ec710c82bd0d530b49ce1;
    typedef enum logic [4:0] {IDLE, W_HDR,W_K,W_V, A_HDR,A_ROW,A_PAD,
        R_HDR,R_HDR_WAIT,R_K,R_K_WAIT,R_V,R_V_WAIT,V_HDR,V_ROW,V_PAD,
        HASH_WAIT, APPENDED,LOADED,COMMITTED,ERROR} state_t;
    state_t state, hash_kind;
    reg [63:0] epoch;
    reg [8:0] committed;
    reg [7:0] pos,cursor;
    reg [1:0] group_i;
    reg head_verified,exhausted,committed_bank;
    reg [2:0] active_layer,sealed_layers,verified_layers,verified_groups;
    reg [255:0] work_k[0:3],work_v[0:3];
    reg [255:0] head_ram[0:511],head_q;
    // Keep both token generations until the decoder publishes the whole token.
    // Old payload rows do not move. Failed append writes only the unreachable tail.
    reg [255:0] tags[0:2*ROWS-1],chains[0:2*ROWS-1];
    reg [255:0] chain,first,second;
    wire [8:0] local_count={1'b0,cursor}+9'd1;
    wire [8:0] append_count={1'b0,pos}+9'd1;
    wire [4:0] slot={active_layer,group_i};
    wire [META_BITS-1:0] committed_index=META_BITS'(int'(slot)+(committed_bank ? ROWS : 0));
    wire [META_BITS-1:0] pending_index=META_BITS'(int'(slot)+(committed_bank ? 0 : ROWS));
    wire [21:0] slot_addr=22'h300000+({17'd0,slot}<<14)+({17'd0,slot}<<5);
    wire [21:0] row_addr=slot_addr+22'd32+({14'd0,cursor}<<6);
    wire [255:0] hdr={64'd0,16'd8,16'd0,8'd1,8'(PAGE_SHIFT),
                      6'd0,group_i,5'd0,active_layer,epoch,64'h31564b36324d4c54};
    function automatic [255:0] reverse_bytes(input [255:0] x);
        for(integer i=0;i<32;i++) reverse_bytes[i*8+:8]=x[(31-i)*8+:8];
    endfunction
    wire hash_start=state==A_HDR || state==A_ROW || state==A_PAD ||
                    state==V_HDR || state==V_ROW || state==V_PAD;
    wire is_header=state==A_HDR || state==V_HDR;
    wire is_pad=state==A_PAD || state==V_PAD;
    wire [63:0] bits_in_message=(64'd1+(state==A_PAD ? {55'd0,append_count} : {55'd0,local_count}))<<9;
    wire [511:0] hash_block=is_header ? {MODEL,reverse_bytes(state==A_HDR ? hdr : first)} :
        is_pad ? {8'h80,440'd0,bits_in_message} :
        state==A_ROW ? {reverse_bytes(work_k[group_i]),reverse_bytes(work_v[group_i])} :
                       {reverse_bytes(first),reverse_bytes(second)};
    wire hash_done;
    wire [255:0] hashed;
    moe_sha256_core sha(.clk(clk),.rst_n(rst_n),.clear(clear_i || abort_i),
        .start(hash_start),.block(hash_block),.state_in(is_header ? IV : chain),
        .busy(),.done(hash_done),.state_out(hashed),.nz());
    reg [255:0] expected;
    reg expected_valid;
    wire compare_event=state==HASH_WAIT && hash_kind==V_PAD && hash_done;
    wire tag_event=state==HASH_WAIT && hash_kind==A_PAD && hash_done;
    wire header_fault_event=state==R_HDR_WAIT && ret_i && rdata_i!=hdr;
    wire last_pos=(cursor==pos);
    assign req_o=rst_n && !clear_i && !abort_i &&
        (state==W_HDR || state==W_K || state==W_V || state==R_HDR || state==R_K || state==R_V);
    assign write_o=state==W_HDR || state==W_K || state==W_V;
    assign addr_o=(state==W_HDR || state==R_HDR) ? slot_addr :
                  (state==W_V || state==R_V) ? row_addr+22'd32 : row_addr;
    assign wdata_o=state==W_HDR ? hdr : state==W_K ? work_k[group_i] : work_v[group_i];
    assign available_o=rst_n && !exhausted && state==IDLE;
    assign head_ready_o=head_verified && layer_i==active_layer && query_group_i==group_i && !clear_i && !abort_i;
    assign operand_o=head_ready_o ? head_q[read_lane_i*32+:32] : 0;
    assign done_o=state==APPENDED || state==LOADED || state==COMMITTED;
    assign failed_o=state==ERROR;
    wire take=req_o && ready_i;
    // A header request starts one verification. Its layer, group, pending bank,
    // token position and epoch remain owned until compare or cancellation.
    always @(posedge clk) begin
        if(!rst_n || clear_i || abort_i || header_fault_event || compare_event)
            expected_valid<=0;
        else if(state==R_HDR && take) begin
            expected<=tags[pending_index];
            expected_valid<=1;
        end
    end
    always @(posedge clk) begin
        head_q<=head_ram[{read_pos_i,read_v_i}];
        if(rst_n && !clear_i && !abort_i) begin
            if(state==R_K_WAIT && ret_i) head_ram[{cursor,1'b0}]<=rdata_i;
            if(state==R_V_WAIT && ret_i) head_ram[{cursor,1'b1}]<=rdata_i;
            if(capture_i) begin
                if(capture_v_i) work_v[capture_lane_i[4:3]][capture_lane_i[2:0]*32+:32]<=capture_data_i;
                else work_k[capture_lane_i[4:3]][capture_lane_i[2:0]*32+:32]<=capture_data_i;
            end
        end
    end
    always @(posedge clk) begin
        if(!rst_n) begin
            state<=IDLE; epoch<=0; committed<=0; committed_bank<=0; exhausted<=0;
            active_layer<=0; sealed_layers<=0; verified_layers<=0; verified_groups<=0; head_verified<=0;
        end else if(clear_i) begin
            if(&epoch) exhausted<=1; else epoch<=epoch+1'b1;
            state<=IDLE; committed<=0; committed_bank<=0; head_verified<=0;
            sealed_layers<=0; verified_layers<=0; verified_groups<=0;
        end else if(abort_i) begin
            state<=IDLE; head_verified<=0; sealed_layers<=0; verified_layers<=0; verified_groups<=0;
        end else case(state)
            IDLE: begin
                if(append_i) begin
                    head_verified<=0; pos<=pos_i[7:0]; cursor<=pos_i[7:0]; group_i<=0;
                    active_layer<=layer_i; verified_groups<=0;
                    if(exhausted || pos_i!=committed || pos_i>=256 || layer_i>=3'(EXTERNAL_LAYERS) ||
                       layer_i!=sealed_layers || sealed_layers!=verified_layers) state<=ERROR;
                    else if(pos_i==0) state<=W_HDR; else state<=W_K;
                end else if(fetch_i) begin
                    group_i<=query_group_i; cursor<=0; head_verified<=0;
                    if(pos_i!=committed || layer_i!=active_layer || sealed_layers!=active_layer+3'd1 ||
                       verified_layers!=active_layer || verified_groups!={1'b0,query_group_i}) state<=ERROR;
                    else state<=R_HDR;
                end else if(commit_i) begin
                    head_verified<=0;
                    if(pos_i!=committed || sealed_layers!=3'(EXTERNAL_LAYERS) ||
                       verified_layers!=3'(EXTERNAL_LAYERS)) state<=ERROR;
                    else begin
                        committed_bank<=!committed_bank; committed<=committed+1'b1;
                        sealed_layers<=0; verified_layers<=0; verified_groups<=0; state<=COMMITTED;
                    end
                end
            end
            W_HDR: if(take) state<=W_K;
            W_K: if(take) state<=W_V;
            W_V: if(take) begin
                chain<=chains[committed_index]; if(pos==0) state<=A_HDR; else state<=A_ROW;
            end
            A_HDR,A_ROW,A_PAD,V_HDR,V_ROW,V_PAD: begin hash_kind<=state; state<=HASH_WAIT; end
            HASH_WAIT: if(hash_done) begin
                chain<=hashed;
                case(hash_kind)
                    A_HDR: state<=A_ROW;
                    A_ROW: begin chains[pending_index]<=hashed; state<=A_PAD; end
                    A_PAD: begin
                        tags[pending_index]<=hashed;
                        if(group_i==3) begin sealed_layers<=sealed_layers+1'b1; state<=APPENDED; end
                        else begin group_i<=group_i+1'b1; if(pos==0) state<=W_HDR; else state<=W_K; end
                    end
                    V_HDR: state<=R_K;
                    V_ROW: begin
                        if(last_pos) state<=V_PAD;
                        else begin cursor<=cursor+1'b1; state<=R_K; end
                    end
                    V_PAD: begin
                        if(!expected_valid || hashed!=expected) state<=ERROR;
                        else begin
                            verified_groups<=verified_groups+1'b1;
                            if(group_i==3) verified_layers<=verified_layers+1'b1;
                            head_verified<=1; state<=LOADED;
                        end
                    end
                    default: state<=ERROR;
                endcase
            end
            R_HDR: if(take) state<=R_HDR_WAIT;
            R_HDR_WAIT: if(ret_i) begin first<=rdata_i; if(rdata_i==hdr) state<=V_HDR; else state<=ERROR; end
            R_K: if(take) state<=R_K_WAIT;
            R_K_WAIT: if(ret_i) begin first<=rdata_i; state<=R_V; end
            R_V: if(take) state<=R_V_WAIT;
            R_V_WAIT: if(ret_i) begin second<=rdata_i; state<=V_ROW; end
            APPENDED,LOADED,COMMITTED: state<=IDLE;
            ERROR: state<=ERROR;
            default: state<=ERROR;
        endcase
    end
endmodule
