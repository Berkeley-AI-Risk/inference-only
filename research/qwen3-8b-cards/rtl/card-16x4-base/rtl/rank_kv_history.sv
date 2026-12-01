// The numerical decoder owns append_* and consumes previously authenticated
// rows. The platform owns bind_* and permit. The record memory is untrusted.
// An optional second traversal supplies verified values beyond a consumer's local buffer.
module rank_kv_history #(parameter bit RESCAN_VALUES=0, parameter int unsigned BUFFERED_ROWS=0,
                         parameter bit TWO_TAPES=0)(
    input logic clk,rst_n,clear,permit,memory_idle,
    input logic bind_tape,append_tape,drain_context,input logic [1:0] clear_tapes,
    input logic bind_valid,output logic bind_ready,input logic [2:0] bind_rank,
    input logic [31:0] bind_generation,input logic [255:0] bind_key,
    input logic append_valid,output logic append_ready,input logic [5:0] append_layer,
    input logic [14:0] append_position,input logic [2047:0] append_key,append_value,
    output logic cmd_valid,input logic cmd_ready,output logic cmd_write,output logic [33+TWO_TAPES:0] cmd_address,
    output logic write_valid,input logic write_ready,output logic [255:0] write_data,output logic write_last,
    input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,
    output logic row_valid,input logic row_ready,output logic [14:0] row_position,
    output logic [2047:0] row_key,row_value,output logic row_value_pass,done,fault
);
    typedef enum logic [4:0] {UNBOUND,IDLE,SIGN_START,SIGN_LOAD,SIGN_WAIT,WRITE_CMD,WRITE_BODY,WRITE_ACK,
        READ_CMD,READ_BODY,VERIFY_START,VERIFY_LOAD,VERIFY_WAIT,COPY_VERIFIED,ROW,FAILED} state_t;
    state_t state;
    localparam integer SLOTS=TWO_TAPES ? 2 : 1;
    wire bind_slot=TWO_TAPES && bind_tape;
    wire append_slot=TWO_TAPES && append_tape;
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b0;
    logic owner;
    logic [SLOTS-1:0] bound;
    logic [2:0] ranks[SLOTS];
    // Survives CLEAR and permit withdrawal. Reset requires a fresh private
    // boot key from the platform, even if the session generation is reused.
    logic [31:0] generations[SLOTS];
    logic [255:0] keys[SLOTS];
    logic [255:0] tag_q;
    logic [5:0] layer_q;
    logic [14:0] position_q,cursor;
    logic [15:0] next_position[SLOTS][36];
    logic [4:0] beat;
    logic [255:0] body[0:15];
    logic [127:0] returned_header;
    logic completed,value_pass;
    localparam logic [15:0] FIRST_UNBUFFERED=16'(BUFFERED_ROWS);
    wire live=rst_n && !clear && permit;
    wire idle=state==UNBOUND || state==IDLE;
    wire cancel_work=(TWO_TAPES && drain_context) || (!idle && drop[owner]);
    wire binding=bind_valid && bind_ready;
    wire bad_bind=binding && (bind_generation<=generations[bind_slot] || read_valid || ack_valid);
    wire append_offer=idle && bound[append_slot] && !drop[append_slot] && !binding;
    wire bad_append=append_offer && append_valid && (append_layer>=36 ||
                     next_position[append_slot][append_layer]!= {1'b0,append_position});
    wire wrong_bus=state!=UNBOUND && state!=FAILED && ((ack_valid && state!=WRITE_ACK) || (read_valid && state!=READ_BODY));
    wire bad_beat=state==READ_BODY && read_valid &&
                  (read_error || read_last!=(beat==17) || (beat==0 && read_data[127:0]!='0));
    logic mac_ready,mac_done,mac_ok,mac_bad;
    logic [255:0] mac_tag,released;
    assign fault=live && !cancel_work && (state==FAILED || bad_bind || bad_append || wrong_bus || bad_beat ||
        (state==WRITE_ACK && ack_valid && ack_error) || ((state==VERIFY_WAIT || state==SIGN_WAIT) && mac_done && !mac_ok));
    wire allowed=live && !cancel_work && !fault;
    assign bind_ready=live && idle && !bound[bind_slot] && !drop[bind_slot] && memory_idle;
    assign append_ready=allowed && append_offer && memory_idle && !read_valid && !ack_valid;
    assign abort_memory=!live || cancel_work || state==UNBOUND || state==FAILED || fault;
    function automatic logic [31:0] little32(input logic [31:0] n);
        little32={n[7:0],n[15:8],n[23:16],n[31:24]};
    endfunction
    wire writing=state==SIGN_START || state==SIGN_LOAD || state==SIGN_WAIT || state==WRITE_CMD ||
                 state==WRITE_BODY || state==WRITE_ACK;
    wire [14:0] selected=writing ? position_q : cursor;
    wire [127:0] header={little32(generations[owner]),little32({26'b0,layer_q}),
                         little32({28'b0,owner,ranks[owner]}),little32({17'b0,selected})};
    wire checking=state==VERIFY_START || state==VERIFY_LOAD || state==VERIFY_WAIT || state==COPY_VERIFIED;
    peer_auth_keyed #(.KV_RECORD(1)) authentication(.clk,.rst_n,.clear(!live || cancel_work || state==FAILED),
        .session_key(keys[owner]),.start(allowed && (state==SIGN_START || state==VERIFY_START)),.verify(checking),
        .header(checking ? returned_header : header),.expected_header(header),.expected_tag(tag_q),.length(11'd512),
        .data_valid(allowed && (state==SIGN_LOAD || state==VERIFY_LOAD)),.data_word(body[beat[3:0]]),.data_ready(mac_ready),
        .done(mac_done),.accepted(mac_ok),.rejected(mac_bad),.tag(mac_tag),.read_word(beat),.released_data(released));
    // Header rejection may complete immediately, before the first body word.
    wire rejected_identity=state==VERIFY_LOAD && mac_done && mac_bad;
    assign cmd_valid=allowed && (state==WRITE_CMD || state==READ_CMD);
    assign cmd_write=cmd_valid && writing;
    if(TWO_TAPES) assign cmd_address=cmd_valid ? {owner,ranks[owner],layer_q,selected,10'b0} : '0;
    else assign cmd_address=cmd_valid ? {ranks[0],layer_q,selected,10'b0} : '0;
    assign write_valid=allowed && state==WRITE_BODY;
    assign write_last=write_valid && beat==17;
    assign write_data=!write_valid ? '0 : beat==0 ? {header,128'b0} : beat==17 ? tag_q : body[4'(beat-1'b1)];
    assign ack_ready=allowed && state==WRITE_ACK;
    assign read_ready=allowed && state==READ_BODY;
    assign row_valid=allowed && state==ROW;
    assign row_value_pass=row_valid && value_pass;
    assign row_position=row_valid ? cursor : '0;
    for (genvar w=0;w<8;w++) begin
        assign row_key[2047-256*w-:256]=row_valid ? body[w] : '0;
        assign row_value[2047-256*w-:256]=row_valid ? body[w+8] : '0;
    end
    assign done=allowed && completed && !drop[owner];
    wire fault_owner=bad_bind ? bind_slot : (bad_append ? append_slot : owner);
    for(genvar s=0;s<SLOTS;s++) begin: contexts
        always_ff @(posedge clk) begin
            if(!rst_n) generations[s]<=0;
            if(!live || drop[s] || ((fault || rejected_identity) && fault_owner==1'(s))) begin
                bound[s]<=0;keys[s]<=0;
            end else if(binding && bind_slot==1'(s) && !fault) begin
                bound[s]<=1;keys[s]<=bind_key;ranks[s]<=bind_rank;generations[s]<=bind_generation;
                for(int i=0;i<36;i++) next_position[s][i]<=0;
            end else if(state==WRITE_ACK && allowed && ack_valid && owner==1'(s)) begin
                next_position[s][layer_q]<={1'b0,position_q}+16'd1;
            end
        end
    end
    always_ff @(posedge clk) begin
        completed<=0;
        if(!live || cancel_work) begin state<=UNBOUND;owner<=0;end
        else if(fault || rejected_identity) begin
            state<=FAILED;
            if(bad_bind) owner<=bind_slot;
            else if(bad_append) owner<=append_slot;
        end
        else case(state)
            UNBOUND, IDLE: if(binding) state<=IDLE;
            else if(append_valid && append_ready) begin
                owner<=append_slot;
                layer_q<=append_layer;position_q<=append_position;cursor<=0;value_pass<=0;
                for(int i=0;i<8;i++) begin
                    body[i]<=append_key[2047-256*i-:256];
                    body[8+i]<=append_value[2047-256*i-:256];
                end
                beat<=0;state<=SIGN_START;
            end
            SIGN_START: begin beat<=0;state<=SIGN_LOAD;end
            SIGN_LOAD,VERIFY_LOAD: if(mac_ready) begin
                beat<=beat+1'b1;
                if(beat==15) state<=state==SIGN_LOAD ? SIGN_WAIT : VERIFY_WAIT;
            end
            SIGN_WAIT: if(mac_done) begin tag_q<=mac_tag;state<=WRITE_CMD;end
            WRITE_CMD: if(cmd_ready) begin beat<=0;state<=WRITE_BODY;end
            WRITE_BODY: if(write_ready) begin beat<=beat+1'b1;if(beat==17) state<=WRITE_ACK;end
            WRITE_ACK: if(ack_valid) begin cursor<=0;state<=READ_CMD;end
            READ_CMD: if(cmd_ready) begin beat<=0;state<=READ_BODY;end
            READ_BODY: if(read_valid) begin
                if(beat==0) returned_header<=read_data[255:128];
                else if(beat==17) begin tag_q<=read_data;state<=VERIFY_START;end
                else body[4'(beat-1'b1)]<=read_data;
                beat<=beat+1'b1;
            end
            VERIFY_START: begin beat<=0;state<=VERIFY_LOAD;end
            VERIFY_WAIT: if(mac_done) begin beat<=0;state<=COPY_VERIFIED;end
            COPY_VERIFIED: begin
                body[beat[3:0]]<=released;beat<=beat+1'b1;
                if(beat==15) state<=ROW;
            end
            ROW: if(row_ready) begin
                if(cursor==position_q) begin
                    if(RESCAN_VALUES && !value_pass && {1'b0,position_q}>=FIRST_UNBUFFERED) begin
                        value_pass<=1;cursor<=FIRST_UNBUFFERED[14:0];state<=READ_CMD;
                    end else begin completed<=1;state<=IDLE;end
                end
                else begin cursor<=cursor+1'b1;state<=READ_CMD;end
            end
            default: ;
        endcase
    end
endmodule
