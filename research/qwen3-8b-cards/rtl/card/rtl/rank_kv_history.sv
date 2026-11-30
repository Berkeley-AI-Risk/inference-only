// The numerical decoder owns append_* and consumes previously authenticated
// rows. The platform owns bind_* and permit. The record memory is untrusted.
//
// Line-rate GCM arm (analysis/long-context-gcm/DESIGN.md). A drop-in replacement for the GCM arm's
// rank_kv_history (../peer-gcm/src-gcm/rtl/rank_kv_history.sv, sha256 33d7949d...) with the same
// ports, the same record key, record nonce, header (AAD), 576-byte record and freshness rules. What
// changes is the schedule:
//   - The record key is expanded once per job (14 clocks); H = E(0) and H^2 are computed once per job.
//   - Keystream is computed ahead: every record the job will read is known at append time
//     (positions 0..p, then BUFFERED_ROWS..p for the value pass), so a pipelined AES-256 (FOLD clocks
//     per pair of counter blocks) fills a keystream FIFO with E(J0) and 16 x 256 keystream bits per
//     record before its ciphertext arrives.
//   - GHASH is aggregated two blocks per clock: X <- (X ^ C_hi).H^2 ^ C_lo.H, so one 256-bit beat per
//     clock is absorbed with one multiply on the feedback path.
//   - Up to OUTSTANDING read commands are in flight on the record bus; returns are in order.
//   - Decrypted words are written into one of RECORD_BUFFERS provisional buffers. A buffer becomes
//     visible as a row only after its tag has been compared (one clock after the tag beat). A header
//     that is not the expected one, a bad framing beat or a bad tag faults before any word of that
//     record (or any later record) is released.
//   - Zeroization: every record buffer, keystream FIFO entry, round key, H, H^2, digest, tag mask and
//     AES stage is zeroed in one clock on CLEAR, reset, permit withdrawal, cancel and fault, and when
//     the job completes. A released buffer is zeroed when its row is taken; a keystream entry is
//     zeroed when it is used. The seal path encrypts the appended row from buffer 0 and zeroes it
//     once the ciphertext has been written.
// One record per (slot generation, layer, position) is sealed: next_position admits each position
// once per bind, any cancelled write unbinds the slot, and a rebind needs a larger generation
// (bad_bind). After reset the platform must supply a fresh record key.
module rank_kv_history import qwen_card_shape::*; #(parameter bit RESCAN_VALUES=0, parameter int unsigned BUFFERED_ROWS=0,
                         parameter bit TWO_TAPES=0,
                         parameter int FOLD=1,            // clocks per AES block pair: 1, 2, 7 or 14
                         parameter int OUTSTANDING=4,     // read commands in flight (in-order returns)
                         parameter int RECORD_BUFFERS=2,  // provisional/verified record buffers (>= 2)
                         parameter int KS_DEPTH=34)(      // keystream FIFO entries (17 per record)
    input logic clk,rst_n,clear,permit,memory_idle,
    input logic bind_tape,append_tape,drain_context,input logic [1:0] clear_tapes,
    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,
    input logic [31:0] bind_generation,input logic [255:0] bind_key,
    input logic append_valid,output logic append_ready,input logic [5:0] append_layer,
    input logic [14:0] append_position,input logic [2047:0] append_key,append_value,
    output logic cmd_valid,input logic cmd_ready,output logic cmd_write,output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,
    output logic write_valid,input logic write_ready,output logic [255:0] write_data,output logic write_last,
    input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,
    output logic row_valid,input logic row_ready,output logic [14:0] row_position,
    output logic [2047:0] row_key,row_value,output logic row_value_pass,done,fault
);
    import qwen_aes256_math::*;
    import qwen_gcm_math::mul;
`ifndef SYNTHESIS
    initial if (RECORD_BUFFERS < 2 || OUTSTANDING < 1 || KS_DEPTH < 2) $fatal(1, "rank_kv_history: bad parameters");
`endif
    typedef enum logic [3:0] {UNBOUND,IDLE,SETUP,WRITE_CMD,WRITE_BODY,WRITE_TAG,WRITE_LAST,WRITE_ACK,SCAN,FAILED} state_t;
    state_t state;
    localparam integer SLOTS=TWO_TAPES ? 2 : 1;
    localparam int RB=RECORD_BUFFERS;
    localparam int RBW=RB>1 ? $clog2(RB) : 1;
    localparam int KW=$clog2(KS_DEPTH+1);
    localparam int KAW=KS_DEPTH>1 ? $clog2(KS_DEPTH) : 1;
    localparam int OW=$clog2(OUTSTANDING+1);
    localparam logic [1:0] KIND_H=2'd0, KIND_MASK=2'd1, KIND_STREAM=2'd2;
    localparam logic [1:0] FREE=2'd0, FILLING=2'd1, VERIFIED=2'd2;
    localparam logic [127:0] LENGTHS={64'd128,64'd4096};
    wire bind_slot=TWO_TAPES && bind_tape;
    wire append_slot=TWO_TAPES && append_tape;
    wire [1:0] drop=TWO_TAPES ? clear_tapes : 2'b0;
    logic owner;
    logic [SLOTS-1:0] bound;
    logic [RANK_BITS-1:0] ranks[SLOTS];
    // Survives CLEAR and permit withdrawal. Reset requires a fresh private
    // boot key from the platform, even if the session generation is reused.
    logic [31:0] generations[SLOTS];
    logic [255:0] keys[SLOTS];
    logic [5:0] layer_q;
    logic [14:0] position_q;
    logic [15:0] next_position[SLOTS][36];
    logic completed;
    localparam logic [15:0] FIRST_UNBUFFERED=16'(BUFFERED_ROWS);
    wire live=rst_n && !clear && permit;
    wire idle=state==UNBOUND || state==IDLE;
    wire cancel_work=(TWO_TAPES && drain_context) || (!idle && drop[owner]);
    wire binding=bind_valid && bind_ready;
    wire bad_bind=binding && (bind_generation<=generations[bind_slot] || read_valid || ack_valid);
    wire append_offer=idle && bound[append_slot] && !drop[append_slot] && !binding;
    wire bad_append=append_offer && append_valid && (append_layer>=36 ||
                     next_position[append_slot][append_layer]!= {1'b0,append_position});
    wire rescan=RESCAN_VALUES && {1'b0,position_q}>=FIRST_UNBUFFERED;

    // ---- Schedule cursors. Every record of a job is known at append time: the Key pass reads
    // positions 0..p, then (rescan) the Value pass reads FIRST_UNBUFFERED..p.
    function automatic logic [16:0] advance(input logic [14:0] pos, input logic pass);
        // returns {end, pass', pos'}
        if (pos == position_q) begin
            if (!pass && rescan) return {1'b0, 1'b1, FIRST_UNBUFFERED[14:0]};
            return {1'b1, pass, pos};
        end
        return {1'b0, pass, pos + 1'b1};
    endfunction
    function automatic logic [31:0] little32(input logic [31:0] n);
        little32={n[7:0],n[15:8],n[23:16],n[31:24]};
    endfunction
    function automatic logic [127:0] header_of(input logic [14:0] p);
        return {little32(generations[owner]),little32({26'b0,layer_q}),
                little32(32'({owner,ranks[owner]})),little32({17'b0,p})};
    endfunction
    function automatic logic [95:0] nonce_of(input logic [14:0] p);
        return {16'h4b56,generations[owner],8'({owner,ranks[owner]}),8'(layer_q),{1'b0,p},16'h0};
    endfunction

    // ---- Round keys (once per job), H and H^2.
    logic [127:0] rk[0:14], older_key, current_key;
    logic [7:0] rcon;
    logic [3:0] round_number;
    logic keys_ready, h_seen, h_ready;
    logic [127:0] hash_key, hash_key2;
    logic [1919:0] round_keys;
    for (genvar i=0;i<15;i++) assign round_keys[1919-128*i -: 128]=rk[i];
    function automatic logic [127:0] next_key(
        input logic [127:0] older, recent, input logic odd, input logic [7:0] rc
    );
        logic [31:0] t, a, b, c;
        t = odd ? subword({recent[23:0], recent[31:24]}) ^ {rc,24'd0}
                : subword(recent[31:0]);
        a = older[127:96] ^ t;
        b = older[95:64] ^ a;
        c = older[63:32] ^ b;
        return {a,b,c,older[31:0] ^ c};
    endfunction

    // ---- Keystream generator: H first, then per record {E(J0)} and 16 pairs of counter blocks.
    logic [1:0] gen_phase;        // 0: H, 1: seal record, 2: scan records, 3: done
    logic [14:0] gen_pos;
    logic gen_pass;
    logic [4:0] gen_slot;         // 0: J0, 1..16: counters 2k and 2k+1
    logic [KW-1:0] in_flight, ks_count;
    logic [KAW-1:0] ks_write, ks_read;
    logic [255:0] ks_mem[KS_DEPTH];
    wire [14:0] gen_position=gen_phase==2'd1 ? position_q : gen_pos;
    wire [95:0] gen_nonce=nonce_of(gen_position);
    wire [31:0] gen_counter={26'd0,gen_slot,1'b0};
    wire [255:0] gen_block=gen_phase==2'd0 ? 256'd0 :
                           gen_slot==0 ? {gen_nonce,32'd1,128'd0} :
                           {gen_nonce,gen_counter,gen_nonce,gen_counter+32'd1};
    wire [1:0] gen_kind=gen_phase==2'd0 ? KIND_H : gen_slot==0 ? KIND_MASK : KIND_STREAM;
    wire gen_room=({1'b0,in_flight}+{1'b0,ks_count}) < (KW+1)'(KS_DEPTH);
    logic pipe_ready,pipe_out_valid;
    logic [255:0] pipe_out;
    logic [1:0] pipe_out_kind;
    wire pipe_clear;
    wire gen_issue=keys_ready && gen_phase!=2'd3 && gen_room && pipe_ready;
    kv_aes256_pipe #(.FOLD(FOLD),.TAGW(2)) aes(.clk,.clear(pipe_clear),.round_keys,
        .in_valid(gen_issue),.in_ready(pipe_ready),.in_block(gen_block),.in_tag(gen_kind),
        .out_valid(pipe_out_valid),.out_block(pipe_out),.out_tag(pipe_out_kind));
    wire ks_push=pipe_out_valid && pipe_out_kind!=KIND_H;
    // A J0 slot's second lane encrypts a zero block (that is H); it is dropped, never stored.
    wire [255:0] ks_entry=pipe_out_kind==KIND_MASK ? {pipe_out[255:128],128'd0} : pipe_out;
    wire [16:0] gen_next=advance(gen_pos,gen_pass);
    wire [16:0] cmd_next=advance(cmd_pos,cmd_pass);
    wire [16:0] rx_next=advance(rx_pos,rx_pass);
    wire [255:0] ks_head=ks_mem[ks_read];
    wire ks_any=ks_count!=0;

    // ---- Record buffers: buffer 0 holds the appended row until it is sealed; afterwards the buffers
    // are a ring of provisional (FILLING) and tag-checked (VERIFIED) records.
    logic [255:0] rbuf[RB][16];
    logic [1:0] bstate[RB];
    logic [14:0] bpos[RB];
    logic [RB-1:0] bpass;
    logic [RBW-1:0] fill_ptr, rel_ptr;

    // ---- GHASH (two multipliers) and tag registers.
    logic [127:0] digest, mask_q, tag_q, check_calc, check_recv;
    logic check_pending;
    logic [RBW-1:0] check_buf;

    // ---- Write (seal) side.
    logic [4:0] wbeat;
    // ---- Read side.
    logic [14:0] cmd_pos, rx_pos;
    logic cmd_pass, rx_pass, cmd_end;
    logic [OW-1:0] outstanding;
    logic [4:0] rx_beat;
    wire [127:0] rx_header=header_of(rx_pos);
    wire [127:0] write_header=header_of(position_q);

    wire scanning=state==SCAN;
    wire wrong_bus=state!=UNBOUND && state!=FAILED &&
                   ((ack_valid && state!=WRITE_ACK) || (read_valid && (!scanning || outstanding==0)));
    // Internal readiness, independent of the fault gate (no combinational loop through read_ready).
    wire rx_can=scanning && outstanding!=0 && h_ready &&
                (rx_beat==0 ? (ks_any && bstate[fill_ptr]==FREE) : rx_beat<=16 ? ks_any : 1'b1);
    wire rx_offer=read_valid && rx_can;
    wire bad_beat=rx_offer && (read_error || read_last!=(rx_beat==17) ||
                               ((rx_beat==0 || rx_beat==17) && read_data[127:0]!='0));
    wire bad_header=rx_offer && rx_beat==0 && read_data[255:128]!=rx_header;
    wire bad_tag=check_pending && check_calc!=check_recv;
    assign fault=live && !cancel_work && (state==FAILED || bad_bind || bad_append || wrong_bus || bad_beat ||
        bad_header || bad_tag || (state==WRITE_ACK && ack_valid && ack_error));
    wire allowed=live && !cancel_work && !fault;
    assign bind_ready=live && idle && !bound[bind_slot] && !drop[bind_slot] && memory_idle;
    assign append_ready=allowed && append_offer && memory_idle && !read_valid && !ack_valid;
    assign abort_memory=!live || cancel_work || state==UNBOUND || state==FAILED || fault;
    assign pipe_clear=!live || cancel_work || fault || idle || state==FAILED;

    // ---- Bus.
    wire cmd_read=scanning && !cmd_end && outstanding<OW'(OUTSTANDING);
    assign cmd_valid=allowed && (state==WRITE_CMD || cmd_read);
    assign cmd_write=cmd_valid && state==WRITE_CMD;
    wire [14:0] cmd_position=state==WRITE_CMD ? position_q : cmd_pos;
    if(TWO_TAPES) assign cmd_address=cmd_valid ? {owner,ranks[owner],layer_q,cmd_position,10'b0} : '0;
    else assign cmd_address=cmd_valid ? {ranks[0],layer_q,cmd_position,10'b0} : '0;
    wire write_body_valid=state==WRITE_BODY && ks_any && h_ready;
    assign write_valid=allowed && (write_body_valid || state==WRITE_LAST);
    assign write_last=write_valid && state==WRITE_LAST;
    assign write_data=!write_valid ? '0 : state==WRITE_LAST ? {tag_q,128'b0} :
                      wbeat==0 ? {write_header,128'b0} : rbuf[0][4'(wbeat-1'b1)] ^ ks_head;
    wire write_take=write_valid && write_ready;
    assign ack_ready=allowed && state==WRITE_ACK;
    assign read_ready=allowed && rx_can;
    wire rx_take=read_valid && read_ready;

    // ---- Rows.
    assign row_valid=allowed && scanning && bstate[rel_ptr]==VERIFIED;
    assign row_value_pass=row_valid && bpass[rel_ptr];
    assign row_position=row_valid ? bpos[rel_ptr] : '0;
    for (genvar w=0;w<8;w++) begin
        assign row_key[2047-256*w-:256]=row_valid ? rbuf[rel_ptr][w] : '0;
        assign row_value[2047-256*w-:256]=row_valid ? rbuf[rel_ptr][w+8] : '0;
    end
    wire row_take=row_valid && row_ready;
    wire last_row=bpos[rel_ptr]==position_q && (bpass[rel_ptr] || !rescan);
    wire finish=row_take && last_row;
    assign done=allowed && completed && !drop[owner];

    // ---- GHASH datapath. Operands are muxed by phase; only one record is hashed at a time.
    wire writing_word=write_take && state==WRITE_BODY;
    wire rx_word=rx_take && rx_beat>=1 && rx_beat<=16;
    wire [255:0] cipher=writing_word ? (rbuf[0][4'(wbeat-1'b1)] ^ ks_head) : read_data;
    wire hash_aad=(writing_word && wbeat==0) || (rx_take && rx_beat==0);
    wire hash_final=state==WRITE_TAG || (rx_take && rx_beat==17);
    // H^2 is computed once per job on the same multiplier, before any record is hashed.
    wire squaring=h_seen && !h_ready;
    wire [127:0] mul_a_x=squaring ? hash_key : hash_aad ? (writing_word ? write_header : rx_header) :
                         hash_final ? (digest ^ LENGTHS) : (digest ^ cipher[255:128]);
    wire [127:0] mul_a_y=(squaring || hash_aad || hash_final) ? hash_key : hash_key2;
    wire [127:0] product_a=mul(mul_a_x,mul_a_y);
    wire [127:0] product_b=mul(cipher[127:0],hash_key);
    wire [127:0] body_digest=product_a ^ product_b;
    wire [127:0] final_tag=product_a ^ mask_q;

    wire fault_owner=bad_bind ? bind_slot : (bad_append ? append_slot : owner);
    for(genvar s=0;s<SLOTS;s++) begin: contexts
        always_ff @(posedge clk) begin
            if(!rst_n) generations[s]<=0;
            if(!live || drop[s] || (fault && fault_owner==1'(s))) begin
                bound[s]<=0;keys[s]<=0;
            end else if(binding && bind_slot==1'(s) && !fault) begin
                bound[s]<=1;keys[s]<=bind_key;ranks[s]<=bind_rank;generations[s]<=bind_generation;
                for(int i=0;i<36;i++) next_position[s][i]<=0;
            end else if(state==WRITE_ACK && allowed && ack_valid && owner==1'(s)) begin
                next_position[s][layer_q]<={1'b0,position_q}+16'd1;
            end
        end
    end

`ifndef SYNTHESIS
    // Test-only observation (tests/tb_kv.cpp): non-zero while any record buffer, keystream entry,
    // round key, hash key, digest, mask, tag register or AES stage is non-zero.
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = aes.residue_probe || |older_key || |current_key || |hash_key || |hash_key2 ||
                        |digest || |mask_q || |tag_q || |check_calc || |check_recv;
        for (int b=0;b<RB;b++) for (int w=0;w<16;w++) residue_probe |= |rbuf[b][w];
        for (int i=0;i<KS_DEPTH;i++) residue_probe |= |ks_mem[i];
        for (int i=0;i<15;i++) residue_probe |= |rk[i];
    end
`endif
    // Everything that can hold key, keystream, hash-key or plaintext material.
    wire wipe=!live || cancel_work || fault || finish;
    always_ff @(posedge clk) begin
        completed<=0;
        check_pending<=0;
        if(!live || cancel_work) begin state<=UNBOUND;owner<=0;end
        else if(fault) begin
            state<=FAILED;
            if(bad_bind) owner<=bind_slot;
            else if(bad_append) owner<=append_slot;
        end
        else begin
            // Keystream FIFO and generator.
            if(gen_issue) begin
                if(gen_phase==2'd0) gen_phase<=2'd1;
                else if(gen_slot==5'd16) begin
                    gen_slot<=0;
                    if(gen_phase==2'd1) begin gen_phase<=2'd2;gen_pos<=0;gen_pass<=0;end
                    else if(gen_next[16]) gen_phase<=2'd3;
                    else begin gen_pass<=gen_next[15];gen_pos<=gen_next[14:0];end
                end else gen_slot<=gen_slot+1'b1;
            end
            if(pipe_out_valid && pipe_out_kind==KIND_H) begin hash_key<=pipe_out[255:128];h_seen<=1;end
            if(squaring) begin hash_key2<=product_a;h_ready<=1;end
            if(ks_push) begin ks_mem[ks_write]<=ks_entry;ks_write<=ks_write==KAW'(KS_DEPTH-1) ? '0 : ks_write+1'b1;end
            begin : fifo_accounting
                logic pop;
                pop=(write_take && state==WRITE_BODY) || (rx_take && rx_beat<=16);
                if(pop) begin ks_mem[ks_read]<='0;ks_read<=ks_read==KAW'(KS_DEPTH-1) ? '0 : ks_read+1'b1;end
                ks_count<=ks_count+KW'(ks_push)-KW'(pop);
                in_flight<=in_flight+KW'(gen_issue)-KW'(pipe_out_valid);
            end
            case(state)
                UNBOUND, IDLE: if(binding) state<=IDLE;
                else if(append_valid && append_ready) begin
                    owner<=append_slot;
                    layer_q<=append_layer;position_q<=append_position;
                    for(int i=0;i<8;i++) begin
                        rbuf[0][i]<=append_key[2047-256*i-:256];
                        rbuf[0][8+i]<=append_value[2047-256*i-:256];
                    end
                    // Expand the slot's record key once for the whole job (as the internal review frame does).
                    rk[0]<=keys[append_slot][255:128];
                    older_key<=keys[append_slot][255:128];
                    current_key<=keys[append_slot][127:0];
                    round_number<=1;rcon<=1;keys_ready<=0;
                    gen_phase<=2'd0;gen_slot<=0;gen_pos<=0;gen_pass<=0;
                    cmd_pos<=0;cmd_pass<=0;cmd_end<=0;rx_pos<=0;rx_pass<=0;rx_beat<=0;
                    outstanding<='0;wbeat<=0;fill_ptr<=0;rel_ptr<=0;
                    state<=SETUP;
                end
                SETUP: begin
                    rk[round_number]<=current_key;
                    if(round_number==14) begin
                        keys_ready<=1;older_key<='0;current_key<='0;state<=WRITE_CMD;
                    end else begin
                        current_key<=next_key(older_key,current_key,round_number[0],rcon);
                        older_key<=current_key;
                        if(round_number[0]) rcon<=xt(rcon);
                        round_number<=round_number+1'b1;
                    end
                end
                WRITE_CMD: if(cmd_ready) begin wbeat<=0;state<=WRITE_BODY;end
                WRITE_BODY: if(write_take) begin
                    if(wbeat==0) begin mask_q<=ks_head[255:128];digest<=product_a;end
                    else digest<=body_digest;
                    wbeat<=wbeat+1'b1;
                    if(wbeat==16) state<=WRITE_TAG;
                end
                WRITE_TAG: begin
                    tag_q<=final_tag;mask_q<='0;digest<='0;
                    for(int w=0;w<16;w++) rbuf[0][w]<='0;  // the appended plaintext is no longer needed
                    state<=WRITE_LAST;
                end
                WRITE_LAST: if(write_take) begin tag_q<='0;state<=WRITE_ACK;end
                WRITE_ACK: if(ack_valid) state<=SCAN;
                SCAN: begin
                    if(cmd_valid && cmd_ready) begin
                        {cmd_end,cmd_pass,cmd_pos}<=cmd_next;
                    end
                    outstanding<=outstanding+OW'(cmd_valid && cmd_ready)-OW'(rx_take && rx_beat==17);
                    if(rx_take) begin
                        rx_beat<=rx_beat==17 ? 5'd0 : rx_beat+1'b1;
                        if(rx_beat==0) begin
                            bstate[fill_ptr]<=FILLING;bpos[fill_ptr]<=rx_pos;bpass[fill_ptr]<=rx_pass;
                            mask_q<=ks_head[255:128];digest<=product_a;
                        end else if(rx_beat<=16) begin
                            rbuf[fill_ptr][4'(rx_beat-1'b1)]<=read_data ^ ks_head;
                            digest<=body_digest;
                        end else begin
                            check_calc<=final_tag;check_recv<=read_data[255:128];
                            check_pending<=1;check_buf<=fill_ptr;
                            mask_q<='0;digest<='0;
                            fill_ptr<=fill_ptr==RBW'(RB-1) ? '0 : fill_ptr+1'b1;
                            {rx_pass,rx_pos}<=rx_next[15:0];
                        end
                    end
                    // The tag passed (a failure is a fault and takes the branch above instead).
                    if(check_pending) begin bstate[check_buf]<=VERIFIED;check_calc<='0;check_recv<='0;end
                    if(row_take) begin
                        bstate[rel_ptr]<=FREE;bpass[rel_ptr]<=0;bpos[rel_ptr]<='0;
                        for(int w=0;w<16;w++) rbuf[rel_ptr][w]<='0;
                        rel_ptr<=rel_ptr==RBW'(RB-1) ? '0 : rel_ptr+1'b1;
                        if(finish) begin completed<=1;state<=IDLE;end
                    end
                end
                default: ;
            endcase
        end
        // Last, so that it wins over every other assignment on the same edge.
        if(wipe) begin
            for(int b=0;b<RB;b++) begin
                bstate[b]<=FREE;bpos[b]<='0;
                for(int w=0;w<16;w++) rbuf[b][w]<='0;
            end
            bpass<='0;
            for(int i=0;i<KS_DEPTH;i++) ks_mem[i]<='0;
            for(int i=0;i<15;i++) rk[i]<='0;
            older_key<='0;current_key<='0;hash_key<='0;hash_key2<='0;
            digest<='0;mask_q<='0;tag_q<='0;check_calc<='0;check_recv<='0;
            keys_ready<=0;h_seen<=0;h_ready<=0;in_flight<='0;ks_count<='0;ks_write<='0;ks_read<='0;
            gen_phase<=2'd3;outstanding<='0;cmd_end<=1;
        end
    end
endmodule
