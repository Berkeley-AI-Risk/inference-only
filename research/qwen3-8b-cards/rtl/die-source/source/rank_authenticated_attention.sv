// QUERY_HEADS query heads share one authenticated K/V history and QUERY_HEADS/2 identical
// arithmetic pairs (four and two on an eight-rank card). The only historical input is the external record bus.
module rank_authenticated_attention import qwen_card_shape::*; #(
    parameter EXP_ROM_FILE="softmax-exp2.hex",
    parameter int unsigned BUFFERED_ROWS=64, parameter bit TWO_TAPES=0
)(
    input logic clk,rst_n,clear,permit,memory_idle,
    input logic bind_tape,job_tape,input logic [1:0] clear_tapes,
    input logic bind_valid,output logic bind_ready,input logic [RANK_BITS-1:0] bind_rank,
    // k2: no external record key or generation. FPGA EMULATION ONLY: the seed of kv_entropy_source (kv_record_key.sv).
    input logic [255:0] kv_entropy_seed_emulation,
    input logic job_valid,output logic job_ready,input logic [5:0] layer,
    input logic [14:0] position,input logic [QUERY_HEADS*2048-1:0] queries,input logic [2047:0] new_key,new_value,
    output logic cmd_valid,input logic cmd_ready,output logic cmd_write,output logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] cmd_address,
    output logic write_valid,input logic write_ready,output logic [255:0] write_data,output logic write_last,
    input logic ack_valid,ack_error,output logic ack_ready,
    input logic read_valid,read_last,read_error,input logic [255:0] read_data,output logic read_ready,
    output logic abort_memory,output logic result_valid,input logic result_ready,output logic [QUERY_HEADS*2048-1:0] result,
    output logic fault,result_tape
);
    typedef enum logic [2:0] {IDLE,LOAD_QUERY,START_PAIR,RUN,FAILED} state_t;
    state_t state;
    localparam int PAIRS=QUERY_HEADS/2;
    logic [QUERY_HEADS*2048-1:0] queries_q;
    logic [15:0] length;
    logic [6:0] query_word;
    logic history_done,history_fault,history_abort,history_ready,history_finished;
    logic owner,history_bind_ready;
    wire cancel_job=TWO_TAPES && state!=IDLE && clear_tapes[owner];
    wire [1:0] affected_tapes=clear_tapes | ((TWO_TAPES && state==FAILED) ? (2'b01<<owner) : 2'b00);
    // k2 erasure gate (fpga153-onecfg gcmkv2; internal review): `erasing` is a qwen_zeroize_hold counted from the entry of
    // !live (reset, CLEAR, permit loss), so it lasts max(cause, ERASE_CLOCKS+1) clocks and the value sweep
    // below gets at least its NEED consecutive clocks even after a one-clock CLEAR. No bind and no job is
    // offered to, or accepted by, this unit or its history until the sweep has finished.
    localparam int ERASE_AW=BUFFERED_ROWS<=1 ? 1 : $clog2(BUFFERED_ROWS);
    localparam int ERASE_CLOCKS=BUFFERED_ROWS<1 ? 1 : BUFFERED_ROWS+((1<<ERASE_AW)==BUFFERED_ROWS ? 0 : 1);
    logic erasing;
    // k2 on-die record key (kv_record_key.sv): a fresh key from KDF(entropy) at reset and at the entry of every
    // revocation cause (!live: CLEAR, permit loss; or a fault, from the registered FAILED state, so that the
    // key's valid bit does not depend combinationally on the history's fault). The bind generation is internal: one more
    // than the previous accepted bind since reset (the history's floor makes it strictly increasing per key).
    logic kv_key_valid,kv_entropy_fault;
    logic [255:0] kv_record_key;
    logic [31:0] kv_generation;
    wire kv_generation_left=kv_generation!=32'hffffffff;
    assign bind_ready=state==IDLE && history_bind_ready && !erasing && kv_key_valid && kv_generation_left;
    logic row_valid,row_ready,row_value_pass;
    logic [14:0] row_position;
    logic [2047:0] row_key_wire,row_value_wire,row_key,row_value,append_key,append_value;
    // Numerical coordinates use little-endian BF16. The HMAC bus sends the first byte at the MSB.
    for(genvar b=0;b<256;b++) begin
        assign append_key[2047-8*b-:8]=new_key[8*b+:8];
        assign append_value[2047-8*b-:8]=new_value[8*b+:8];
        assign row_key[8*b+:8]=row_key_wire[2047-8*b-:8];
        assign row_value[8*b+:8]=row_value_wire[2047-8*b-:8];
    end
    logic history_cmd,history_write,history_data_valid,history_write_last,history_ack_ready,history_read_ready;
    logic [KV_ADDRESS_BITS+TWO_TAPES-1:0] history_address;
    logic [255:0] history_data;
    // fpga153-onecfg gcmkv: line-rate history at FOLD 2 (half the port rate, about half the AES area).
    rank_kv_history #(.RESCAN_VALUES(1),.BUFFERED_ROWS(BUFFERED_ROWS),.TWO_TAPES(TWO_TAPES),.FOLD(2)) history(
        .clk,.rst_n,.clear(clear || (!TWO_TAPES && state==FAILED)),.permit,.memory_idle,
        .bind_valid(bind_valid && state==IDLE && !erasing && kv_key_valid && kv_generation_left),.bind_ready(history_bind_ready),
        .bind_tape,.append_tape(job_tape),.clear_tapes(affected_tapes),.drain_context(cancel_job),
        .bind_rank,.bind_generation(kv_generation+32'd1),.bind_key(kv_record_key),.append_valid(state==IDLE && job_valid && !erasing),
        .append_ready(history_ready),.append_layer(layer),.append_position(position),.append_key,.append_value,
        .cmd_valid(history_cmd),.cmd_ready,.cmd_write(history_write),.cmd_address(history_address),
        .write_valid(history_data_valid),.write_ready,.write_data(history_data),.write_last(history_write_last),
        .ack_valid,.ack_error,.ack_ready(history_ack_ready),.read_valid,.read_last,.read_error,.read_data,
        .read_ready(history_read_ready),
        .abort_memory(history_abort),.row_valid,.row_ready,.row_position,.row_key(row_key_wire),
        .row_value(row_value_wire),.row_value_pass,.done(history_done),.fault(history_fault));
    logic [PAIRS-1:0] query_ready,start_ready,key_ready,value_ready,value_group,pair_valid,pair_error,pair_abort;
    logic [14:0] key_index[PAIRS],value_index[PAIRS];
    logic [QUERY_HEADS*2048-1:0] pair_results;
    logic [PAIRS-1:0] key_aligned,value_aligned;
    wire live=rst_n && !clear && permit && !cancel_job;
    qwen_zeroize_hold #(.CLOCKS(ERASE_CLOCKS)) erase_hold(.clk,.rst_n,.trigger(!live),.hold(erasing));
    kv_record_kdf #(.RANK_BITS(RANK_BITS)) record_key_source(.clk,.rst_n,.rotate(!live || state==FAILED),.rank(bind_rank),
        .emulation_seed(kv_entropy_seed_emulation),.key_valid(kv_key_valid),.record_key(kv_record_key),
        .entropy_fault(kv_entropy_fault));
    always_ff @(posedge clk)
        if(!rst_n) kv_generation<='0;
        else if(bind_valid && bind_ready) kv_generation<=kv_generation+32'd1;
    wire pair_failure=state==RUN && (|(pair_error & pair_valid) || |pair_abort);
    // k3 (release reviewer P3, internal review): a failed entropy health test is a die fault (TRNG builds; the FPGA
    // emulation never reports one).
    assign fault=live && (state==FAILED || history_fault || pair_failure || kv_entropy_fault);
    assign abort_memory=history_abort || fault || cancel_job;
    // A fault in either pair also withdraws an outstanding raw-bus handshake
    // on this very edge. The external bridge drains before the next binding.
    assign cmd_valid=history_cmd && !fault;
    assign cmd_write=cmd_valid && history_write;
    assign cmd_address=cmd_valid ? history_address : '0;
    assign write_valid=history_data_valid && !fault;
    assign write_last=write_valid && history_write_last;
    assign write_data=write_valid ? history_data : '0;
    assign ack_ready=history_ack_ready && !fault;
    assign read_ready=history_read_ready && !fault;
    assign job_ready=state==IDLE && history_ready && !fault && !erasing;
    wire running=live && state==RUN && !fault;
    wire send_key=running && row_valid && !row_value_pass && (&key_ready) && (&key_aligned);
    wire query_load=live && state==LOAD_QUERY && (&query_ready) && !history_fault;
    wire start=live && state==START_PAIR && (&start_ready) && !history_fault;
    // At most BUFFERED_ROWS authenticated V words survive between the K and V
    // phases of this job. Each unwritten RAM location is excluded by saved_count.
    logic [15:0] saved_count;
    logic saved_valid;
    logic [14:0] saved_index;
    logic [2047:0] saved_value;
    wire same_value_index=&value_aligned;
    wire use_saved={1'b0,value_index[0]}<saved_count;
    wire saved_available=saved_valid && saved_index==value_index[0];
    wire tail_available=row_valid && row_value_pass && row_position==value_index[0];
    wire send_value=running && (&value_ready) && same_value_index && (use_saved ? saved_available : tail_available);
    wire [2047:0] selected_value=use_saved ? saved_value : row_value;
    wire [1023:0] value_half=value_group[0] ? selected_value[2047:1024] : selected_value[1023:0];
    assign row_ready=send_key || (send_value && !use_saved && value_group[0]);
    if(BUFFERED_ROWS>0) begin:buffer
        localparam int AW=BUFFERED_ROWS<=1 ? 1 : $clog2(BUFFERED_ROWS);
        logic [2047:0] values[0:BUFFERED_ROWS-1];
        wire fill=send_key && int'(row_position)<BUFFERED_ROWS;
        wire fetch=running && use_saved && !saved_available;
        // Zeroize (analysis/zeroize/DESIGN.md, Z10, on the FOLD 2 wrapper): values holds plaintext V rows of
        // the history. Zero writes, one word per clock, for as long as `erasing`; saved_value cleared.
        logic sweep_write;
        logic [AW-1:0] sweep_address;
        qwen_zeroize_sweep #(.DEPTH(BUFFERED_ROWS)) value_sweep(.clk,.wipe(erasing),.sweep_write,.sweep_address);
        // k3-lka1-ram (internal review): one write port, alive first and the sweep second, so the RAM maps to block RAM (k2f3-B Synth 8-6849). Here `erasing` wins, as before.
        wire value_we=erasing ? sweep_write : fill;
        wire [AW-1:0] value_wa=erasing ? sweep_address : AW'(row_position);
        wire [2047:0] value_wd=erasing ? 2048'b0 : row_value;
        always_ff @(posedge clk) begin
            if(value_we) values[value_wa]<=value_wd;
            if(erasing) begin
                saved_value<='0;
            end else begin
                if(fetch) saved_value<=values[AW'(value_index[0])];
            end
            if(!running) begin saved_valid<=0;saved_count<=0;end
            else begin
                if(fill) saved_count<=saved_count+1'b1;
                if(fetch) begin saved_valid<=1;saved_index<=value_index[0];end
            end
        end
    end else begin
        assign saved_valid=0;assign saved_count=0;assign saved_index=0;assign saved_value=0;
    end
    assign result_valid=running && history_finished && (&pair_valid);
    assign result=result_valid ? pair_results : '0;
    assign result_tape=result_valid && owner;
    // analysis/long-context-gcm: the line-rate history keeps record reads in flight from the start of
    // the job, so the bus is never idle when the pairs start. Every response on the bus at START_PAIR
    // belongs to this job: the job was accepted only with append_ready, which requires memory_idle, and
    // a fault or CLEAR leaves START_PAIR. So the pairs may start in START_PAIR; FLUSH after CLEAR or a
    // fault still waits for the real memory_idle (the attention is then IDLE or FAILED).
    wire pair_quiescent=memory_idle || (live && state==START_PAIR);
    for(genvar pair=0;pair<PAIRS;pair++) begin:pairs
        assign key_aligned[pair]=key_index[pair]==row_position;
        assign value_aligned[pair]=value_index[pair]==value_index[0] && value_group[pair]==value_group[0];
        wire [2047:0] q=query_word[6] ? queries_q[4096*pair+2048+:2048] : queries_q[4096*pair+:2048];
        qwen_attention_pair #(.EXP_ROM_FILE(EXP_ROM_FILE)) engine(.clk,.rst_n,.clear(clear || !permit || cancel_job || state==FAILED),
            .start_valid(start),.start_ready(start_ready[pair]),.context_length(length),
            .query_write_valid(query_load),.query_write_ready(query_ready[pair]),.query_write_head(query_word[6]),
            .query_write_index(query_word[5:0]),.query_write_low(q[16*query_word[5:0]+:16]),
            .query_write_high(q[1024+16*query_word[5:0]+:16]),.key_valid(send_key),.key_ready(key_ready[pair]),
            .key_position(key_index[pair]),.key(row_key),.value_valid(send_value),.value_ready(value_ready[pair]),
            .value_position(value_index[pair]),.value_group(value_group[pair]),.values(value_half),
            .memory_error(history_fault),.memory_abort(pair_abort[pair]),.memory_quiescent(pair_quiescent),
            .out_valid(pair_valid[pair]),.out_ready(result_valid && result_ready),
            .result0(pair_results[4096*pair+:2048]),.result1(pair_results[4096*pair+2048+:2048]),
            .out_error(pair_error[pair]));
    end
    always_ff @(posedge clk) begin
        if(!live) begin state<=IDLE;history_finished<=0;owner<=0;queries_q<='0;end
        else if(fault) begin
            if(state==IDLE && bind_valid && bind_ready) owner<=TWO_TAPES && bind_tape;
            else if(state==IDLE && job_valid) owner<=TWO_TAPES && job_tape;
            state<=FAILED;
        end
        else begin
            if(history_done) history_finished<=1;
            case(state)
                IDLE: if(job_ready && job_valid) begin
                    owner<=TWO_TAPES && job_tape;
                    queries_q<=queries;length<={1'b0,position}+16'd1;query_word<=0;
                    history_finished<=0;state<=LOAD_QUERY;
                end
                LOAD_QUERY: if(query_load) begin
                    if(query_word==127) state<=START_PAIR;
                    else query_word<=query_word+1'b1;
                end
                START_PAIR: if(start) state<=RUN;
                RUN: if(result_valid && result_ready) state<=IDLE;
                default: ;
            endcase
        end
    end
endmodule
