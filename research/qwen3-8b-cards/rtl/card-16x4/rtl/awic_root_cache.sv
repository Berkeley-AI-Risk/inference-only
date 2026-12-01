// PRIVATE multi-client authenticated root cache; no public memory/root API.
// All geometry, model identity and the immutable digest backend are static.
// A page header may be admitted ONLY by grant; fixed_root_read belongs to that
// grant three rising edges later, matching the frozen Qwen worker contract.
// Metadata transport and SHA service MUST share the caller's reset/CLEAR and
// cancellation/drain domain. raw_quiescent means no cancelled old reply remains.
module awic_root_cache #(
    parameter integer PAGES=134705,
    parameter integer ROOTS_PER_BLOCK=1024,
    parameter integer CACHE_BLOCKS=8,
    parameter integer STREAMS=4,
    parameter integer PREFETCH=1,
    parameter DIGEST_FILE="root-block-digests.hex",
    parameter [255:0] MODEL_TAG=256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f
) (
    input wire clk,rst_n,clear,
    input wire [STREAMS-1:0] request,
    input wire [STREAMS*18-1:0] page,
    output wire [STREAMS-1:0] grant,
    output wire [255:0] fixed_root_read,
    output wire error,busy,quiescent,
    output wire raw_request_valid,input wire raw_request_ready,
    output wire [31:0] raw_block,
    input wire raw_data_valid,output wire raw_data_ready,
    input wire [511:0] raw_data,input wire raw_last,raw_error,
    output wire raw_abort,input wire raw_quiescent,
    output wire sha_request_valid,input wire sha_request_ready,
    output wire [511:0] sha_block,output wire [255:0] sha_initial,
    output wire [15:0] sha_tag,
    input wire sha_response_valid,output wire sha_response_ready,
    input wire [255:0] sha_digest,input wire [15:0] sha_response_tag
);
    localparam integer BLOCKS=(PAGES+ROOTS_PER_BLOCK-1)/ROOTS_PER_BLOCK;
    localparam integer BANK_BITS=$clog2(CACHE_BLOCKS);
    localparam integer STREAM_BITS=STREAMS>1 ? $clog2(STREAMS) : 1;
    localparam integer OFFSET_BITS=$clog2(ROOTS_PER_BLOCK);
    localparam integer LOCAL_TAG_BITS=16-BANK_BITS;
    localparam [2:0] F_IDLE=0,F_DIGEST=1,F_LOAD=2,F_REQUEST=3,F_DATA=4,F_VERIFY=5,F_YIELD=6;
    localparam [1:0] L_IDLE=0,L_READ=1,L_GRANT=2,L_ISSUE=3;
    initial begin
        if(CACHE_BLOCKS<2 || CACHE_BLOCKS>16 || (CACHE_BLOCKS&(CACHE_BLOCKS-1))!=0 ||
           !(STREAMS==1 || STREAMS==2 || STREAMS==4 || STREAMS==8) || PAGES>262144 ||
           (PREFETCH!=0 && PREFETCH!=1)) $fatal(1,"Invalid static root cache geometry");
    end
    reg failed,draining;
    reg [2:0] fill_state;
    reg [1:0] lookup_state;
    reg [BANK_BITS-1:0] fill_bank,victim_next,lookup_bank,sha_next;
    reg [STREAM_BITS-1:0] next_stream,lookup_stream;
    reg [31:0] fill_block,lookup_block;
    reg [17:0] lookup_page;
    reg [255:0] reserved_root;
    reg [255:0] root_pipe0,root_pipe1,root_pipe2;
    reg [31:0] bank_tag [0:CACHE_BLOCKS-1];
    // Admission uses a clocked publication bit, not the verifier's live
    // read-error output (which depends on the currently selected address).
    reg [CACHE_BLOCKS-1:0] published;
    reg hint_valid;
    reg [31:0] hint_block;
    // READ_AHEAD_YIELDS: a block that is being filled only as a read-ahead
    // gives way when a page asks for another block that is not published,
    // while the read-ahead's bytes are still arriving (F_DIGEST to F_DATA).
    // In F_YIELD the read is aborted and its bank's verifier held in clear;
    // the cache is free again when the transport has drained and the one
    // compression that may be with an engine has come back and been dropped.
    // The block that gave way is not published, not resumed, and not left set
    // to be read ahead again: the next header granted sets the next
    // read-ahead, as before. The verifier is not edited: a block is published
    // only when it has been hashed whole and its digest equals the fixed one.
    // A block a page is waiting for, and a block whose bytes are all in
    // (F_VERIFY), never give way.
    localparam integer READ_AHEAD_YIELDS=1;
    reg fill_ahead;            // the block being filled was begun as a read-ahead
    reg job_out;               // one of its compressions is with an engine
    reg other_wanted,fill_wanted;
    wire yielding=fill_state==F_YIELD;
    wire yield_now=READ_AHEAD_YIELDS!=0 && fill_ahead && other_wanted && !fill_wanted &&
        (fill_state==F_DIGEST || fill_state==F_LOAD || fill_state==F_REQUEST || fill_state==F_DATA);
    reg [STREAMS-1:0] recent_valid;
    reg [31:0] recent_block [0:STREAMS-1];
    wire [CACHE_BLOCKS-1:0] verified,bank_busy,bank_error,bank_load_ready;
    wire [CACHE_BLOCKS-1:0] bank_data_ready,bank_root_valid,bank_read_ready;
    wire [CACHE_BLOCKS*256-1:0] bank_root;
    wire [CACHE_BLOCKS-1:0] bank_sha_valid,bank_sha_ready,bank_sha_response_ready;
    wire [CACHE_BLOCKS*512-1:0] bank_sha_block;
    wire [CACHE_BLOCKS*256-1:0] bank_sha_initial;
    wire [CACHE_BLOCKS*16-1:0] bank_sha_tag;
    wire alive=rst_n && !clear && !failed && !draining;
    reg hit_found,miss_found,victim_found,hash_found;
    reg [STREAM_BITS-1:0] hit_stream;
    reg [BANK_BITS-1:0] hit_bank,victim,hash_bank;
    reg [31:0] missing_block;
    reg missing_prefetch;
    reg invalid_page;
    integer i,j,k,s,b;
    reg present,protected_bank,recent_bank;
    // Hit/miss arbitration uses only PRIVATE fixed-model page descriptors.
    // Misses do not prevent another stream's checked hit from being served.
    always @* begin
        hit_found=0;miss_found=0;hit_stream=0;hit_bank=0;missing_block=0;
        invalid_page=0;present=0;s=0;
        other_wanted=0;fill_wanted=0;
        for(i=0;i<STREAMS;i=i+1) begin
            s=(int'(next_stream)+i)&(STREAMS-1);
            if(request[s]) begin
                if({1'b0,page[s*18+:18]}>=19'(PAGES)) invalid_page=1;
                present=0;
                for(j=0;j<CACHE_BLOCKS;j=j+1) begin
                    if(published[j] && bank_tag[j]==(32'(page[s*18+:18])>>OFFSET_BITS)) begin
                        present=1;
                        if(!hit_found) begin hit_found=1;hit_stream=STREAM_BITS'(s);hit_bank=BANK_BITS'(j);end
                    end
                end
                if(!present && !miss_found) begin
                    miss_found=1;missing_block=32'(page[s*18+:18])>>OFFSET_BITS;
                end
                // READ_AHEAD_YIELDS: is a page waiting for the block being
                // filled, or for another block that is not published?
                if((32'(page[s*18+:18])>>OFFSET_BITS)==fill_block) fill_wanted=1;
                else if(!present) other_wanted=1;
            end
        end
        missing_prefetch=0;
        if(!miss_found && hint_valid) begin
            present=0;
            for(j=0;j<CACHE_BLOCKS;j=j+1)
                if(published[j] && bank_tag[j]==hint_block) present=1;
            if(!present)begin miss_found=1;missing_block=hint_block;missing_prefetch=1;end
        end
        // An unverified bank is preferred. Demand misses may evict old
        // recent blocks, but NEVER an outstanding request or synchronous read.
        // Optional prefetch also protects each stream's most recent block.
        victim_found=0;victim=0;b=0;protected_bank=0;recent_bank=0;
        for(k=0;k<2;k=k+1) begin
            for(i=0;i<CACHE_BLOCKS;i=i+1) begin
                b=(int'(victim_next)+i)&(CACHE_BLOCKS-1);
                protected_bank=bank_busy[b] || ((lookup_state==L_ISSUE || lookup_state==L_READ) && lookup_bank==BANK_BITS'(b));
                recent_bank=0;
                for(j=0;j<STREAMS;j=j+1) begin
                    if(published[b] && request[j] && bank_tag[b]==(32'(page[j*18+:18])>>OFFSET_BITS))protected_bank=1;
                    if(published[b] && recent_valid[j] && bank_tag[b]==recent_block[j])recent_bank=1;
                end
                // Fixed Qwen profile. Retain these two already authenticated
                // metadata blocks until the grant domain resets the published bits.
                // Misses still take the ordinary digest, payload and publication path.
                if(published[b] && (bank_tag[b]==32'd0 || bank_tag[b]==32'd112))
                    protected_bank=1;
                if(!victim_found && !protected_bank && (!missing_prefetch || !recent_bank) &&
                   (k==1 || !published[b])) begin victim_found=1;victim=BANK_BITS'(b);end
            end
        end
        hash_found=0;hash_bank=0;
        for(i=0;i<CACHE_BLOCKS;i=i+1) begin
            b=(int'(sha_next)+i)&(CACHE_BLOCKS-1);
            if(!hash_found && bank_sha_valid[b])begin hash_found=1;hash_bank=BANK_BITS'(b);end
        end
    end
    // PRIVATE ready control: choose a one-hot winner before encoding a tag.
    // Data/tag selection and sha_next updates retain the original arbiter.
    wire [CACHE_BLOCKS-1:0] sha_after_next,sha_ready_choice;
    wire sha_have_after_next=|sha_after_next;
    genvar ready_bank;
    generate for(ready_bank=0;ready_bank<CACHE_BLOCKS;ready_bank=ready_bank+1)begin:sha_ready_control
        localparam [CACHE_BLOCKS-1:0] LOWER_BANKS=(CACHE_BLOCKS'(1)<<ready_bank)-1'b1;
        if(ready_bank==CACHE_BLOCKS-1)begin:last_bank
            assign sha_after_next[ready_bank]=bank_sha_valid[ready_bank];
        end else begin:other_bank
            assign sha_after_next[ready_bank]=bank_sha_valid[ready_bank] && BANK_BITS'(ready_bank)>=sha_next;
        end
        assign sha_ready_choice[ready_bank]=sha_have_after_next ?
            (sha_after_next[ready_bank] && !(|(sha_after_next & LOWER_BANKS))) :
            (bank_sha_valid[ready_bank] && !(|(bank_sha_valid & LOWER_BANKS)));
    end endgenerate
    // READ_AHEAD_YIELDS: a word of the aborted read may still be shown on the
    // first clock of F_YIELD. It is discarded below and given to no verifier.
    wire malformed_raw=raw_error || (raw_data_valid && fill_state!=F_DATA && !yielding);
    wire bad_tag=sha_response_valid && int'(sha_response_tag[15:LOCAL_TAG_BITS])>=CACHE_BLOCKS;
    wire fault=alive && ((|bank_error) || invalid_page || malformed_raw || bad_tag);
    assign error=rst_n && !clear && (failed || fault);
    wire live_output=alive && !fault;
    wire grant_matches=request[lookup_stream] && page[lookup_stream*18+:18]==lookup_page;
    assign grant=live_output && lookup_state==L_GRANT && grant_matches ?
        STREAMS'(1)<<lookup_stream : STREAMS'(0);
    assign fixed_root_read=live_output ? root_pipe2 : 256'b0;
    assign busy=alive && (fill_state!=F_IDLE || lookup_state!=L_IDLE || (|bank_busy));
    assign raw_abort=rst_n && (clear || failed || draining || fault || yielding);
    assign quiescent=rst_n && raw_quiescent && fill_state==F_IDLE && lookup_state==L_IDLE && !(|bank_busy);
    assign raw_request_valid=alive && fill_state==F_REQUEST;
    assign raw_block=fill_block;
    // On abort, discard old transport replies; no cancelled byte is retained.
    assign raw_data_ready=rst_n && (clear || failed || draining || yielding ||
        (alive && fill_state==F_DATA && bank_data_ready[fill_bank]));
    wire raw_take=raw_data_valid && raw_data_ready && alive && !fault;
    // Do not feed aggregate faults back into the ready/admission logic which
    // detects malformed payloads. Internal first-fault advances are cancelled;
    // every externally consumable grant/root remains masked in that cycle.
    assign sha_request_valid=alive && hash_found;
    assign sha_block=bank_sha_block[hash_bank*512+:512];
    assign sha_initial=bank_sha_initial[hash_bank*256+:256];
    assign sha_tag={hash_bank,bank_sha_tag[hash_bank*16+:LOCAL_TAG_BITS]};
    wire [BANK_BITS-1:0] result_bank=sha_response_tag[15:LOCAL_TAG_BITS];
    assign sha_response_ready=rst_n && (clear || failed || draining || yielding || bank_sha_response_ready[result_bank]);
    wire [255:0] fixed_digest;
    awic_root_digest_rom #(.ENTRIES(BLOCKS),.FILE(DIGEST_FILE)) immutable_digest(
        .clk(clk),.index(fill_block),.digest(fixed_digest));
    genvar bank;
    generate for(bank=0;bank<CACHE_BLOCKS;bank=bank+1)begin:banks
        wire load=alive && fill_state==F_LOAD && fill_bank==BANK_BITS'(bank);
        // Snapshot owner/address BEFORE SRAM read and its live bad-read check.
        // This cuts the cross-stream request -> fault -> grant round trip.
        wire read=alive && lookup_state==L_ISSUE && lookup_bank==BANK_BITS'(bank);
        wire [31:0] local_index=32'(lookup_page) & 32'(ROOTS_PER_BLOCK-1);
        assign bank_sha_ready[bank]=alive && sha_ready_choice[bank] && sha_request_ready;
        awic_root_block_verifier #(.PAGES(PAGES),.ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),.MODEL_TAG(MODEL_TAG)) retained(
            .clk(clk),.rst_n(rst_n),.clear(clear || failed || draining || (yielding && fill_bank==BANK_BITS'(bank))),
            .load_valid(load),.load_ready(bank_load_ready[bank]),.load_block(fill_block),.expected_digest(fixed_digest),
            .data_valid(alive && fill_state==F_DATA && fill_bank==BANK_BITS'(bank) && raw_data_valid && !raw_error),
            .data_ready(bank_data_ready[bank]),.data(raw_data),.data_last(raw_last),
            .verified(verified[bank]),.busy(bank_busy[bank]),.error(bank_error[bank]),
            .read_valid(read),.read_ready(bank_read_ready[bank]),.read_index(local_index),
            .root_valid(bank_root_valid[bank]),.root_data(bank_root[bank*256+:256]),.root_block(),
            .sha_request_valid(bank_sha_valid[bank]),.sha_request_ready(bank_sha_ready[bank]),
            .sha_block(bank_sha_block[bank*512+:512]),.sha_initial(bank_sha_initial[bank*256+:256]),
            .sha_tag(bank_sha_tag[bank*16+:16]),
            .sha_response_valid(alive && sha_response_valid && !bad_tag && result_bank==BANK_BITS'(bank)),
            .sha_response_ready(bank_sha_response_ready[bank]),.sha_digest(sha_digest),
            .sha_response_tag({{BANK_BITS{1'b0}},sha_response_tag[LOCAL_TAG_BITS-1:0]}));
    end endgenerate
    integer n;
    always @(posedge clk) begin
        if(!rst_n || clear)begin
            failed<=0;draining<=1;fill_state<=F_IDLE;lookup_state<=L_IDLE;
            fill_bank<=0;fill_block<=0;victim_next<=0;next_stream<=0;sha_next<=0;
            lookup_bank<=0;lookup_stream<=0;lookup_page<=0;lookup_block<=0;
            hint_valid<=0;hint_block<=0;recent_valid<=0;published<=0;
            fill_ahead<=0;job_out<=0;
            for(n=0;n<CACHE_BLOCKS;n=n+1)bank_tag[n]<=0;
            for(n=0;n<STREAMS;n=n+1)recent_block[n]<=0;
        end else begin
            if(draining && raw_quiescent)draining<=0;
            if(fault)begin failed<=1;fill_state<=F_IDLE;lookup_state<=L_IDLE;end
            if(alive && !fault)begin
                if(sha_request_valid && sha_request_ready)sha_next<=hash_bank+1'b1;
                if(lookup_state==L_IDLE && hit_found)begin
                    lookup_state<=L_ISSUE;lookup_bank<=hit_bank;lookup_stream<=hit_stream;
                    lookup_page<=page[hit_stream*18+:18];lookup_block<=bank_tag[hit_bank];
                end else if(lookup_state==L_ISSUE && bank_read_ready[lookup_bank])begin
                    lookup_state<=L_READ;
                end else if(lookup_state==L_READ && bank_root_valid[lookup_bank])begin
                    reserved_root<=bank_root[lookup_bank*256+:256];lookup_state<=L_GRANT;
                end else if(lookup_state==L_GRANT)begin
                    lookup_state<=L_IDLE;
                    if(grant_matches)begin
                        root_pipe0<=reserved_root;
                        next_stream<=lookup_stream==STREAM_BITS'(STREAMS-1) ? STREAM_BITS'(0) : lookup_stream+1'b1;
                        recent_valid[lookup_stream]<=1;recent_block[lookup_stream]<=lookup_block;
                        // GUIDED READ-AHEAD (candidate): read the next block ahead only when this
                        // stream's previous granted page was in the same block, i.e. the stream is
                        // scanning the block. A single visit to another block sets no read-ahead.
                        if(PREFETCH!=0 && lookup_block+1<32'(BLOCKS) && recent_valid[lookup_stream] &&
                           recent_block[lookup_stream]==lookup_block)begin hint_valid<=1;hint_block<=lookup_block+1;end
                    end
                end
                root_pipe1<=root_pipe0;root_pipe2<=root_pipe1;
                // READ_AHEAD_YIELDS: the cache has one compression out at a time.
                if(sha_request_valid && sha_request_ready)job_out<=1;
                else if(sha_response_valid && sha_response_ready)job_out<=0;
                case(fill_state)
                    F_IDLE:if(miss_found && victim_found && raw_quiescent)begin
                        fill_bank<=victim;fill_block<=missing_block;fill_state<=F_DIGEST;
                        published[victim]<=0;
                        victim_next<=victim+1'b1;
                        if(missing_prefetch)hint_valid<=0;
                        fill_ahead<=missing_prefetch;
                    end
                    F_DIGEST:fill_state<=F_LOAD;
                    F_LOAD:if(bank_load_ready[fill_bank])begin bank_tag[fill_bank]<=fill_block;fill_state<=F_REQUEST;end
                    F_REQUEST:if(raw_request_valid && raw_request_ready)fill_state<=F_DATA;
                    F_DATA:if(raw_take && raw_last)fill_state<=F_VERIFY;
                    F_VERIFY:if(verified[fill_bank])begin published[fill_bank]<=1;fill_state<=F_IDLE;end
                    F_YIELD:if(raw_quiescent && !job_out)fill_state<=F_IDLE;
                    default: ;
                endcase
                // READ_AHEAD_YIELDS: this overrides the step chosen above.
                if(yield_now)begin
                    fill_state<=F_YIELD;
                    // The block that gave way is not left set to be read ahead
                    // again. A header granted on this clock sets the next one.
                    if(hint_block==fill_block && !(lookup_state==L_GRANT && grant_matches))hint_valid<=0;
                end
            end
        end
    end
endmodule
