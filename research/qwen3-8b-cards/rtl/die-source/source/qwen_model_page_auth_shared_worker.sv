// PRIVATE multi-page, verify-before-release model buffer. No application ports.
// The fixed memory controller supplies complete 64-KiB pages; roots and model
// identity are build-time constants. Input byte zero is load_data[7:0].
// Pages are released in submission order, only from the retained private copy.
// Failed verification/transport is sticky until CLEAR/reset; it releases no
// further data. The outer HBM reader must separately drain cancelled bus work
// before reusing this component after CLEAR. This is not that HBM bus adapter.
module qwen_model_page_auth_shared_worker #(
    parameter integer SLOTS=8,
    parameter ROOT_FILE="model-page-roots.hex",
    parameter [255:0] MODEL_TAG=256'hd2e8e6bc0a5f3e019d133b6da82a89cd2379745f8908eff0c07f12bb559badf8
) (
    input wire clk,input wire rst_n,input wire clear,
    input wire [255:0] fixed_root_read,
    input wire load_valid,output wire load_ready,input wire [17:0] load_page,
    input wire load_data_valid,output wire load_data_ready,
    input wire [2047:0] load_data,input wire load_last,input wire load_error,
    output wire out_valid,input wire out_ready,output wire [2047:0] out_data,
    output wire [17:0] out_page,output wire out_last,
    output wire diagnostic_eligible,
    output wire error,output wire busy
);
    // Exact legacy external interface; its private core retains a local SHA.
    wire hash_job_valid,hash_job_ready,hash_result_valid,hash_result_ready;
    wire hash_cancel,hash_owner_busy;
    wire [511:0] hash_job_block;
    wire [255:0] hash_job_state,hash_result_state;
    wire [15:0] hash_job_tag,hash_result_tag;
    qwen_model_page_auth_shared_worker_core #(.SLOTS(SLOTS),.ROOT_FILE(ROOT_FILE),.MODEL_TAG(MODEL_TAG)) private_worker(
        .clk(clk),.rst_n(rst_n),.clear(clear),.fixed_root_read(fixed_root_read),
        .load_valid(load_valid),.load_ready(load_ready),.load_page(load_page),
        .load_data_valid(load_data_valid),.load_data_ready(load_data_ready),.load_data(load_data),
        .load_last(load_last),.load_error(load_error),.out_valid(out_valid),.out_ready(out_ready),
        .out_data(out_data),.out_page(out_page),.out_last(out_last),
        .diagnostic_eligible(diagnostic_eligible),.error(error),.busy(busy),
        .hash_job_valid(hash_job_valid),.hash_job_ready(hash_job_ready),
        .hash_job_block(hash_job_block),.hash_job_state(hash_job_state),.hash_job_tag(hash_job_tag),
        .hash_cancel(hash_cancel),.hash_result_valid(hash_result_valid),.hash_result_ready(hash_result_ready),
        .hash_result_state(hash_result_state),.hash_result_tag(hash_result_tag),.hash_owner_busy(hash_owner_busy));
    qwen_sha256_pipeline #(.TAG_BITS(16),.PRIVATE_OUTPUT_METADATA(1'b1)) sha(
        .clk(clk),.rst_n(rst_n),.clear(hash_cancel),
        .in_valid(hash_job_valid),.in_ready(hash_job_ready),
        .block_data(hash_job_block),.initial_state(hash_job_state),.in_tag(hash_job_tag),
        .out_valid(hash_result_valid),.out_ready(hash_result_ready),
        .final_state(hash_result_state),.out_tag(hash_result_tag),.busy(hash_owner_busy));
endmodule

// PRIVATE multi-page, verify-before-release model buffer. No application ports.
// The fixed memory controller supplies complete 64-KiB pages; roots and model
// identity are build-time constants. Input byte zero is load_data[7:0].
// Pages are released in submission order, only from the retained private copy.
// Failed verification/transport is sticky until CLEAR/reset; it releases no
// further data. The outer HBM reader must separately drain cancelled bus work
// before reusing this component after CLEAR. This is not that HBM bus adapter.
module qwen_model_page_auth_shared_worker_core #(
    parameter integer SLOTS=8,
    // FOUR_ENGINES: how many of its oldest unverified pages a worker hashes at
    // once. Three is the carried OLDEST_THREE rule, for a worker with three
    // quarters of an engine. The enclosing verifier sets it.
    parameter integer PAGES_HASHED=3,
    parameter DIGEST_MEMORY_STYLE="auto",
    parameter ROOT_FILE="model-page-roots.hex",
    parameter [255:0] MODEL_TAG=256'hd2e8e6bc0a5f3e019d133b6da82a89cd2379745f8908eff0c07f12bb559badf8
) (
    input wire clk,input wire rst_n,input wire clear,
    input wire [255:0] fixed_root_read,
    input wire load_valid,output wire load_ready,input wire [17:0] load_page,
    input wire load_data_valid,output wire load_data_ready,
    input wire [2047:0] load_data,input wire load_last,input wire load_error,
    output wire out_valid,input wire out_ready,output wire [2047:0] out_data,
    output wire [17:0] out_page,output wire out_last,
    output wire diagnostic_eligible,
    output wire error,output wire busy,
    output wire hash_job_valid,input wire hash_job_ready,
    output wire [511:0] hash_job_block,output wire [255:0] hash_job_state,
    output wire [15:0] hash_job_tag,output wire hash_cancel,
    input wire hash_result_valid,output wire hash_result_ready,
    input wire [255:0] hash_result_state,input wire [15:0] hash_result_tag,input wire hash_owner_busy
);
    localparam integer SLOT_BITS=SLOTS>1 ? $clog2(SLOTS) : 1;
    localparam integer CONTEXT_BITS=SLOT_BITS+5;
    localparam integer CONTEXTS=1<<CONTEXT_BITS;
    localparam integer PAGE_ADDRESS_BITS=$clog2(SLOTS*256);
    localparam [255:0] IV=256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    initial if(SLOTS!=1 && SLOTS!=2 && SLOTS!=4 && SLOTS!=8 && SLOTS!=16)
        $fatal(1,"Unsupported private model buffer count");
    function automatic [511:0] reverse_bytes(input [511:0] value);
        integer i;
        begin for(i=0;i<64;i=i+1) reverse_bytes[511-i*8 -:8]=value[i*8 +:8];end
    endfunction
    function automatic [SLOT_BITS-1:0] next_slot(input [SLOT_BITS-1:0] value);
        next_slot=value==SLOT_BITS'(SLOTS-1) ? {SLOT_BITS{1'b0}} : value+1'b1;
    endfunction

    // Nonzero configuration-time contents require block RAM: UltraRAM has no
    // user-defined INIT contents (AMD UG573). No runtime root-write port exists.
    // The PRIVATE ROM output relay and local owner relay add one matching edge.
    reg root_lookup_valid;
    reg [SLOT_BITS-1:0] root_lookup_slot;
    wire [255:0] root_lookup_data=fixed_root_read;
    // ROOT_ADDRESS198: a private ROM-address pipeline, not a release gate.
    // Root address is registered once in the enclosing wrapper.
    reg root_commit_valid;
    reg [SLOT_BITS-1:0] root_commit_slot;
    reg root_relay_valid;
    reg [SLOT_BITS-1:0] root_relay_slot;
    reg failed,loading;
    wire io_prefer_write=1'b1;   // LOAD_BEFORE_RELEASE: was a register that alternated
    reg [SLOTS-1:0] occupied,filled,verified;
    reg [17:0] page_ids [0:SLOTS-1];
    // PAGE_ID_COMMIT103: private metadata is committed from a registered
    // accepted header. CLEAR may discard that slot while this write completes.
    // No consumer may use it until the unchanged filled/verified guards pass.
    reg [17:0] page_lookup_data;
    always @(posedge clk) begin
        page_lookup_data<=load_page;
        if(root_lookup_valid)page_ids[root_lookup_slot]<=page_lookup_data;
    end
    reg [255:0] expected_roots [0:SLOTS-1];
    reg [SLOT_BITS-1:0] write_slot,read_slot,inject_slot;
    reg [4:0] injected [0:SLOTS-1];
    reg [7:0] load_beat;
    reg [8:0] output_count;
    reg [CONTEXTS-1:0] inflight,complete;
    reg [6:0] blocks [0:CONTEXTS-1];
    (* ram_style="block" *) reg [255:0] chain [0:CONTEXTS-1];
    wire alive=rst_n && !clear && !failed;
    // Registered private cleanup only: immediate error and output rejection
    // below still use fault_event. All privately advanced work is discarded
    // by the existing sticky failure before it can become an output.
    wire fault_event;
    assign load_ready=alive && !loading && !occupied[write_slot];
    wire emit_intent;
    // Loading and verified-output reads share one physical RAM port. Hashing
    // uses the other. On contention the load goes first (io_prefer_write is a
    // constant), so new hash work is never held up and load_data_ready does
    // not depend on the output side. A verified page waits for at most the
    // one page load in progress. Transport honors backpressure.
    assign load_data_ready=alive && loading && (!emit_unmasked || io_prefer_write);
    wire load_take=load_valid && load_ready;
    wire data_take=load_data_valid && load_data_ready;
    wire malformed_header=load_take && load_page>=18'd134705;
    // PRIVATE_PAGE_IO_COFACTOR: exactly the same fault in the same cycle.
    // All accepted RAM operations and externally visible permits keep alive.
    wire malformed_data=alive && load_data_valid && (!loading
        || ((!emit_unmasked || io_prefer_write)
            && (load_error || load_last!=(load_beat==8'd255))));
    // Dedicated synchronous ROM read, followed by a private slot register.
    // Keeping this separate avoids inferring an asynchronous ROM read feeding
    // several independently enabled slot registers.
    // ROOT_READ140: this register is private, not an authenticated output.
    // Only the unchanged accepted-header valid/slot control can commit it.
    // Invalid addresses may refresh invalid lookup bits; they cannot commit.
    // Unconditional address/read registers are shared; accepted-header commit stays local.

    // A ready-job FIFO interleaves independent leaves and roots. A returned
    // chaining state is requeued immediately instead of waiting for a sweep
    // across empty/busy contexts. Two enqueue banks admit a continuation and
    // a new leaf together; the hash pipeline still consumes one job per clock.
    reg [CONTEXT_BITS-1:0] queue_read_pointer,queue_write_pointer;
    reg [CONTEXT_BITS:0] queue_count;
    reg queue_head_valid,queue_head_bank;
    wire [CONTEXT_BITS+6:0] queue_bank_read [0:1];
    wire [CONTEXT_BITS-1:0] scan_context=queue_bank_read[queue_head_bank][CONTEXT_BITS-1:0];
    wire [SLOT_BITS-1:0] scan_slot=scan_context[CONTEXT_BITS-1:5];
    wire [4:0] scan_node=scan_context[4:0];
    wire scan_root=scan_node==5'd16;
    wire [6:0] scan_block=queue_bank_read[queue_head_bank][CONTEXT_BITS +: 7];
    // MODEL_JOB_GUARD203: the same predicate, factored by constant slot.
    // No failure is delayed and no authentication/release condition is removed.
    wire [16:0] selected_job_node;
    wire [SLOTS-1:0] legal_job_slot;
    genvar job_node,job_slot;
    generate
        for(job_node=0;job_node<17;job_node=job_node+1) begin:job_node_decode
            assign selected_job_node[job_node]=scan_node==5'(job_node);
        end
        for(job_slot=0;job_slot<SLOTS;job_slot=job_slot+1) begin:job_slot_guard
            wire [16:0] available_nodes=~complete[32*job_slot +:17] & ~inflight[32*job_slot +:17];
            wire root_ready=&complete[32*job_slot +:16];
            wire [16:0] qualified_nodes=available_nodes & {root_ready,16'hffff};
            assign legal_job_slot[job_slot]=scan_slot==SLOT_BITS'(job_slot)
                && filled[job_slot] && !verified[job_slot]
                && (|(selected_job_node & qualified_nodes));
        end
    endgenerate
    wire job_legal=|legal_job_slot;
    wire eligible=queue_head_valid && job_legal;
    reg stage_valid,stage_root;
    reg [3:0] stage_leaf;
    reg [6:0] stage_block;
    reg [17:0] stage_page;
    reg [15:0] stage_tag;
    reg [255:0] stage_state,framed_state;
    wire frame_ready,frame_valid,frame_error,frame_last,sha_ready,sha_valid,sha_busy;
    wire [511:0] frame_data;
    wire [15:0] frame_tag,sha_tag;
    wire [255:0] sha_result;
    wire advance_stage=alive && (!stage_valid || frame_ready);
    wire launch=advance_stage && eligible;
    wire frame_take=stage_valid && frame_ready && alive;
    wire [CONTEXT_BITS-1:0] result_context=sha_tag[CONTEXT_BITS-1:0];
    wire [SLOT_BITS-1:0] result_slot=sha_tag[CONTEXT_BITS-1:5];
    wire [4:0] result_node=sha_tag[4:0];
    wire result_root=result_node==16;
    wire result_final=result_root ? blocks[result_context]==8 : blocks[result_context]==64;
    // RESULT_GUARD_COFACTOR: same-cycle predicates, no state or pipeline.
    // Decode legal nodes once, then keep each slot's metadata local instead
    // of selecting a wide inflight/complete vector with the returned tag.
    // Immediate error/release vetoes below are byte-identical to the parent.
    wire result_tag_format=sha_tag[15:CONTEXT_BITS]==0 && int'(result_slot)<SLOTS
        && result_node<=16;
    wire [16:0] result_node_select;
    wire [SLOTS-1:0] legal_result_slot,final_leaf_result_slot;
    genvar result_guard_node,result_guard_slot;
    generate
        for(result_guard_node=0;result_guard_node<17;result_guard_node=result_guard_node+1) begin:result_node_decode
            assign result_node_select[result_guard_node]=result_node==5'(result_guard_node);
        end
        for(result_guard_slot=0;result_guard_slot<SLOTS;result_guard_slot=result_guard_slot+1) begin:result_slot_guard
            wire result_guard_inflight=|(result_node_select & inflight[32*result_guard_slot +:17]);
            wire result_guard_leaves_ready=&(complete[32*result_guard_slot +:16] | result_node_select[15:0]);
            assign legal_result_slot[result_guard_slot]=result_slot==SLOT_BITS'(result_guard_slot)
                && filled[result_guard_slot] && result_guard_inflight;
            assign final_leaf_result_slot[result_guard_slot]=legal_result_slot[result_guard_slot]
                && result_guard_leaves_ready;
        end
    endgenerate
    wire result_legal=result_tag_format && (|legal_result_slot);
    wire result_take=sha_valid && alive;
    wire root_mismatch=result_take && result_legal && result_root && result_final
        && sha_result!=expected_roots[result_slot];
    // PRIVATE_QUEUE_INTENT: the overflow predicate is consumed only while
    // alive. Compute its inputs without an outward-and-back CLEAR dependency.
    // All accepted jobs, RAM writes, state changes and external fault/release
    // signals retain their original immediate alive qualification.
    wire final_leaf_intent=sha_valid && result_tag_format && result_final && !result_root
        && (|final_leaf_result_slot);
    wire requeue_intent=sha_valid && result_legal && (!result_final || final_leaf_intent);
    // OLDEST_THREE: a page's sixteen leaf chains enter the ready queue only
    // while fewer than PAGES_HASHED pages ahead of it in this worker are still
    // unverified. Slots are loaded and released in rotation, so the pages
    // ahead of a slot are the occupied slots from read_slot up to it, and the
    // page the consumer needs first is always among those being hashed. The
    // oldest unverified page has none ahead of it, so it is never held.
    // The count is registered, one flag per slot, so only that flag is added
    // to the path from the slot state to the queue. A flag is one clock old.
    // From the clock a page starts to load into a slot the pages ahead of it
    // only get fewer, and a page takes 256 clocks to load, so a flag that is
    // set when its page is filled is still true. The queue, its order, every
    // guard and every fault are unchanged.
    // FOUR_ENGINES: PAGES_HASHED is now a parameter of this module.
    reg [SLOTS-1:0] hash_turn,hash_turn_next;
    // A slot's place in the release order: slots behind read_slot. Unsigned,
    // so that it wraps with the rotation.
    reg [SLOT_BITS-1:0] turn_place,ahead_place;
    reg [SLOT_BITS:0] turn_ahead;
    integer turn_slot,ahead_slot;
    always @* begin
        for(turn_slot=0;turn_slot<SLOTS;turn_slot=turn_slot+1) begin
            turn_place=SLOT_BITS'(turn_slot)-read_slot;
            turn_ahead=0;
            for(ahead_slot=0;ahead_slot<SLOTS;ahead_slot=ahead_slot+1) begin
                ahead_place=SLOT_BITS'(ahead_slot)-read_slot;
                if(occupied[ahead_slot] && !verified[ahead_slot]
                    && ahead_place<turn_place)
                    turn_ahead=turn_ahead+1'b1;
            end
            hash_turn_next[turn_slot]=int'(turn_ahead)<PAGES_HASHED;
        end
    end
    always @(posedge clk) hash_turn<=hash_turn_next;
    wire inject_intent=filled[inject_slot] && injected[inject_slot]<16 && hash_turn[inject_slot];
    wire final_leaf=alive && final_leaf_intent;
    wire requeue=alive && requeue_intent;
    wire inject=alive && inject_intent;
    wire [1:0] enqueue_intent={1'b0,requeue_intent}+{1'b0,inject_intent};
    wire [CONTEXT_BITS-1:0] injected_context={inject_slot,1'b0,injected[inject_slot][3:0]};
    wire [CONTEXT_BITS-1:0] returned_context=final_leaf ? {result_slot,5'd16} : result_context;
    wire [1:0] enqueue_count={1'b0,requeue}+{1'b0,inject};
    wire [CONTEXT_BITS-1:0] enqueue_first=requeue ? returned_context : injected_context;
    // Private next-job metadata: new leaf/root jobs start at block zero.
    // A continuation snapshots the same increment committed below.
    wire [6:0] enqueue_first_block=requeue && !final_leaf
        ? blocks[result_context]+7'd1 : 7'd0;
    wire [CONTEXT_BITS-1:0] second_write_pointer=queue_write_pointer+1'b1;
    wire queue_overflow=(int'(queue_count)+int'(enqueue_intent))>CONTEXTS;
    wire advance_head=alive && (!queue_head_valid || launch);
    wire fetch_head=advance_head && queue_count!=0;
    assign fault_event=malformed_header || malformed_data || (alive && frame_valid && frame_error)
        || (result_take && !result_legal) || root_mismatch
        || (alive && (queue_overflow || (queue_head_valid && !job_legal)));
    assign error=rst_n && !clear && (failed || fault_event);

    wire [2047:0] page_read,output_read;
    wire [1023:0] digest_read;
    wire [5:0] scan_word=scan_block==0 ? 6'd0 : scan_block[5:0]-6'd1;
    wire [5:0] stage_word=stage_block==0 ? 6'd0 : stage_block[5:0]-6'd1;
    wire [1:0] stage_bank=stage_word[1:0],stage_next_bank=stage_bank+2'd1;
    wire [511:0] payload_first=page_read[stage_bank*512 +:512];
    wire [511:0] payload_second=page_read[stage_next_bank*512 +:512];
    wire [1023:0] root_pair=stage_word[0]
        ? {digest_read[767:512],digest_read[1023:768],digest_read[255:0],digest_read[511:256]}
        : {digest_read[255:0],digest_read[511:256],digest_read[767:512],digest_read[1023:768]};
    wire [1023:0] payload_pair=stage_root ? root_pair : {payload_first,payload_second};

    // All framer consumers below are immediately gated by this worker
    // alive=rst_n && !clear && !failed. Framer CLEAR is clear || failed.
    // Thus unmasked PRIVATE metadata is never consumed during reset/CLEAR;
    // it avoids propagating that same control out and back through framing.
    qwen_model_hash_frame #(.MODEL_TAG(MODEL_TAG),.PRIVATE_OUTPUT_METADATA(1'b1)) framer(
        .clk(clk),.rst_n(rst_n),.clear(clear || failed),
        .in_valid(stage_valid && alive),.in_ready(frame_ready),.root_mode(stage_root),
        .page_index(stage_page),.leaf_index(stage_leaf),.block_index(stage_block),
        .payload_pair(payload_pair),.in_tag(stage_tag),
        .out_valid(frame_valid),.out_ready(sha_ready),.block_data(frame_data),
        .out_last(frame_last),.out_error(frame_error),.out_tag(frame_tag));
    // Private compression seam; every original admission/fault/release guard stays local.
    assign hash_job_valid=frame_valid && !frame_error && alive;
    assign hash_job_block=frame_data;assign hash_job_state=framed_state;assign hash_job_tag=frame_tag;
    assign hash_cancel=clear || failed;
    assign sha_ready=hash_job_ready;assign sha_valid=hash_result_valid;
    assign hash_result_ready=alive;
    assign sha_result=hash_result_state;assign sha_tag=hash_result_tag;assign sha_busy=hash_owner_busy;

    reg output_valid;
    reg [SLOT_BITS-1:0] output_slot;
    reg [7:0] output_beat;
    assign out_valid=alive && !fault_event && output_valid;
    // Diagnostic only: not a data permit, capture enable or retirement signal.
    assign diagnostic_eligible=alive && output_valid;
    assign out_last=output_beat==8'd255;
    assign out_page=page_ids[output_slot];
    wire output_take=out_valid && out_ready;
    wire advance_output=alive && (!output_valid || out_ready);
    wire emit_unmasked=(!output_valid || out_ready)
        && occupied[read_slot] && verified[read_slot] && output_count<9'd256;
    assign emit_intent=alive && emit_unmasked;
    wire io_contention=emit_intent && loading && load_data_valid;
    wire emit=emit_intent && !(loading && load_data_valid && io_prefer_write);
    assign busy=alive && ((|occupied) || loading || stage_valid || frame_valid || sha_busy || output_valid
        || queue_head_valid || queue_count!=0);

    genvar queue_bank;
    generate for(queue_bank=0;queue_bank<2;queue_bank=queue_bank+1) begin:ready_queue
        (* ram_style="block" *) reg [CONTEXT_BITS+6:0] entries [0:CONTEXTS/2-1];
        reg [CONTEXT_BITS+6:0] read_data;
        wire first_write=enqueue_count!=0 && queue_write_pointer[0]==1'(queue_bank);
        wire second_write=enqueue_count==2 && second_write_pointer[0]==1'(queue_bank);
        wire [CONTEXT_BITS-2:0] write_address=first_write
            ? queue_write_pointer[CONTEXT_BITS-1:1] : second_write_pointer[CONTEXT_BITS-1:1];
        always @(posedge clk) begin
            if(alive && (first_write || second_write))
                entries[write_address]<=first_write ? {enqueue_first_block,enqueue_first}
                    : {7'd0,injected_context};
            if(fetch_head) read_data<=entries[queue_read_pointer[CONTEXT_BITS-1:1]];
        end
        assign queue_bank_read[queue_bank]=read_data;
    end endgenerate

    // Four deep, 64-byte-wide banks hold ALL page slots. Port A alternates
    // between loading and verified output; port B reads hash operands. This
    // avoids both three-port RAM inference and shallow per-page RAM waste.
    // No RAM contents are reset, and a filled page cannot be loaded again.
    // Zeroize (analysis/zeroize/DESIGN.md, Z4): the payload RAM holds plaintext weight pages
    // (verified, provisional, refused and consumed). One zero-write pass through port A while the
    // worker is in reset or CLEAR; loads need alive, so the sweep never meets a load. Both read
    // registers are cleared in the same window. Its rst_n is the bank's enable, so this runs on
    // every die flush.
    wire payload_wipe=!rst_n || clear;
    wire payload_sweep_write;
    wire [PAGE_ADDRESS_BITS-1:0] payload_sweep_address;
    qwen_zeroize_sweep #(.DEPTH(SLOTS*256)) payload_sweep(.clk(clk),.wipe(payload_wipe),
        .sweep_write(payload_sweep_write),.sweep_address(payload_sweep_address));
    genvar bank;
    generate for(bank=0;bank<4;bank=bank+1) begin:banks
        wire [511:0] read_data,output_data;
        wire hash_read=launch && !scan_root;
        wire [7:0] hash_row={scan_node[3:0],scan_word[5:2]}
            + (bank==0 && scan_word[1:0]==3 ? 8'd1 : 8'd0);
        wire [PAGE_ADDRESS_BITS-1:0] hash_address=PAGE_ADDRESS_BITS'({scan_slot,hash_row});
        wire [PAGE_ADDRESS_BITS-1:0] io_address=payload_sweep_write ? payload_sweep_address : data_take
            ? PAGE_ADDRESS_BITS'({write_slot,load_beat}) : PAGE_ADDRESS_BITS'({read_slot,output_count[7:0]});
        (* keep_hierarchy="yes" *) qwen_auth_private_payload_ram #(.SLOTS(SLOTS)) payload_ram (
            .clk(clk),.io_enable(data_take || emit || payload_sweep_write),.io_write(data_take || payload_sweep_write),
            .io_address(io_address),.write_data(payload_sweep_write ? 512'b0 : reverse_bytes(load_data[bank*512 +:512])),
            .clear_reads(payload_wipe),
            .hash_read(hash_read),.hash_address(hash_address),
            .output_data(output_data),.read_data(read_data));
        assign page_read[bank*512 +:512]=read_data;
        assign output_read[bank*512 +:512]=output_data;
        (* ram_style=DIGEST_MEMORY_STYLE *) reg [255:0] digests [0:SLOTS*4-1];
        reg [255:0] digest_data;
        wire [1:0] digest_row=scan_word[2:1]+(bank<2 && scan_word[0] ? 2'd1 : 2'd0);
        wire [$clog2(SLOTS*4)-1:0] digest_address=$clog2(SLOTS*4)'({scan_slot,digest_row});
        wire [$clog2(SLOTS*4)-1:0] digest_write=$clog2(SLOTS*4)'({result_slot,result_node[3:2]});
        always @(posedge clk) begin
            if(result_take && result_legal && !result_root && result_final && result_node[1:0]==2'(bank))
                digests[digest_write]<=sha_result;
            if(launch && scan_root) digest_data<=digests[digest_address];
        end
        assign digest_read[bank*256 +:256]=digest_data;
    end
    for(bank=0;bank<4;bank=bank+1) begin:output_bytes
        assign out_data[bank*512 +:512]=reverse_bytes(output_read[bank*512 +:512]);
    end endgenerate

    integer i;
    always @(posedge clk) begin
        if(!rst_n || clear) failed<=0;
        else if(fault_event) failed<=1;
        if(!alive) begin
            occupied<=0;filled<=0;verified<=0;loading<=0;
            write_slot<=0;read_slot<=0;inject_slot<=0;load_beat<=0;
            inflight<=0;complete<=0;stage_valid<=0;output_valid<=0;output_count<=0;
            root_lookup_valid<=0;root_commit_valid<=0;root_relay_valid<=0;
            queue_head_valid<=0;queue_head_bank<=0;queue_read_pointer<=0;queue_write_pointer<=0;queue_count<=0;
            for(i=0;i<CONTEXTS;i=i+1) blocks[i]<=0;
            for(i=0;i<SLOTS;i=i+1) injected[i]<=0;
        end else begin
            root_lookup_valid<=load_take;
            root_commit_valid<=root_lookup_valid;
            root_commit_slot<=root_lookup_slot;
            root_relay_valid<=root_commit_valid;
            root_relay_slot<=root_commit_slot;
            if(root_relay_valid) expected_roots[root_relay_slot]<=root_lookup_data;
            if(load_take) begin
                occupied[write_slot]<=1;filled[write_slot]<=0;verified[write_slot]<=0;
                root_lookup_slot<=write_slot;
                loading<=1;load_beat<=0;injected[write_slot]<=0;
                for(i=0;i<17;i=i+1) begin
                    blocks[32*write_slot+i]<=0;inflight[32*write_slot+i]<=0;complete[32*write_slot+i]<=0;
                end
            end
            if(data_take) begin
                load_beat<=load_beat+1'b1;
                if(load_beat==8'd255) begin
                    filled[write_slot]<=1;loading<=0;write_slot<=next_slot(write_slot);
                end
            end
            if(inject) begin
                injected[inject_slot]<=injected[inject_slot]+1'b1;
                if(injected[inject_slot]==15) inject_slot<=next_slot(inject_slot);
            end else inject_slot<=next_slot(inject_slot);
            queue_count<=queue_count+(CONTEXT_BITS+1)'(enqueue_count)-(CONTEXT_BITS+1)'(fetch_head);
            queue_write_pointer<=queue_write_pointer+CONTEXT_BITS'(enqueue_count);
            if(advance_head) queue_head_valid<=fetch_head;
            if(fetch_head) begin
                queue_head_bank<=queue_read_pointer[0];queue_read_pointer<=queue_read_pointer+1'b1;
            end
            if(advance_stage) begin
                stage_valid<=eligible;
                if(launch) begin
                    stage_root<=scan_root;stage_leaf<=scan_root ? 4'b0 : scan_node[3:0];
                    stage_page<=page_ids[scan_slot];stage_block<=scan_block;
                    stage_tag<={{(16-CONTEXT_BITS){1'b0}},scan_context};
                    stage_state<=scan_block==0 ? IV : chain[scan_context];
                    inflight[scan_context]<=1;
                end
            end
            if(frame_take) framed_state<=stage_state;
            if(result_take) begin
                chain[result_context]<=sha_result;inflight[result_context]<=0;
                if(result_final) begin
                    complete[result_context]<=1;
                    if(result_root) verified[result_slot]<=1;
                end else blocks[result_context]<=blocks[result_context]+1'b1;
            end
            if(advance_output) begin
                output_valid<=emit;
                if(emit) begin
                    output_slot<=read_slot;output_beat<=output_count[7:0];output_count<=output_count+1'b1;
                end
            end
            if(output_take && out_last) begin
                occupied[output_slot]<=0;filled[output_slot]<=0;verified[output_slot]<=0;
                read_slot<=next_slot(read_slot);output_count<=0;
            end
        end
    end
endmodule

// Fixed private verifier storage; this is not an application-accessible port.
// A filled slot is never loaded again while either read port can consume it.
(* keep_hierarchy="yes" *) module qwen_auth_private_payload_ram #(
    parameter integer SLOTS=8,
    parameter integer ADDRESS_BITS=$clog2(SLOTS*256)
) (
    input wire clk,io_enable,io_write,hash_read,clear_reads,
    input wire [ADDRESS_BITS-1:0] io_address,hash_address,
    input wire [511:0] write_data,
    output reg [511:0] output_data,read_data
);
    (* ram_style="ultra" *) reg [511:0] memory [0:SLOTS*256-1];
    always @(posedge clk) begin
        if(io_enable && io_write) memory[io_address]<=write_data;
        if(clear_reads) output_data<=512'b0;
        else if(io_enable && !io_write) output_data<=memory[io_address];
    end
    always @(posedge clk) begin
        if(clear_reads) read_data<=512'b0;
        else if(hash_read) read_data<=memory[hash_address];
    end
endmodule
