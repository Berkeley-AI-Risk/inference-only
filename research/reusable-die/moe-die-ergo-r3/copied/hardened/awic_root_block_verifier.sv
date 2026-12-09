// PRIVATE component prototype, not connected to the released Qwen machine.
// Authenticate a retained block of page roots BEFORE publishing any root.
// All geometry/model parameters are fabrication/elaboration-time constants.
// expected_digest is from a trusted immutable table, NEVER from the host/HBM.
// The SHA seam is an internal compression service, not an application API.
// Its owner must reset/CLEAR this controller and compression queue together.
// BUFFERED (candidate): the block is taken from the memory port at the port's pace
// into the retained SRAM, and hashed from that SRAM afterwards, one compression
// at a time. The port is no longer held for the length of the hash. Nothing is
// readable before the whole block has been hashed and its digest has matched.
// SRAM backend: paired 256-bit roots, clocked write and clocked read, no reset
// of payload. Replace the memory with a macro wrapper preserving this contract.
//
// FAULT HARDENING (the design review, from frozen k3-lka1-z2s sha256
// bdfe5619d9a91b8e060f7b747c47fbdc4b08f2221dd6cf6ef3cc9623229c7094). Ports, cycle timing and every
// fault-free output are unchanged. Changes (README "awic_root_block_verifier"):
//  W1 State codes from the extended Hamming [8,4,4] code: every pair of states, VERIFIED included, is at
//     distance >= 4, and any other code is illegal and is a fault (state_illegal).
//  W2 Hash-done token `hashed`: written HASHED only by the final (padding) compression response, and only
//     when an independent response counter shows that header, every payload pair and padding were hashed.
//  W3 Second digest decision `digest_ok`: a separate equality on complemented operands in the same clock;
//     it alone writes the 8-bit token `ok`. A glitch on bad_digest or fault leaves VERIFIED without `ok`.
//  W4 State/token agreement: VERIFIED <=> (ok==OK && hashed==HASHED); any other token value is a fault.
//     `verified` (and so read_ready/root_valid) requires both tokens.
//  W5 Retained-SRAM check word per pair: the pair's own index and one even parity bit per 64-bit lane,
//     written with the pair and read with it. Each published root is checked against the index that was
//     actually requested (pub_index, latched on the read take, apart from read_half and the SRAM read enable) in the clock it is shown; a
//     mismatch is a fault in that clock, so the root is not shown (root_valid needs !fault).
//  W6 Reply flag kept twice (`reply_valid`, `reply_valid_b`), written identically. They must agree; a
//     disagreement is a fault in that clock, and root_valid needs both. Without it, one upset of
//     reply_valid in VERIFIED showed a root that no read had asked for (found by the formal P_root check).
//  W7 A reply is set only for a read taken in state VERIFIED (`reply_take`). Without it, a glitch on
//     `verified` (= read_ready) in the last hashing clock took a read with no range check, and its root
//     was shown once the block verified (found by the formal P_root check).
//  W8 `selected_block` and `root_count` are kept with complemented copies, written together; any
//     disagreement is a fault (`bad_geometry`). Without it, one upset of a high bit of root_count let an
//     out-of-range read index through the range check, and the truncated SRAM address showed another
//     index's root under it (found by the formal P_root check).
//  W9 `fill_index` is kept with a complemented copy `fill_index_n`; any disagreement is a fault
//     (`bad_fill`). Without it, one upset that lowered fill_index after a pair was hashed let the port
//     write new, unhashed data over that pair, and its roots were shown (found by the formal P_root check).
module awic_root_block_verifier #(
    parameter integer PAGES=134705,
    parameter integer ROOTS_PER_BLOCK=1024,
    parameter [255:0] MODEL_TAG=256'hba16880c7270f2e98e093701931864d0eeda588ce2be0d7f698d4a2d77d82f3f
) (
    input wire clk,rst_n,clear,
    input wire load_valid,output wire load_ready,
    input wire [31:0] load_block,input wire [255:0] expected_digest,
    input wire data_valid,output wire data_ready,
    input wire [511:0] data,input wire data_last,
    output wire verified,busy,error,
    input wire read_valid,output wire read_ready,input wire [31:0] read_index,
    output wire root_valid,output wire [255:0] root_data,
    output wire [31:0] root_block,
    output wire sha_request_valid,input wire sha_request_ready,
    output wire [511:0] sha_block,output wire [255:0] sha_initial,
    output wire [15:0] sha_tag,
    input wire sha_response_valid,output wire sha_response_ready,
    input wire [255:0] sha_digest,input wire [15:0] sha_response_tag
);
    localparam integer PAIRS=ROOTS_PER_BLOCK/2;
    localparam integer ADDRESS_BITS=PAIRS>1 ? $clog2(PAIRS) : 1;
    localparam integer BLOCKS=(PAGES+ROOTS_PER_BLOCK-1)/ROOTS_PER_BLOCK;
    localparam [63:0] MESSAGE_BITS=64'(64+ROOTS_PER_BLOCK*32)*64'd8;
    localparam [255:0] IV=256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    // W1: extended Hamming [8,4,4] codewords; minimum pairwise distance 4.
    localparam [7:0] IDLE=8'h00,HEADER=8'h1E,WAIT_HEADER=8'h2D,PAYLOAD=8'h33,
        WAIT_PAYLOAD=8'h4B,PADDING=8'h55,WAIT_PADDING=8'h66,VERIFIED=8'hB4,FAILED=8'hFF;
    // W2/W3: token values of weight 4 (distance >= 4 from zero and from each other).
    localparam [7:0] OK=8'hA5,HASHED=8'h5A;
    initial begin
        if(PAGES<1 || ROOTS_PER_BLOCK<2 || ROOTS_PER_BLOCK>4096 ||
           (ROOTS_PER_BLOCK & (ROOTS_PER_BLOCK-1))!=0)
            $fatal(1,"Invalid static root-block geometry");
    end
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) reg [7:0] state;
    reg [31:0] selected_block,root_count;
    (* keep = "true", dont_touch = "true" *) reg [31:0] selected_block_n,root_count_n;   // W8
    reg [255:0] expected,chain;
    reg [15:0] pair_index,fill_index;
    (* keep = "true", dont_touch = "true" *) reg [15:0] fill_index_n;   // W9
    reg hash_word_valid;
    reg [511:0] retained [0:PAIRS-1];
    reg [511:0] read_word;
    reg read_half;
    (* keep = "true", dont_touch = "true" *) reg reply_valid,reply_valid_b;   // W6
    // W2/W3 tokens and the independent response count.
    (* keep = "true", dont_touch = "true" *) reg [7:0] ok,hashed;
    reg [15:0] responses;
    // W5: per-pair check word {pair index, lane parity}, its read register and the requested index.
    reg [ADDRESS_BITS+7:0] retained_check [0:PAIRS-1];
    reg [ADDRESS_BITS+7:0] read_check;
    reg [ADDRESS_BITS:0] pub_index;
    function automatic [7:0] lane_parity(input [511:0] w);
        integer i;
        begin for(i=0;i<8;i=i+1) lane_parity[i]=^w[64*i +:64]; end
    endfunction
    wire alive=rst_n && !clear;
    assign load_ready=alive && (state==IDLE || state==VERIFIED);
    wire load_take=load_valid && load_ready;
    wire response_expected=state==WAIT_HEADER || state==WAIT_PAYLOAD || state==WAIT_PADDING;
    wire [15:0] expected_tag=state==WAIT_HEADER ? 16'd0 :
        state==WAIT_PADDING ? 16'(PAIRS+1) : pair_index+16'd1;
    assign sha_response_ready=alive;
    wire filling=state==HEADER || state==WAIT_HEADER || state==PAYLOAD || state==WAIT_PAYLOAD;
    assign data_ready=alive && filling && fill_index<16'(PAIRS);
    wire data_take=data_valid && data_ready;
    wire bad_load=load_take && load_block>=32'(BLOCKS);
    wire bad_last=data_take && (data_last!=(fill_index==16'(PAIRS-1)));
    wire bad_read=state==VERIFIED && !load_valid && read_valid && read_index>=root_count;
    wire bad_response=sha_response_valid && state!=FAILED &&
        (!response_expected || sha_response_tag!=expected_tag);
    wire bad_digest=state==WAIT_PADDING && sha_response_valid && sha_digest!=expected;
    // W1
    wire state_illegal=!(state==IDLE || state==HEADER || state==WAIT_HEADER || state==PAYLOAD ||
        state==WAIT_PAYLOAD || state==PADDING || state==WAIT_PADDING || state==VERIFIED || state==FAILED);
    // W3: the second decision. Keep it separate from bad_digest in synthesis (keep / dont_touch).
    (* keep *) wire digest_ok=(~sha_digest)==(~expected);
    // W2: the padding response completes the hash only after header and every payload pair returned.
    (* keep *) wire hash_complete=responses==16'(PAIRS+1) && fill_index==16'(PAIRS) &&
        pair_index==16'(PAIRS-1);
    // W4
    wire tokens_set=ok==OK && hashed==HASHED;
    wire bad_token=((state==VERIFIED)!=tokens_set) || (ok!=8'h00 && ok!=OK) ||
        (hashed!=8'h00 && hashed!=HASHED);
    // W5: checked in the clock the root is shown.
    wire bad_store=state==VERIFIED && reply_valid &&
        (read_check!={pub_index[ADDRESS_BITS:1],lane_parity(read_word)} || read_half!=pub_index[0]);
    wire bad_reply=reply_valid!=reply_valid_b;   // W6
    wire bad_fill=fill_index!=~fill_index_n;   // W9
    wire bad_geometry=selected_block!=~selected_block_n || root_count!=~root_count_n;   // W8
    wire fault=bad_load || bad_last || bad_read || bad_response || bad_digest ||
        state_illegal || bad_token || bad_store || bad_reply || bad_geometry || bad_fill;
    assign error=alive && (state==FAILED || fault);
    assign verified=alive && state==VERIFIED && tokens_set && !fault && !load_valid;
    assign busy=alive && state!=IDLE && state!=VERIFIED && state!=FAILED;
    assign read_ready=verified;
    wire read_take=read_valid && read_ready;
    wire reply_take=read_take && !bad_read && state==VERIFIED;   // W7
    assign root_valid=verified && reply_valid && reply_valid_b;   // W6
    assign root_data=root_valid ? (read_half ? read_word[255:0] : read_word[511:256]) : 256'b0;
    assign root_block=root_valid ? selected_block : 32'b0;

    // A distinct 16-byte domain, model ID, 64-bit BE block index, 32-bit BE
    // valid-root count and geometry make exactly one SHA header block.
    wire [511:0] header={128'h415749432d524f4f54532d7631000000,MODEL_TAG,
        32'b0,selected_block,root_count,32'(ROOTS_PER_BLOCK)};
    assign sha_request_valid=alive && (state==HEADER || state==PADDING ||
        (state==PAYLOAD && hash_word_valid));
    assign sha_block=state==HEADER ? header : state==PADDING ?
        {8'h80,440'b0,MESSAGE_BITS} : read_word;
    assign sha_initial=state==HEADER ? IV : chain;
    assign sha_tag=state==HEADER ? 16'b0 : state==PADDING ? 16'(PAIRS+1) : pair_index+16'd1;
    // Only the retained, hashed copy is read. No external-memory reread.
    // The word for the next compression is read from the SRAM while the previous
    // compression is out, so hashing from the SRAM adds no clock per compression.
    wire request_take=sha_request_valid && sha_request_ready;
    wire [15:0] want_index=state==WAIT_PAYLOAD ? pair_index+16'd1 : pair_index;
    wire hash_read=alive && (state==WAIT_HEADER || state==PAYLOAD || state==WAIT_PAYLOAD) &&
        !hash_word_valid && !(state==PAYLOAD && request_take) && want_index<fill_index;
    // One synchronous read port: the address is selected first and the SRAM is read once.
    wire publish_read=read_take && !bad_read;
    wire [ADDRESS_BITS-1:0] ram_read_index=hash_read ? ADDRESS_BITS'(want_index) : ADDRESS_BITS'(read_index>>1);
    always @(posedge clk) begin
        if(data_take) begin
            retained[ADDRESS_BITS'(fill_index)]<=data;
            retained_check[ADDRESS_BITS'(fill_index)]<={ADDRESS_BITS'(fill_index),lane_parity(data)};
        end
        if(hash_read || publish_read) begin
            read_word<=retained[ram_read_index];
            read_check<=retained_check[ram_read_index];
        end
        if(!hash_read && publish_read) read_half<=read_index[0];
        // Latched on the take itself (not publish_read), so a fault on the read-enable path that
        // leaves read_word stale is seen as an index mismatch when the root is shown.
        if(read_take) pub_index<=(ADDRESS_BITS+1)'(read_index);
    end
    always @(posedge clk) begin
        if(!rst_n || clear) begin
            state<=IDLE;selected_block<=0;root_count<=0;pair_index<=0;
            selected_block_n<='1;root_count_n<='1;   // W8
            expected<=0;chain<=IV;reply_valid<=0;reply_valid_b<=0;fill_index<=0;fill_index_n<='1;hash_word_valid<=0;
            ok<=0;hashed<=0;responses<=0;
        end else begin
            reply_valid<=reply_take; reply_valid_b<=reply_take;   // W6, W7
            if(fault) begin state<=FAILED;reply_valid<=0;reply_valid_b<=0;ok<=0;hashed<=0;end
            else if(load_take) begin
                selected_block<=load_block;expected<=expected_digest;pair_index<=0;
                root_count<=load_block==32'(BLOCKS-1) ?
                    32'(PAGES-(BLOCKS-1)*ROOTS_PER_BLOCK) : 32'(ROOTS_PER_BLOCK);
                selected_block_n<=~load_block;root_count_n<=~(load_block==32'(BLOCKS-1) ?
                    32'(PAGES-(BLOCKS-1)*ROOTS_PER_BLOCK) : 32'(ROOTS_PER_BLOCK));   // W8
                state<=HEADER;reply_valid<=0;reply_valid_b<=0;fill_index<=0;fill_index_n<='1;hash_word_valid<=0;
                ok<=0;hashed<=0;responses<=0;
            end else begin
            if(data_take) begin fill_index<=fill_index+1'b1; fill_index_n<=fill_index_n-1'b1; end   // W9
            if(hash_read) hash_word_valid<=1;
            else if(state==PAYLOAD && request_take) hash_word_valid<=0;
            if(sha_response_valid) responses<=responses+1'b1;
            case(state)
                HEADER:if(sha_request_valid && sha_request_ready)state<=WAIT_HEADER;
                WAIT_HEADER:if(sha_response_valid)begin chain<=sha_digest;state<=PAYLOAD;end
                PAYLOAD:if(request_take)state<=WAIT_PAYLOAD;
                WAIT_PAYLOAD:if(sha_response_valid)begin
                    chain<=sha_digest;
                    if(pair_index==16'(PAIRS-1))state<=PADDING;
                    else begin pair_index<=pair_index+1'b1;state<=PAYLOAD;end
                end
                PADDING:if(sha_request_valid && sha_request_ready)state<=WAIT_PADDING;
                WAIT_PADDING:if(sha_response_valid)begin
                    state<=VERIFIED;
                    ok<=digest_ok ? OK : 8'h00;
                    hashed<=hash_complete ? HASHED : 8'h00;
                end
                default: ;
            endcase
            end
        end
    end
endmodule
