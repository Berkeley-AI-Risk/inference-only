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
    localparam [3:0] IDLE=0,HEADER=1,WAIT_HEADER=2,PAYLOAD=3,
        WAIT_PAYLOAD=4,PADDING=5,WAIT_PADDING=6,VERIFIED=7,FAILED=8;
    initial begin
        if(PAGES<1 || ROOTS_PER_BLOCK<2 || ROOTS_PER_BLOCK>4096 ||
           (ROOTS_PER_BLOCK & (ROOTS_PER_BLOCK-1))!=0)
            $fatal(1,"Invalid static root-block geometry");
    end
    reg [3:0] state;
    reg [31:0] selected_block,root_count;
    reg [255:0] expected,chain;
    reg [15:0] pair_index,fill_index;
    reg hash_word_valid;
    reg [511:0] retained [0:PAIRS-1];
    reg [511:0] read_word;
    reg read_half,reply_valid;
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
    wire fault=bad_load || bad_last || bad_read || bad_response || bad_digest;
    assign error=alive && (state==FAILED || fault);
    assign verified=alive && state==VERIFIED && !fault && !load_valid;
    assign busy=alive && state!=IDLE && state!=VERIFIED && state!=FAILED;
    assign read_ready=verified;
    wire read_take=read_valid && read_ready;
    assign root_valid=verified && reply_valid;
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
    // (Two read statements with different addresses do not map to a block RAM or to an
    // SRAM macro; Vivado built the 512 x 512 store from LUT RAM, 2026-11-29.) Same values
    // under the same conditions as the two-statement form.
    wire publish_read=read_take && !bad_read;
    wire [ADDRESS_BITS-1:0] ram_read_index=hash_read ? ADDRESS_BITS'(want_index) : ADDRESS_BITS'(read_index>>1);
    always @(posedge clk) begin
        if(data_take) retained[ADDRESS_BITS'(fill_index)]<=data;
        if(hash_read || publish_read) read_word<=retained[ram_read_index];
        if(!hash_read && publish_read) read_half<=read_index[0];
    end
    always @(posedge clk) begin
        if(!rst_n || clear) begin
            state<=IDLE;selected_block<=0;root_count<=0;pair_index<=0;
            expected<=0;chain<=IV;reply_valid<=0;fill_index<=0;hash_word_valid<=0;
        end else begin
            reply_valid<=read_take && !bad_read;
            if(fault) begin state<=FAILED;reply_valid<=0;end
            else if(load_take) begin
                selected_block<=load_block;expected<=expected_digest;pair_index<=0;
                root_count<=load_block==32'(BLOCKS-1) ?
                    32'(PAGES-(BLOCKS-1)*ROOTS_PER_BLOCK) : 32'(ROOTS_PER_BLOCK);
                state<=HEADER;reply_valid<=0;fill_index<=0;hash_word_valid<=0;
            end else begin
            if(data_take) fill_index<=fill_index+1'b1;
            if(hash_read) hash_word_valid<=1;
            else if(state==PAYLOAD && request_take) hash_word_valid<=0;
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
                WAIT_PADDING:if(sha_response_valid)state<=VERIFIED;
                default: ;
            endcase
            end
        end
    end
endmodule
