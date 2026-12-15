// Private verifier for a 4 KiB plaintext page, standard SHA3-256.
// Keccak lanes are indexed x+5*y, first byte at bits 7:0.
module w4_round #(parameter integer INDEX=0) (
    input wire [1599:0] a, input wire second, output wire [1599:0] y
);
    localparam [1535:0] RC = {
        64'h8000000080008008,64'h0000000080000001,64'h8000000000008080,64'h8000000080008081,
        64'h800000008000000a,64'h000000000000800a,64'h8000000000000080,64'h8000000000008002,
        64'h8000000000008003,64'h8000000000008089,64'h800000000000008b,64'h000000008000808b,
        64'h000000008000000a,64'h0000000080008009,64'h0000000000000088,64'h000000000000008a,
        64'h8000000000008009,64'h8000000080008081,64'h0000000080000001,64'h000000000000808b,
        64'h8000000080008000,64'h800000000000808a,64'h0000000000008082,64'h0000000000000001};
    localparam [149:0] ROT = {
        6'd14,6'd56,6'd61,6'd2,6'd18,
        6'd8,6'd21,6'd15,6'd45,6'd41,
        6'd39,6'd25,6'd43,6'd10,6'd3,
        6'd20,6'd55,6'd6,6'd44,6'd36,
        6'd27,6'd28,6'd62,6'd1,6'd0};
    wire [63:0] rc=second ? RC[64*(INDEX+12)+:64] : RC[64*INDEX+:64];
    wire [63:0] c[0:4], d[0:4], b[0:24];
    for(genvar x=0;x<5;x++) begin : column
        assign c[x]=a[64*x+:64]^a[64*(x+5)+:64]^a[64*(x+10)+:64]^
                    a[64*(x+15)+:64]^a[64*(x+20)+:64];
        assign d[x]=c[(x+4)%5]^{c[(x+1)%5][62:0],c[(x+1)%5][63]};
        for(genvar j=0;j<5;j++) begin : row
            localparam integer K=x+5*j;
            localparam integer R=32'(ROT[6*K+:6]);
            wire [63:0] v=a[64*K+:64]^d[x];
            assign b[j+5*((2*x+3*j)%5)]=(v<<R)|(v>>((64-R)%64));
            assign y[64*K+:64]=b[K]^(~b[(x+1)%5+5*j]&b[(x+2)%5+5*j])^(K==0 ? rc : 64'd0);
        end
    end
endmodule

// 13 independent streaming SHA3 contexts. Each visit reads two 64-byte
// words from a private port of the GCM quarantine, never from external RAM.
// The caller retains each entry until authenticated release AND consumption.
module w4_digest #(parameter int PAGE_BITS=5) (
    input wire clk, live,
    input wire page_done,                 // tag-verified last word written
    output wire [PAGE_BITS+5:0] check_addr, input wire [511:0] check_word,
    output wire [11:0] expect_index, input wire [255:0] approved,
    output wire grant, output wire fault
);
    reg [11:0] received, launched, retired;
    reg [3:0] slot;
    reg phase, failed;
    reg [5:0] visit[0:12];
    reg [11:0] number[0:12];
    reg [1023:0] previous[0:12];
    reg [511:0] first;
    wire [5:0] step=visit[slot];
    wire finishing=step==33;
    wire allocate=step==0 || finishing;
    wire [PAGE_BITS-1:0] current=allocate ? launched[PAGE_BITS-1:0] : number[slot][PAGE_BITS-1:0];
    assign check_addr={current,allocate ? 5'd0 : step[4:0],phase};
    assign expect_index=retired;

    // 17 64-bit limbs per rate block, 16 limbs per visit.
    // Visits 0 and 17 only save the pair. Each other payload visit
    // consumes a suffix of the previous pair and a prefix of this pair.
    // After 30 absorptions 16 bytes remain, then domain 06 and pad bit.
    wire [1023:0] pair={check_word,first};
    wire [1023:0] prior=previous[slot];
    wire [3:0] offset=step>=18 ? 4'(step-18) : 4'(step-1);
    wire [2047:0] joined={pair,prior};
    wire [1087:0] block_data=step==32 ? {8'h80,944'd0,8'h06,prior[1023:896]} :
                                          joined[64*offset+:1088];
    // Even clocks launch the second twelve rounds. The input register
    // makes the two passes use opposite phases of the same 12 round cells.
    reg [1599:0] pipe[0:12];
    reg [12:0] bypass;
    wire [1599:0] feedback=pipe[11];
    wire [1599:0] input_state=!phase || step==17 ? feedback :
                              allocate ? 1600'd0 : feedback^{512'd0,block_data};
    wire bubble=phase ? (allocate || step==17) : bypass[11];
    for(genvar r=0;r<12;r++) begin : round
        wire [1599:0] state_in;
        wire skip;
        if(r==0) begin : head
            assign state_in=pipe[12];
            assign skip=bypass[12];
        end else begin : next_round
            assign state_in=pipe[r-1];
            assign skip=bypass[r-1];
        end
        wire [1599:0] result;
        w4_round #(.INDEX(r)) f(.a(state_in),.second(phase!=1'(r%2)),.y(result));
        always @(posedge clk) begin
            pipe[r]<=!live ? '0 : skip ? state_in : result;
            bypass[r]<=!live || skip;
        end
    end
    // Only the expected, oldest page can advance the consumer's frontier.
    wire invalid=step>33 || retired>launched || launched>received ||
                 (page_done && received>=3609) ||
                 (phase && finishing && (retired>=launched || number[slot]!=retired ||
                                          feedback[255:0]!=approved || bypass[11]));
    assign fault=failed || (live && invalid);
    assign grant=live && phase && finishing && !fault;
    always @(posedge clk) begin
        if(!live) begin
            pipe[12]<=0; bypass[12]<=1;
            first<=0; phase<=0; slot<=0; failed<=0;
            received<=0; launched<=0; retired<=0;
            for(integer i=0;i<13;i++) begin
                visit[i]<=0; number[i]<=0; previous[i]<=0;
            end
        end else begin
            // Register absorption separately so the word selector does not
            // share a timing path with round zero. No extra visits.
            pipe[12]<=input_state; bypass[12]<=bubble;
            if(invalid) failed<=1;
            if(page_done) received<=received+1'b1;
            if(grant) retired<=retired+1'b1;
            phase<=!phase;
            if(!phase) first<=check_word;
            else begin
                slot<=slot==12 ? 0 : slot+1'b1;
                previous[slot]<=pair;
                if(allocate) begin
                    if(launched<received) begin
                        visit[slot]<=1;
                        number[slot]<=launched;
                        launched<=launched+1'b1;
                    end else visit[slot]<=0;
                end else visit[slot]<=step+1'b1;
            end
        end
    end
endmodule
