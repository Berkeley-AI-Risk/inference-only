// Package-only key ladder, never host-programmable. All static credential
// buses use MSB-first AES notation. The 256-bit sample is low byte first.
// One KMAC256 invocation per ordered pair. Diagonal slots serve local KV.
module w4_keys(
    input wire clk,por_n,purge,
    input wire sealed,debug_closed,epoch_ok,health_ok,sample_valid,
    input wire [255:0] sample,master,authority,
    input wire [127:0] device_id,
    input wire [1023:0] pages,
    input wire [31:0] session,
    output wire take,ready,fault,
    output wire [4095:0] traffic,
    output wire [1023:0] installed_pages,
    output wire [255:0] grant_key,
    output wire [127:0] card_id
);
    function automatic [255:0] rev(input [255:0] a);
        integer j;
        for(j=0;j<32;j=j+1) rev[8*j+:8]=a[248-8*j+:8];
    endfunction
    // Refuse these public fixture prefixes in ANY static slot. Avoid
    // embedding usable demo keys even in the denylist.
    function automatic unacceptable(input [255:0] k);
        case(k[255:192])
            64'h42a0a2d37de957f5,64'h6ab19cb639e0f6fe,64'h3f27b99024979512,
            64'h9762779d76fee4d6,64'h28d5a2569062b9c6,64'h9c6442c93c804801,
            64'h0b86330fc763853d: unacceptable=1;
            default: unacceptable=!(|k) || (&k);
        endcase
    endfunction
    wire [1535:0] fixed_keys={master,authority,pages};
    function automatic invalid_slots(input [1535:0] slots);
        integer i,j;
        begin
            invalid_slots=0;
            for(i=0;i<6;i=i+1) begin
                if(unacceptable(slots[256*i+:256])) invalid_slots=1;
                for(j=0;j<i;j=j+1)
                    if(slots[256*i+:256]==slots[256*j+:256]) invalid_slots=1;
            end
        end
    endfunction
    reg [1535:0] latched;
    reg [127:0] id;
    reg [31:0] epoch;
    reg [255:0] seed;
    reg [4095:0] material;
    reg [1599:0] sponge;
    reg [4:0] round;
    reg [1:0] block_id;
    reg [3:0] slot;
    reg have_last,failed,running,complete;
    reg [63:0] last;
    wire [63:0] fingerprint=sample[63:0]^sample[127:64]^sample[191:128]^sample[255:192];
    wire static_bad=!sealed || !debug_closed || !epoch_ok || !health_ok ||
                    session[31:16]==0 || session[15:0]==0 || invalid_slots(fixed_keys) ||
                    device_id==0 || &device_id || device_id==128'h513533332d57342d44454d4f00000001;
    wire changed=(running || complete) &&
                 (session!=epoch || id!=device_id || latched!=fixed_keys);
    wire waiting=!running && !complete && !failed && !static_bad && por_n;
    assign take=waiting && !purge;
    wire bad_sample=waiting && sample_valid &&
                   (sample==0 || &sample || (have_last && last==fingerprint));
    assign fault=por_n && (failed || static_bad || changed);
    assign ready=por_n && complete && !fault;
    assign traffic=ready ? material : 0;
    assign installed_pages=ready ? latched[1023:0] : 0;
    assign grant_key=ready ? latched[1279:1024] : 0;
    assign card_id=ready ? id : 0;

    // KMAC256(K, "W4K1" || slot || LE32(session) || LE128(card) ||
    // sample, 256, ""). Three rate blocks. State byte zero is the LSB.
    localparam [1599:0] FIRST={1520'b0,80'h000143414d4b20018801};
    wire [1599:0] second_block={1304'b0,rev(latched[1535:1280]),40'h0001028801};
    wire [1599:0] final_block={512'b0,8'h80,592'b0,8'h04,24'h020001,
                               seed,id,epoch,4'b0,slot,32'h314b3457};
    // Reuse the existing combinational Keccak round, removing its fixed
    // round-zero iota before applying the current round constant.
    localparam [1535:0] RC = {
        64'h8000000080008008,64'h0000000080000001,64'h8000000000008080,64'h8000000080008081,
        64'h800000008000000a,64'h000000000000800a,64'h8000000000000080,64'h8000000000008002,
        64'h8000000000008003,64'h8000000000008089,64'h800000000000008b,64'h000000008000808b,
        64'h000000008000000a,64'h0000000080008009,64'h0000000000000088,64'h000000000000008a,
        64'h8000000000008009,64'h8000000080008081,64'h0000000080000001,64'h000000000000808b,
        64'h8000000080008000,64'h800000000000808a,64'h0000000000008082,64'h0000000000000001};
    wire [1599:0] transformed;
    w4_round #(.INDEX(0)) step(.a(sponge),.second(1'b0),.y(transformed));
    wire [1599:0] next_state=transformed^{1536'b0,RC[64*round+:64]}^1600'b1;
    wire [255:0] derived=rev(next_state[255:0]);
    wire reject_key=running && round==23 && block_id==2 && unacceptable(derived);
    // Keep only the repetition monitor and a terminal fault through
    // ordinary clears. A fresh physical sample is needed for each grant.
    always @(posedge clk) begin
        if(!por_n) begin have_last<=0;last<=0;failed<=0;end
        else begin
            if(fault || reject_key || (take && bad_sample)) failed<=1;
            if(take && sample_valid && !bad_sample) begin
                have_last<=1;last<=fingerprint;
            end
        end
        if(!por_n || purge || fault || reject_key || (take && bad_sample)) begin
            running<=0;complete<=0;latched<=0;seed<=0;epoch<=0;id<=0;
            sponge<=0;slot<=0;round<=0;block_id<=0;material<=0;
        end else if(take && sample_valid) begin
            running<=1;latched<=fixed_keys;seed<=sample;epoch<=session;id<=device_id;
            sponge<=FIRST;
        end else if(running) begin
            if(round!=23) begin round<=round+1'b1;sponge<=next_state;end
            else begin
                round<=0;
                if(block_id==0) begin
                    block_id<=1;sponge<=next_state^second_block;
                end else if(block_id==1) begin
                    block_id<=2;sponge<=next_state^final_block;
                end else begin
                    material[256*slot+:256]<=derived;
                    block_id<=0;
                    if(slot==15) begin
                        complete<=1;running<=0;seed<=0;sponge<=0;
                    end else begin slot<=slot+1'b1;sponge<=FIRST;end
                end
            end
        end
    end
endmodule
