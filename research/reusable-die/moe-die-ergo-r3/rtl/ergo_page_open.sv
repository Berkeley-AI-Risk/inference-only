// ergo_page_open: the hardened tree's AES-256-GCM weight page opener (qwen_weight_page_open, k3-lka1-z2s-fh r4,
// byte-identical copy in ../copied/hardened/) with ONE change for the Ergo streaming die (revision 2,
// the design team): the page length is a parameter, PAGE_BEATS (the hardened module is fixed at 1,024 beats =
// 64 KiB). The Ergo lanes use 68-beat (4,352 B) pages (revision 3; 34 beats until revision 3 C1). What follows the page length (ergo_page_open.diff is the
// whole difference):
//   * index widths (write/read beat, pipeline index, release count, plain_index): $clog2(PAGE_BEATS) bits;
//   * "last word of the page": index == PAGE_BEATS-1 instead of all ones (34 is not a power of two);
//   * the GHASH length block: PAGE_BEATS*512 bits (was the constant 524,288);
//   * the GCM counter of a word: 2 + 4*index + lane, written without the 10-bit concatenation;
//   * the quarantine store (PRIVATE_VERIFY_BUFFER=0 only): two slots of 2**$clog2(PAGE_BEATS) words.
//   * (revision 3, the design review review M2) the key expansion is iterative: one round key per clock, 13 clocks after the
//     key is taken (the hardened `round_keys <= expand(private_key)` is one 4.7 ns path in flow 2). START_H waits
//     for it, so the opener is page-ready 13 clocks later after each key load; round_keys ends equal to expand().
// MODEL and LAYOUT stay build-time parameters (unlike the memory architecture's hbm_page_open, which made them ports, the memory architecture D2).
// The G1-G4 fault hardening, the state codes, the AAD, the tag decisions and the timing are unchanged. With
// PAGE_BEATS=1024 every expression reduces to the hardened one (sim/tb_open_equiv.cpp runs both side by side).
// One immutable-weight return port. Receives 64 bytes in memory order per beat.
// The standalone arm authenticates ciphertext before decryption. The integrated
// arm writes provisional words only into the dedicated model verifier.
// The plaintext sink is the separately committed model-page verifier.
//
// FAULT HARDENING (the design review, from frozen k3-lka1-z2s sha256
// 8034fdccdcf0f52dc53d8f757c9a04fc637d3191215d509f72ae883b00a5b1be). Ports,
// cycle timing and every fault-free output are unchanged. Changes (README "qwen_weight_page_open"):
//  G1 State codes from the extended Hamming [8,4,4] code (distance >= 4 between every pair, WAIT_LAST
//     included); any other code takes the existing default branch (failed).
//  G2 Tag token `tag_ok`: written only in VERIFY by a SECOND tag comparator on complemented operands.
//     Word 1023 (gate_open) needs WAIT_LAST and the token; WAIT_LAST without the token, or a token value
//     other than zero or TAG_OK, is a latched failure.
//  G3 `failed` is four flops, all set together; any one set means failed, so one upset cannot clear it.
//  G4 Release index check: an independent count of words released for this page must equal the index
//     of the word shown; otherwise the word is not shown and the opener fails. One upset of the pipeline
//     index can no longer make word 1023 look like an earlier word and leave before the tag check.
module ergo_page_open #(
    parameter int PAGE_BEATS=1024,
    parameter logic [255:0] MODEL=256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df,
    parameter logic [255:0] LAYOUT=256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a,
    parameter int unsigned PAGE_COUNT=134705,
    parameter bit PRIVATE_VERIFY_BUFFER=0,
    parameter integer AES_LANES=4
)(
    input logic clk,session_n,
    input logic key_valid, output logic key_ready, input logic [255:0] private_key,
    input logic page_valid, output logic page_ready, input logic [31:0] requested_page,
    input logic [127:0] expected_tag,
    input logic beat_valid, output logic beat_ready, input logic [511:0] ciphertext, input logic beat_last,
    output logic plain_valid,input logic plain_ready,output logic [511:0] plaintext,
    output logic [31:0] plain_page,output logic [$clog2(PAGE_BEATS)-1:0] plain_index,output logic fault
);
    import qwen_aes256_math::*;
    import qwen_gcm_math::*;
    // G1
    typedef enum logic [7:0] {NO_KEY=8'h00, START_H=8'h1E, WAIT_H=8'h2D, POWER2=8'h33, POWER3=8'h4B,
                              POWER4=8'h55, IDLE=8'h66, HEADER=8'h78, BODY=8'h87, VERIFY=8'h99,
                              WAIT_LAST=8'hB4} state_t;
    (* fsm_encoding = "none", keep = "true", dont_touch = "true" *) state_t state;
    // G3
    (* keep = "true", dont_touch = "true" *) logic [3:0] failed_q;
    wire failed=|failed_q;
    // G2
    localparam logic [7:0] TAG_OK=8'hA5;
    (* keep = "true", dont_touch = "true" *) logic [7:0] tag_ok;
    // G4
    localparam int PB=$clog2(PAGE_BEATS);
    localparam logic [PB-1:0] LAST=PB'(PAGE_BEATS-1);
    logic [PB-1:0] release_count;
    logic [1919:0] round_keys;
    // Iterative expansion (revision 3): the key is loaded into the low 256 bits; each clock shifts round_keys up by one
    // round key and puts round key xk (words 4xk .. 4xk + 3 of expand()) below, from the 8 words before it, which
    // are always round_keys[255:0]. After round key 14 the key is at the top: expand()'s layout. xk 0 = not expanding.
    logic [3:0] xk;
    logic [7:0] xrc;
    wire [255:0] xw=round_keys[255:0];
    wire [31:0] xt0=(xk[0]==1'b0) ? (subword({xw[23:0],xw[31:24]}) ^ {xrc,24'd0}) : subword(xw[31:0]);
    wire [31:0] xn0=xw[255:224] ^ xt0;
    wire [31:0] xn1=xw[223:192] ^ xn0;
    wire [31:0] xn2=xw[191:160] ^ xn1;
    wire [31:0] xn3=xw[159:128] ^ xn2;
    logic [127:0] h,h2,h3,h4,acc,tag_mask,tag;
    logic [2:0] header_index;
    logic [31:0] input_page, slot_page[2];
    logic write_slot,read_slot;
    logic [1:0] sealed_slot;
    logic [PB-1:0] write_beat,read_beat;
    wire active=session_n && !failed;
    assign fault=session_n && failed;
    assign key_ready=active && state==NO_KEY;
    assign page_ready=active && state==IDLE && !sealed_slot[write_slot];
    localparam integer FRAGMENT_BITS=128*AES_LANES;
    initial if ((AES_LANES!=1 && AES_LANES!=2 && AES_LANES!=4) ||
                (AES_LANES!=4 && !PRIVATE_VERIFY_BUFFER))
        $fatal(1,"Folded AES lanes require the private verifier and one or two AES lanes");
    logic advance,word_ready;
    assign beat_ready=active && state==BODY && word_ready;
    wire take_page=page_valid && page_ready;
    wire take_beat=beat_valid && beat_ready;
    wire [895:0] padded_aad={184'h4e4449452d494d4d555441424c452d504147452d763100,MODEL,LAYOUT,64'd0,input_page,104'd0};

    function automatic logic [127:0] reverse_bytes(input logic [127:0] value);
        for(int b=0;b<16;b++) reverse_bytes[127-8*b-:8]=value[8*b+:8];
    endfunction

    // One iterative setup engine derives H and each page's tag mask from the
    // same provisioned key. The mask is ready before the last payload beat.
    logic [3:0] setup_round;
    logic [127:0] setup_state;
    wire [127:0] setup_shift=substitute_shift(setup_state);
    wire [127:0] setup_next=(setup_round==14 ? setup_shift : mix(setup_shift)) ^
                             round_keys[1919-128*int'(setup_round)-:128];
    wire [127:0] c0=reverse_bytes(ciphertext[0+:128]);
    wire [127:0] c1=reverse_bytes(ciphertext[128+:128]);
    wire [127:0] c2=reverse_bytes(ciphertext[256+:128]);
    wire [127:0] c3=reverse_bytes(ciphertext[384+:128]);
    wire [127:0] body_hash=mul(acc ^ c0,h4) ^ mul(c1,h3) ^ mul(c2,h2) ^ mul(c3,h);
    wire [127:0] final_hash=mul(acc ^ {64'd792,64'(PAGE_BEATS*512)},h) ^ tag_mask;
    // G2: the second tag decision. Keep separate in synthesis (keep / dont_touch).
    (* keep *) wire tag_match=(~tag)==(~final_hash) && setup_round==0;

    logic [14:0] pipe_valid;
    logic [PB-1:0] pipe_index[15];
    logic [31:0] pipe_page[15];
    logic [1:0] pipe_lane[15];
    logic [FRAGMENT_BITS-1:0] pipe_cipher[15],opened_fragment;
    logic [127:0] aes[15][AES_LANES];
    logic fetch,out_valid;
    logic [PB-1:0] source_beat,out_index;
    logic [31:0] source_page,out_page;
    logic [1:0] first_lane;
    logic [511:0] out_word;
    // The last word remains private until the full ciphertext passes GCM.
    wire gate_open=!PRIVATE_VERIFY_BUFFER || out_index!=LAST || (state==WAIT_LAST && tag_ok==TAG_OK);
    // G2/G4 checks, latched into failed_q on the next edge; a bad index also hides the word now.
    wire token_bad=((state==WAIT_LAST)!=(tag_ok==TAG_OK)) || (tag_ok!=8'h00 && tag_ok!=TAG_OK);
    wire index_bad=PRIVATE_VERIFY_BUFFER && out_valid && out_index!=release_count;
    assign plain_valid=active && out_valid && gate_open && !index_bad;
    assign plain_index=plain_valid ? out_index : '0;
    assign plain_page=plain_valid ? out_page : '0;
    assign plaintext=plain_valid ? out_word : '0;

    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) begin
            state<=NO_KEY; failed_q<=0; tag_ok<=0; release_count<=0; round_keys<='0; xk<=0; xrc<=8'h01; h<=0; h2<=0; h3<=0; h4<=0;
            acc<=0; tag<=0; tag_mask<=0; setup_round<=0; setup_state<=0;
            header_index<=0; input_page<=0; write_slot<=0; read_slot<=0;
            sealed_slot<=0; write_beat<=0; read_beat<=0;
        end else if(!failed) begin
            if(token_bad || index_bad) failed_q<=4'hf;
            if(plain_valid && plain_ready) release_count<=release_count+1'b1;
            if(xk!=0) begin
                round_keys<={round_keys[1791:0],xn0,xn1,xn2,xn3};
                if(xk[0]==1'b0) xrc<=xt(xrc);
                xk<=xk==4'd14 ? 4'd0 : xk+1'b1;
            end
            if(setup_round!=0) begin
                setup_state<=setup_next;
                if(setup_round==14) begin
                    setup_round<=0;
                    if(state==WAIT_H) begin h<=setup_next; state<=POWER2; end
                    else tag_mask<=setup_next;
                end else setup_round<=setup_round+1'b1;
            end
            if(fetch && !PRIVATE_VERIFY_BUFFER) begin
                read_beat<=read_beat==LAST ? '0 : read_beat+1'b1;
                if(read_beat==LAST) begin sealed_slot[read_slot]<=0;read_slot<=!read_slot; end
            end
            case(state)
                NO_KEY: if(key_valid) begin round_keys<={1664'd0,private_key}; xk<=4'd2; xrc<=8'h01; state<=START_H; end
                START_H: if(xk==0) begin setup_state<=round_keys[1919-:128]; setup_round<=1; state<=WAIT_H; end
                WAIT_H: ;
                POWER2: begin h2<=mul(h,h); state<=POWER3; end
                POWER3: begin h3<=mul(h2,h); state<=POWER4; end
                POWER4: begin h4<=mul(h3,h); state<=IDLE; end
                IDLE: if(take_page) begin
                    if(requested_page>=PAGE_COUNT) failed_q<=4'hf;
                    else begin
                        release_count<=0; tag_ok<=0;
                        input_page<=requested_page; tag<=expected_tag;
                        setup_state<={64'd0,requested_page,32'd1} ^ round_keys[1919-:128];
                        setup_round<=1; acc<=0; header_index<=0; write_beat<=0; state<=HEADER;
                    end
                end
                HEADER: begin
                    acc<=mul(acc ^ padded_aad[895-128*int'(header_index)-:128],h);
                    if(header_index==6) state<=BODY;
                    else header_index<=header_index+1'b1;
                end
                BODY: if(take_beat) begin
                    if(beat_last!=(write_beat==LAST)) failed_q<=4'hf;
                    else begin
                        acc<=body_hash; write_beat<=write_beat+1'b1;
                        if(beat_last) state<=VERIFY;
                    end
                end
                VERIFY: begin
                    if(tag!=final_hash || setup_round!=0) failed_q<=4'hf;
                    else if(PRIVATE_VERIFY_BUFFER) begin state<=WAIT_LAST; tag_ok<=tag_match ? TAG_OK : 8'h00; end
                    else begin sealed_slot[write_slot]<=1;write_slot<=!write_slot;state<=IDLE; end
                end
                WAIT_LAST: if(plain_valid && plain_ready && plain_index==LAST) begin state<=IDLE; tag_ok<=0; end
                default: failed_q<=4'hf;
            endcase
        end
    end
    if(AES_LANES==4) begin: wide
        assign advance=!pipe_valid[14] || (gate_open && plain_ready);
        assign word_ready=!PRIVATE_VERIFY_BUFFER || advance;
        assign fetch=PRIVATE_VERIFY_BUFFER ? take_beat : active && advance && sealed_slot[read_slot];
        assign source_beat=PRIVATE_VERIFY_BUFFER ? write_beat : read_beat;
        assign source_page=PRIVATE_VERIFY_BUFFER ? input_page : slot_page[read_slot];
        assign first_lane=0;
        assign out_valid=pipe_valid[14];
        assign out_word=opened_fragment;
        assign out_index=pipe_index[14];
        assign out_page=pipe_page[14];
        if(PRIVATE_VERIFY_BUFFER) begin: private_hash_intake
            always_ff @(posedge clk) if(fetch) pipe_cipher[0]<=ciphertext;
        end else begin: ciphertext_quarantine
            logic [511:0] storage[2<<PB];
            always_ff @(posedge clk) begin
                if(take_page) slot_page[write_slot]<=requested_page;
                if(take_beat) storage[{write_slot,write_beat}]<=ciphertext;
                if(fetch) pipe_cipher[0]<=storage[{read_slot,read_beat}];
            end
        end
    end else begin: folded
        // Accept one physical 64-byte word, then issue its consecutive AES counters.
        // The final fragment can issue on the edge that accepts the next word.
        logic occupied,assembled;
        logic [511:0] pending_word,assembled_word;
        logic [PB-1:0] pending_index,assembled_index;
        logic [31:0] pending_page,assembled_page;
        logic [1:0] lane_base;
        localparam logic [1:0] FINAL_LANE=2'(4-AES_LANES);
        assign advance=!assembled || (plain_valid && plain_ready);
        assign fetch=active && occupied && advance;
        assign word_ready=!occupied || (fetch && lane_base==FINAL_LANE);
        assign source_beat=pending_index;
        assign source_page=pending_page;
        assign first_lane=lane_base;
        assign out_valid=assembled;
        assign out_word=assembled_word;
        assign out_index=assembled_index;
        assign out_page=assembled_page;
        always_ff @(posedge clk or negedge session_n) begin
            if(!session_n) begin occupied<=0; lane_base<=0; end
            else if(take_beat) begin occupied<=1; lane_base<=0; end
            else if(fetch) begin
                occupied<=lane_base!=FINAL_LANE;
                lane_base<=lane_base+2'(AES_LANES);
            end
        end
        always_ff @(posedge clk) begin
            if(take_beat) begin
                pending_word<=ciphertext; pending_index<=write_beat; pending_page<=input_page;
            end
            if(fetch) pipe_cipher[0]<=pending_word[128*lane_base+:FRAGMENT_BITS];
        end
        always_ff @(posedge clk or negedge session_n) begin
            if(!session_n) begin
                assembled<=0; assembled_word<=0; assembled_index<=0; assembled_page<=0;
            end else if(advance) begin
                assembled<=pipe_valid[14] && pipe_lane[14]==FINAL_LANE;
                if(pipe_valid[14]) begin
                    assembled_word[128*pipe_lane[14]+:FRAGMENT_BITS]<=opened_fragment;
                    assembled_index<=pipe_index[14];
                    assembled_page<=pipe_page[14];
                end
            end
        end
    end
    always_ff @(posedge clk or negedge session_n) begin
        if(!session_n) pipe_valid<='0;
        else if(advance) pipe_valid<={pipe_valid[13:0],fetch};
    end
    always_ff @(posedge clk) if(fetch) begin
        pipe_index[0]<=source_beat;
        pipe_page[0]<=source_page;
        pipe_lane[0]<=first_lane;
    end
    for(genvar lane=0;lane<AES_LANES;lane++) begin: lanes
        wire [31:0] counter=32'd2+(32'(source_beat)<<2)+32'(first_lane)+lane;
        always_ff @(posedge clk or negedge session_n) begin
            if(!session_n) aes[0][lane]<='0;
            else if(fetch) aes[0][lane]<={64'd0,source_page,counter} ^ round_keys[1919-:128];
        end
        assign opened_fragment[lane*128+:128]=pipe_cipher[14][lane*128+:128] ^ reverse_bytes(aes[14][lane]);
    end
    for(genvar r=1;r<=14;r++) begin: rounds
        always_ff @(posedge clk) if(advance && pipe_valid[r-1]) begin
            pipe_index[r]<=pipe_index[r-1]; pipe_page[r]<=pipe_page[r-1];
            pipe_lane[r]<=pipe_lane[r-1];
            pipe_cipher[r]<=pipe_cipher[r-1];
        end
        for(genvar lane=0;lane<AES_LANES;lane++) begin: lanes
            wire [127:0] shifted=substitute_shift(aes[r-1][lane]);
            always_ff @(posedge clk or negedge session_n) begin
                if(!session_n) aes[r][lane]<='0;
                else if(advance && pipe_valid[r-1])
                    aes[r][lane]<=(r==14 ? shifted : mix(shifted)) ^ round_keys[1919-128*r-:128];
            end
        end
    end
endmodule
