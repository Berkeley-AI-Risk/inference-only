// The peer frame uses a 128-bit tag. K/V records use the full digest and a distinct domain.
// The caller owns the expected descriptor and session. The key is a simulation
// fixture; a deployed implementation must bind a private session-specific key.
module peer_auth #(
    parameter bit KV_RECORD=0,
    parameter logic [255:0] KEY=256'hee2750172125a52b05de70cdd4f978a0c71405c3dd3bde8e1ecac4788763a19c
)(
    input logic clk, rst_n, clear, start, verify,
    input logic [127:0] header, expected_header,
    input logic [(KV_RECORD ? 256 : 128)-1:0] expected_tag,
    input logic [10:0] length,
    input logic data_valid, input logic [255:0] data_word,
    output logic data_ready, done, accepted, rejected,
    output logic [(KV_RECORD ? 256 : 128)-1:0] tag,
    input logic [4:0] read_word, output logic [255:0] released_data
);
    peer_auth_keyed #(.KV_RECORD(KV_RECORD)) core(.session_key(KEY),.*);
endmodule

// Capture the private key atomically with the message identity. A deployed
// caller supplies this key from the authorized session, outside the data bus.
module peer_auth_keyed #(parameter bit KV_RECORD=0,parameter bit PEER_SESSION_HEADER=0)(
    input logic [255:0] session_key,
    input logic clk, rst_n, clear, start, verify,
    input logic [127:0] header, expected_header,
    input logic [(KV_RECORD ? 256 : 128)-1:0] expected_tag,
    input logic [10:0] length,
    input logic data_valid, input logic [255:0] data_word,
    output logic data_ready, done, accepted, rejected,
    output logic [(KV_RECORD ? 256 : 128)-1:0] tag,
    input logic [4:0] read_word, output logic [255:0] released_data
);
    localparam logic [255:0] IV=256'h6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19;
    typedef enum logic [2:0] {IDLE, LOAD, ISSUE, WAIT_DIGEST, COMPLETE} state_t;
    typedef enum logic [1:0] {IPAD, INNER, OPAD, OUTER} kind_t;
    state_t state;
    kind_t kind;
    logic [255:0] payload[0:31], chain_state, inner_digest, digest;
    localparam integer TAG_BITS=KV_RECORD ? 256 : 128;
    localparam integer PREFIX_BYTES=KV_RECORD ? 2 : 0;
    logic [255:0] key_q;
    logic [127:0] saved_header;
    logic [TAG_BITS-1:0] saved_tag;
    logic [10:0] size_q;
    logic [5:0] word_index, block_index;
    logic verify_q, passed, failed;
    logic [511:0] block_data;
    logic in_ready, out_valid;
    wire [12:0] msg_size=13'(16+PREFIX_BYTES)+{2'b0,size_q};
    wire [12:0] padded_size=(msg_size+13'd72)&13'h1fc0;
    wire [63:0] inner_bits=(64'(80+PREFIX_BYTES)+{53'd0,size_q})<<3;
    always_comb begin
        int off;
        off=0;
        block_data='0;
        case(kind)
          IPAD: block_data={key_q,256'd0}^{64{8'h36}};
          OPAD: block_data={key_q,256'd0}^{64{8'h5c}};
          OUTER: block_data={inner_digest,8'h80,184'd0,64'd768};
          INNER: for(int b=0;b<64;b++) begin
              off=64*int'(block_index)+b;
              if(KV_RECORD && off<2) block_data[511-8*b -:8]=(off==0) ? 8'h6b : 8'h76;
              else if(off<PREFIX_BYTES+16) block_data[511-8*b -:8]=saved_header[127-8*(off-PREFIX_BYTES) -:8];
              else if(off<int'(msg_size)) block_data[511-8*b -:8]=
                     payload[(off-PREFIX_BYTES-16)/32][255-8*((off-PREFIX_BYTES-16)%32) -:8];
              else if(off==int'(msg_size)) block_data[511-8*b -:8]=8'h80;
              else if(off>=int'(padded_size)-8)
                    block_data[511-8*b -:8]=inner_bits[63-8*(off%8) -:8];
          end
        endcase
    end
    // Legacy peer descriptors store a 32-bit little-endian length. Session
    // descriptors store a 16-bit length and a 16-bit generation extension.
    // Authentication still covers the entire 16-byte descriptor in both layouts.
    wire [31:0] peer_length={PEER_SESSION_HEADER ? 16'b0 : {header[7:0],header[15:8]},
                             header[23:16],header[31:24]};
    wire enabled=rst_n && !clear;
    assign data_ready=enabled && state==LOAD;
    assign done=enabled && state==COMPLETE;
    assign accepted=done && passed;
    assign rejected=done && failed;
    always_comb begin
        released_data='0;
        for(int b=0;b<32;b++)
            if(accepted && verify_q && int'(read_word)*32+b<int'(size_q))
                released_data[255-8*b -:8]=payload[read_word][255-8*b -:8];
    end
    // CANDIDATE: the HMAC issues one chained compression at a time (ISSUE, WAIT_DIGEST),
    // so the compact two-rounds-per-clock core replaces the 32-stage pipeline.
    qwen_sha256_iterative sha(.clk,.rst_n,.clear,.in_valid(enabled && state==ISSUE),.in_ready,
        .block_data,.initial_state(chain_state),.in_tag(16'd0),.out_valid,.out_ready(1'b1),
        .final_state(digest),.out_tag(),.busy());
    always_ff @(posedge clk) begin
        if(!rst_n || clear) begin
            key_q<='0; state<=IDLE; passed<=0; failed<=0; tag<='0;
        end else case(state)
          IDLE,COMPLETE: if(start) begin
            key_q<=session_key; saved_header<=header; saved_tag<=expected_tag; verify_q<=verify;
            size_q<=length; word_index<=0; block_index<=0;
            chain_state<=IV; kind<=IPAD; passed<=0; failed<=0; tag<='0;
            if(length==0 || length>1024 || header!=expected_header ||
               (KV_RECORD ? length!=11'd512 : peer_length!={21'd0,length})) begin
                state<=COMPLETE; failed<=1;
            end else state<=LOAD;
          end
          LOAD: if(data_valid) begin
            payload[word_index[4:0]]<=data_word;
            word_index<=word_index+1'b1;
            if((int'(word_index)+1)*32>=int'(size_q)) state<=ISSUE;
          end
          ISSUE: if(in_ready) state<=WAIT_DIGEST;
          WAIT_DIGEST: if(out_valid) begin
            chain_state<=digest; state<=ISSUE;
            case(kind)
              IPAD: kind<=INNER;
              INNER: if((int'(block_index)+1)*64==int'(padded_size)) begin
                  inner_digest<=digest; kind<=OPAD; chain_state<=IV;
              end else block_index<=block_index+1'b1;
              OPAD: kind<=OUTER;
              OUTER: begin
                state<=COMPLETE;
                if(!verify_q || digest[255 -: TAG_BITS]==saved_tag) begin passed<=1; tag<=digest[255 -: TAG_BITS]; end
                else failed<=1;
              end
            endcase
          end
          default: state<=IDLE;
        endcase
    end
endmodule

// Compact SHA-256 compression core for ONE chained message at a time (candidate).
// Same ports and round equations as qwen_sha256_pipeline, two rounds per clock, one
// job in flight: 32 clocks of rounds and one result register. The root-block
// verifier sends one compression at a time, each waiting for the previous digest,
// so it cannot use the 32-stage pipeline's throughput; this core gives it the
// same latency class with one pair of round circuits instead of thirty-two.
// Equations/constants: RFC 6234 sections 5.1 and 6.2, as in the pipeline.
module qwen_sha256_iterative #(
    parameter integer TAG_BITS=16
) (
    input wire clk,input wire rst_n,input wire clear,
    input wire in_valid,output wire in_ready,
    input wire [511:0] block_data, // first message byte is [511:504]
    input wire [255:0] initial_state, // H0 is [255:224]
    input wire [TAG_BITS-1:0] in_tag,
    output wire out_valid,input wire out_ready,
    output wire [255:0] final_state,
    output wire [TAG_BITS-1:0] out_tag,
    output wire busy
);
    localparam [2047:0] K={
        32'h428a2f98,32'h71374491,32'hb5c0fbcf,32'he9b5dba5,
        32'h3956c25b,32'h59f111f1,32'h923f82a4,32'hab1c5ed5,
        32'hd807aa98,32'h12835b01,32'h243185be,32'h550c7dc3,
        32'h72be5d74,32'h80deb1fe,32'h9bdc06a7,32'hc19bf174,
        32'he49b69c1,32'hefbe4786,32'h0fc19dc6,32'h240ca1cc,
        32'h2de92c6f,32'h4a7484aa,32'h5cb0a9dc,32'h76f988da,
        32'h983e5152,32'ha831c66d,32'hb00327c8,32'hbf597fc7,
        32'hc6e00bf3,32'hd5a79147,32'h06ca6351,32'h14292967,
        32'h27b70a85,32'h2e1b2138,32'h4d2c6dfc,32'h53380d13,
        32'h650a7354,32'h766a0abb,32'h81c2c92e,32'h92722c85,
        32'ha2bfe8a1,32'ha81a664b,32'hc24b8b70,32'hc76c51a3,
        32'hd192e819,32'hd6990624,32'hf40e3585,32'h106aa070,
        32'h19a4c116,32'h1e376c08,32'h2748774c,32'h34b0bcb5,
        32'h391c0cb3,32'h4ed8aa4a,32'h5b9cca4f,32'h682e6ff3,
        32'h748f82ee,32'h78a5636f,32'h84c87814,32'h8cc70208,
        32'h90befffa,32'ha4506ceb,32'hbef9a3f7,32'hc67178f2};
    function automatic [31:0] rotate(input [31:0] x,input integer n);
        rotate=(x>>n)|(x<<(32-n));
    endfunction
    function automatic [31:0] sum3(input [31:0] a,b,c);
        sum3=a^b^c;
    endfunction
    function automatic [31:0] carry3(input [31:0] a,b,c);
        carry3=((a&b)|(a&c)|(b&c))<<1;
    endfunction
    // One original round on (state, window, constant): next state and next schedule word.
    function automatic [287:0] round_step(input [255:0] st,input [511:0] sch,input [31:0] kw);
        reg [31:0] a,b,c,d,e,f,g,h,s1,s0,choose,majority,t0s,t0c,t1s,t1c,t2s,t2c,as0,ac0,next_a,next_e;
        reg [31:0] w0,w1,w9,w14,small0,small1,ws,wc;
        begin
            a=st[255:224];b=st[223:192];c=st[191:160];d=st[159:128];
            e=st[127:96];f=st[95:64];g=st[63:32];h=st[31:0];
            s1=rotate(e,6)^rotate(e,11)^rotate(e,25);
            s0=rotate(a,2)^rotate(a,13)^rotate(a,22);
            choose=(e&f)^(~e&g);majority=(a&b)^(a&c)^(b&c);
            t0s=sum3(h,s1,choose);t0c=carry3(h,s1,choose);
            t1s=sum3(t0s,t0c,kw);t1c=carry3(t0s,t0c,kw);
            t2s=sum3(t1s,t1c,sch[511:480]);t2c=carry3(t1s,t1c,sch[511:480]);
            as0=sum3(t2s,t2c,s0);ac0=carry3(t2s,t2c,s0);
            next_a=sum3(as0,ac0,majority)+carry3(as0,ac0,majority);
            next_e=sum3(t2s,t2c,d)+carry3(t2s,t2c,d);
            w0=sch[511:480];w1=sch[479:448];w9=sch[223:192];w14=sch[63:32];
            small0=rotate(w1,7)^rotate(w1,18)^(w1>>3);
            small1=rotate(w14,17)^rotate(w14,19)^(w14>>10);
            ws=sum3(small1,w9,small0);wc=carry3(small1,w9,small0);
            round_step={next_a,a,b,c,next_e,e,f,g,sum3(ws,wc,w0)+carry3(ws,wc,w0)};
        end
    endfunction
    initial if(TAG_BITS<1 || TAG_BITS>64) $fatal(1,"Invalid private SHA tag width");
    wire alive=rst_n && !clear;
    reg running,result_valid;
    reg [4:0] pair;
    reg [255:0] state,origin,result;
    reg [511:0] window;
    reg [TAG_BITS-1:0] tag,result_tag;
    // One job at a time: a new block is accepted only when no job is running
    // and the previous result has been taken (or is being taken now).
    wire output_take=out_valid && out_ready;
    assign in_ready=alive && !running && (!result_valid || output_take);
    wire input_take=in_valid && in_ready;
    assign out_valid=alive && result_valid;
    assign final_state=result;
    assign out_tag=result_tag;
    assign busy=alive && (running || result_valid);
    wire [31:0] k_even=K[2047-{pair,1'b0}*32 -:32];
    wire [31:0] k_odd=K[2047-{pair,1'b1}*32 -:32];
    wire [287:0] first=round_step(state,window,k_even);
    wire [511:0] window_mid={window[479:0],first[31:0]};
    wire [287:0] second=round_step(first[287:32],window_mid,k_odd);
    wire [255:0] after=second[287:32];
    wire [255:0] digest;
    genvar word_index;
    generate for(word_index=0;word_index<8;word_index=word_index+1) begin:feedforward
        assign digest[255-word_index*32 -:32]=after[255-word_index*32 -:32]+origin[255-word_index*32 -:32];
    end endgenerate
    always @(posedge clk) begin
        if(!rst_n || clear) begin
            running<=0;result_valid<=0;pair<=0;
        end else begin
            if(output_take) result_valid<=0;
            if(input_take) begin
                state<=initial_state;origin<=initial_state;window<=block_data;tag<=in_tag;
                pair<=0;running<=1;
            end else if(running) begin
                state<=after;window<={window_mid[479:0],second[31:0]};pair<=pair+1'b1;
                if(pair==5'd31) begin
                    running<=0;result<=digest;result_tag<=tag;result_valid<=1;
                end
            end
        end
    end
endmodule
