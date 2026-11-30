package qwen_gcm_math;
// GCM bit 127 is the coefficient of x^0. Internally bit i denotes x^i.
function automatic [14:0] clmul8(input logic [7:0] a,b);
    logic [14:0] term[8];
    for(int i=0;i<8;i++) term[i]={7'd0,(a & {8{b[i]}})}<<i;
    return ((term[0]^term[1])^(term[2]^term[3])) ^
           ((term[4]^term[5])^(term[6]^term[7]));
endfunction

// Each double-width product uses three half-width products in GF(2)[x].
`define GHASH_DOUBLE(NAME, HALF_FN, H) \
function automatic [4*H-2:0] NAME(input logic [2*H-1:0] a,b); \
    logic [2*H-2:0] low,high,middle; \
    low=HALF_FN(a[H-1:0],b[H-1:0]); \
    high=HALF_FN(a[2*H-1:H],b[2*H-1:H]); \
    middle=HALF_FN(a[H-1:0]^a[2*H-1:H],b[H-1:0]^b[2*H-1:H])^low^high; \
    return {{(2*H){1'b0}},low} ^ {{H{1'b0}},middle,{H{1'b0}}} ^ {high,{(2*H){1'b0}}}; \
endfunction
`GHASH_DOUBLE(clmul16,clmul8,8)
`GHASH_DOUBLE(clmul32,clmul16,16)
`GHASH_DOUBLE(clmul64,clmul32,32)
`GHASH_DOUBLE(clmul128,clmul64,64)
`undef GHASH_DOUBLE

function automatic [127:0] mul(input logic [127:0] a,b);
    logic [127:0] ar,br,remainder;
    logic [254:0] product;
    logic [133:0] upper,folded;
    logic [127:0] overflow;
    for(int i=0;i<128;i++) begin ar[i]=a[127-i];br[i]=b[127-i];end
    product=clmul128(ar,br);
    // x^128 = x^7 + x^2 + x + 1. The second fold has degree at most 12.
    upper={7'b0,product[254:128]};
    folded={6'b0,product[127:0]} ^ upper ^ (upper<<1) ^ (upper<<2) ^ (upper<<7);
    overflow={122'b0,folded[133:128]};
    remainder=folded[127:0] ^ overflow ^ (overflow<<1) ^ (overflow<<2) ^ (overflow<<7);
    for(int i=0;i<128;i++) mul[127-i]=remainder[i];
endfunction
endpackage
