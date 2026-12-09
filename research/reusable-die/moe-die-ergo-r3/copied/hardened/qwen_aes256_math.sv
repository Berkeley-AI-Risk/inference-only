// AES transforms from tang-weight-confidentiality/rtl/tang_private_aes256.sv
// Source identity is recorded in the release inventory. Used with runtime-provisioned round keys.
package qwen_aes256_math;
    localparam [2047:0] SBOX={
        128'h637c777bf26b6fc53001672bfed7ab76,
        128'hca82c97dfa5947f0add4a2af9ca472c0,
        128'hb7fd9326363ff7cc34a5e5f171d83115,
        128'h04c723c31896059a071280e2eb27b275,
        128'h09832c1a1b6e5aa0523bd6b329e32f84,
        128'h53d100ed20fcb15b6acbbe394a4c58cf,
        128'hd0efaafb434d338545f9027f503c9fa8,
        128'h51a3408f929d38f5bcb6da2110fff3d2,
        128'hcd0c13ec5f974417c4a77e3d645d1973,
        128'h60814fdc222a908846eeb814de5e0bdb,
        128'he0323a0a4906245cc2d3ac629195e479,
        128'he7c8376d8dd54ea96c56f4ea657aae08,
        128'hba78252e1ca6b4c6e8dd741f4bbd8b8a,
        128'h703eb5664803f60e613557b986c11d9e,
        128'he1f8981169d98e949b1e87e9ce5528df,
        128'h8ca1890dbfe6426841992d0fb054bb16};
    function automatic [7:0] sb(input [7:0] x);
        sb=SBOX[2047-8*int'(x) -: 8];
    endfunction
    function automatic [7:0] xt(input [7:0] x);
        xt={x[6:0],1'b0} ^ (x[7] ? 8'h1b : 8'd0);
    endfunction
    function automatic [31:0] subword(input [31:0] x);
        subword={sb(x[31:24]),sb(x[23:16]),sb(x[15:8]),sb(x[7:0])};
    endfunction
    function automatic [1919:0] expand(input [255:0] key);
        reg [31:0] w [0:59];
        reg [31:0] t;
        reg [7:0] rc;
        integer i;
        begin
            rc=8'h01;
            for(i=0;i<8;i=i+1) w[i]=key[255-i*32 -: 32];
            for(i=8;i<60;i=i+1) begin
                t=w[i-1];
                if(i%8==0) begin
                    t=subword({t[23:0],t[31:24]}) ^ {rc,24'd0};
                    rc=xt(rc);
                end else if(i%8==4) t=subword(t);
                w[i]=w[i-8] ^ t;
            end
            for(i=0;i<60;i=i+1) expand[1919-i*32 -: 32]=w[i];
        end
    endfunction
    function automatic [127:0] substitute_shift(input [127:0] state);
        integer c,r;
        begin
            for(c=0;c<4;c=c+1)
                for(r=0;r<4;r=r+1)
                    substitute_shift[127-(4*c+r)*8 -: 8]=sb(state[127-(4*((c+r)%4)+r)*8 -: 8]);
        end
    endfunction
    function automatic [127:0] mix(input [127:0] state);
        reg [7:0] a,b,c,d;
        integer col;
        begin
            for(col=0;col<4;col=col+1) begin
                {a,b,c,d}=state[127-col*32 -: 32];
                mix[127-col*32 -: 32]={xt(a)^xt(b)^b^c^d,
                    a^xt(b)^xt(c)^c^d,a^b^xt(c)^xt(d)^d,xt(a)^a^b^c^xt(d)};
            end
        end
    endfunction
endpackage
