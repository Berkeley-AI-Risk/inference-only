// One 128-word K/V or collective record. See README.md for the contract.
// Adapted from Qwen qwen_peer_gcm_frame and Ergo ergo_kv_record (K14).
// The sequencer supplies the EXPECTED identity from its own state, never
// from the incoming frame. It must never seal two records with the same
// (key, session, src, dst, kind, layer, position, index).
module w4_record #(parameter int FOLD=1) (
    input logic clk, rst_n, wipe, enable,
    input logic in_valid, output logic in_ready,
    input logic decrypt,
    input logic [255:0] key,
    input logic [31:0] session,
    input logic [1:0] src, dst,
    input logic [5:0] layer,
    input logic [3:0] kind,
    input logic [15:0] position, index,
    input logic [2559:0] in_data,
    output logic out_valid, input logic out_ready,
    output logic [2559:0] out_data,
    output logic fault
);
    import qwen_aes256_math::*;
    localparam logic [127:0] LENGTHS = {64'd128,64'd2176};
    localparam logic [7:0] OK = 8'ha5;
    // Extended Hamming states. No state except REPORT can expose data.
    localparam logic [7:0] IDLE=8'h1e, STREAM=8'h2d, FINALIZE=8'h33, REPORT=8'h4b;

    // Wire byte 0 = bits 7:0. AES block byte 0 = bits 127:120.
    function automatic logic [127:0] swap(input logic [127:0] x);
        for (int i=0; i<16; i++) swap[8*i +: 8] = x[127-8*i -: 8];
    endfunction
    function automatic logic [63:0] data_par(input logic [2047:0] x);
        for (int i=0; i<64; i++) data_par[i] = ^x[32*i +: 32];
    endfunction
    // Ergo K14 fold. The encrypted check also contains the high 64 bits
    // of the plaintext GHASH under M = AES_K(1), starting at position.
    function automatic logic [63:0] fold64(input logic [2047:0] x,
                                             input logic [15:0] pos);
        logic [63:0] a, c;
        a = {48'b0,pos};
        for (int j=0; j<32; j++) begin
            c=x[64*j +: 64];
            a ^= (j==0) ? c : ((c<<j) | (c>>(64-j)));
        end
        return a;
    endfunction
    // One round key per cycle, concurrent with the first pass in the pipe.
    function automatic logic [127:0] next_key(
        input logic [127:0] older, input logic [31:0] recent, input logic even, input logic [7:0] rc
    );
        logic [31:0] t,a,b,c;
        t=even ? subword({recent[23:0],recent[31:24]}) ^ {rc,24'd0}
               : subword(recent[31:0]);
        a=older[127:96]^t;
        b=older[95:64]^a;
        c=older[63:32]^b;
        return {a,b,c,older[31:0]^c};
    endfunction

    (* fsm_encoding="none", keep="true" *) logic [7:0] state;
    (* keep="true", dont_touch="true" *) logic [3:0] failed_q;
    (* keep="true", dont_touch="true" *) logic [7:0] good_q;
    (* keep="true", dont_touch="true" *) logic [127:0] tag_q, check_q;
    logic open_q, control_par;
    logic [127:0] header_q, want_tag, want_check;
    logic [2047:0] data_q;
    logic [63:0] parity_q, seal_fold;
    logic [1919:0] keys_q;
    logic [127:0] older_key, current_key;
    logic [7:0] rc;
    logic [3:0] expand_idx, issue_idx, recv_idx;
    logic [7:0] age, due;
    logic [127:0] h, h2, m, m2, mask, check_pad, digest, mac;

    wire [95:0] nonce_in = {16'h5734, session, src, dst, kind, 2'b01, layer, position, index};
    wire [127:0] header_in = {32'h51573301, nonce_in};
    wire [127:0] tag_in = swap(in_data[2048 +: 128]);
    wire [127:0] check_in = swap(in_data[2176 +: 128]);
    wire malformed = decrypt && (swap(in_data[2304 +: 128]) != header_in ||
                                  |in_data[2559:2432]);
    wire [127:0] next_rk = next_key(older_key,current_key[31:0],!expand_idx[0],rc);
    assign fault = |failed_q;
    wire live = rst_n && !wipe && enable && !fault;
    assign in_ready = live && state==IDLE;

    // Each issue advances two 128-bit blocks. Pair 0 derives H and M,
    // pair 1 derives E(J0) and the check pad. Pairs 2..9 cover the row.
    wire [95:0] nonce = header_q[95:0];
    wire [31:0] ctr = 32'd2 * {28'b0,issue_idx} - 32'd2;
    wire [255:0] aes_in = issue_idx==0 ? {128'd0,128'd1} :
                          issue_idx==1 ? {nonce,32'd1,nonce,32'd18} :
                                         {nonce,ctr,nonce,ctr+32'd1};
    wire [255:0] aes_out;
    wire [3:0] aes_id;
    wire aes_ready, aes_valid, aes_bad;
    wire issuing = state==STREAM && issue_idx<10;
    kv_aes256_pipe #(.FOLD(FOLD), .TAGW(4)) pipe (
        .clk, .clear(!live || state!=STREAM), .round_keys(keys_q),
        .in_valid(issuing), .in_ready(aes_ready),
        .in_block(aes_in), .in_tag(issue_idx),
        .out_valid(aes_valid), .out_block(aes_out), .out_tag(aes_id),
        .parity_error(aes_bad)
    );
    wire [127:0] lo=swap(data_q[127:0]), hi=swap(data_q[255:128]);
    wire [127:0] x0=lo^aes_out[255:128], x1=hi^aes_out[127:0];
    wire [127:0] p0=open_q ? x0 : lo, p1=open_q ? x1 : hi;
    wire [127:0] c0=open_q ? lo : x0, c1=open_q ? hi : x1;
    wire [2047:0] shifted = {swap(x1),swap(x0),data_q[2047:256]};

    // Separate checks cover ciphertext authentication and the decrypted
    // payload. A bad encrypted check must still be hashed *as received*.
    wire [63:0] row_fold = open_q ? fold64(data_q,header_q[31:16]) : seal_fold;
    wire [127:0] encrypted_check = {mac[127:64],row_fold} ^ check_pad;
    wire [127:0] hash_check = open_q ? want_check : encrypted_check;
    wire setup = state==STREAM && recv_idx==1;
    wire finish = state==FINALIZE;
    wire [127:0] g0, g1, y0, y1;
    // GHASH over two blocks A,B is (digest XOR A)*H^2 XOR B*H.
    // The setup slot computes H^2, M^2 and the one-block AAD digest.
    w4_record_mul g_left (.a(setup ? header_q : digest ^ (finish ? hash_check : c0)),
                          .b(setup ? h : h2), .z(g0));
    w4_record_mul g_right(.a(setup ? h : (finish ? LENGTHS : c1)), .b(h), .z(g1));
    w4_record_mul m_left (.a(setup ? m : mac^p0), .b(setup ? m : m2), .z(y0));
    w4_record_mul m_right(.a(p1), .b(m), .z(y1));
    wire [127:0] computed_tag = g0 ^ g1 ^ mask;

    // First decision on the computed tag and K14 check. Recheck both
    // registered operands on every REPORT cycle, including under stalls.
    wire first_ok = !open_q || (computed_tag==want_tag && encrypted_check==want_check);
    (* keep="true", dont_touch="true" *) wire second_ok =
        !open_q || ((&(tag_q ^ ~want_tag)) && (&(check_q ^ ~want_check)));
    wire damaged = data_par(data_q)!=parity_q ||
                   (^{open_q,header_q,want_tag,want_check})!=control_par;
    wire pipe_error = aes_bad || aes_valid!=(age+8'd1==due) ||
                      (aes_valid && (aes_id!=recv_idx || recv_idx>=10)) ||
                      age>=8'(10*FOLD+14);
    logic fail;
    always_comb begin
        case (state)
            IDLE:     fail = in_valid && malformed;
            STREAM:   fail = damaged || pipe_error;
            FINALIZE: fail = damaged || !first_ok || recv_idx!=10;
            REPORT:   fail = damaged || !second_ok || good_q!=OK || recv_idx!=10;
            default:  fail = 1'b1;
        endcase
    end
    assign out_valid = live && state==REPORT && !fail;
    assign out_data = !out_valid ? '0 :
        (open_q ? {512'b0,data_q} :
         {128'b0,swap(header_q),swap(check_q),swap(tag_q),data_q});

    always_ff @(posedge clk) begin
        if (!rst_n || wipe) failed_q <= '0;
        else if (live && fail) failed_q <= '1;
    end
    always_ff @(posedge clk) begin
        if (!live || fail || (out_valid && out_ready)) begin
            state<=IDLE;
            open_q<=0; control_par<=0;
            good_q<='0; tag_q<='0; check_q<='0;
            header_q<='0; want_tag<='0; want_check<='0;
            data_q<='0; parity_q<='0; seal_fold<='0;
            keys_q<='0; older_key<='0; current_key<='0; rc<='0;
            expand_idx<='0; issue_idx<='0; recv_idx<='0; age<='0; due<='0;
            h<='0; h2<='0; m<='0; m2<='0; mask<='0; check_pad<='0;
            digest<='0; mac<='0;
        end else case (state)
            IDLE: if (in_valid) begin
                state<=STREAM;
                open_q<=decrypt;
                header_q<=header_in;
                want_tag<=tag_in;
                want_check<=check_in;
                control_par<=^{decrypt,header_in,tag_in,check_in};
                tag_q<=~tag_in;
                check_q<=~check_in;
                data_q<=in_data[2047:0];
                parity_q<=data_par(in_data[2047:0]);
                seal_fold<=fold64(in_data[2047:0],position);
                keys_q<={key,1664'b0};
                older_key<=key[255:128];
                current_key<=key[127:0];
                rc<=8'h01;
                expand_idx<=2;
                due<=8'(14+FOLD);
                mac<={112'b0,position};
            end
            STREAM: begin
                age<=age+1'b1;
                if (expand_idx<=14) begin
                    keys_q[1919-128*int'(expand_idx) -: 128]<=next_rk;
                    older_key<=current_key;
                    current_key<=next_rk;
                    if (!expand_idx[0]) rc<=xt(rc);
                    expand_idx<=expand_idx+1'b1;
                end
                if (issuing && aes_ready) issue_idx<=issue_idx+1'b1;
                if (aes_valid) begin
                    recv_idx<=recv_idx+1'b1;
                    due<=due+8'(FOLD);
                    case (recv_idx)
                        0: begin h<=aes_out[255:128]; m<=aes_out[127:0]; end
                        1: begin
                            mask<=aes_out[255:128]; check_pad<=aes_out[127:0];
                            h2<=g1; m2<=y0; digest<=g0;
                        end
                        default: begin
                            digest<=g0^g1;
                            mac<=y0^y1;
                            data_q<=shifted;
                            parity_q<=data_par(shifted);
                            if (recv_idx==9) state<=FINALIZE;
                        end
                    endcase
                end
            end
            FINALIZE: begin
                good_q<=first_ok ? OK : 8'b0;
                tag_q<=computed_tag;
                check_q<=encrypted_check;
                state<=REPORT;
                keys_q<='0; older_key<='0; current_key<='0; rc<='0;
                h<='0; h2<='0; m<='0; m2<='0; mask<='0; check_pad<='0;
                digest<='0; mac<='0; seal_fold<='0;
            end
            REPORT: ;
            default: state<=IDLE;
        endcase
    end
endmodule

// Share the definition with the weight-page authenticator.
/* verilator lint_off DECLFILENAME */
module w4_record_mul(input logic [127:0] a,b, output logic [127:0] z);
    /* verilator no_inline_module */
    assign z=qwen_gcm_math::mul(a,b);
endmodule
/* verilator lint_on DECLFILENAME */
