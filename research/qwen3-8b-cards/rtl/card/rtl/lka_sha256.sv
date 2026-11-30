// internal review. Iterative SHA-256 compression, one round per clock (64 rounds + 1 finishing clock).
// h_in and block are sampled on start. done pulses for one clock with h_out valid; every working
// register, including the message schedule, is zeroed in that same clock and on clear or reset.
module lka_sha256 (
    input  logic clk, rst_n, clear,
    input  logic start,
    input  logic [255:0] h_in,
    input  logic [511:0] block,
    output logic busy, done,
    output logic [255:0] h_out
);
    function automatic logic [31:0] k_const(input logic [5:0] i);
        case (i)
            6'd0: k_const=32'h428a2f98; 6'd1: k_const=32'h71374491; 6'd2: k_const=32'hb5c0fbcf; 6'd3: k_const=32'he9b5dba5;
            6'd4: k_const=32'h3956c25b; 6'd5: k_const=32'h59f111f1; 6'd6: k_const=32'h923f82a4; 6'd7: k_const=32'hab1c5ed5;
            6'd8: k_const=32'hd807aa98; 6'd9: k_const=32'h12835b01; 6'd10: k_const=32'h243185be; 6'd11: k_const=32'h550c7dc3;
            6'd12: k_const=32'h72be5d74; 6'd13: k_const=32'h80deb1fe; 6'd14: k_const=32'h9bdc06a7; 6'd15: k_const=32'hc19bf174;
            6'd16: k_const=32'he49b69c1; 6'd17: k_const=32'hefbe4786; 6'd18: k_const=32'h0fc19dc6; 6'd19: k_const=32'h240ca1cc;
            6'd20: k_const=32'h2de92c6f; 6'd21: k_const=32'h4a7484aa; 6'd22: k_const=32'h5cb0a9dc; 6'd23: k_const=32'h76f988da;
            6'd24: k_const=32'h983e5152; 6'd25: k_const=32'ha831c66d; 6'd26: k_const=32'hb00327c8; 6'd27: k_const=32'hbf597fc7;
            6'd28: k_const=32'hc6e00bf3; 6'd29: k_const=32'hd5a79147; 6'd30: k_const=32'h06ca6351; 6'd31: k_const=32'h14292967;
            6'd32: k_const=32'h27b70a85; 6'd33: k_const=32'h2e1b2138; 6'd34: k_const=32'h4d2c6dfc; 6'd35: k_const=32'h53380d13;
            6'd36: k_const=32'h650a7354; 6'd37: k_const=32'h766a0abb; 6'd38: k_const=32'h81c2c92e; 6'd39: k_const=32'h92722c85;
            6'd40: k_const=32'ha2bfe8a1; 6'd41: k_const=32'ha81a664b; 6'd42: k_const=32'hc24b8b70; 6'd43: k_const=32'hc76c51a3;
            6'd44: k_const=32'hd192e819; 6'd45: k_const=32'hd6990624; 6'd46: k_const=32'hf40e3585; 6'd47: k_const=32'h106aa070;
            6'd48: k_const=32'h19a4c116; 6'd49: k_const=32'h1e376c08; 6'd50: k_const=32'h2748774c; 6'd51: k_const=32'h34b0bcb5;
            6'd52: k_const=32'h391c0cb3; 6'd53: k_const=32'h4ed8aa4a; 6'd54: k_const=32'h5b9cca4f; 6'd55: k_const=32'h682e6ff3;
            6'd56: k_const=32'h748f82ee; 6'd57: k_const=32'h78a5636f; 6'd58: k_const=32'h84c87814; 6'd59: k_const=32'h8cc70208;
            6'd60: k_const=32'h90befffa; 6'd61: k_const=32'ha4506ceb; 6'd62: k_const=32'hbef9a3f7; default: k_const=32'hc67178f2;
        endcase
    endfunction
    function automatic logic [31:0] rotr(input logic [31:0] x, input int n);
        return (x >> n) | (x << (32-n));
    endfunction

    logic [31:0] w [0:15];
    logic [31:0] a,b,c,d,e,f,g,h;
    logic [255:0] h0;
    logic [5:0] round;
    logic running, finishing;
    wire [31:0] s1 = rotr(e,6) ^ rotr(e,11) ^ rotr(e,25);
    wire [31:0] ch = (e & f) ^ (~e & g);
    wire [31:0] t1 = h + s1 + ch + k_const(round) + w[0];
    wire [31:0] s0 = rotr(a,2) ^ rotr(a,13) ^ rotr(a,22);
    wire [31:0] maj = (a & b) ^ (a & c) ^ (b & c);
    wire [31:0] t2 = s0 + maj;
    wire [31:0] g0 = rotr(w[1],7) ^ rotr(w[1],18) ^ (w[1] >> 3);
    wire [31:0] g1 = rotr(w[14],17) ^ rotr(w[14],19) ^ (w[14] >> 10);
    wire [31:0] w_next = w[0] + g0 + w[9] + g1;
    wire live = rst_n && !clear;
    assign busy = running || finishing;

    always_ff @(posedge clk) begin
        if (!live || done) begin
            running <= 0; finishing <= 0; done <= 0; round <= 0; h0 <= '0;
            {a,b,c,d,e,f,g,h} <= '0;
            for (int i=0;i<16;i++) w[i] <= '0;
            h_out <= '0;
        end else if (start && !busy) begin
            h0 <= h_in;
            {a,b,c,d,e,f,g,h} <= h_in;
            for (int i=0;i<16;i++) w[i] <= block[511-32*i -: 32];
            round <= 0; running <= 1;
        end else if (running) begin
            h <= g; g <= f; f <= e; e <= d + t1; d <= c; c <= b; b <= a; a <= t1 + t2;
            for (int i=0;i<15;i++) w[i] <= w[i+1];
            w[15] <= w_next;
            round <= round + 1'b1;
            if (round == 6'd63) begin running <= 0; finishing <= 1; end
        end else if (finishing) begin
            h_out <= {h0[255:224]+a, h0[223:192]+b, h0[191:160]+c, h0[159:128]+d,
                      h0[127:96]+e, h0[95:64]+f, h0[63:32]+g, h0[31:0]+h};
            finishing <= 0; done <= 1;
        end
    end
    // h_out is valid during the done clock only; it is zeroed on the following clock.
`ifdef LKA_TEST
    wire residue = |{a,b,c,d,e,f,g,h,h0} || (|{w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],w[10],w[11],w[12],w[13],w[14],w[15]});
`endif
endmodule
