// Pipelined AES-256 encryption of two 128-bit blocks per issue (two cores in lockstep), for the
// line-rate K/V record opener (analysis/long-context-gcm/DESIGN.md).
//
// FOLD sets the throughput: the 14 rounds are cut into 14/FOLD stages, each stage applies FOLD
// rounds over FOLD clocks, so one block pair is accepted (and one leaves) every FOLD clocks. FOLD=1
// is fully unrolled (14 stages, 28 round circuits, one pair per clock); FOLD=14 is one iterative round
// per core (the internal review frame's datapath). The latency is always 14 clocks from issue to output.
//
// The round keys are a flat input, key i at round_keys[1919-128*i -: 128], computed once per job by
// the caller. The pipeline never stalls: the caller issues only when it has room for the result.
// Hygiene: a stage that holds no valid block is loaded with zero, so a drained pipeline holds no key-
// dependent state; `clear` zeroes every stage in one clock (CLEAR, reset, fault, idle).
module kv_aes256_pipe #(parameter int FOLD=1, parameter int TAGW=2)(
    input logic clk, clear,
    input logic [1919:0] round_keys,
    input logic in_valid, output logic in_ready,
    input logic [255:0] in_block, input logic [TAGW-1:0] in_tag,
    output logic out_valid, output logic [255:0] out_block, output logic [TAGW-1:0] out_tag
);
    import qwen_aes256_math::*;
    localparam int S = 14/FOLD;
    localparam int PW = FOLD>1 ? $clog2(FOLD) : 1;
`ifndef SYNTHESIS
    initial if (14 % FOLD != 0) $fatal(1, "kv_aes256_pipe: FOLD must divide 14");
`endif
    logic [255:0] st [S];
    logic [S-1:0] v;
    logic [TAGW-1:0] tg [S];
    logic [PW-1:0] ph;
    wire shift = FOLD == 1 ? 1'b1 : ph == PW'(FOLD-1);
    assign in_ready = shift && !clear;

    function automatic logic [127:0] rk(input logic [1919:0] keys, input int i);
        return keys[1919-128*i -: 128];
    endfunction
    function automatic logic [127:0] aes_round(input logic [127:0] s, input logic [127:0] k, input logic last);
        logic [127:0] t;
        t = substitute_shift(s);
        return (last ? t : mix(t)) ^ k;
    endfunction

    logic [255:0] r [S];
    for (genvar s = 0; s < S; s++) begin : rounds
        // Stage s applies rounds s*FOLD+1 .. s*FOLD+FOLD; the phase selects which one this clock.
        logic [3:0] index;
        logic [127:0] key;
        always_comb begin
            index = 4'(s*FOLD + 1) + 4'(ph);
            key = '0;
            for (int i = 1; i <= 14; i++) if (index == 4'(i)) key = rk(round_keys, i);
        end
        assign r[s] = {aes_round(st[s][255:128], key, index == 4'd14),
                       aes_round(st[s][127:0], key, index == 4'd14)};
    end

    always_ff @(posedge clk) begin
        if (clear) begin
            ph <= '0;
            v <= '0;
            for (int s = 0; s < S; s++) begin st[s] <= '0; tg[s] <= '0; end
        end else begin
            ph <= shift ? '0 : ph + 1'b1;
            if (shift) begin
                v[0] <= in_valid;
                st[0] <= in_valid ? in_block ^ {rk(round_keys,0), rk(round_keys,0)} : '0;
                tg[0] <= in_valid ? in_tag : '0;
                for (int s = 1; s < S; s++) begin
                    v[s] <= v[s-1];
                    st[s] <= v[s-1] ? r[s-1] : '0;
                    tg[s] <= v[s-1] ? tg[s-1] : '0;
                end
            end else begin
                for (int s = 0; s < S; s++) st[s] <= v[s] ? r[s] : '0;
            end
        end
    end
`ifndef SYNTHESIS
    // Test-only observation (tests/tb_kv.cpp): non-zero while any stage holds key-dependent state.
    logic residue_probe /*verilator public_flat_rd*/;
    always_comb begin
        residue_probe = 1'b0;
        for (int s = 0; s < S; s++) residue_probe |= |st[s];
    end
`endif
    assign out_valid = shift && v[S-1] && !clear;
    assign out_block = out_valid ? r[S-1] : '0;
    assign out_tag = out_valid ? tg[S-1] : '0;
endmodule
