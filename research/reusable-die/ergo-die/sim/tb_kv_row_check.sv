// Ordinary transfers of nonzero BF16 words, including a request that waits
// on the input bus. Check the reference at capture, both slots and wipe.
module tb_kv_row_check;
    localparam int N = 128, P = 16;
    logic clk, on, qk_take, hold_valid, hold_free, pend_valid;
    logic [2047:0] k_row, v_row, hold_k, hold_v;
    logic c_take, c_kind, fill_w, rd_s, drain;
    logic [N-1:0] c_byp;
    logic [1:0] slot_full;
    logic [3:0] rd_g;
    logic [P*2048-1:0] a_kv;
    wire hold_bad, slot_bad;
    ergo_kv_row_check dut (.*);
    task automatic tick;
        #1;
        if ({hold_bad, slot_bad} !== 2'b00) $fatal(1, "unexpected row status");
        clk = 1; #1; clk = 0;
    endtask
    task automatic present(input int id);
        for (int i=0; i<128; i++) begin
            k_row[16*i +: 16] = 16'(id*7 + 3*i);
            v_row[16*i +: 16] = 16'(id*13 + 9*i);
        end
        qk_take = 1; tick(); qk_take = 0;
    endtask
    task automatic held;
        hold_k = k_row; hold_v = v_row; hold_valid = 1;
        for (int i=0; i<128; i++)
            if (dut.hk[i] !== ^k_row[16*i +: 16] || dut.hv[i] !== ^v_row[16*i +: 16])
                $fatal(1, "held code %d", i);
        tick();
    endtask
    task automatic stage(input bit kind, input int lane);
        c_kind = kind; fill_w = kind; c_byp = '0; c_byp[lane] = 1;
        c_take = 1; tick(); c_take = 0; slot_full[kind] = 1;
        if (dut.code[kind] !== (kind ? dut.hv : dut.hk) || dut.lanes[kind] !== c_byp)
            $fatal(1, "slot code");
    endtask
    task automatic consume(input bit kind, input int lane, input logic [2047:0] row);
        rd_s = kind;
        for (int g=0; g<N/P; g++) begin
            rd_g = 4'(g); a_kv = '0;
            if (g == lane/P) a_kv[2048*(lane%P) +: 2048] = row;
            drain = g == N/P-1;
            tick();
        end
        drain = 0; slot_full[kind] = 0;
        if ({dut.code[kind],dut.lanes[kind],dut.lane_check[kind]} !== '0)
            $fatal(1, "slot clear");
    endtask
    logic [2047:0] first_k, first_v;
    initial begin
        clk=0; on=0; qk_take=0; hold_valid=0; hold_free=0; pend_valid=0;
        k_row='0; v_row='0; hold_k='0; hold_v='0;
        c_take=0; c_kind=0; fill_w=0; rd_s=0; drain=0; c_byp='0;
        slot_full=0; rd_g=0; a_kv='0; tick(); on=1;
        present(3); held(); first_k = hold_k; first_v = hold_v;
        present(41); pend_valid=1; repeat (3) tick();
        stage(0,127); stage(1,127); hold_free=1; tick();
        hold_free=0; hold_valid=0; tick(); pend_valid=0; held();
        consume(0,127,first_k); consume(1,127,first_v);
        stage(0,0); a_kv[0 +: 2048]=hold_k; rd_g=0; rd_s=0;
        stage(1,0);
        consume(0,0,hold_k); consume(1,0,hold_v);
        stage(0,32); on=0; tick();
        if ({dut.hk,dut.hv,dut.pk,dut.pv,dut.lanes[0],dut.code[0],dut.lane_check} !== '0)
            $fatal(1, "wipe");
        $display("PASS AP16 direct and pending K/V, first and last bypass lanes, two slots, drain and wipe");
        $finish;
    end
endmodule
