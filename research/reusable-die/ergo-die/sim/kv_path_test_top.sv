// kv_path_test_top: ergo_kv_path (with its openers, sealer, key context and the real ergo_attention) for
// sim/tb_kv_path.cpp. The testbench plays the core (announces, the
// lanes' lockstep beats, the write-address query), the vector path (qk_valid, attn_q) and the K/V memory.
// TEST-ONLY OBSERVATIONS: tb_record_key shows the on-die record key (the working key ergo_kv_ctx derives
// from the unchanged kv_record_kdf's key, while the keys are ready; tb_key_epoch its epoch) so the testbench can open the written records with OpenSSL; dbg_start pulses when an attention
// run starts; dbg_wst is the writer's state. The die has no such ports.
// The release monitor mon_* (below), written apart from the path's own join.
module kv_path_test_top #(
    parameter int N_LANES = 8, parameter int AP = 4, parameter int ACH = 2, parameter int WIN = 16,
    parameter int SLOTS = 2, parameter int LAYERS = 2, parameter int CTX_MAX = 64, parameter int MAXCTX = 64,
    parameter logic [31:0] KV_LO = 32'h0000_1000, parameter logic [31:0] KV_HI = 32'h0000_2000,
    parameter int REGQ = 8, parameter int WR_TIMEOUT = 1024,
    parameter EXP_ROM_FILE = "softmax-exp2.hex"
)(
    input  logic clk, rst_n, wipe, permit,
    input  logic [2:0] rank,
    input  logic [255:0] seed,
    output logic kv_fault, kv_logic_fault, attn_err,
    output logic [1:0] erase_done,
    input  logic sess_bind_valid, output logic sess_bind_ready, input logic [7:0] sess_bind_user,
    input  logic [SLOTS-1:0] sess_end,
    output logic [SLOTS-1:0] sess_bound, kv_ctx_full,
    input  logic reg_valid, output logic reg_ready,
    input  logic [7:0] reg_layer, reg_user, input logic reg_kind, reg_glob,
    input  logic [19:0] reg_pos, input logic [20:0] reg_len, input logic [31:0] reg_base,
    input  logic [4:0] q_role, input logic [7:0] q_layer, q_user, input logic [19:0] q_pos,
    output logic kv_ok,
    input  logic kv_beat_valid, output logic kv_beat_ready,
    input  logic [N_LANES*512-1:0] beats,
    output logic [7:0] wq_layer, wq_user, output logic wq_kind,
    input  logic [31:0] wq_base, wq_beats,
    output logic kv_wr_idle,
    input  logic [31:0] qk_seq,
    input  logic qk_valid,
    input  logic [7:0] qk_layer, qk_user, input logic [19:0] qk_pos, input logic qk_glob,
    input  logic [2047:0] k_row, v_row,
    input  logic [8*2048-1:0] attn_q,
    output logic ao_valid, ao_valid_n,
    output logic [31:0] ao_seq,
    output logic [8*128-1:0] ao_parity,
    output logic [8*2048-1:0] ao,
    output logic [7:0] ao_layer, ao_user,
    output logic kv_wr_valid, input logic kv_wr_ready,
    output logic [6:0] kv_wr_lane, output logic [31:0] kv_wr_addr, output logic [511:0] kv_wr_data, output logic kv_wr_last,
    input  logic kv_wr_ack_valid, kv_wr_ack_error, output logic kv_wr_ack_ready,
    output logic [3:0] attn_phase,
    output logic kv_idle,
    output logic [255:0] tb_record_key,
    output logic [31:0] tb_key_epoch,
    output logic tb_keys_ready,
    output logic dbg_start,
    output logic [2:0] dbg_wst,
    output logic [31:0] mon_xfers, mon_partial, mon_lost, mon_unready
);
    ergo_kv_path #(.N_LANES(N_LANES), .AP(AP), .ACH(ACH), .WIN(WIN), .SLOTS(SLOTS), .LAYERS(LAYERS), .CTX_MAX(CTX_MAX),
                   .MAXCTX(MAXCTX), .KV_LO(KV_LO), .KV_HI(KV_HI), .REGQ(REGQ), .WR_TIMEOUT(WR_TIMEOUT), .EXP_ROM_FILE(EXP_ROM_FILE)) dut (
        .clk, .rst_n, .wipe, .permit, .rank, .kv_entropy_seed_emulation(seed), .kv_fault, .kv_logic_fault, .attn_err, .erase_done,
        .sess_bind_valid, .sess_bind_ready, .sess_bind_user, .sess_end, .sess_bound, .kv_ctx_full,
        .reg_valid, .reg_ready, .reg_layer, .reg_user, .reg_kind, .reg_glob, .reg_pos, .reg_len, .reg_base,
        .q_role, .q_layer, .q_user, .q_pos, .kv_ok, .kv_beat_valid, .kv_beat_ready, .beats,
        .wq_layer, .wq_user, .wq_kind, .wq_base, .wq_beats, .kv_wr_idle,
        .qk_valid, .qk_seq, .qk_layer, .qk_user, .qk_pos, .qk_glob, .k_row, .v_row, .attn_q, .ao_valid, .ao_valid_n, .ao_seq, .ao_parity, .ao, .ao_layer, .ao_user,
        .kv_wr_valid, .kv_wr_ready, .kv_wr_lane, .kv_wr_addr, .kv_wr_data, .kv_wr_last,
        .kv_wr_ack_valid, .kv_wr_ack_error, .kv_wr_ack_ready, .attn_phase, .kv_idle);
    assign tb_record_key = dut.ctx.obs_work_key;
    assign tb_key_epoch = dut.ctx.obs_epoch;
    assign tb_keys_ready = dut.ctx.keys_ready;
    assign dbg_start = dut.a_start;
    assign dbg_wst = dut.wst;
    // TEST-ONLY MONITOR of the row release. It looks only at each opener's own row_valid and row_ready
    // ports, at walker C's row (which lanes it keeps) and at the staging's slot_full bits, not at the path's join:
    //   mon_xfers    clocks in which some opener released a row (row_valid && row_ready)
    //   mon_partial  times a staging slot went from empty to full after a clock in which the lanes that released a
    //                row were not exactly the lanes that walker C's row keeps (a row staged without every release)
    //   mon_lost     clocks in which some opener released a row and no staging slot went from empty to full
    //   mon_unready  clocks in which some opener saw row_ready without row_valid
    logic [N_LANES-1:0] m_valid, m_ready, m_rel_q, m_keep_q;
    logic [1:0] m_full_q;
    for (genvar l = 0; l < N_LANES; l++) begin : mon
        assign m_valid[l] = dut.lanes[l].open.row_valid;
        assign m_ready[l] = dut.lanes[l].open.row_ready;
    end
    wire [1:0] m_rise = dut.slot_full & ~m_full_q;
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            mon_xfers <= '0; mon_partial <= '0; mon_lost <= '0; mon_unready <= '0; m_rel_q <= '0; m_keep_q <= '0; m_full_q <= '0;
        end else begin
            m_rel_q <= m_valid & m_ready; m_keep_q <= dut.c_keep; m_full_q <= dut.slot_full;
            if ((m_valid & m_ready) != '0) mon_xfers <= mon_xfers + 1;
            if ((m_ready & ~m_valid) != '0) mon_unready <= mon_unready + 1;
            if (m_rise != '0 && m_rel_q != m_keep_q) mon_partial <= mon_partial + 1;
            if (m_rise == '0 && m_rel_q != '0) mon_lost <= mon_lost + 1;
        end
    end
endmodule
