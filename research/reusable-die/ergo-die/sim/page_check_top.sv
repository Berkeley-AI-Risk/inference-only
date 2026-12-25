// page_check_top: NL opener lanes and one ergo_page_check, for sim/tb_page_check.cpp. The lanes
// are wired as ergo_die wires them (one consumer for all lanes, page_base = {rank, lane} << 22). RC = 0 builds
// the lanes alone (the control: the tag is the only check).
module page_check_top #(
    parameter int NL = 4,
    parameter bit RC = 1,
    parameter int HASH_SHARE = 1,
    parameter int PAGE_BEATS = 68,
    parameter int BUF_BEATS = 2048,
    parameter int RXQ = 128,
    parameter int ROOT_PAGES = 256,
    parameter int ROOTS_PER_BLOCK = 4,
    parameter int ROOT_SPLIT = -1,
    parameter int ROOT_HI_BASE = 0,
    parameter int LANE_SLOTS = 16,
    parameter int SLICE_SLOTS = 16,
    parameter logic [255:0] MODEL = '0,
    parameter logic [255:0] LAYOUT = '0,
    parameter int NLP = NL < 3 ? 3 : NL       // derived: the 32-bit-per-lane ports are at least 96 bits (C++ arrays)
)(
    input  logic clk, rst_n, go, wipe, session_n, key_valid,
    input  logic [255:0] private_key,
    output logic key_ready,
    input  logic [31:0] desc_count,
    output logic [NLP*32-1:0] walk_idx,
    input  logic [NLP*32-1:0] walk_base, walk_beats,
    input  logic [NL*3-1:0]  walk_kind,
    output logic [NL-1:0] req_valid, req_tag,
    output logic [NLP*32-1:0] req_addr,
    input  logic [NL-1:0] rsp_valid, rsp_tag,
    input  logic [NL*512-1:0] rsp_data,
    output logic [NL-1:0] beat_avail,
    output logic [NL*512-1:0] head_beat,
    input  logic consume, mac_en, first, last,
    input  logic [2:0] kind,
    input  logic [7:0] beat_idx,
    output logic [NL-1:0] lane_fault, open_fault,
    input  logic [2:0] rank,
    input  logic load_valid,
    input  logic [511:0] load_data,
    input  logic load_ok,                 // the verifier's verdict on the block being loaded (the bench stands in for it)
    input  logic admitted,
    output logic table_ok, grant, check_fault,
    output logic [5:0] cause,
    output logic [1:0] erase_done,
    output logic [31:0] slices_granted,
    output logic [15:0] lane_used_max, slice_used_max
);
    logic [NL-1:0] kr, rc_start, rc_pv, rc_pf, rc_room;
    logic [NL*512-1:0] rc_pd;
    logic [NL*32-1:0] rc_pp;
    logic [1:0] le [0:NL-1];
    logic [1:0] ce;
    logic [2047:0] x;
    always_comb for (int j = 0; j < 128; j++) x[16*j +: 16] = 16'(j * 37 + 11);
    for (genvar l = 0; l < NL; l++) begin : lanes
        /* verilator lint_off PINCONNECTEMPTY */
        ergo_stream_lane_open #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .RXQ(RXQ), .MODEL(MODEL), .LAYOUT(LAYOUT),
                                .ROOT_CHECK(RC)) lane (
            .clk, .rst_n, .go, .desc_count, .walk_idx(walk_idx[32*l +: 32]), .walk_adv(),
            .walk_base(walk_base[32*l +: 32]), .walk_beats(walk_beats[32*l +: 32]), .walk_kind(walk_kind[3*l +: 3]),
            .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(req_addr[32*l +: 32]),
            .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
            .beat_avail(beat_avail[l]), .head_beat(head_beat[512*l +: 512]), .consume, .mac_en, .is_scale(1'b0), .first, .last,
            .kind, .blk_mode(1'b0), .beat_idx, .cmw(8'sd0), .int_lsb(6'sd0), .bf_lsb(11'sd0), .x, .xe(32'd0), .xetok(8'd0),
            .row_valid(), .row_sum(), .row_lsb8(), .bad_weight(), .occupancy(), .fault(lane_fault[l]), .fault_rx(),
            .session_n, .key_valid, .key_ready(kr[l]), .private_key, .page_base({rank, 7'(l), 22'd0}), .wipe,
            .erase_done(le[l]), .open_fault(open_fault[l]),
            .rc_start(rc_start[l]), .rc_plain_valid(rc_pv[l]), .rc_plain_first(rc_pf[l]), .rc_plain_data(rc_pd[512*l +: 512]),
            .rc_plain_page(rc_pp[32*l +: 32]), .rc_room(rc_room[l]), .rc_grant(grant));
        /* verilator lint_on PINCONNECTEMPTY */
    end
    assign key_ready = &kr;
    if (NLP > NL) begin : pad
        assign walk_idx[NLP*32-1:NL*32] = '0; assign req_addr[NLP*32-1:NL*32] = '0;
        wire unused_pad = ^{walk_base[NLP*32-1:NL*32], walk_beats[NLP*32-1:NL*32]};
    end
    always_comb begin
        erase_done = ce;
        for (int l = 0; l < NL; l++) erase_done = erase_done & le[l];
    end
    if (RC) begin : chk
        ergo_page_check #(.N_LANES(NL), .PAGE_BEATS(PAGE_BEATS), .ROOT_PAGES(ROOT_PAGES), .ROOTS_PER_BLOCK(ROOTS_PER_BLOCK),
                          .ROOT_SPLIT(ROOT_SPLIT), .ROOT_HI_BASE(ROOT_HI_BASE), .HASH_SHARE(HASH_SHARE), .LANE_SLOTS(LANE_SLOTS), .SLICE_SLOTS(SLICE_SLOTS)) check (
            .clk, .rst_n, .wipe, .rank, .blind(256'd0), .lane_start(rc_start), .lane_room(rc_room),
            .plain_valid(rc_pv), .plain_first(rc_pf), .plain_data(rc_pd), .plain_page(rc_pp), .grant,
            .load_valid, .load_data, .load_ok, .admitted, .table_ok, .erase_done(ce), .slices_granted, .lane_used_max, .slice_used_max,
            .fault(check_fault), .cause);
    end else begin : nochk
        assign rc_room = '1; assign grant = 1'b0; assign table_ok = 1'b0; assign check_fault = 1'b0; assign cause = '0;
        assign ce = 2'b11; assign slices_granted = '0; assign lane_used_max = '0; assign slice_used_max = '0;
        wire unused = ^{rc_start, rc_pv, rc_pf, rc_pd, rc_pp, load_valid, load_data, load_ok, admitted};
    end
endmodule
