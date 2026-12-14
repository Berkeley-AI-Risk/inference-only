// The projection datapath of one of four cooperating dies.
// The benchmark explicitly sets N_LANES=128 and REAL_GCM=1.
// This variant permits reads of previously committed activation chunks.
//
// N_LANES lanes, one per HBM3E pseudo-channel (128 = 4 stacks x 32). Each lane streams
// its share of every matrix of the layer schedule (rows dealt to lanes, each row whole
// inside one lane) through its own ring buffer and page check (hbm_stream_lane).
//
// One lockstep consumer drives all lanes: in a clock where every lane has a released
// beat and the current segment's activation is ready, every lane multiplies its beat by
// the same broadcast chunk of 64 activation codes. All lanes hold the same number of
// rows of the same length for every segment, so they always need the same chunk.
// The consumer runs at 64 B per lane per clock (8,192 B/clk for 128 lanes), 1.71x the
// HBM3E rate assumed per pseudo-channel (37.5 B/clk), so after a dependency gap it can
// catch up on what the ring buffers prefetched during the gap.
//
// A segment is one weight matrix (or K or V record stream) of the layer, described by
// rows per lane, 64-byte beats per row, and the gap: clocks that must pass after the
// previous segment's last row before this segment's activation exists (norm, attention
// softmax, all-gather over the board links, quantization). Gap lengths come from the
// testbench configuration and are labelled there; they are the modelled part of this
// simulation. The activation is also physically written into the activation SRAM by the
// testbench at 64 codes per clock, and RUN can start with the first committed code chunk.
module hbm_die_stream #(
    parameter int N_LANES    = 128,
    parameter int BUF_BEATS  = 2048,
    parameter int PAGE_BEATS = 64,
    parameter int VERIFY_LAT = 40,
    parameter int MAX_SEGS   = 8,
    parameter int ACT_DEPTH  = 1024,    // 64-code chunks per activation bank (65,536 codes)
    parameter int ACC_BITS   = 40,
    parameter bit REAL_GCM   = 0
)(
    input  logic clk, rst_n,
    // configuration (written before go)
    input  logic        cfg_we,
    input  logic [3:0]  cfg_field,      // 0 rows, 1 beats per row, 2 gap, 3 layers, 4 segments, 5 total beats,
                                        // 6 MAC duty numerator, 7 MAC duty denominator (sensitivity only)
    input  logic [3:0]  cfg_seg,
    input  logic [31:0] cfg_data,
    input  logic        go,
    input  logic [255:0] key, model_id, layout_id,   // REAL_GCM: demo key and the admitted model's identity
    // activation SRAM write port (64 codes per clock) and its completion strobe
    input  logic        act_we,
    input  logic        act_bank,
    input  logic [$clog2(ACT_DEPTH)-1:0] act_addr,
    input  logic [1023:0] act_wdata,
    input  logic        act_loaded,     // pulse: next segment's activation is complete
    // pseudo-channel ports
    output logic [N_LANES-1:0]        req_valid,
    output logic [N_LANES-1:0]        req_tag,
    output logic [N_LANES*32-1:0]     req_addr,
    input  logic [N_LANES-1:0]        rsp_valid,
    input  logic [N_LANES-1:0]        rsp_tag,
    input  logic [N_LANES*512-1:0]    rsp_data,
    // results: all lanes report a row in the same clock
    output logic                      row_valid,
    output logic [N_LANES*ACC_BITS-1:0] row_sums,
    output logic [15:0]               row_layer,
    output logic [3:0]                row_seg,
    output logic [15:0]               row_index,
    output logic                      seg_done,      // with the segment's last row
    output logic                      run_done,
    // observation
    output logic [1:0]                phase,         // 0 idle/done, 1 gap, 2 run
    output logic                      consuming,
    output logic                      starved,       // running, some lane has no released beat
    output logic [N_LANES*32-1:0]     occupancy,
    output logic                      fault
);
    // ---------------- configuration ----------------
    logic [15:0] rows_cfg [0:MAX_SEGS-1];
    logic [15:0] bpr_cfg  [0:MAX_SEGS-1];
    logic [31:0] gap_cfg  [0:MAX_SEGS-1];
    logic [15:0] n_layers;
    logic [3:0]  n_segs;
    logic [31:0] total_beats;
    // MAC duty (sensitivity only): the consumer may take a beat in duty_num of every duty_den
    // clocks. 1/1 is the design (64 B per lane per clock).
    logic [7:0] duty_num = 1, duty_den = 1, duty_cnt;
    always_ff @(posedge clk) duty_cnt <= (!rst_n || duty_cnt + 1 >= duty_den) ? 0 : duty_cnt + 1;
    always_ff @(posedge clk) if (cfg_we) case (cfg_field)
        0: rows_cfg[cfg_seg] <= cfg_data[15:0];
        1: bpr_cfg[cfg_seg]  <= cfg_data[15:0];
        2: gap_cfg[cfg_seg]  <= cfg_data;
        3: n_layers <= cfg_data[15:0];
        4: n_segs   <= cfg_data[3:0];
        5: total_beats <= cfg_data;
        6: duty_num <= cfg_data[7:0];
        7: duty_den <= cfg_data[7:0];
        default: ;
    endcase

    // ---------------- activation SRAM: two banks, alternate segments ----------------
    logic [1023:0] act_mem [0:1][0:ACT_DEPTH-1];
    wire accept, prefix_ready, prefix_fault;
    always_ff @(posedge clk) if (accept) act_mem[act_bank][act_addr] <= act_wdata;

    // ---------------- consumer state ----------------
    typedef enum logic [1:0] {IDLE, GAP, RUN, DONE} st_t;
    st_t st;
    logic [15:0] layer;
    logic [3:0]  seg;
    logic [15:0] row, chunk;
    logic [31:0] timer;
    logic        bank;
    wire [N_LANES-1:0] avail, lane_fault, lane_row_valid;
    wire all_avail = &avail;
    wire consume = (st == RUN) && prefix_ready && all_avail && !fault && duty_cnt < duty_num;
    wire first_chunk = chunk == 0;
    wire last_chunk  = chunk == bpr_cfg[seg] - 1;
    wire last_row    = row == rows_cfg[seg] - 1;
    wire [1023:0] act = act_mem[bank][chunk[$clog2(ACT_DEPTH)-1:0]];
    activation_prefix #(.DEPTH(ACT_DEPTH)) prefix (
        .clk, .rst_n, .live(st==GAP || st==RUN), .bank, .length(bpr_cfg[seg]), .chunk(st==GAP ? 16'd0 : chunk),
        .act_we, .act_bank, .act_addr, .act_loaded,
        .retire(consume && last_chunk && last_row), .accept, .ready(prefix_ready), .fault(prefix_fault));
    assign fault = prefix_fault || (|lane_fault);
    assign phase = st == GAP ? 2'd1 : st == RUN ? 2'd2 : 2'd0;
    assign consuming = consume;
    assign starved = (st == RUN) && !all_avail && duty_cnt < duty_num;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            st <= IDLE; layer <= 0; seg <= 0; row <= 0; chunk <= 0; timer <= 0;
            bank <= 0; seg_done <= 0; run_done <= 0;
            row_layer <= 0; row_seg <= 0; row_index <= 0;
        end else begin
            seg_done <= 0;
            case (st)
                IDLE: if (go) begin st <= GAP; timer <= 0; end
                GAP: begin
                    timer <= timer + 1;
                    if (timer >= gap_cfg[seg] && (accept || prefix_ready)) begin
                        st <= RUN; row <= 0; chunk <= 0;
                    end
                end
                RUN: if (consume) begin
                    row_layer <= layer; row_seg <= seg; row_index <= row;
                    if (!last_chunk) chunk <= chunk + 1;
                    else begin
                        chunk <= 0;
                        if (!last_row) row <= row + 1;
                        else begin
                            seg_done <= 1;
                            bank <= !bank;
                            timer <= 0;
                            if (seg == n_segs - 1) begin
                                seg <= 0;
                                if (layer == n_layers - 1) st <= DONE;
                                else begin layer <= layer + 1; st <= GAP; end
                            end else begin seg <= seg + 1; st <= GAP; end
                        end
                    end
                end
                DONE: run_done <= 1;
                default: ;
            endcase
        end
    end

    // ---------------- lanes ----------------
    for (genvar l = 0; l < N_LANES; l++) begin : lanes
        logic signed [ACC_BITS-1:0] s;
        logic [31:0] occ, ra;
        hbm_stream_lane #(.BUF_BEATS(BUF_BEATS), .PAGE_BEATS(PAGE_BEATS), .VERIFY_LAT(VERIFY_LAT),
                          .ACC_BITS(ACC_BITS), .REAL_GCM(REAL_GCM)) lane (
            .clk, .rst_n, .total_beats, .go(st != IDLE), .key, .model_id, .layout_id,
            .page_base(32'(l) << 24),
            .req_valid(req_valid[l]), .req_tag(req_tag[l]), .req_addr(ra),
            .rsp_valid(rsp_valid[l]), .rsp_tag(rsp_tag[l]), .rsp_data(rsp_data[512*l +: 512]),
            .beat_avail(avail[l]), .consume, .first_chunk, .last_chunk, .act,
            .row_valid(lane_row_valid[l]), .row_sum(s), .occupancy(occ), .fault(lane_fault[l]));
        assign req_addr[32*l +: 32] = ra;
        assign row_sums[ACC_BITS*l +: ACC_BITS] = s;
        assign occupancy[32*l +: 32] = occ;
    end
    assign row_valid = lane_row_valid[0];
endmodule
