// Simulation perturbations live outside the die and the fabric.
module q533_exchange_test (
    input logic clk, rst_n, wipe, enable,
    input logic [3:0] start, hold_tx, hold_rx,
    input logic [2:0] tamper,
    input logic save, bad_route,
    input logic [255:0] key,
    input logic [31:0] session,
    input logic [5:0] layer, input logic [3:0] kind,
    input logic [15:0] position, input logic [4:0] packets,
    output logic [19:0] rd_index,
    input logic [8191:0] rd_data,
    output logic [3:0] wr_valid, done, busy, fault,
    output logic [7:0] wr_rank,
    output logic [19:0] wr_index,
    output logic [8191:0] wr_data,
    output logic [3:0] sent, received,
    output logic net_fault
);
    wire [3:0] tx_valid, rx_ready;
    wire [7:0] tx_dst;
    wire [10239:0] tx_data, rx_data;
    q533_fabric fabric (
        .clk, .rst_n, .clear(wipe || !enable),
        .tx_valid(tx_valid & ~hold_tx),
        .tx_dst(tx_dst ^ {7'b0,bad_route}), .tx_data,
        .tx_ready(sent), .rx_valid(received), .rx_data,
        .rx_ready(rx_ready & ~hold_rx), .fault(net_fault)
    );
    logic [2559:0] stale, altered;
    always_ff @(posedge clk) if (received[0] && save) stale<=rx_data[2559:0];
    always_comb begin
        case (tamper)
            1: altered=rx_data[2559:0] ^ 2560'd1;
            2: altered=stale;
            3: altered={rx_data[2559:2304],stale[2303:0]};
            4: altered=rx_data[5119:2560];
            5: altered=rx_data[2559:0] ^ (2560'd1<<2048);
            default: altered=rx_data[2559:0];
        endcase
    end
    for (genvar r=0;r<4;r++) begin: rank
        q533_exchange die (
            .clk,.rst_n,.wipe,.enable,.start(start[r]),.rank_id(2'(r)),
            .key,.session,.layer,.kind,.position,.packets,
            .rd_index(rd_index[5*r +: 5]),.rd_data(rd_data[2048*r +: 2048]),
            .wr_valid(wr_valid[r]),.wr_rank(wr_rank[2*r +: 2]),
            .wr_index(wr_index[5*r +: 5]),.wr_data(wr_data[2048*r +: 2048]),
            .done(done[r]),.busy(busy[r]),.fault(fault[r]),
            .tx_valid(tx_valid[r]),.tx_dst(tx_dst[2*r +: 2]),
            .tx_data(tx_data[2560*r +: 2560]),.tx_ready(sent[r]),
            .rx_valid(received[r]),.rx_data(r==0 ? altered : rx_data[2560*r +: 2560]),
            .rx_ready(rx_ready[r])
        );
    end
endmodule
