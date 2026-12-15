// Four real peers. Test-only control of untrusted wire delays and data.
module striped_tb #(parameter integer PIPELINES=4) (
    input logic clk, rst_n, wipe, enable,
    input logic [3:0] start, hold_tx, hold_rx,
    input logic [2:0] tamper,
    input logic [2559:0] replay,
    input logic bad_route,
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
    output logic [3:0] sent, received, tx_valid,
    output logic [7:0] tx_dst,
    output logic [10239:0] tx_data,
    input logic [255:0] master,sample,input logic [127:0] device_id,
    output logic keys_ready,key_fault,
    output logic commit,rejected,output logic [3:0] vv,
    output logic [1023:0] hashes,
    input logic [19:0] available,
    output logic [3:0] offered,issued,rx_ready,
    output logic net_fault
);
    wire [4095:0] traffic;
    wire take;
    wire [1023:0] installed_pages;
    wire [255:0] grant_key;
    wire [127:0] card_id;
    w4_keys ladder(.clk,.por_n(rst_n),.purge(!rst_n),.sealed(1'b1),.debug_closed(1'b1),
        .epoch_ok(1'b1),.health_ok(1'b1),.sample_valid(1'b1),.sample,.master,
        .authority(256'd158),.device_id,.pages({256'd4,256'd3,256'd2,256'd1}),.session,
        .take,.ready(keys_ready),.fault(key_fault),.traffic,.installed_pages,.grant_key,.card_id);

    wire [10239:0] rx_data;
    q533_fabric fabric (
        .clk, .rst_n, .clear(wipe || !enable),
        .tx_valid(tx_valid & ~hold_tx),
        .tx_dst(tx_dst ^ {7'b0,bad_route}), .tx_data,
        .tx_ready(sent), .rx_valid(received), .rx_data,
        .rx_ready(rx_ready & ~hold_rx), .fault(net_fault)
    );
    logic [2559:0] altered;
    always_comb begin
        case (tamper)
            1: altered=rx_data[2559:0] ^ 2560'd1;
            2: altered=replay;
            3: altered={rx_data[2559:2304],replay[2303:0]};
            4: altered=rx_data[5119:2560];
            5: altered=rx_data[2559:0] ^ (2560'd1<<2048);
            default: altered=rx_data[2559:0];
        endcase
    end
    for (genvar r=0;r<4;r++) begin: rank

        // Static wiring. The root, authority and other dies' local keys
        // never appear at this die's boundary.
        wire [1535:0] routes;
        for(genvar j=0;j<3;j++) begin : directed
            localparam integer DST=(r+1+j)%4, SRC=(r+3-j)%4;
            assign routes[256*j+:256]=traffic[256*(4*r+DST)+:256];
            assign routes[768+256*j+:256]=traffic[256*(4*SRC+r)+:256];
        end
        assign offered[r]=die.offer;
        assign issued[r]=die.accept_tx;
        q533_exchange_striped #(.PIPELINES(PIPELINES)) die (
            .clk,.rst_n,.wipe,.enable,.start(start[r]),.rank_id(2'(r)),
            .routes,.view_valid(vv[r]),.view(hashes[256*r+:256]),.session,.layer,.kind,.position,.packets,.available(available[5*r+:5]),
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
    w4_agree vote(.clk,.live(rst_n && !wipe && enable),
        .abort_tx(net_fault || (|fault)),.start,.done,.valid(vv),
        .packets({4{packets}}),.digest(hashes),.commit,.fault(rejected));
endmodule
