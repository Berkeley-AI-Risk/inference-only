// Untrusted fixed-latency link model. A FIFO of ciphertext quartets
// holds one complete group (24 packets to each of three peers). A launch
// shift register controls maturation without advancing the data on stalls.
// Rank 0 occupies the low slices. Ready/valid complete on all ranks at once.
// Only the receiving die can authorize use of a received packet.
module q533_fabric #(parameter int LATENCY=300)(
    input logic clk, rst_n, clear,
    input logic [3:0] tx_valid,
    input logic [7:0] tx_dst,
    input logic [10239:0] tx_data,
    output logic [3:0] tx_ready, rx_valid,
    output logic [10239:0] rx_data,
    input logic [3:0] rx_ready,
    output logic fault
);
    localparam int DEPTH=72;
    localparam int W=$clog2(DEPTH+1);
    logic [10239:0] frames[DEPTH];
    logic [W-1:0] wr_ptr, rd_ptr, used, mature;
    logic [LATENCY-1:0] flight;
    wire [1:0] delta = tx_dst[1:0];
    wire rotation = delta!=0 && tx_dst[3:2]==delta+2'd1 &&
                    tx_dst[5:4]==delta+2'd2 && tx_dst[7:6]==delta+2'd3;
    wire malformed = &tx_valid && !rotation;
    wire live = rst_n && !clear && !fault && !malformed;
    wire arrives = flight[LATENCY-1];
    wire push = live && &tx_valid && used<W'(DEPTH);
    wire pop = live && &rx_ready && (arrives || mature!=0);
    assign tx_ready = {4{push}};
    assign rx_valid = {4{pop}};


    // Latch the destination permutation with the data. Changing the next
    // send offset while older packets are in flight cannot redirect them.
    logic [10239:0] routed;
    for (genvar i=0; i<4; i++) begin : rotate
        assign rx_data[2560*i +: 2560] = pop ? frames[rd_ptr][2560*i +: 2560] : 2560'b0;
        localparam int A=(i+3)%4, B=(i+2)%4, C=(i+1)%4;
        assign routed[2560*i +: 2560] =
            delta==1 ? tx_data[2560*A +: 2560] :
            delta==2 ? tx_data[2560*B +: 2560] : tx_data[2560*C +: 2560];
    end
    always_ff @(posedge clk) begin
        if (!rst_n || clear) fault<=0;
        else if (malformed) fault<=1;
        if (!live) begin
            wr_ptr<='0; rd_ptr<='0; used<='0; mature<='0; flight<='0;
        end else begin
            flight<=(flight<<1) | LATENCY'(push);
            used<=used + W'(push) - W'(pop);
            mature<=mature + W'(arrives) - W'(pop);
            if (push) begin
                frames[wr_ptr]<=routed;
                wr_ptr<=wr_ptr==W'(DEPTH-1) ? '0 : wr_ptr+1'b1;
            end
            if (pop) rd_ptr<=rd_ptr==W'(DEPTH-1) ? '0 : rd_ptr+1'b1;
        end
    end
endmodule
