// Each die receives only its three transmit and three receive credentials.
// Direction is the locally scheduled rotation, never a wire header.
module w4_route_keys(
    input wire clk,live,capture,
    input wire [1535:0] routes,
    input wire [1:0] tx_delta,rx_delta,
    output wire [255:0] tx_key,rx_key,
    output wire damaged
);
    reg [1535:0] saved;
    reg [5:0] parity;
    for(genvar i=0;i<6;i++) begin : check
        wire [255:0] data=routes[i*256+:256];
        always @(posedge clk) begin
            if(!live) begin saved[i*256+:256]<=0;parity[i]<=0;end
            else if(capture) begin saved[i*256+:256]<=data;parity[i]<=^data;end
        end
    end
    wire [5:0] invalid;
    for(genvar i=0;i<6;i++) begin : compare
        assign invalid[i]=parity[i]!=^saved[i*256+:256];
    end
    assign damaged=|invalid;
    assign tx_key=tx_delta==1 ? saved[255:0] :
                  tx_delta==2 ? saved[511:256] : saved[767:512];
    assign rx_key=rx_delta==1 ? saved[1023:768] :
                  rx_delta==2 ? saved[1279:1024] : saved[1535:1280];
endmodule
