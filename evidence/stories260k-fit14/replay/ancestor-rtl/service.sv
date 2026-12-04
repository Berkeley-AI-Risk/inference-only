`timescale 1ns/1ps
module stories260k_service #(parameter integer BIT_CLOCKS=234) (
    input wire clk, rst_n, uart_rx,
    output wire uart_tx
);
    `include "geometry.svh"
    wire rx_valid, tx_ready;
    wire [7:0] rx_byte;
    fixed_uart_rx #(.CLKS_PER_BIT(BIT_CLOCKS)) rx (
        .clk(clk), .rst_n(rst_n), .serial_i(uart_rx),
        .byte_valid_o(rx_valid), .byte_o(rx_byte)
    );
    function automatic [7:0] crc8(input [7:0] crc, input [7:0] b);
        reg [7:0] c;
        begin
            c=crc^b;
            for (integer i=0; i<8; i=i+1)
                c=c[7] ? (c<<1)^8'h07 : c<<1;
            crc8=c;
        end
    endfunction
    logic [2:0] rx_index, tx_index;
    logic [7:0] opcode, low_byte, high_byte, checksum;
    logic sending;
    wire byte_in = rst_n && rx_valid && !sending;
    wire packet = byte_in && rx_index==4;
    wire well_formed = checksum==rx_byte && high_byte[7:4]==0 && opcode<=2;
    wire [11:0] argument = {high_byte[3:0],low_byte};
    wire clear = packet && well_formed && opcode==2 && argument==0;
    logic [7:0] length, cached;
    wire busy, done, tape_read;
    wire [6:0] tape_addr;
    wire [8:0] winner;
    wire append_ok = packet && !busy && well_formed && opcode==0 &&
                     argument<TP_VOCAB && length<TP_CONTEXT;
    wire start = packet && !busy && well_formed && opcode==1 && argument==0 &&
                 length!=0 && length<=TP_CONTEXT;
    wire respond = clear || done || (packet && !busy && !start);
    logic [7:0] kind;
    wire [8:0] response_token = done ? winner : 9'd0;
    always_comb begin
        if (clear) kind=8'h82;
        else if (done) kind=8'h81;
        else if (!well_formed) kind=8'hcf;
        else if (append_ok) kind=8'h80;
        else kind=8'hc0 | opcode;
    end
    wire [35:0] tape_word;
    wire signed [9:0] tape_data = $signed({1'b0,tape_word[8:0]});
    wire [8:0] tape_write_data = done ? winner : argument[8:0];
    SDPX9B #(.BIT_WIDTH_0(9), .BIT_WIDTH_1(9), .READ_MODE(1'b0),
             .RESET_MODE("SYNC"), .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) tape_ram (
        .CLKA(clk), .CEA(append_ok || done), .ADA({3'b000,length,3'b000}),
        .DI({27'b0,tape_write_data}), .BLKSELA(3'b0),
        .CLKB(clk), .CEB(tape_read), .ADB({4'b0,tape_addr,3'b000}),
        .DO(tape_word), .BLKSELB(3'b0), .OCE(1'b0), .RESET(1'b0)
    );
    stories260k_core core (.clk(clk),.rst_n(rst_n),.cancel(clear),.start(start),
                           .first_pos(cached[6:0]),.last_pos(7'(length-1'b1)),
                           .busy(busy),.done(done),.winner(winner),.tape_read(tape_read),
                           .tape_addr(tape_addr),.tape_data(tape_data));

    logic [7:0] response_kind, response_low, response_high, response_crc;
    logic [7:0] tx_byte;
    always_comb case (tx_index)
        1: tx_byte=response_kind;
        2: tx_byte=response_low;
        3: tx_byte=response_high;
        4: tx_byte=response_crc;
        default: tx_byte=0;
    endcase
    fixed_uart_tx #(.CLKS_PER_BIT(BIT_CLOCKS)) tx (
        .clk(clk), .rst_n(rst_n), .byte_valid_i(respond || (sending && tx_index<5)),
        .byte_ready_o(tx_ready), .byte_i(respond ? 8'h5a : tx_byte), .serial_o(uart_tx)
    );
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            rx_index<=0; tx_index<=0; sending<=0; length<=0; cached<=0;
            opcode<=0; low_byte<=0; high_byte<=0; checksum<=0;
            response_kind<=0; response_low<=0; response_high<=0; response_crc<=0;
        end else begin
            if (clear) begin length<=0; cached<=0; end
            else if (done) begin cached<=length; length<=length+1'b1; end
            else if (append_ok) length<=length+1'b1;
            if (byte_in) case (rx_index)
                0: if (rx_byte==8'ha5) begin checksum<=crc8(0,rx_byte); rx_index<=1; end
                1: begin opcode<=rx_byte; checksum<=crc8(checksum,rx_byte); rx_index<=2; end
                2: begin low_byte<=rx_byte; checksum<=crc8(checksum,rx_byte); rx_index<=3; end
                3: begin high_byte<=rx_byte; checksum<=crc8(checksum,rx_byte); rx_index<=4; end
                default: rx_index<=0;
            endcase
            if (respond) begin
                rx_index<=0; sending<=1; tx_index<=1;
                response_kind<=kind;
                response_low<=response_token[7:0];
                response_high<={7'd0,response_token[8]};
            end else if (sending) begin
                if (tx_index==1)
                    response_crc<=crc8(crc8(crc8(crc8(0,8'h5a),response_kind),
                                           response_low),response_high);
                if (tx_ready) begin
                    if (tx_index==5) sending<=0;
                    else tx_index<=tx_index+1'b1;
                end
            end
        end
    end
endmodule
