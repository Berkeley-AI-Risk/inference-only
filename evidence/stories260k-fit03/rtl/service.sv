`timescale 1ns/1ps
module stories260k_service #(parameter integer BIT_CLOCKS=234) (
    input wire clk, rst_n, uart_rx,
    output wire uart_tx
);
    `include "geometry.svh"
    localparam integer TIMEOUT = 40*BIT_CLOCKS;
    localparam integer TIMER_BITS = $clog2(TIMEOUT+1);
    wire rx_valid, tx_ready;
    wire [7:0] rx_byte;
    fixed_uart_rx #(.CLKS_PER_BIT(BIT_CLOCKS)) rx (
        .clk(clk), .rst_n(rst_n), .serial_i(uart_rx),
        .byte_valid_o(rx_valid), .byte_o(rx_byte));
    function automatic [7:0] crc8(input [7:0] crc, input [7:0] b);
        reg [7:0] c;
        begin
            c = crc ^ b;
            for (integer i=0; i<8; i=i+1) c = (c<<1) ^ (c[7] ? 8'h07 : 8'h00);
            crc8 = c;
        end
    endfunction

    logic [4:0] rx_index;
    logic [2:0] tx_index;
    logic [7:0] opcode, low_byte, high_byte, checksum;
    logic [127:0] pending_seed;
    logic [TIMER_BITS-1:0] wait_clocks;
    logic sending;
    wire byte_in = rst_n && rx_valid && !sending;
    wire settings = rx_index >= 2 && opcode == 3;
    wire packet = byte_in && (settings ? rx_index == 19 : rx_index == 4);
    wire timed_out = rst_n && settings && !sending && !rx_valid && wait_clocks == TIMEOUT-1;
    wire valid_crc = checksum == rx_byte;
    wire normal = packet && !settings && valid_crc && high_byte[7:4] == 0 && opcode <= 2;
    wire [11:0] argument = {high_byte[3:0],low_byte};
    wire clear = normal && opcode == 2 && argument == 0;
    logic [7:0] length, cached;
    wire core_busy, sample_busy, done, tape_read, score_write;
    wire busy = core_busy || sample_busy;
    wire [6:0] tape_addr;
    wire [8:0] winner, score_index;
    wire signed [39:0] score;
    wire append_ok = normal && !busy && opcode == 0 && argument < TP_VOCAB && length < TP_CONTEXT;
    wire start = normal && !busy && opcode == 1 && argument == 0 && length != 0 && length <= TP_CONTEXT;
    wire seed_write = packet && settings && valid_crc && low_byte == 2 && !busy && length == 0;
    wire respond = clear || done || (!busy && (timed_out || (packet && !start)));
    wire [8:0] response_token = done ? winner : seed_write ? 9'd2 : 9'd0;
    logic [7:0] kind;
    always_comb begin
        if (clear) kind=8'h82;
        else if (done) kind=8'h81;
        else if (timed_out || !valid_crc) kind=8'hcf;
        else if (seed_write) kind=8'h83;
        else if (settings) kind=low_byte<=3 ? 8'hc3 : 8'hcf;
        else if (!normal) kind=8'hcf;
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
        .first_pos(cached[6:0]),.last_pos(7'(length-1'b1)),.busy(core_busy),
        .score_write(score_write),.score_index(score_index),.score(score),
        .tape_read(tape_read),.tape_addr(tape_addr),.tape_data(tape_data));
    stories260k_sampler sampler (.clk(clk),.rst_n(rst_n),.clear(clear),.seed_write(seed_write),
        .seed_in(pending_seed),.score_write(score_write),.score_index(score_index),
        .score(score),.busy(sample_busy),.done(done),.token(winner));

    logic [7:0] response_kind, response_low, response_high, response_crc, tx_byte;
    always_comb case (tx_index)
        1: tx_byte=response_kind;
        2: tx_byte=response_low;
        3: tx_byte=response_high;
        4: tx_byte=response_crc;
        default: tx_byte=0;
    endcase
    fixed_uart_tx #(.CLKS_PER_BIT(BIT_CLOCKS)) tx (
        .clk(clk),.rst_n(rst_n),.byte_valid_i(respond || (sending && tx_index<5)),
        .byte_ready_o(tx_ready),.byte_i(respond ? 8'h5a : tx_byte),.serial_o(uart_tx));

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            rx_index<=0; tx_index<=0; sending<=0; length<=0; cached<=0;
            opcode<=0; low_byte<=0; high_byte<=0; checksum<=0; wait_clocks<=0;
            response_kind<=0; response_low<=0; response_high<=0; response_crc<=0;
        end else begin
            if (clear) begin length<=0; cached<=0; end
            else if (done) begin cached<=length; length<=length+1'b1; end
            else if (append_ok) length<=length+1'b1;

            if (settings && !byte_in && !timed_out) wait_clocks<=wait_clocks+1'b1;
            else wait_clocks<=0;
            if (timed_out) rx_index <= 0;
            if (byte_in) begin
                if (rx_index==0) begin
                    if (rx_byte==8'ha5) begin checksum<=crc8(0,rx_byte); rx_index<=1; end
                end else if (packet) rx_index<=0;
                else begin
                    rx_index<=rx_index+1'b1; checksum<=crc8(checksum,rx_byte);
                    case (rx_index)
                        1: opcode<=rx_byte;
                        2: low_byte<=rx_byte;
                        default: if (settings)
                            pending_seed <= {rx_byte,pending_seed[127:8]};
                        else high_byte<=rx_byte;
                    endcase
                end
            end
            if (respond) begin
                rx_index<=0; sending<=1; tx_index<=1;
                response_kind<=kind; response_low<=response_token[7:0];
                response_high<={7'd0,response_token[8]};
            end else if (sending) begin
                if (tx_index==1)
                    response_crc<=crc8(crc8(crc8(crc8(0,8'h5a),response_kind),response_low),response_high);
                if (tx_ready) begin
                    if (tx_index==5) sending<=0;
                    else tx_index<=tx_index+1'b1;
                end
            end
        end
    end
endmodule
