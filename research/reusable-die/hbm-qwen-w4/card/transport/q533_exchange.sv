// One die of the four-way collective. All ranks traverse the three
// nonlocal offsets in the same order. TX and RX make independent progress.
// The caller supplies each identity once, from the fixed decoder schedule.
// rd_data is the local 128-word row at rd_index. A write is a verified
// remote row. No K/V identities can be issued through this port.
module q533_exchange (
    input logic clk, rst_n, wipe, enable, start,
    input logic [1:0] rank_id,
    input logic [255:0] key,
    input logic [31:0] session,
    input logic [5:0] layer,
    input logic [3:0] kind,
    input logic [15:0] position,
    input logic [4:0] packets,
    output logic [4:0] rd_index,
    input logic [2047:0] rd_data,
    output logic wr_valid,
    output logic [1:0] wr_rank,
    output logic [4:0] wr_index,
    output logic [2047:0] wr_data,
    output logic done, busy, fault,
    output logic tx_valid,
    output logic [1:0] tx_dst,
    output logic [2559:0] tx_data,
    input logic tx_ready, rx_valid,
    input logic [2559:0] rx_data,
    output logic rx_ready
);
    logic active, complete, tx_finished, rx_finished;
    logic [1:0] rank_q, tx_delta, rx_delta;
    logic [4:0] tx_i, rx_i, count_q;
    logic [255:0] key_q;
    logic [31:0] session_q;
    logic [5:0] layer_q;
    logic [3:0] kind_q;
    logic [15:0] position_q;
    logic meta_par;
    (* keep="true", dont_touch="true" *) logic [3:0] failed;
    wire tx_fault, rx_fault;
    wire [1:0] to_rank = rank_q + tx_delta;
    wire [1:0] from_rank = rank_q - rx_delta;
    wire valid_count = packets==1 || packets==8 || packets==24;
    wire illegal = start && (active || !valid_count || kind<2 || kind>7);
    wire damaged = active && (tx_i>=count_q || rx_i>=count_q ||
                             tx_delta==0 || rx_delta==0 ||
                             meta_par!=(^{rank_q,key_q,session_q,layer_q,kind_q,
                                          position_q,count_q}));
    assign fault = |failed || tx_fault || rx_fault;
    wire permitted = rst_n && !wipe && enable && !fault;
    wire live = permitted && !illegal && !damaged;
    assign busy = permitted && active;
    assign done = permitted && complete;
    wire transmit = live && active && !tx_finished;
    wire receive = live && active && !rx_finished;

    // Inputs are kept stable through a stalled transaction. Move the
    // sequence only on output retirement, never on an offered packet.
    wire unused_seal_ready;
    assign rd_index = transmit ? tx_i : 5'd0;
    assign tx_dst = transmit ? to_rank : 2'd0;
    w4_record tx (
        .clk,.rst_n,.wipe,.enable(transmit),
        .in_valid(transmit),.in_ready(unused_seal_ready),.decrypt(1'b0),
        .key(key_q),.session(session_q),.src(rank_q),.dst(to_rank),
        .layer(layer_q),.kind(kind_q),.position(position_q),.index({11'b0,tx_i}),
        .in_data({512'b0,rd_data}),.out_valid(tx_valid),.out_ready(tx_ready),
        .out_data(tx_data),.fault(tx_fault)
    );

    wire opened;
    wire [2559:0] authenticated;
    w4_record rx (
        .clk,.rst_n,.wipe,.enable(receive),
        .in_valid(rx_valid),.in_ready(rx_ready),.decrypt(1'b1),
        .key(key_q),.session(session_q),.src(from_rank),.dst(rank_q),
        .layer(layer_q),.kind(kind_q),.position(position_q),.index({11'b0,rx_i}),
        .in_data(rx_data),.out_valid(opened),.out_ready(1'b1),
        .out_data(authenticated),.fault(rx_fault)
    );
    wire bad_release = opened && |authenticated[2559:2048];
    assign wr_valid = opened && !bad_release;
    assign wr_rank = wr_valid ? from_rank : 2'd0;
    assign wr_index = wr_valid ? rx_i : 5'd0;
    assign wr_data = wr_valid ? authenticated[2047:0] : '0;

    wire sent = tx_valid && tx_ready;
    wire last_tx_row = tx_i==count_q-1'b1;
    wire last_rx_row = rx_i==count_q-1'b1;
    wire final_tx = sent && last_tx_row && tx_delta==3;
    wire final_rx = wr_valid && last_rx_row && rx_delta==3;
    wire finish = active && (tx_finished || final_tx) && (rx_finished || final_rx);

    always_ff @(posedge clk) begin
        if (!rst_n || wipe) failed<='0;
        else if (enable && (illegal || damaged || bad_release)) failed<='1;
    end
    always_ff @(posedge clk) begin
        if (!live || finish || bad_release) begin
            active<=0; complete<=live && finish && !bad_release;
            rank_q<='0; key_q<='0; session_q<='0; layer_q<='0;
            kind_q<='0; position_q<='0; count_q<='0; meta_par<=0;
            tx_delta<='0; rx_delta<='0; tx_i<='0; rx_i<='0;
            tx_finished<=0; rx_finished<=0;
        end else begin
            complete<=0;
            if (start) begin
                active<=1;
                rank_q<=rank_id; key_q<=key; session_q<=session; layer_q<=layer;
                kind_q<=kind; position_q<=position; count_q<=packets;
                meta_par<=^{rank_id,key,session,layer,kind,position,packets};
                tx_delta<=1; rx_delta<=1;
            end
            if (sent) begin
                if (final_tx) tx_finished<=1;
                else if (last_tx_row) begin tx_i<=0; tx_delta<=tx_delta+1'b1; end
                else tx_i<=tx_i+1'b1;
            end
            if (wr_valid) begin
                if (final_rx) rx_finished<=1;
                else if (last_rx_row) begin rx_i<=0; rx_delta<=rx_delta+1'b1; end
                else rx_i<=rx_i+1'b1;
            end
        end
    end
endmodule
