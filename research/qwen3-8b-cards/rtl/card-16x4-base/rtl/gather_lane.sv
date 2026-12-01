// One direction of one rank's two-way authenticated all-gather.
// Private scratch stores one half-shard from each origin in global rank order.
// All data beats are complete 32-byte words. Header byte order matches ring.py.
module gather_lane #(
    parameter int RANK = 0,
    parameter int REVERSE = 0,
    parameter int MAX_WORDS = 48,
    parameter bit SESSION_KEYS=0, BOUND_RANK=0,
    parameter logic [255:0] KEY = 256'd0
) (
    input logic [2:0] bound_rank,
    input logic [255:0] session_key,input logic [15:0] generation_high,
    input logic clk, rst_n, clear, phase_start, loading, output_enable,
    input logic [2:0] phase,
    input logic [15:0] generation, position,
    input logic [7:0] layer_id, stage_id,
    input logic [6:0] half_words,
    input logic local_valid,
    output logic local_ready,
    input logic [255:0] local_data,
    output logic [6:0] loaded,
    output logic tx_valid,
    input logic tx_ready,
    output logic [255:0] tx_data,
    input logic rx_valid,
    output logic rx_ready,
    input logic [255:0] rx_data,
    output logic phase_done, fault,
    input logic [2:0] read_origin,
    input logic [5:0] read_index,
    output logic [255:0] result_data
);
    wire [2:0] my_rank = BOUND_RANK ? bound_rank : 3'(RANK);
    wire [2:0] dest = REVERSE != 0 ? my_rank-3'd1 : my_rank+3'd1;
    wire [2:0] prev = REVERSE != 0 ? my_rank+3'd1 : my_rank-3'd1;
    if (MAX_WORDS < 1 || MAX_WORDS > 64 || RANK < 0 || RANK > 7 || REVERSE < 0 || REVERSE > 1)
        initial $fatal(1, "invalid ring lane parameters");

    typedef enum logic [2:0] {T_IDLE,T_START,T_FILL,T_WAIT,T_HEADER,T_BODY,T_DONE} tx_state_t;
    typedef enum logic [2:0] {R_IDLE,R_HEADER,R_BODY,R_WAIT,R_COPY,R_DONE} rx_state_t;
    tx_state_t tx;
    rx_state_t rx;
    logic [255:0] scratch [0:8*MAX_WORDS-1];
    logic tx_failed, rx_failed;
    logic [6:0] tx_base, rx_base, tx_word, rx_word;
    logic [2:0] send_origin, receive_origin;
    logic [6:0] tx_count, rx_count;
    wire enabled = rst_n && !clear;
    always_comb begin
        send_origin = (REVERSE != 0) ? my_rank+phase : my_rank-phase;
        receive_origin = (REVERSE != 0) ? prev+phase : prev-phase;
        tx_count = half_words-tx_base > 32 ? 7'd32 : half_words-tx_base;
        rx_count = half_words-rx_base > 32 ? 7'd32 : half_words-rx_base;
    end

    function automatic [127:0] descriptor(input logic [2:0] sender, receiver, origin,
                                          input logic [6:0] base, count);
        logic [15:0] byte_offset;
        logic [31:0] size;
        byte_offset = 16'(base)*16'd32;
        size = 32'(count)*32'd32;
        descriptor={generation[7:0],generation[15:8],position[7:0],position[15:8],
                layer_id,stage_id,5'd0,phase,8'(sender),8'(receiver),8'(origin),
                byte_offset[7:0],byte_offset[15:8],size[7:0],size[15:8],(SESSION_KEYS ? generation_high[7:0] : 8'd0),(SESSION_KEYS ? generation_high[15:8] : 8'd0)};
    endfunction

    wire [127:0] outgoing = descriptor(my_rank,dest,send_origin,tx_base,tx_count);
    wire [127:0] expected = descriptor(prev,my_rank,receive_origin,rx_base,rx_count);
    wire [255:0] send_word = scratch[int'(send_origin)*MAX_WORDS+int'(tx_base)+int'(tx_word)];
    logic sign_ready, sign_done, sign_ok, verify_ready, verify_done, verify_ok;
    logic [127:0] signed_tag;
    logic [255:0] verified_data;
    assign fault = tx_failed || rx_failed;
    wire live = enabled && !fault;
    assign local_ready = live && loading && loaded < half_words;
    assign tx_valid = live && (tx == T_HEADER || tx == T_BODY);
    assign tx_data = !tx_valid ? '0 : tx == T_HEADER ? {outgoing,signed_tag} : send_word;
    assign rx_ready = live && (rx == R_HEADER || (rx == R_BODY && verify_ready));
    assign phase_done = live && tx == T_DONE && rx == R_DONE;
    assign result_data = live && output_enable && {1'b0,read_index} < half_words ?
                         scratch[int'(read_origin)*MAX_WORDS+int'(read_index)] : '0;

    peer_auth_keyed #(.PEER_SESSION_HEADER(SESSION_KEYS)) signer(
        .session_key(SESSION_KEYS ? session_key : KEY),
        .clk,.rst_n,.clear,.start(live && tx==T_START),.verify(1'b0),
        .header(outgoing),.expected_header(outgoing),.expected_tag(128'd0),
        .length(11'(tx_count)*11'd32),.data_valid(live && tx==T_FILL),.data_word(send_word),
        .data_ready(sign_ready),.done(sign_done),.accepted(sign_ok),.rejected(),
        .tag(signed_tag),.read_word(5'd0),.released_data());
    peer_auth_keyed #(.PEER_SESSION_HEADER(SESSION_KEYS)) verifier(
        .session_key(SESSION_KEYS ? session_key : KEY),
        .clk,.rst_n,.clear,.start(rx_ready && rx_valid && rx==R_HEADER),.verify(1'b1),
        .header(rx_data[255:128]),.expected_header(expected),.expected_tag(rx_data[127:0]),
        .length(11'(rx_count)*11'd32),.data_valid(rx_valid && rx_ready && rx==R_BODY),
        .data_word(rx_data),.data_ready(verify_ready),.done(verify_done),.accepted(verify_ok),
        .rejected(),.tag(),.read_word(rx_word[4:0]),.released_data(verified_data));

    always_ff @(posedge clk) begin
        if (local_valid && local_ready)
            scratch[int'(my_rank)*MAX_WORDS+int'(loaded)] <= local_data;
        else if (live && rx == R_COPY)
            scratch[int'(receive_origin)*MAX_WORDS+int'(rx_base)+int'(rx_word)] <= verified_data;
        if (!enabled) begin
            tx <= T_IDLE; rx <= R_IDLE; loaded <= 0; tx_failed <= 0; rx_failed <= 0;
            tx_base <= 0; rx_base <= 0; tx_word <= 0; rx_word <= 0;
        end else if (live) begin
            if (local_valid && local_ready) loaded <= loaded+1'b1;
            if (phase_start) begin
                if (half_words==0 || int'(half_words)>MAX_WORDS || loaded!=half_words || phase>6 ||
                    !((tx==T_IDLE && rx==R_IDLE) || (tx==T_DONE && rx==R_DONE))) tx_failed<=1;
                else begin
                    tx<=T_START; rx<=R_HEADER;
                    tx_base<=0; rx_base<=0; tx_word<=0; rx_word<=0;
                end
            end else begin
                case (tx)
                    T_START: tx<=T_FILL;
                    T_FILL: if (sign_done && !sign_ok) tx_failed<=1;
                    else if (sign_ready) begin
                        if (tx_word+1'b1==tx_count) begin tx_word<=0; tx<=T_WAIT; end
                        else tx_word<=tx_word+1'b1;
                    end
                    T_WAIT: if (sign_done) begin
                        if (sign_ok) tx<=T_HEADER; else tx_failed<=1;
                    end
                    T_HEADER: if (tx_ready) tx<=T_BODY;
                    T_BODY: if (tx_ready) begin
                        if (tx_word+1'b1==tx_count) begin
                            tx_word<=0;
                            if (tx_base+tx_count==half_words) tx<=T_DONE;
                            else begin tx_base<=tx_base+tx_count; tx<=T_START; end
                        end else tx_word<=tx_word+1'b1;
                    end
                    default: ;
                endcase
                case (rx)
                    R_HEADER: if (rx_valid && rx_ready) begin
                        if (rx_data[255:128]!=expected) rx_failed<=1;
                        else begin rx_word<=0; rx<=R_BODY; end
                    end
                    R_BODY: if (verify_done && !verify_ok) rx_failed<=1;
                    else if (rx_valid && rx_ready) begin
                        if (rx_word+1'b1==rx_count) begin rx_word<=0; rx<=R_WAIT; end
                        else rx_word<=rx_word+1'b1;
                    end
                    R_WAIT: if (verify_done) begin
                        if (verify_ok) rx<=R_COPY; else rx_failed<=1;
                    end
                    R_COPY: begin
                        if (rx_word+1'b1==rx_count) begin
                            rx_word<=0;
                            if (rx_base+rx_count==half_words) rx<=R_DONE;
                            else begin rx_base<=rx_base+rx_count; rx<=R_HEADER; end
                        end else rx_word<=rx_word+1'b1;
                    end
                    default: ;
                endcase
            end
        end
    end
endmodule
