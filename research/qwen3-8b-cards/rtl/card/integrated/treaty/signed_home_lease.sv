// Fixed 128-byte grant followed by an RFC 8554 H10 signature. The source can
// submit bytes; only a successful private verification can change a lease.
module signed_home_lease import qwen_card_shape::*; #(
    parameter logic [127:0] HOME_ID='0,
    parameter logic [255:0] HOME_ROOT='0
)(
    input logic clk, rst_n, treaty_current,
    input logic [63:0] treaty_epoch,
    input logic byte_valid, last, input logic [7:0] byte_in, output logic byte_ready,
    input logic grant_ready, output logic verified_grant, processed, accepted,
    output logic [RANK_BITS-1:0] grant_rank, output logic [127:0] grant_boot,
    output logic [255:0] grant_context, output logic [63:0] grant_serial, not_before, expires
);
    localparam logic [127:0] DOMAIN=128'h4e4449452d484f4d452d763100000000;
    localparam int BODY=128, SIG=1452;
    initial if(HOME_ROOT=='0) $fatal(1,"missing Home authority root");
    typedef enum logic [2:0] {LOAD,DRAIN,SCREEN,KICK,VERIFY} state_t;
    state_t state;
    logic [10:0] offset;
    logic [1023:0] message;
    logic [7:0] signature[0:SIG-1];
    // The grant names its rank in a 64-bit big-endian field; every bit above the rank index must be zero.
    assign grant_rank=message[192+:RANK_BITS];
    assign grant_boot=message[639:512];
    assign grant_context=message[895:640];
    assign grant_serial=message[447:384];
    assign not_before=message[383:320];
    assign expires=message[319:256];
    wire eligible=treaty_current && message[1023:896]==DOMAIN &&
                  message[511:448]==treaty_epoch && grant_boot!='0 &&
                  message[255:192+RANK_BITS]=='0 && message[191:0]=='0 && grant_ready;
    wire [10:0] sa;
    wire [7:0] ma;
    wire done, valid, fault;
    wire verifying=rst_n && treaty_current && (state==KICK || state==VERIFY);
    su_lms_verify #(.MAX_MESSAGE_BYTES(BODY)) verifier(
        .clk,.reset_n(verifying),.start_i(state==KICK),.home_h10_i(1'b1),
        .public_i_i(HOME_ID),.public_root_i(HOME_ROOT),.message_length_i(9'd128),
        .signature_address_o(sa),.signature_byte_i(signature[sa]),.signature_ready_i(1'b1),
        .message_address_o(ma),.message_byte_i(message[1023-8*int'(ma) -:8]),
        .done_o(done),.valid_o(valid),.fault_o(fault),.busy_o(),
        .shared_hash_start_o(),.shared_hash_byte_valid_o(),.shared_hash_length_o(),
        .shared_hash_byte_o(),.shared_hash_ready_i(1'b0),.shared_hash_busy_i(1'b0),
        .shared_hash_done_i(1'b0),.shared_hash_fault_i(1'b0),.shared_hash_offset_i('0),
        .shared_hash_digest_i('0));
    assign verified_grant=verifying && state==VERIFY && done && valid && !fault && eligible;
    assign byte_ready=rst_n && treaty_current && (state==LOAD || state==DRAIN);
    always_ff @(posedge clk) begin
        processed<=0; accepted<=0;
        if(!rst_n || !treaty_current) begin state<=LOAD; offset<=0; end
        else case(state)
            LOAD: if(byte_valid) begin
                if(int'(offset)<BODY) message<={message[1015:0],byte_in};
                else signature[int'(offset)-BODY]<=byte_in;
                if(last || int'(offset)==BODY+SIG-1) begin
                    offset<=0;
                    if(last && int'(offset)==BODY+SIG-1) state<=SCREEN;
                    else if(last) processed<=1;
                    else state<=DRAIN;
                end else offset<=offset+1'b1;
            end
            DRAIN: if(byte_valid && last) begin processed<=1; state<=LOAD; end
            SCREEN: if(eligible) state<=KICK; else begin processed<=1; state<=LOAD; end
            KICK: state<=VERIFY;
            VERIFY: if(done) begin accepted<=verified_grant; processed<=1; state<=LOAD; end
            default: begin state<=LOAD; offset<=0; end
        endcase
    end
endmodule
