// Simulation only. Model the four predictions and a sealed provisioning source.
// The public card has none of the observation or row-stimulus ports below.
module renewal_test(
    input logic clk,por_n,clear,revoke,healthy,
    input logic [15:0] boot_epoch,
    input logic [127:0] device_id,
    input logic [255:0] authority,sample,
    input logic grant_valid,input logic [2559:0] grant_data,
    output logic grant_ready,
    input logic cmd_valid,input logic [1:0] cmd,input logic [17:0] cmd_token,
    output logic cmd_ready,out_valid,output logic [17:0] out_token,
    input logic out_ready,output logic fault,
    input logic [3:0] die_complete,die_fault,
    input logic [17:0] prediction,
    input logic link_fault,
    output logic start,retire,permit,purge,keys_ready,take,
    output logic [11:0] position,erase_idx,admission_erase,
    output logic [17:0] token,
    output logic [31:0] session,serial,
    output logic [63:0] age,deadline,
    output logic [255:0] observed_key,
    input logic row_valid,reading,guard_on,flip_row,
    input logic [2559:0] row_data,
    output logic row_ready,row_done,row_fault,guard_busy,guard_fault,
    output logic [2559:0] row_result
);
    wire [255:0] grant_key;
    wire [127:0] card_id;
    wire [4095:0] traffic;
    wire key_fault;
    w4_keys ladder(.clk,.por_n,.purge,.sealed(1'b1),.debug_closed(1'b1),
        .epoch_ok(1'b1),.health_ok(healthy),.sample_valid(take),.sample,
        .master(256'd987),.authority,.device_id,
        .pages({256'd201,256'd202,256'd203,256'd204}),.session,
        .take,.ready(keys_ready),.fault(key_fault),.traffic,
        .installed_pages(),.grant_key,.card_id);
    assign observed_key=traffic[255:0];

    wire [3:0] die_ready=4'hf;
    wire [71:0] predictions={4{prediction}};
    q533_service service(.*);
    assign age=service.authority.age_q;
    assign deadline=service.authority.until_q;
    assign serial=service.authority.serial_q;
    assign admission_erase=service.authority.erase_idx;

    // One rank-0, layer-0, head-0 K row at position zero. The host-side
    // test holds ciphertext between the two STEPs, as external memory would.
    w4_record row(.clk,.rst_n(por_n),.wipe(!permit),.enable(permit),
        .in_valid(row_valid),.in_ready(row_ready),.decrypt(reading),
        .key(observed_key),.session,.src(2'd0),.dst(2'd0),.layer(6'd0),
        .kind(4'd0),.position(16'd0),.index(16'd0),.in_data(row_data),
        .out_valid(row_done),.out_ready(1'b1),.out_data(row_result),.fault(row_fault));
    w4_history_guard guard0(.clk,.rst_n(por_n),.wipe(!permit),
        .enable(guard_on && permit),.session,.rank_id(2'd0),.layer(6'd0),.position,
        .finished(1'b0),.complete(retire),
        .seal(row_ready && row_valid && !reading),.store(row_done && reading),
        .old_row(reading),.wr(2'b0),.retired(15'b0),.fresh(row_data[2047:0]),
        .opened(row_result[2047:0] ^ {2047'd0,flip_row}),.busy(guard_busy),.fault(guard_fault));
endmodule
