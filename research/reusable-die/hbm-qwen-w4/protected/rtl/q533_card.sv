// Four compute dies. All external memory data are ciphertext.
module q533_card (
    input logic clk,por_n,clear,revoke,
    input logic grant_valid,input logic [2559:0] grant_data,
    output logic grant_ready,
    input logic cmd_valid,input logic [1:0] cmd,input logic [17:0] cmd_token,
    output logic cmd_ready,out_valid,output logic [17:0] out_token,
    input logic out_ready,output logic fault,
    output logic h_live[0:3],
    output logic [127:0] h_req_valid[0:3],h_req_tag[0:3],h_req_local[0:3],
    output logic [4095:0] h_req_addr[0:3],
    input logic [127:0] h_req_ready[0:3],h_rsp_valid[0:3],h_rsp_tag[0:3],h_rsp_err[0:3],
    input logic [4095:0] h_rsp_addr[0:3],
    input logic [65535:0] h_rsp_data[0:3],
    output logic h_kv_valid[0:3],h_kv_write[0:3],
    output logic [31:0] h_kv_addr[0:3],
    output logic [5119:0] h_kv_wdata[0:3],
    input logic h_kv_ready[0:3],h_kv_rsp_valid[0:3],h_kv_rsp_write[0:3],h_kv_rsp_err[0:3],
    input logic [31:0] h_kv_rsp_addr[0:3],
    input logic [5119:0] h_kv_rdata[0:3],
    output logic h_kv_rsp_ready[0:3]
);
    wire [3:0] die_ready,die_fault,die_complete,tx_valid,tx_ready,rx_valid,rx_ready;
    wire [71:0] predictions;
    wire [7:0] tx_dst;
    wire [10239:0] tx_data,rx_data;
    wire link_fault,start,retire,permit;
    wire [11:0] position,erase_idx;
    wire [17:0] token;
    wire [31:0] session;

    localparam int OPENERS=27, LATENCY=300;
    wire [15:0] boot_epoch;
    wire sealed,debug_closed,epoch_ok,health_ok,sample_valid,take;
    wire [255:0] sample,master,authority,grant_key;
    wire [127:0] device_id,card_id;
    wire [1023:0] pages,installed_pages;
    wire [4095:0] traffic;
    wire keys_ready,key_fault,purge;
    w4_secure_store vault(.*);
    w4_keys ladder(.ready(keys_ready),.fault(key_fault),.*);
    wire [3:0] peer_start,peer_done,view_valid;
    wire [19:0] peer_size;
    wire [1023:0] view;
    wire agreed,disagree;
    w4_agree collective(.clk,.live(permit),.abort_tx(link_fault || (|die_fault)),
        .start(peer_start),.done(peer_done),.valid(view_valid),.packets(peer_size),
        .digest(view),.commit(agreed),.fault(disagree));
    q533_service service(.link_fault(link_fault || disagree),.*);
    q533_fabric #(.LATENCY(LATENCY)) network(
        .clk,.rst_n(por_n),.clear(!permit),.tx_valid,.tx_dst,.tx_data,.tx_ready,
        .rx_valid,.rx_data,.rx_ready,.fault(link_fault));
    for(genvar i=0;i<4;i++) begin : dies

        // Static wiring. The root, authority and other dies' local keys
        // never appear at this die's boundary.
        wire [1535:0] routes;
        for(genvar j=0;j<3;j++) begin : directed
            localparam integer DST=(i+1+j)%4, SRC=(i+3-j)%4;
            assign routes[256*j+:256]=traffic[256*(4*i+DST)+:256];
            assign routes[768+256*j+:256]=traffic[256*(4*SRC+i)+:256];
        end
        q533_die #(.OPENERS(OPENERS),.RANK(i)) u(
            .page_key(installed_pages[256*i+:256]),.kv_key(traffic[256*(4*i+i)+:256]),
            .routes,.agreed,.peer_start(peer_start[i]),.peer_done(peer_done[i]),
            .peer_size(peer_size[5*i+:5]),.view_valid(view_valid[i]),.view(view[256*i+:256]),
            .clk,.rst_n(por_n),.permit,.start,.retire,.erase_idx,.position,.rank_id(2'(i)),
            .session,.token,.ready(die_ready[i]),.complete(die_complete[i]),.fault(die_fault[i]),
            .prediction(predictions[i*18+:18]),.tx_valid(tx_valid[i]),.tx_dst(tx_dst[i*2+:2]),
            .tx_data(tx_data[i*2560+:2560]),.tx_ready(tx_ready[i]),.rx_valid(rx_valid[i]),
            .rx_data(rx_data[i*2560+:2560]),.rx_ready(rx_ready[i]),
            .h_live(h_live[i]),
            .h_req_valid(h_req_valid[i]),
            .h_req_tag(h_req_tag[i]),
            .h_req_local(h_req_local[i]),
            .h_req_addr(h_req_addr[i]),
            .h_req_ready(h_req_ready[i]),
            .h_rsp_valid(h_rsp_valid[i]),
            .h_rsp_tag(h_rsp_tag[i]),
            .h_rsp_err(h_rsp_err[i]),
            .h_rsp_addr(h_rsp_addr[i]),
            .h_rsp_data(h_rsp_data[i]),
            .h_kv_valid(h_kv_valid[i]),
            .h_kv_write(h_kv_write[i]),
            .h_kv_addr(h_kv_addr[i]),
            .h_kv_wdata(h_kv_wdata[i]),
            .h_kv_ready(h_kv_ready[i]),
            .h_kv_rsp_valid(h_kv_rsp_valid[i]),
            .h_kv_rsp_write(h_kv_rsp_write[i]),
            .h_kv_rsp_err(h_kv_rsp_err[i]),
            .h_kv_rsp_addr(h_kv_rsp_addr[i]),
            .h_kv_rdata(h_kv_rdata[i]),
            .h_kv_rsp_ready(h_kv_rsp_ready[i]));
    end
endmodule
