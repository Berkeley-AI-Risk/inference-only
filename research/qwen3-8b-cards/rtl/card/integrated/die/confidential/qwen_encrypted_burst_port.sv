// 64-bit DQ. The original root-table region reserves 64 KiB per 1024 pages.
// Its first 32 KiB hold page roots; the next 16 KiB hold GCM tags in page order.
// All reads use the same 512-byte burst interface. A tag fetch takes exclusive
// ownership of ID 0 only after the normal controller has drained.
module qwen_encrypted_burst_port #(parameter bit PRIVATE_VERIFY_BUFFER=0, parameter integer AES_LANES=4)(
    input logic clk,rst_n,session_n,group_fence,
    input logic key_valid,output logic key_ready,input logic [255:0] private_key,
    output logic idle,payload_slot,meta_idle,meta_accept,fault,
    input logic payload_request,input logic [31:0] payload_page,
    input logic meta_req,input logic [31:0] meta_block,
    output logic raw_valid,raw_last,output logic [2047:0] raw_data,input logic raw_ready,
    output logic meta_valid,meta_last,output logic [511:0] meta_data,input logic meta_ready,
    output logic cmd_valid,input logic cmd_ready,output logic [1:0] cmd_id,
    output logic cmd_metadata,output logic [47:0] cmd_address,
    input logic rsp_valid,output logic rsp_ready,input logic [1:0] rsp_id,
    input logic [511:0] rsp_data,input logic rsp_last,rsp_error,phy_idle
);
    typedef enum logic [2:0] {FREE, OWN_BUS, TAG_COMMAND, TAG_WAIT, OPEN_PAGE, PAYLOAD, RETIRE} phase_t;
    phase_t phase;
    wire enabled=rst_n && session_n;
    logic sampled;
    always_ff @(posedge clk or negedge enabled) begin
        if(!enabled) sampled<=0; else sampled<=1;
    end
    logic port_fault,open_fault,format_fault;
    wire running=sampled && enabled && !fault && !group_fence;
    assign fault=enabled && (format_fault || port_fault || open_fault);
    logic port_idle,port_meta_accept,port_slot,port_cmd,port_meta,port_rsp_ready;
    logic [1:0] port_id;
    logic [47:0] port_address;
    logic [31:0] page;
    logic [127:0] tag;
    logic tag_debt;
    logic [2:0] tag_beat;
    wire issuing=phase==TAG_COMMAND && !tag_debt && running;
    wire exclusive=issuing || tag_debt;
    wire allow_meta=running && !tag_debt && (phase==FREE || phase==PAYLOAD || phase==RETIRE);
    assign cmd_valid=running && (issuing || (!exclusive && port_cmd));
    assign cmd_id=cmd_valid && !issuing ? port_id : '0;
    assign cmd_metadata=cmd_valid && (issuing || port_meta);
    assign cmd_address=!cmd_valid ? '0 : issuing ?
        {10'b0,page[31:10],2'b10,page[9:5],9'b0} : port_address;
    assign rsp_ready=tag_debt ? rst_n : port_rsp_ready;
    wire tag_return=tag_debt && rst_n && rsp_valid;
    wire malformed_tag=rsp_id!=0 || rsp_error || rsp_last!=(&tag_beat);
    // Keep physical transaction ownership across loss of the local session.
    // Cold reset requires the same platform-quiescent bus as the original port.
    always_ff @(posedge clk) begin
        if(!rst_n) begin tag_debt<=0;tag_beat<=0;end
        else if(issuing && cmd_ready) begin tag_debt<=1;tag_beat<=0;end
        else if(tag_return && rsp_id==0) begin tag_beat<=tag_beat+1'b1;if(&tag_beat) tag_debt<=0;end
    end
    logic [2047:0] ordered_data;
    logic ordered_valid,ordered_last,ordered_ready;
    logic open_page_valid,open_page_ready,beat_ready,plain_valid,plain_ready;
    logic [511:0] plain;
    logic [9:0] plain_index;
    logic [31:0] plain_page;
    logic [1:0] segment;
    logic packed_valid,packed_last;
    logic [2047:0] packed_data;
    assign payload_slot=running && phase==FREE && !tag_debt && open_page_ready;
    assign meta_accept=allow_meta && port_meta_accept;
    assign idle=phase==FREE && !tag_debt && port_idle && !packed_valid && !plain_valid;
    assign open_page_valid=running && phase==OPEN_PAGE && port_slot;
    wire launch= open_page_valid && open_page_ready;
    wire feed=running && phase==PAYLOAD && ordered_valid;
    assign ordered_ready=feed && beat_ready && (&segment);
    qwen_burst_memory_port #(.DQ_BITS(64)) bursts(.clk,.rst_n,.clear(!sampled),.cancel(!enabled),
        .group_fence(group_fence || format_fault || open_fault),.idle(port_idle),.payload_slot(port_slot),.meta_idle,
        .meta_accept(port_meta_accept),.fault(port_fault),.payload_request(launch),.payload_page(page),
        .meta_req(meta_req && allow_meta),.meta_block,.raw_valid(ordered_valid),.raw_data(ordered_data),
        .raw_last(ordered_last),.raw_ready(ordered_ready),.meta_valid,.meta_last,.meta_data,.meta_ready,
        .cmd_valid(port_cmd),.cmd_ready(cmd_ready && running && !exclusive),.cmd_metadata(port_meta),
        .cmd_address(port_address),.cmd_id(port_id),.rsp_valid(rsp_valid && !tag_debt),.rsp_ready(port_rsp_ready),
        .rsp_id,.rsp_data,.rsp_last,.rsp_error,.phy_idle(phy_idle && !tag_debt));

    qwen_weight_page_open #(.PRIVATE_VERIFY_BUFFER(PRIVATE_VERIFY_BUFFER),.AES_LANES(AES_LANES)) decrypt(.clk,.session_n(enabled),.key_valid,.key_ready,.private_key,
        .page_valid(open_page_valid),.page_ready(open_page_ready),.requested_page(page),.expected_tag(tag),
        .beat_valid(feed),.beat_ready,.ciphertext(ordered_data[512*segment+:512]),
        .beat_last(ordered_last && (&segment)),.plain_valid,.plain_ready,.plaintext(plain),
        .plain_page,.plain_index,.fault(open_fault));
    assign plain_ready=running && (!packed_valid || raw_ready);
    assign raw_valid=running && packed_valid;
    assign raw_last=raw_valid && packed_last;
    assign raw_data=raw_valid ? packed_data : '0;

    always_ff @(posedge clk or negedge enabled) begin
        if(!enabled) begin
            phase<=FREE;page<=0;tag<=0;format_fault<=0;segment<=0;
            packed_valid<=0;packed_last<=0;packed_data<=0;
        end else if(running) begin
            if(raw_valid && raw_ready) packed_valid<=0;
            if(plain_valid && plain_ready) begin
                if(plain_page!=page) format_fault<=1;
                packed_data[512*plain_index[1:0]+:512]<=plain;
                if(&plain_index[1:0]) begin packed_valid<=1;packed_last<=(&plain_index);end
            end
            case(phase)
                FREE: if(payload_request && payload_slot) begin page<=payload_page;phase<=OWN_BUS;end
                OWN_BUS: if(port_idle && !tag_debt) phase<=TAG_COMMAND;
                TAG_COMMAND: if(issuing && cmd_ready) phase<=TAG_WAIT;
                TAG_WAIT: if(tag_return) begin
                    if(malformed_tag) format_fault<=1;
                    else begin
                        if(tag_beat==page[4:2])
                            for(int b=0;b<16;b++) tag[127-8*b-:8]<=rsp_data[128*page[1:0]+8*b+:8];
                        if(&tag_beat) phase<=OPEN_PAGE;
                    end
                end
                OPEN_PAGE: if(launch) begin segment<=0;phase<=PAYLOAD;end
                PAYLOAD: if(feed && beat_ready) begin
                    segment<=segment+1'b1;
                    if(ordered_ready && ordered_last) phase<=RETIRE;
                end
                RETIRE: if(raw_valid && raw_ready && raw_last) phase<=FREE;
                default: format_fault<=1;
            endcase
        end
    end
endmodule
