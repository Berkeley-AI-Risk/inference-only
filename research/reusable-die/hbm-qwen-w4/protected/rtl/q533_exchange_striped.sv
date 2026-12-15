// Ordered variant of q533_exchange. The packet descriptors and on-wire
// format are unchanged. At most one record can enter and one leave each
// direction per clock. The oldest receive bank alone may release a row.
module q533_exchange_striped #(parameter int PIPELINES=4) (
    input logic clk, rst_n, wipe, enable, start,
    input logic [1:0] rank_id,
    input logic [1535:0] routes,
    output logic view_valid,output logic [255:0] view,
    input logic [31:0] session,
    input logic [5:0] layer,
    input logic [3:0] kind,
    input logic [15:0] position,
    input logic [4:0] packets,
    // A monotone count of complete local rows. Never sample a partial row.
    input logic [4:0] available,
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
    localparam int N=PIPELINES;
    localparam int W=N>1 ? $clog2(N) : 1;
    logic active, complete;
    logic [1:0] rank_q;
    logic [4:0] count_q;
    logic [31:0] session_q;
    logic [5:0] layer_q;
    logic [3:0] kind_q;
    logic [15:0] position_q;
    logic meta_par, cursor_par;
    (* keep="true", dont_touch="true" *) logic [3:0] failed;

    // Absolute ordinals range from 0 to 72. Separate round-robin cursors
    // avoid a general divider. The wire order is delta then row number.
    logic [6:0] ti, tr, ri, rr;
    logic [W-1:0] ti_bank,tr_bank,ri_bank,rr_bank;
    function automatic logic [W-1:0] advance(input logic [W-1:0] slot);
        return slot==W'(N-1) ? '0 : slot+1'b1;
    endfunction
    function automatic logic [6:0] descriptor(input logic [6:0] seq,
                                               input logic [4:0] count);
        logic [6:0] p;
        p={2'd0,count};
        if(seq<p) return {2'd1,seq[4:0]};
        if(seq<p+p) return {2'd2,5'(seq-p)};
        return {2'd3,5'(seq-p-p)};
    endfunction
    wire [6:0] total=7'(count_q)*7'd3;
    wire [6:0] tx_input=descriptor(ti,count_q);
    wire [6:0] tx_output=descriptor(tr,count_q);
    wire [6:0] rx_input=descriptor(ri,count_q);
    wire [6:0] rx_output=descriptor(rr,count_q);
    wire [N-1:0] seal_ready, seal_valid, seal_fault;
    wire [N-1:0] open_ready, open_valid, open_fault;
    wire [2559:0] sealed[N], opened[N];

    wire valid_count=packets==1 || packets==8 || packets==24;
    wire illegal=start && (active || !valid_count || |position[15:12] || kind<2 || kind>7);
    wire cursor_corrupt = (tr<total && tx_output[4:0]>=count_q) ||
                          ti>total || ri>total || tr>ti || rr>ri ||
                          ti-tr>7'(N) || ri-rr>7'(N) ||
                          cursor_par!=(^{ti,tr,ri,rr,ti_bank,tr_bank,ri_bank,rr_bank});
    wire [255:0] tx_key,rx_key;
    wire key_error;
    wire damaged=active && (cursor_corrupt || key_error ||
                         meta_par!=(^{rank_q,session_q,layer_q,kind_q,
                                      position_q,count_q}));
    assign fault=|failed || (|seal_fault) || (|open_fault);
    wire permitted=rst_n && !wipe && enable && !fault;
    wire live=permitted && !illegal && !damaged;
    assign busy=permitted && active;
    assign done=permitted && complete;
    wire run=live && active;

    wire offer=run && ti<total && ti-tr<7'(N) && tx_input[4:0]<available;
    wire receive=run && ti>={2'b0,count_q} && ri<total && ri-rr<7'(N);
    assign rd_index=offer ? tx_input[4:0] : '0;
    assign rx_ready=receive && open_ready[ri_bank];
    for(genvar i=0; i<N; i++) begin: stripe
        w4_record tx (
            .clk,.rst_n,.wipe,.enable(run),
            .in_valid(offer && ti_bank==W'(i)),.in_ready(seal_ready[i]),.decrypt(1'b0),
            .key(tx_key),.session(session_q),.src(rank_q),.dst(rank_q+tx_input[6:5]),
            .layer(layer_q),.kind(kind_q),.position(position_q),.index({11'b0,tx_input[4:0]}),
            .in_data({512'b0,rd_data}),.out_valid(seal_valid[i]),
            .out_ready(tr<ti && tr_bank==W'(i) && tx_ready),
            .out_data(sealed[i]),.fault(seal_fault[i])
        );
        w4_record rx (
            .clk,.rst_n,.wipe,.enable(run),
            .in_valid(receive && ri_bank==W'(i) && rx_valid),
            .in_ready(open_ready[i]),.decrypt(1'b1),
            .key(rx_key),.session(session_q),.src(rank_q-rx_input[6:5]),.dst(rank_q),
            .layer(layer_q),.kind(kind_q),.position(position_q),.index({11'b0,rx_input[4:0]}),
            .in_data(rx_data),.out_valid(open_valid[i]),
            .out_ready(rr<ri && rr_bank==W'(i)),
            .out_data(opened[i]),.fault(open_fault[i])
        );
    end

    // Never select an arbitrary completed bank. Only an authenticated
    // result for the next ordinal can be emitted, even under backpressure.
    assign tx_valid=run && tr<ti && seal_valid[tr_bank];
    assign tx_dst=tx_valid ? rank_q+tx_output[6:5] : '0;
    assign tx_data=tx_valid ? sealed[tr_bank] : '0;
    wire head=run && rr<ri && open_valid[rr_bank];
    wire bad_release=head && (|opened[rr_bank][2559:2048]);
    assign wr_valid=head && !bad_release;
    assign wr_rank=wr_valid ? rank_q-rx_output[6:5] : '0;
    assign wr_index=wr_valid ? rx_output[4:0] : '0;
    assign wr_data=wr_valid ? opened[rr_bank][2047:0] : '0;

    wire accept_tx=offer && seal_ready[ti_bank];
    wire emit_tx=tx_valid && tx_ready;
    wire accept_rx=rx_valid && rx_ready;
    wire [6:0] nti=ti+7'(accept_tx), ntr=tr+7'(emit_tx);
    wire [6:0] nri=ri+7'(accept_rx), nrr=rr+7'(wr_valid);
    wire [W-1:0] nti_bank=accept_tx ? advance(ti_bank) : ti_bank;
    wire [W-1:0] ntr_bank=emit_tx ? advance(tr_bank) : tr_bank;
    wire [W-1:0] nri_bank=accept_rx ? advance(ri_bank) : ri_bank;
    wire [W-1:0] nrr_bank=wr_valid ? advance(rr_bank) : rr_bank;
    wire finish=active && ntr==total && nrr==total;
    w4_route_keys route(.clk,.live(live && !finish && !bad_release),
        .capture(start),.routes,.tx_delta(tx_input[6:5]),.rx_delta(rx_input[6:5]),
        .tx_key,.rx_key,.damaged(key_error));

    // Local snapshot for the first rotation, then all opened rows. No
    // received packet can enter an opener until this snapshot is issued.
    wire local_row=accept_tx && ti<{2'b0,count_q};
    wire [1:0] origin=local_row ? rank_q : wr_rank;
    wire [4:0] item=local_row ? tx_input[4:0] : wr_index;
    wire [1:0] shape=count_q==1 ? 2'd0 : count_q==8 ? 2'd1 : 2'd2;
    wire [63:0] descriptor_word={1'b1,session_q,position_q[11:0],layer_q,
                                 kind_q,origin,item,shape};
    w4_peer_hash monitor(.clk,.live(permitted),.issue(local_row || wr_valid),
        .identity(descriptor_word),.row(local_row ? rd_data : wr_data),
        .valid(view_valid),.digest(view));
    always_ff @(posedge clk) begin
        if(!rst_n || wipe) failed<='0;
        else if(enable && (illegal || damaged || bad_release)) failed<='1;
    end
    always_ff @(posedge clk) begin
        if(!live || finish || bad_release) begin
            active<=0; complete<=live && finish && !bad_release;
            rank_q<='0; session_q<='0; layer_q<='0;
            kind_q<='0; position_q<='0; count_q<='0; meta_par<=0;
            ti<=0; tr<=0; ri<=0; rr<=0; cursor_par<=0;
            ti_bank<='0; tr_bank<='0; ri_bank<='0; rr_bank<='0;
        end else begin
            complete<=0;
            if(start) begin
                active<=1;
                rank_q<=rank_id; session_q<=session; layer_q<=layer;
                kind_q<=kind; position_q<=position; count_q<=packets;
                meta_par<=^{rank_id,session,layer,kind,position,packets};
            end
            ti<=nti; tr<=ntr; ri<=nri; rr<=nrr;
            ti_bank<=nti_bank; tr_bank<=ntr_bank;
            ri_bank<=nri_bank; rr_bank<=nrr_bank;
            cursor_par<=^{nti,ntr,nri,nrr,nti_bank,ntr_bank,nri_bank,nrr_bank};
        end
    end
endmodule
