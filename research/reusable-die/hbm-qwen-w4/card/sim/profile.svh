// Non-driving simulation only. Partition each active rank's cycles once.
// A weight wait is charged only when the activation is already available.
integer totals[0:7];
integer bucket;
always_comb begin
    if(projector.consume) bucket=0;
    else if(projector.ready && !(&projector.avail)) bucket=1;
    else case(state)
        EMB,WAIT_EMB: bucket=2;
        EXCHANGE,WAIT_X: bucket=3;
        ATTN,WAIT_ATTN: bucket=4;
        VSTART,VWAIT: bucket=5;
        PSTART,LOAD,ROWS: bucket=6;
        default: bucket=7;
    endcase
end
always @(posedge clk) begin
    if(!active) begin
        for(integer c=0;c<8;c++) totals[c]<=0;
    end else if(state!=COMMIT) totals[bucket]<=totals[bucket]+1;
    if(complete && retire)
        $display("PROFILE %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",pos,rank_id,
                totals[0],totals[1],totals[2],totals[3],totals[4],totals[5],totals[6],totals[7]);
end
