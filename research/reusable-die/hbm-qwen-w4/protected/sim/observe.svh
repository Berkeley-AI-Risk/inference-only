// Simulation only. Count concurrency separately from the disjoint profile.
integer overlap_q, overlap_mac, overlap_rom, transfers, early_tx, early_seals;
integer current_words;
logic approved;
always @(posedge clk) begin
    if(!active) begin
        overlap_q<=0; overlap_mac<=0; overlap_rom<=0; transfers<=0;
        early_tx<=0; early_seals<=0; current_words<=0; approved<=0;
    end else begin
        if(peer_start) begin
            if(rank_id==0)
                $display("ARM %0d %0d %0d %0d %0d",$time,pos,layer,peer_kind,packets);
            approved<=0;
        end
        if(agreed) approved<=1;
        if(state==GATHER && !approved) $fatal(1,"premature gather");
        if(constants_we) overlap_rom<=overlap_rom+1;
        if(projector.consume && (state==CODES || state==PSTART)) overlap_mac<=overlap_mac+1;
        if(history.preload && history.qready && history.state!=7) overlap_q<=overlap_q+1;
        if(history.state==8 && (!history.query_full || history.guard_busy))
            $fatal(1,"attention before authorization");
        if(tx_valid && tx_ready) begin
            transfers<=transfers+1;
            if(state==ROWS && !v_done) early_tx<=early_tx+1;
        end
        if(arm) current_words<=0;
        if(octet_valid) current_words<=current_words+1;
        if(peer.accept_tx && peer_kind>=5) begin
            if((int'(x_rd)+1)*16>current_words) $fatal(1,"incomplete packet");
            if(state==ROWS && !v_done) early_seals<=early_seals+1;
        end
        if(complete && retire)
            $display("OVERLAP %0d %0d %0d %0d %0d %0d %0d %0d",pos,rank_id,
                overlap_q,overlap_mac,overlap_rom,transfers,early_tx,early_seals);
    end
end
