// Simulation only. Occupancy counts payloads requested but not consumed.
// These include in-flight, quarantined and verified words. One sample per core clock.
integer peak, over_old, any_full, all_full;
integer max_used, min_used;
integer pending[0:4];
always_comb begin
    max_used=0;
    min_used=4096;
    for(integer lane_idx=0; lane_idx<128; lane_idx++) begin
        if(projector.used[lane_idx]>max_used) max_used=projector.used[lane_idx];
        if(projector.used[lane_idx]<min_used) min_used=projector.used[lane_idx];
    end
end
always @(posedge clk) begin
    if(!active) begin
        peak<=0; over_old<=0; any_full<=0; all_full<=0;
        for(integer k=0;k<5;k++) pending[k]<=0;
    end else if(state!=COMMIT) begin
        if(max_used>4096) $fatal(1,"payload ring overrun");
        if(max_used>peak) peak<=max_used;
        if(max_used>2048) over_old<=over_old+1;
        if(max_used==4096) any_full<=any_full+1;
        if(min_used==4096) all_full<=all_full+1;
        if(projector.ready && !(&projector.avail))
            pending[stage]<=pending[stage]+1;
    end
    if(complete && retire)
        $display("BUFFER %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",pos,rank_id,
            peak,over_old,any_full,all_full,pending[0],pending[1],pending[2],pending[3],pending[4]);
end
