// Drive the actual 4-port interface (shaped by make_harness_shape.py). Each port can own four in-flight
// 512-byte transactions. Response beats are 64 bytes and keep their ID.
import "DPI-C" function void rank_lab_key(output bit [255:0] key);
import "DPI-C" function void rank_memory_beat(input bit metadata, input longint unsigned address,
                                              output bit [511:0] data);
import "DPI-C" function void rank_reference_operand(input int unsigned token, input int unsigned index,
                                                    output bit [127:0] data);

bit owned[4][4], meta[4][4];
bit [47:0] address[4][4];
integer beat[4][4], issued[4][4], selected[4];
integer words=0, raw_bursts=0, root_bursts=0, tag_bursts=0, responded=0;
integer first_offer=-1, first_word=-1, commits=0, held_command=0, peak_owned=0;
bit damaged, injected=0;
bit [255:0] key_from_fixture;
bit [127:0] expected;
wire observed_fire=ref_rank.die.allowed && ref_rank.die.accepted && ref_rank.die.layer==0;
wire [127:0] observed_operand=ref_rank.die.operand;

task drive_service;
    bit [511:0] data;
    integer p,id,best,count;
    rsp_data=0; rsp_id=0; rsp_last=0; rsp_valid=0; rsp_error=0; phy_idle='1; burst_ready=0;
    for(p=0;p<4;p++) begin
        best=-1; count=0;
        for(id=0;id<4;id++) if(owned[p][id]) begin
            phy_idle[p]=0; count++;
            if(edges-issued[p][id]>=12 && (best<0 || issued[p][id]>issued[p][best])) best=id;
        end
        if(count>peak_owned) peak_owned=count;
        burst_ready[p]=(edges+p)%11!=1;
        selected[p]=(edges+p)%5==4 ? -1 : best;
        if(selected[p]>=0) begin
            id=selected[p];
            rank_memory_beat(meta[p][id],address[p][id]+64*beat[p][id],data);
            if(damaged && !injected && !meta[p][id]) data[16]=!data[16];
            rsp_data[p*512+:512]=data; rsp_id[p*2+:2]=id; rsp_valid[p]=1;
            rsp_last[p]=beat[p][id]==7;
        end
    end
endtask

task sample_service;
    integer p,id;
    for(p=0;p<4;p++) begin
        if(rsp_valid[p] && ref_rsp_ready[p]) begin
            id=selected[p];
            if(damaged && !injected && !meta[p][id]) injected=1;
            if(beat[p][id]==7) owned[p][id]=0;
            beat[p][id]++; responded++;
        end
        if(ref_burst_valid[p] && !burst_ready[p]) held_command++;
        if(ref_burst_valid[p] && burst_ready[p]) begin
            id=ref_burst_id[p*2+:2];
            if(owned[p][id] || ref_burst_address[p*48+:9]!=0) $fatal(1,"invalid native burst");
            owned[p][id]=1; meta[p][id]=ref_burst_metadata[p];
            address[p][id]=ref_burst_address[p*48+:48]; issued[p][id]=edges; beat[p][id]=0;
            if(!meta[p][id]) raw_bursts++;
            else if(address[p][id][15]) tag_bursts++;
            else root_bursts++;
        end
    end
endtask

initial begin
    init_inputs();
    phy_idle='1; record_idle=1; generation=65537; active_token=9707;
    kv_entropy_seed_emulation=256'h58d8ff0f4783bf97eac09e89d4cdcc79c89cca5fd5436d07cf638311dd8038cd; peer_key=256'h94e98df747294849be579ae19dcbfb9a403d611bd9caa5012d67cf8813f7f320;
    draw_temperature=1; draw_word=13;
    rank_lab_key(key_from_fixture); private_weight_keys=key_from_fixture;
    damaged=$test$plusargs("damaged");
    provision_and_bind();
    local_start=1; tick(); local_start=0; loop_start=edges;
    while(edges-loop_start<100000 && words<512) begin
        drive_service();
        #1; check_pins();
        // The registered return count advances on the target edge. Sample
        // refusal after the PHY has supplied its next beat at the low phase.
        if(ref_errors) break;
        if(ref_embed_offer && first_offer<0) first_offer=edges;
        embed_accept=ref_embed_offer && commits==0 && edges-first_offer>=7;
        #1; check_pins();
        if(embed_accept) commits++;
        if(observed_fire) begin
            if(damaged || commits!=1) $fatal(1,"embedding published without a valid accepted page");
            rank_reference_operand(active_token,words,expected);
            if(expected!==observed_operand) $fatal(1,"trained embedding mismatch at word %0d",words);
            if(first_word<0) first_word=edges;
            words++;
        end
        sample_service();
        tick();
        embed_accept=0;
    end
    $display("BOUNDARY edges=%0d words=%0d raw=%0d root=%0d tag=%0d responses=%0d live_ids=%0d stalls=%0d errors=%0d", edges, words, raw_bursts,root_bursts,tag_bursts,responded,peak_owned,held_command,ref_errors);
    if(!raw_bursts || !root_bursts || !tag_bursts || !responded || peak_owned!=4 || !held_command)
        $fatal(1,"missing physical burst/credit/stall coverage");
    if(damaged) begin
        if(!injected || !ref_errors || words || commits || ref_token_present) $fatal(1,"corrupt page escaped");
        repeat(16) begin
            drive_service(); #1; check_pins();
            if(!ref_errors || observed_fire || ref_token_present || ref_embed_offer)
                $fatal(1,"corrupt page refusal lost");
            sample_service(); tick();
        end
    end else if(words!=512 || commits!=1 || ref_errors || ref_token_present)
        $fatal(1,"trained page did not supply the full row");
    if (emu_errors || sess!=0) $fatal(1,"neighbour emulator: %0d errors, %0d sessions",emu_errors,sess+1);
    $display("LINK %0d die flits, %0d neighbour flits, %0d sessions, emu_errors=%0d",link_flits,nb_flits,sess+1,emu_errors);
    $display("TRAINED damaged=%0d clocks=%0d samples=%0d raw=%0d metadata=%0d tags=%0d replies=%0d peak_ids=%0d held_cmd=%0d offer=%0d first=%0d words=%0d fault=%0d",
             damaged,edges,comparisons,raw_bursts,root_bursts,tag_bursts,responded,peak_owned,
             held_command,first_offer,first_word,words,ref_errors);
    $finish;
end
