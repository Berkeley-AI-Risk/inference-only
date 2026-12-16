// CLEAR and REVOKE take priority over commands and publication.
module q533_service (
    input logic clk,por_n,clear,revoke,
    input logic [255:0] grant_key,
    input logic [127:0] card_id,
    input logic keys_ready,key_fault,
    output logic purge,
    input logic [15:0] boot_epoch,
    input logic grant_valid,input logic [2559:0] grant_data,
    output logic grant_ready,
    input logic cmd_valid,input logic [1:0] cmd,input logic [17:0] cmd_token,
    output logic cmd_ready,out_valid,output logic [17:0] out_token,
    input logic out_ready,output logic fault,
    input logic [3:0] die_ready,die_complete,die_fault,
    input logic [71:0] predictions,
    input logic link_fault,
    output logic start,retire,permit,
    output logic [11:0] position,erase_idx,
    output logic [17:0] token,
    output logic [31:0] session
);
    logic processing,publish,pending,valid_q;
    logic [17:0] reply,next_token;
    logic [12:0] count;
    logic trip,admit_fault,sticky;
    wire all_done=&die_complete;
    wire unanimous=predictions=={4{predictions[17:0]}} && predictions[17:0]<151936;
    wire compromised=(|die_fault) || link_fault || (all_done && (!unanimous || !processing));
    q533_admission authority(.grant_key,.card_id,.keys_ready,.key_fault,.purge,.clk,.por_n,.clear(clear || trip),.revoke,.boot_epoch,
        .grant_valid,.grant_data,.grant_ready,.permit,.session,.erase_idx(),.fault(admit_fault));
    // Admission restarts its 4096-clock cooldown on every external clear.
    // The erase address must keep advancing even while the host holds it.
    always_ff @(posedge clk) begin
        if(!por_n || permit) erase_idx<=0;
        else erase_idx<=erase_idx+1'b1;
    end
    wire live=permit && !compromised && !trip;
    assign cmd_ready=live && !processing && !valid_q && (&die_ready);
    wire take=cmd_valid && cmd_ready;
    wire append_token=cmd==0 && cmd_token<151936;
    wire step=cmd==1 && cmd_token==0;
    wire legal=(append_token || (step && pending)) && !count[12] &&
               !(append_token && pending && count==4095);
    assign start=take && legal && pending;
    assign position=count[11:0];
    assign retire=live && processing && all_done;
    assign fault=key_fault || admit_fault || sticky || trip;
    assign out_valid=live && valid_q;
    assign out_token=out_valid ? reply : '0;
    always_ff @(posedge clk) begin
        if(!por_n) begin trip<=0;sticky<=0;end
        else begin
            trip<=permit && (compromised || (take && !legal));
            // Renewal shares the grant channel with initial admission.
            // Do not clear a simultaneous service fault on a renewal.
            if(clear || (grant_valid && grant_ready && !permit)) sticky<=0;
            else if(permit) sticky<=compromised || (take && !legal);
        end
        if(!live) begin
            processing<=0;publish<=0;pending<=0;valid_q<=0;reply<=0;
            token<=0;next_token<=0;count<=0;
        end else begin
            if(out_valid && out_ready) begin valid_q<=0;reply<=0;end
            if(take && legal) begin
                if(!pending) begin pending<=1;token<=cmd_token;end
                else begin processing<=1;publish<=step;next_token<=cmd_token;end
            end
            if(retire) begin
                processing<=0;count<=count+1'b1;
                token<=publish ? predictions[17:0] : next_token;
                if(publish) begin reply<=predictions[17:0];valid_q<=1;end
            end
        end
    end
endmodule
