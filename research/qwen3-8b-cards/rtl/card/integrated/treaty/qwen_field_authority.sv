// Fixed trained-model profile. These identifiers are part of the immutable
// design alongside the bank root ROM. check_model_binding.py recomputes both.
module qwen_field_authority import qwen_card_shape::*; #(
    parameter int N=3, K=2,
    parameter logic [N-1:0][127:0] KEY_IDS='0,
    parameter logic [N-1:0][255:0] KEY_ROOTS='0,
    parameter logic [127:0] HOME_ID='0,
    parameter logic [255:0] HOME_ROOT='0,
    parameter int unsigned MAX_RUN_SECONDS=60, MAX_HOME_SECONDS=86400
)(
    input logic clk,rst_n,clear,production,tamper_trip,clock_good,manifest_intact,
    input logic [63:0] seconds_now, input logic [127:0] load_nonce,
    input logic [CARD_RANKS-1:0] rank_online, withdraw,
    input logic nv_valid,nv_allow, input logic [63:0] nv_epoch,
    input logic [255:0] nv_model,nv_deployment,
    output logic write_request,write_allow,output logic [63:0] write_epoch,
    output logic [255:0] write_model,write_deployment,
    input logic treaty_byte_valid,treaty_last,input logic [7:0] treaty_byte,
    output logic treaty_byte_ready,treaty_processed,treaty_current,
    input logic home_byte_valid,home_last,input logic [7:0] home_byte,
    output logic home_byte_ready,home_processed,home_accepted,
    output logic [CARD_RANKS-1:0] rank_permitted,output logic protected_use
);
    localparam logic [255:0] MODEL=256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df;
    // The deployment commitment names the ordered rank membership, so each card shape has its own.
    // Eight ranks: the enrolled lab identity (unchanged). Sixteen ranks: the same formula of
    // treaty/make_fixtures.py with "16x64" and ranks 0..15 (a lab proposal, not an enrolled identity).
    localparam logic [255:0] DEPLOYMENT=CARD_RANKS==8 ?
        256'hbab585a1b674e5aa936f6d789961ad047ff0fe6ecd128569dd95b712a1f7a16b :
        256'h9299004d9253123783f712d2109b351b3d02d686fc1437108fc8a25ea6be650e;
    if (!((CARD_RANKS==8 && CARD_BANKS==8) || (CARD_RANKS==16 && CARD_BANKS==4))) begin: deployment_shape
        initial $fatal(1,"no deployment identity for this card shape");
    end
    initial for(int i=0;i<N;i++) if(KEY_ROOTS[i]==HOME_ROOT)
        $fatal(1,"Home key must be independent of treaty member keys");
    treaty_gate #(.N(N),.K(K),.KEY_IDS(KEY_IDS),.KEY_ROOTS(KEY_ROOTS),.MAX_RUN_SECONDS(MAX_RUN_SECONDS)) treaty(
        .clk,.rst_n,.production,.tamper_trip,.clock_good,.seconds_now,.load_nonce,
        .model_root(MODEL),.deployment(DEPLOYMENT),.publisher_approved(manifest_intact),
        .ranks_healthy(&rank_online),.nv_valid,.nv_allow,.nv_epoch,.nv_model,.nv_deployment,
        .write_request,.write_allow,.write_epoch,.write_model,.write_deployment,
        .byte_valid(treaty_byte_valid),.last(treaty_last),.byte_in(treaty_byte),.byte_ready(treaty_byte_ready),
        .processed(treaty_processed),.vote_accepted(),.quorum_observed(),.operating(treaty_current),.clear_private(),
        .verified_weight_valid(1'b0),.verified_weight_model('0),.verified_weight('0),
        .mac_ready(1'b0),.verified_weight_ready(),.mac_valid(),.mac_weight());

    // A distinct epoch must obtain fresh Home grants even if its numeric
    // lease deadlines extend across the change.
    logic [63:0] observed_epoch;
    always_ff @(posedge clk) if(!rst_n) observed_epoch<=0; else observed_epoch<=nv_epoch;
    wire current=treaty_current && observed_epoch==nv_epoch && load_nonce!='0;
    logic verified_grant, grant_ready;
    logic [RANK_BITS-1:0] grant_rank;
    logic [127:0] grant_boot;
    logic [255:0] grant_context;
    logic [63:0] grant_serial,not_before,expires;
    signed_home_lease #(.HOME_ID(HOME_ID),.HOME_ROOT(HOME_ROOT)) home(
        .clk,.rst_n,.treaty_current(current),.treaty_epoch(nv_epoch),
        .byte_valid(home_byte_valid),.byte_in(home_byte),.last(home_last),.byte_ready(home_byte_ready),
        .processed(home_processed),.accepted(home_accepted),.grant_ready,.verified_grant,.grant_rank,
        .grant_boot,.grant_context,.grant_serial,.not_before,.expires);
    home_lease_bank #(.MAX_LEASE_SECONDS(MAX_HOME_SECONDS)) leases(
        .clk,.rst_n,.clear,.platform_valid(production && clock_good && !tamper_trip && load_nonce!='0),
        .seconds_now,.boot_id(load_nonce),.context_id(DEPLOYMENT),.rank_online(rank_online & {CARD_RANKS{current}}),
        .withdraw,.verified_grant,.grant_rank,.grant_boot,.grant_context,.grant_serial,.not_before,.expires,
        .grant_ready,.clock_or_identity_fault(),.rank_permitted,.protected_use);
endmodule
