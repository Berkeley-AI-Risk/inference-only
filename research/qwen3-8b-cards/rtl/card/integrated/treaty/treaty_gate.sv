// The committee keys and threshold are immutable hardware parameters. Management
// can supply untrusted envelopes; only the private LMS result can add a vote.
module treaty_gate #(
    parameter int N=3, K=2,
    parameter logic [N-1:0][127:0] KEY_IDS='0,
    parameter logic [N-1:0][255:0] KEY_ROOTS='0,
    parameter int unsigned MAX_RUN_SECONDS=60
)(
    input logic clk, rst_n, production, tamper_trip, clock_good,
    input logic [63:0] seconds_now,
    input logic [255:0] model_root, deployment,
    input logic [127:0] load_nonce,
    input logic publisher_approved, ranks_healthy,
    // Trusted atomic store for this model and deployment. An initial record
    // is (0,deny). The product must protect this service against rollback.
    input logic nv_valid, nv_allow,
    input logic [63:0] nv_epoch,
    input logic [255:0] nv_model, nv_deployment,
    output logic write_request, write_allow,
    output logic [63:0] write_epoch,
    output logic [255:0] write_model, write_deployment,
    input logic byte_valid, last,
    output logic byte_ready,
    input logic [7:0] byte_in,
    output logic processed, vote_accepted, quorum_observed, operating, clear_private,
    input logic verified_weight_valid, mac_ready,
    input logic [255:0] verified_weight_model, verified_weight,
    output logic verified_weight_ready, mac_valid,
    output logic [255:0] mac_weight
);
    localparam logic [127:0] DOMAIN=128'h4e4449452d5452454154592d76310000;
    localparam int INDEX_BITS=(N>1) ? $clog2(N) : 1;
    localparam int BODY=128, SIG=1452, FINAL=BODY+SIG;
    initial begin
        if (N<1 || N>256 || K<1 || K>N || MAX_RUN_SECONDS==0)
            $fatal(1,"invalid treaty parameters");
        for (int i=0;i<N;i++) begin
            if (KEY_ROOTS[i]=='0) $fatal(1,"missing committee root");
            for(int j=0;j<i;j++) if (KEY_ROOTS[i]==KEY_ROOTS[j])
                $fatal(1,"committee slots must have independent roots");
        end
    end

    typedef enum logic [2:0] {LOAD,DRAIN,SCREEN,KICK,VERIFY,COMMIT} state_t;
    state_t state;
    logic [10:0] offset;
    logic [7:0] signer, signature[0:SIG-1];
    logic [1023:0] message, ballot;
    logic [N-1:0] votes;
    wire [7:0] action=message[895:888];
    wire [63:0] epoch=message[831:768];
    wire [255:0] candidate_model=message[767:512];
    wire [255:0] candidate_deployment=message[511:256];
    wire [127:0] nonce=message[255:128];
    wire [63:0] not_before=message[127:64], expires=message[63:0];
    wire allow=(action==1), deny=(action==2);
    logic enrolled, platform_fault, armed;
    logic [63:0] last_time, live_epoch, live_end;
    logic [255:0] live_model, live_deployment;
    logic [127:0] live_nonce;
    wire trusted=rst_n && production && !tamper_trip && clock_good &&
                 !platform_fault && (!enrolled || seconds_now>=last_time);
    wire slot=nv_valid && nv_model==model_root && nv_deployment==deployment;
    wire scoped=slot && candidate_model==model_root && candidate_deployment==deployment;
    wire fresh_allow=allow && nonce!='0 && nonce==load_nonce && not_before<=seconds_now &&
                     seconds_now<expires && expires-not_before<=64'(MAX_RUN_SECONDS) &&
                     (nonce!=live_nonce || expires>live_end) &&
                     (epoch>nv_epoch || (epoch==nv_epoch && nv_allow));
    wire fresh_deny=deny && nonce=='0 && not_before==0 && expires==0 && epoch>=nv_epoch;
    wire admissible=trusted && scoped && epoch!=0 && message[1023:896]==DOMAIN &&
                    message[887:832]==0 && int'(signer)<N && (fresh_allow || fresh_deny);
    wire [INDEX_BITS-1:0] key_index=INDEX_BITS'(signer);
    logic [N-1:0] prior_votes, with_signer;
    always_comb begin
        prior_votes=(ballot==message) ? votes : '0;
        with_signer=prior_votes;
        with_signer[key_index]=1'b1;
    end

    wire [10:0] sa;
    wire [7:0] ma;
    wire done, signature_ok, verify_fault;
    wire verifying=rst_n && (state==KICK || state==VERIFY);
    su_lms_verify #(.MAX_MESSAGE_BYTES(BODY)) lms(
        .clk,.reset_n(verifying),.start_i(state==KICK),.home_h10_i(1'b1),
        .public_i_i(KEY_IDS[key_index]),.public_root_i(KEY_ROOTS[key_index]),
        .message_length_i(9'd128),.signature_address_o(sa),
        .signature_byte_i(signature[sa]),.signature_ready_i(1'b1),
        .message_address_o(ma),.message_byte_i(message[1023-8*int'(ma) -:8]),
        .done_o(done),.valid_o(signature_ok),.fault_o(verify_fault),.busy_o(),
        .shared_hash_start_o(),.shared_hash_byte_valid_o(),.shared_hash_length_o(),
        .shared_hash_byte_o(),.shared_hash_ready_i(1'b0),.shared_hash_busy_i(1'b0),
        .shared_hash_done_i(1'b0),.shared_hash_fault_i(1'b0),.shared_hash_offset_i('0),
        .shared_hash_digest_i('0));

    wire signed_vote=state==VERIFY && done && signature_ok && !verify_fault &&
                     admissible && !prior_votes[key_index];
    wire reached=signed_vote && $countones(with_signer)>=K;
    wire live_binding=slot && nv_allow && nv_epoch==live_epoch &&
                      live_model==model_root && live_deployment==deployment &&
                      live_nonce==load_nonce && seconds_now<live_end;
    // A verified withdrawal wins even on the edge of a ready/valid transfer.
    assign operating=trusted && armed && live_binding && publisher_approved && ranks_healthy &&
                     !(reached && deny) && !(state==COMMIT && deny);
    assign clear_private=!operating;
    assign mac_valid=operating && verified_weight_valid && verified_weight_model==live_model;
    assign mac_weight=mac_valid ? verified_weight : '0;
    assign verified_weight_ready=operating && mac_ready && verified_weight_model==live_model;
    assign write_allow=allow;
    assign write_epoch=epoch;
    assign write_model=candidate_model;
    assign write_deployment=candidate_deployment;
    wire committed=slot && nv_epoch==epoch && nv_allow==allow;
    // A device-side model switch cannot cancel a quorum withdrawal while its
    // monotonic store is committing. The durable port is addressed by the ballot.
    wire durable_key=nv_valid && nv_model==candidate_model && nv_deployment==candidate_deployment;
    wire recorded_deny=durable_key && (nv_epoch>epoch || (nv_epoch==epoch && !nv_allow));
    assign write_request=state==COMMIT && trusted &&
                         (deny ? !recorded_deny : (admissible && !committed));
    assign byte_ready=rst_n && (state==LOAD || state==DRAIN);

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            state<=LOAD; offset<=0; votes<='0; ballot<='0; armed<=0;
            processed<=0; vote_accepted<=0; quorum_observed<=0;
            enrolled<=0; platform_fault<=0; last_time<=0;
            live_epoch<=0; live_model<=0; live_deployment<=0; live_nonce<=0; live_end<=0;
        end else begin
            processed<=0; vote_accepted<=0; quorum_observed<=0;
            if (tamper_trip || (enrolled && (!trusted || !production))) platform_fault<=1;
            if (trusted) begin enrolled<=1; last_time<=seconds_now; end
            if (!trusted || !live_binding || !publisher_approved || !ranks_healthy) armed<=0;
            case (state)
                LOAD: if (byte_valid) begin
                    if (offset==0) signer<=byte_in;
                    else if (int'(offset)<=BODY) message<={message[1015:0],byte_in};
                    else signature[int'(offset)-BODY-1]<=byte_in;
                    if (last || int'(offset)==FINAL) begin
                        offset<=0;
                        if (last && int'(offset)==FINAL) state<=SCREEN;
                        else if (last) processed<=1;
                        else state<=DRAIN;
                    end else offset<=offset+1'b1;
                end
                DRAIN: if (byte_valid && last) begin processed<=1; state<=LOAD; end
                SCREEN: if (admissible) state<=KICK;
                        else begin processed<=1; state<=LOAD; end
                KICK: state<=VERIFY;
                VERIFY: if (done) begin
                    vote_accepted<=signed_vote;
                    if (signed_vote) begin ballot<=message; votes<=with_signer; end
                    if (reached) begin
                        quorum_observed<=1; votes<='0; state<=COMMIT;
                        if (deny) armed<=0;
                    end else begin processed<=1; state<=LOAD; end
                end
                COMMIT: if (deny ? recorded_deny : (!admissible || committed)) begin
                    if (admissible && committed && allow && publisher_approved && ranks_healthy) begin
                        armed<=1; live_epoch<=epoch; live_end<=expires;
                        live_model<=candidate_model; live_deployment<=candidate_deployment; live_nonce<=nonce;
                    end
                    processed<=1; state<=LOAD;
                end
                default: begin state<=LOAD; armed<=0; votes<='0; offset<=0; end
            endcase
        end
    end
endmodule
