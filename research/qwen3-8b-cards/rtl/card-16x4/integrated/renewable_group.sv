// Home-authorized profile. The trusted verifier supplies authenticated grant
// fields. Context commits to deployment, model, authority epoch, policy and
// ordered rank membership. The time source and boot identity are platform inputs.
// All eight ranks and the publication queue share a synchronous reference clock.
module renewable_group import qwen_card_shape::*; #(
    parameter int unsigned MAX_LEASE_SECONDS = 86400
)(
    input logic clk, rst_n, clear,
    input logic platform_valid,
    input logic [63:0] seconds_now,
    input logic [127:0] boot_id,
    input logic [255:0] context_id,
    input logic [CARD_RANKS-1:0] rank_online, withdraw,
    input logic verified_grant,
    input logic [RANK_BITS-1:0] grant_rank,
    input logic [127:0] grant_boot,
    input logic [255:0] grant_context,
    input logic [63:0] grant_serial, not_before, expires,
    output logic grant_ready, clock_or_identity_fault,
    output logic [CARD_RANKS-1:0] rank_permitted,
    output logic protected_use, cancel_work,
    input logic start,
    output logic start_ready,
    output logic [63:0] issued_ticket,
    input logic winner_valid,
    input logic [63:0] winner_ticket,
    input logic [127:0] winner_boot,
    input logic [31:0] winner_token,
    output logic token_valid,
    input logic token_ready,
    output logic [31:0] token
);
    logic working, queued;
    logic [63:0] next_ticket, pending_ticket;
    logic [31:0] held_token;
    home_lease_bank #(.MAX_LEASE_SECONDS(MAX_LEASE_SECONDS)) leases(.*);
    assign cancel_work = (working || queued) && !protected_use;
    assign start_ready = protected_use && !working && !queued && next_ticket!='1;
    assign issued_ticket = start_ready ? next_ticket : '0;
    assign token_valid = protected_use && queued;
    assign token = token_valid ? held_token : '0;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            working<=0; queued<=0; next_ticket<=1; pending_ticket<=0; held_token<=0;
        end else begin
            if (!protected_use) begin
                queued<=0; working<=0; held_token<=0;
            end else if (start && start_ready) begin
                working<=1; pending_ticket<=next_ticket; next_ticket<=next_ticket+1'b1;
            end else if (working && winner_valid && winner_boot==boot_id &&
                         winner_ticket==pending_ticket) begin
                working<=0; queued<=1; held_token<=winner_token;
            end else if (queued && token_ready) begin
                queued<=0; held_token<=0;
            end
        end
    end
endmodule

// Per-rank lease state used by both the ticketed adapter and the complete decoder.
module home_lease_bank import qwen_card_shape::*; #(
    parameter int unsigned MAX_LEASE_SECONDS = 86400
)(
    input logic clk, rst_n, clear,
    input logic platform_valid,
    input logic [63:0] seconds_now,
    input logic [127:0] boot_id,
    input logic [255:0] context_id,
    input logic [CARD_RANKS-1:0] rank_online, withdraw,
    input logic verified_grant,
    input logic [RANK_BITS-1:0] grant_rank,
    input logic [127:0] grant_boot,
    input logic [255:0] grant_context,
    input logic [63:0] grant_serial, not_before, expires,
    output logic grant_ready, clock_or_identity_fault,
    output logic [CARD_RANKS-1:0] rank_permitted,
    output logic protected_use
);
    logic enrolled, bad_platform;
    logic [63:0] last_seconds;
    logic [127:0] boot_q;
    logic [255:0] context_q;
    logic [CARD_RANKS-1:0] admitted;
    logic [63:0] last_serial[CARD_RANKS], deadline[CARD_RANKS];

    wire changed = seconds_now < last_seconds || boot_id != boot_q || context_id != context_q;
    assign clock_or_identity_fault = rst_n && (bad_platform || (enrolled && (!platform_valid || changed)));
    wire trusted = rst_n && enrolled && platform_valid && !clock_or_identity_fault;
    for (genvar r=0;r<CARD_RANKS;r++) begin: check_rank
        assign rank_permitted[r] = trusted && admitted[r] && rank_online[r] &&
                                   !withdraw[r] && seconds_now < deadline[r];
    end
    assign protected_use = !clear && (&rank_permitted);
    assign grant_ready = trusted && rank_online[grant_rank] && !(|withdraw) &&
                         grant_boot == boot_q && grant_context == context_q &&
                         grant_serial > last_serial[grant_rank] &&
                         not_before <= seconds_now && seconds_now < expires &&
                         expires-not_before <= 64'(MAX_LEASE_SECONDS);
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            enrolled<=0; bad_platform<=0; last_seconds<=0;
            boot_q<=0; context_q<=0; admitted<=0;
            for (int r=0;r<CARD_RANKS;r++) begin last_serial[r]<=0; deadline[r]<=0; end
        end else begin
            if (!enrolled && platform_valid) begin
                enrolled<=1; boot_q<=boot_id; context_q<=context_id;
                last_seconds<=seconds_now;
            end else if (enrolled) begin
                if (!platform_valid || changed) bad_platform<=1;
                if (trusted) last_seconds<=seconds_now;
            end

            // Loss of contact or explicit withdrawal requires that rank to obtain
            // a higher-sequence grant. Reconnecting alone cannot restore access.
            admitted <= admitted & rank_online & ~withdraw;
            if (verified_grant && grant_ready) begin
                last_serial[grant_rank]<=grant_serial; deadline[grant_rank]<=expires;
                admitted[grant_rank]<=1;
            end
        end
    end
endmodule
