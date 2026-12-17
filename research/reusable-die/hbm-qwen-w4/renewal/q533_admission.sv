// Shared package controller. Only a qualified cold POR can initialize
// generation 1. Epoch and keys must come from the sealed package.
module q533_admission (
    input logic clk, por_n, clear, revoke,
    input logic [255:0] grant_key,
    input logic [127:0] card_id,
    input logic keys_ready,key_fault,
    output logic purge,
    input logic [15:0] boot_epoch,
    input logic grant_valid, input logic [2559:0] grant_data,
    output logic grant_ready, permit, fault,
    output logic [31:0] session, output logic [11:0] erase_idx
);
    localparam logic [255:0] MODEL =
        256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df;
    localparam logic [255:0] LAYOUT =
        256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a;
    localparam logic [7:0] SCRUB=8'h1e, READY=8'h2d, CHECK=8'h33, ACTIVE=8'h4b, LOCK=8'h55;
    (* fsm_encoding="none", keep="true" *) logic [7:0] state;
    logic booted;
    logic [15:0] epoch_q;
    (* keep="true", dont_touch="true" *) logic [15:0] gen_q, gen_n;
    // Deadlines are absolute counts of running ACTIVE edges, including
    // idle, stalled and verification clocks. No renewal can authorize more
    // than this many clocks into the future (one hour at exactly 1 GHz).
    localparam logic [63:0] HORIZON=64'd3600000000000;
    localparam logic [3:0] V1_START=15, V2_START=13, V2_RENEW=14;
    localparam logic [7:0] LEGACY=8'ha5, RENEWABLE=8'h5a;
    localparam logic [7:0] IDLE=8'h3c, BUSY=8'hc3;
    (* keep="true", dont_touch="true" *) logic [63:0] age_q, age_n, until_q, until_n;
    (* keep="true", dont_touch="true" *) logic [31:0] serial_q, serial_n;
    (* keep="true", dont_touch="true" *) logic [11:0] erase_n;
    (* keep="true", dont_touch="true" *) logic [7:0] mode, pending;
    logic failed;

    task automatic reset_lease;
        begin
            age_q<=0; age_n<='1; until_q<=0; until_n<='1;
            serial_q<=0; serial_n<='1; mode<=0; pending<=IDLE;
        end
    endtask

    assign session={booted ? epoch_q : boot_epoch,gen_q};
    wire active=state==ACTIVE;
    wire renewable=active && mode==RENEWABLE;
    wire busy=pending==BUSY;
    wire fatal = key_fault || ((state==CHECK || active) && !keys_ready) ||
                 (booted && boot_epoch!=epoch_q) || gen_q!=~gen_n || gen_q==0 ||
                 erase_idx!=~erase_n || age_q!=~age_n || until_q!=~until_n ||
                 serial_q!=~serial_n || (active && age_q>=until_q) ||
                 (pending!=IDLE && !busy) || (busy && !renewable) ||
                 (state!=SCRUB && state!=READY && state!=CHECK && !active && state!=LOCK) ||
                 ((active || state==CHECK) ? (mode!=LEGACY && mode!=RENEWABLE) : mode!=0);
    wire allow = por_n && !clear && !revoke && !failed && !fatal;
    wire accepting, opened, bad_frame;
    wire [2559:0] plain;

    // The wire header selects only which initial format to try. The opener
    // checks the complete expected header, GCM tag and encrypted redundancy.
    // In ACTIVE the entire nonce comes from local state. No rollover.
    wire [3:0] initial_kind=grant_data[2384+:4]==V2_START ? V2_START : V1_START;
    wire [31:0] expected=serial_q+32'd1;
    wire can_renew=renewable && !(&serial_q);
    wire [31:0] nonce_serial=can_renew ? expected : 0;
    wire [63:0] next_age=age_q+64'd1;
    wire expired=active && next_age>=until_q;
    wire duplicate=active && grant_valid && !can_renew;
    assign grant_ready=accepting && (state==READY || (can_renew && !busy && !expired));

    w4_record opener (
        .clk, .rst_n(por_n), .wipe(clear || revoke || state==SCRUB || state==LOCK),
        .enable(allow && keys_ready && (state==READY || state==CHECK || can_renew)),
        .in_valid(grant_valid && grant_ready), .in_ready(accepting), .decrypt(1'b1),
        .key(grant_key), .session, .src(2'd3), .dst(2'd3), .layer(6'd63),
        .kind(active ? V2_RENEW : initial_kind),
        .position(nonce_serial[31:16]), .index(nonce_serial[15:0]),
        .in_data(grant_data), .out_valid(opened), .out_ready(1'b1),
        .out_data(plain), .fault(bad_frame)
    );

    wire identity_ok = plain[255:0]==MODEL && plain[511:256]==LAYOUT &&
                       plain[639:512]==card_id && plain[671:640]==session;
    wire [31:0] serial_or_life=plain[703:672];
    wire [63:0] previous=plain[799:736], proposed=plain[863:800];
    wire v1_ok = mode==LEGACY && plain[735:704]==32'h00010001 &&
                 serial_or_life!=0 && plain[2559:736]=='0;
    wire v2_ok = mode==RENEWABLE && plain[735:704]==32'h00020001 &&
                 plain[2559:864]=='0;
    wire initial_ok = identity_ok && (v1_ok || (v2_ok && serial_or_life==0 &&
                      previous==0 && proposed!=0 && proposed<=HORIZON));
    wire [63:0] initial_limit = v1_ok ? {32'd0,serial_or_life} : proposed;
    // An extension is for this exact chain, not a duration added at
    // delivery. Comparing by subtraction avoids an overflowing cap.
    wire renewal_ok = can_renew && busy && identity_ok && v2_ok &&
                      serial_or_life==expected && previous==until_q &&
                      proposed>until_q && proposed-next_age<=HORIZON;
    wire rejected = (state==CHECK || active) &&
                    (bad_frame || (opened && !(active ? renewal_ok : initial_ok)));
    wire invalidate = clear || revoke || rejected || expired || duplicate;
    // As in v1, the old grant still covers its last transfer edge.
    // A failed verification suppresses publication on the verdict edge.
    assign permit = allow && keys_ready && active && !duplicate && !rejected;
    assign fault = failed;
    assign purge = fatal || invalidate || state==LOCK;
    always_ff @(posedge clk) begin
        if (!por_n) begin
            booted<=0; epoch_q<=0;
            state<=SCRUB; failed<=0;
            gen_q<=1; gen_n<=~16'd1;
            erase_idx<=0; erase_n<='1;
            reset_lease();
        end else begin
            if (!booted) begin booted<=1; epoch_q<=boot_epoch; end
            if (state==LOCK) begin
                // Terminal lockout still sweeps all memory addresses.
                if (erase_idx!=4095) begin
                    erase_idx<=erase_idx+1'b1;
                    erase_n<=~(erase_idx+1'b1);
                end
            end else if (fatal || invalidate) begin
                // While scrubbing there is no exposed generation to
                // invalidate. A held clear keeps the sweep at zero.
                erase_idx<=0; erase_n<='1;
                reset_lease();
                if (fatal || (state!=SCRUB && gen_q==16'hffff)) begin
                    state<=LOCK;
                    failed<=1;
                end else begin
                    state<=SCRUB;
                    if (state!=SCRUB) begin
                        gen_q<=gen_q+1'b1;
                        gen_n<=~(gen_q+1'b1);
                    end
                    failed<=failed || revoke || rejected || expired || duplicate;
                end
            end else case (state)
                SCRUB: if (erase_idx==4095) begin
                    failed<=0;
                    state<=READY;
                end else begin
                    erase_idx<=erase_idx+1'b1;
                    erase_n<=~(erase_idx+1'b1);
                end
                READY: if (grant_valid && grant_ready) begin
                    state<=CHECK;
                    mode<=initial_kind==V2_START ? RENEWABLE : LEGACY;
                end
                CHECK: if (opened && initial_ok) begin
                    state<=ACTIVE;
                    until_q<=initial_limit;
                    until_n<=~initial_limit;
                end
                ACTIVE: begin
                    // The outer invalidation branch wins even on a valid
                    // verdict at the old final edge. No pause for crypto.
                    age_q<=next_age;
                    age_n<=~next_age;
                    if (grant_valid && grant_ready) pending<=BUSY;
                    if (opened && renewal_ok) begin
                        pending<=IDLE;
                        serial_q<=expected;
                        serial_n<=~expected;
                        until_q<=proposed;
                        until_n<=~proposed;
                    end
                end
                default: begin state<=LOCK; failed<=1; end
            endcase
        end
    end
endmodule
