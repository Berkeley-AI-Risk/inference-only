// Shared package controller. Only a qualified cold POR can initialize
// generation 1. boot_epoch is a trusted, non-repeating cold-boot input.
// All external resets after that are clears. The authority key is a
// reproducible simulation constant. It is NOT a deployment secret.
module q533_admission (
    input logic clk, por_n, clear, revoke,
    input logic [15:0] boot_epoch,
    input logic grant_valid, input logic [2559:0] grant_data,
    output logic grant_ready, permit, fault,
    output logic [31:0] session, output logic [11:0] erase_idx
);
    localparam logic [255:0] MODEL =
        256'h611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df;
    localparam logic [255:0] LAYOUT =
        256'h47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a;
    localparam logic [127:0] CARD_ID = 128'h513533332d57342d44454d4f00000001;
    // SHA-256 of the ASCII string q533/research/authority/v1.
    localparam logic [255:0] DEMO_AUTHORITY =
        256'h0b86330fc763853dad8dde8480f6e2c51fa8912e8eef861b6d2e24af01b22c8c;

    localparam logic [7:0] SCRUB=8'h1e, READY=8'h2d, CHECK=8'h33, ACTIVE=8'h4b, LOCK=8'h55;
    (* fsm_encoding="none", keep="true" *) logic [7:0] state;
    logic booted;
    logic [15:0] epoch_q;
    (* keep="true", dont_touch="true" *) logic [15:0] gen_q, gen_n;
    (* keep="true", dont_touch="true" *) logic [31:0] budget_q, budget_n;
    (* keep="true", dont_touch="true" *) logic [11:0] erase_n;
    (* keep="true", dont_touch="true" *) logic [7:0] token;
    logic failed;

    assign session={booted ? epoch_q : boot_epoch,gen_q};
    wire fatal = (booted && boot_epoch!=epoch_q) || gen_q!=~gen_n || gen_q==0 ||
                 erase_idx!=~erase_n || budget_q!=~budget_n ||
                 (state!=SCRUB && state!=READY && state!=CHECK && state!=ACTIVE && state!=LOCK) ||
                 (state==ACTIVE ? (token!=8'ha5 || budget_q==0) : token!=0);
    wire allow = por_n && !clear && !revoke && !failed && !fatal;
    wire accepting, opened, bad_frame;
    wire [2559:0] plain;
    assign grant_ready = allow && state==READY && accepting;
    assign permit = allow && state==ACTIVE && !grant_valid;
    assign fault = failed;
    w4_record opener (
        .clk, .rst_n(por_n), .wipe(clear || revoke || state==SCRUB || state==LOCK),
        .enable(allow && (state==READY || state==CHECK)),
        .in_valid(state==READY && grant_valid), .in_ready(accepting), .decrypt(1'b1),
        .key(DEMO_AUTHORITY), .session, .src(2'd3), .dst(2'd3), .layer(6'd63),
        .kind(4'd15), .position(16'b0), .index(16'b0),
        .in_data(grant_data), .out_valid(opened), .out_ready(1'b1),
        .out_data(plain), .fault(bad_frame)
    );
    // Version 1, fixed greedy inference permission only, measured in
    // running core clocks (including idle clocks), no pause or renewal.
    wire [31:0] lifetime=plain[703:672];
    wire match = plain[255:0]==MODEL && plain[511:256]==LAYOUT &&
                 plain[639:512]==CARD_ID && plain[671:640]==session &&
                 lifetime!=0 && plain[735:704]==32'h00010001 && plain[2559:736]=='0;
    wire rejected = state==CHECK && (bad_frame || (opened && !match));
    wire expired = state==ACTIVE && budget_q==1;
    wire duplicate = state==ACTIVE && grant_valid;
    wire invalidate = clear || revoke || rejected || expired || duplicate;

    always_ff @(posedge clk) begin
        if (!por_n) begin
            booted<=0; epoch_q<=0;
            state<=SCRUB; failed<=0;
            gen_q<=1; gen_n<=~16'd1;
            erase_idx<=0; erase_n<='1;
            budget_q<=0; budget_n<='1; token<=0;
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
                budget_q<=0; budget_n<='1; token<=0;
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
                READY: if (grant_valid && grant_ready) state<=CHECK;
                CHECK: if (opened && match) begin
                    state<=ACTIVE;
                    budget_q<=lifetime;
                    budget_n<=~lifetime;
                    token<=8'ha5;
                end
                ACTIVE: begin
                    budget_q<=budget_q-1'b1;
                    budget_n<=~(budget_q-1'b1);
                end
                default: begin state<=LOCK; failed<=1; end
            endcase
        end
    end
endmodule
