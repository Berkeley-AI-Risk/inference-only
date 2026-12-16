// Simulation-only observation. No drives, writes to the DUT or key logging.
logic watched;
logic [4095:0] original_traffic;
logic [31:0] original_session, prior_sequence;
logic [63:0] next_age;
wire [63:0] age_seen = service.authority.age_q;
wire [31:0] sequence_seen = service.authority.serial_q;
task automatic observe(input string event_name);
    $display("LIVE %s %0d %0d %08x %0d %0d %0d %0d %0d %0d %0d %0d",
        event_name, $time, age_seen, session, sequence_seen,
        service.authority.until_q, position, token, service.processing,
        dies[0].u.layer, out_valid, out_token);
endtask
always @(posedge clk) begin
    if (!por_n || clear) begin
        watched <= 0;
        prior_sequence <= 0;
        next_age <= 0;
    end else if (permit || watched) begin
        if (!permit || purge || !keys_ready || fault || age_seen != next_age)
            $fatal(1, "interrupted session");
        if (!watched) begin
            watched <= 1;
            original_traffic <= traffic;
            original_session <= session;
            observe("admit");
        end else if (traffic != original_traffic || session != original_session)
            $fatal(1, "changed session or traffic keys");
        prior_sequence <= sequence_seen;
        next_age <= age_seen + 1;
        if (start) observe("step");
        if (grant_valid && grant_ready) observe("submit");
        if (sequence_seen != prior_sequence) observe("commit");
        if (age_seen == 800000) observe("past");
        if (out_valid && out_ready) observe("reply");
    end
end
