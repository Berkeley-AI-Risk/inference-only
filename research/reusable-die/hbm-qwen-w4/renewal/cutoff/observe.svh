// Simulation-only, sampled at transfer edges. No drives into the card.
bit stopped;
int unsigned sweep;
logic [11:0] previous_erase;
always @(posedge clk) begin
    if (!por_n) begin
        watched <= 0;
        stopped <= 0;
        prior_sequence <= 0;
        next_age <= 0;
        sweep <= 0;
    end else if (stopped) begin
        if (out_valid || out_token != 0 || start || retire)
            $fatal(1,"old publication or computation");
        if (session == original_session || (permit && (!keys_ready || traffic == original_traffic)))
            $fatal(1,"generation or traffic keys reused");
        if (sweep == 0) begin
            if (permit || !fault || keys_ready || traffic != 0 || installed_pages != 0 ||
                grant_key != 0 || ladder.material != 0 || ladder.latched != 0)
                $fatal(1,"failed invalidation");
            observe("purged");
        end
        if (sweep < 4096) begin
            if (grant_ready || permit || cmd_ready || service.authority.erase_idx != sweep[11:0])
                $fatal(1,"admission sweep");
            if (sweep != 0 && erase_idx != previous_erase+12'd1)
                $fatal(1,"service erase address");
            previous_erase <= erase_idx;
            sweep <= sweep+1;
            if (sweep == 4095) observe("swept");
        end
        if (sweep != 0 && (service.count != 0 || service.pending || service.processing ||
            service.valid_q || token != 0 || service.reply != 0 || service.next_token != 0))
            $fatal(1,"stale service context");
        if (grant_valid && grant_ready) observe("present");
        if (permit) begin
            if (!cmd_valid || !cmd_ready || cmd != 1 || service.legal)
                $fatal(1,"unexpected fresh session");
            observe("empty");
        end
    end else if (permit || watched) begin
        if (!keys_ready || fault || age_seen != next_age)
            $fatal(1,"interrupted session");
        if (!watched) begin
            watched <= 1;
            original_traffic <= traffic;
            original_session <= session;
            observe("admit");
        end else if (traffic != original_traffic || session != original_session)
            $fatal(1,"changed session or traffic keys");
        prior_sequence <= sequence_seen;
        next_age <= age_seen+1;
        if (start) observe("step");
        if (grant_valid && grant_ready) observe("submit");
        if (sequence_seen != prior_sequence) observe("commit");
        if (age_seen == 800000 || age_seen == 1800000) observe("past");
        if (out_valid && out_ready) observe("reply");
        if (revoke || service.authority.expired) begin
            if (!purge || permit == revoke || out_valid || out_token != 0 ||
                sequence_seen != 2 || service.authority.until_q != 2800000)
                $fatal(1,"stop edge");
            if (!revoke) begin
                if (service.authority.busy || !service.processing) $fatal(1,"expiry");
                observe("expire");
            end else if (service.valid_q) begin
                if (!out_ready || service.reply != token || service.processing)
                    $fatal(1,"stalled reply");
                observe("cancel");
            end else begin
                if (!service.authority.busy || !service.processing) $fatal(1,"verification");
                observe("revoke");
            end
            stopped <= 1;
        end else if (!permit || purge)
            $fatal(1,"early stop");
    end
end
