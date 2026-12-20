    // Revoke takes priority even if the receiver first becomes ready on
    // that very edge. Leave ready high for the remainder of each trial.
    auto finish = [&](unsigned step) {
        const bool expired = mode=="expire";
        insist(step==(mode=="stall" ? 4u : 5u), "stop position");
        insist(submitted==(mode=="verdict" ? 3u : 2u), "extension count");
        d.out_ready=1;
        d.revoke=!expired;
        tick();
        d.revoke=0;
        auto quiet=[&] {
            insist(!d.out_valid && !d.out_token && !d.cmd_ready, "unexpected service");
            for(int i=0;i<4;i++) insist(!d.h_live[i], "live die");
        };
        auto scrub=[&] {
            for(unsigned i=0;i<4096;i++) {
                quiet();
                insist(d.fault && !d.grant_ready, "cooldown");
                tick();
            }
            quiet();
            insist(!d.fault && d.grant_ready,"readmission port");
            cout<<"STOP ready "<<clk<<endl;
        };
        auto send=[&](unsigned frame) {
            g.seekg(320*frame);
            insist(bool(g.read((char*)&d.grant_data[0],320)),"post-stop frame");
            insist(d.grant_ready, "blocked presentation");
            d.grant_valid=1;
            tick();
            d.grant_valid=0;
            for(int i=0;i<64 && !d.cmd_ready && !d.fault;i++) {
                quiet();
                tick();
            }
        };
        scrub();
        if(expired) {
            // Deliver the original, unmodified third extension as soon as
            // the port reopens. Wait for rejection and another full sweep.
            send(3);
            quiet();
            insist(d.fault,"late extension accepted");
            cout<<"STOP rejected "<<clk<<endl;
            scrub();
        }
        send(expired ? 6 : 5);
        insist(!d.fault && d.cmd_ready && !d.out_valid && !d.out_token,"fresh grant");
        // A fresh grant alone cannot resume a conversation.
        d.cmd_valid=1; d.cmd=1; d.cmd_token=0; tick(); d.cmd_valid=0;
        insist(d.fault && !d.out_valid && !d.out_token && !d.cmd_ready,"unprompted STEP");
        for(int i=0;i<64;i++) { tick(); quiet(); }
        cout<<"STOP blocked "<<clk<<" "<<mode<<endl;
        d.final();
        cerr<<"PASS "<<mode<<endl;
        return 0;
    };
