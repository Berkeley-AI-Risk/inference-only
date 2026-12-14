    Collective link;
    bool vectors=false;
    std::array<int,nr> written{}, consumed{};
    int first_consume=-1, coincident=0, active_writes=0;
    void open(int l,int s) {
        link.begin(l,s,vectors,control=="bad-link");
    }
    void network() {
        if(!link.active) return;
        bool scanned=false;
        for(int i=0;i<nr;i++) scanned|=link.scan(i,ranks[i]->residual);
        link.scan_clocks+=scanned;
        link.advance(stats.clk,layer!=link.layer || seg!=link.target || (seg==1 && !link.complete() && in_attention));
        stats.link_bytes+=256*link.this_clock;
    }
    bool in_attention=false;
    void produced(int i,const Rank &r,int row) {
        if(seg==1 || (seg==3 && layer+1<layers)) {
            link.publish(i,row,&r.scaled[row*128],stats.clk+1);
        } else if(seg==2 && row>=24) {
            // The gate half is already complete. Reserve four vector clocks
            // for each 128-word product before it can use a link.
            Words block(128);
            for(int j=0;j<128;j++) {
                int k=128*(row-24)+j;
                block[j]=bf(expand(silu[r.scaled[k]])*expand(r.scaled[k+3072]));
            }
            link.publish(i,row-24,block.data(),stats.clk+5);
        }
    }
    void observe(int i,const Vhbm_die_stream &p) {
        if(p.consuming) {
            require(consumed[i]%chunks[seg]<written[i],"read before activation write");
            ++consumed[i];
            if(first_consume<0) first_consume=stats.clk;
        }
        if(p.act_we) {
            require(p.act_addr==written[i] && p.act_bank==seg%2,"activation address");
            require(bool(p.act_loaded)==(written[i]+1==chunks[seg]),"last activation write");
            ++written[i];
        }
    }
    void operand() {
        if(seg==1) {
            open(layer,1);
            in_attention=true;
            attention();
            in_attention=false;
        }
        while(!link.complete()) cycle(Phase::gather);
        while(!link.reduced()) cycle(Phase::vectors);
        link.finish(layer,seg,stats.clk,ranks[0]->stages[layer*4+seg].gather);

        bool residual=seg==0 || seg==2;
        Words weights;
        if(residual) weights=file<uint16_t>(root+"/l"+std::to_string(layer)+"norm"+(seg==0?"0":"1"),4096);
        std::array<Words,nr> input;
        std::array<float,nr> inv{},peak{};
        for(int i=0;i<nr;i++) {
            auto &r=*ranks[i]; auto &rx=link.rx[i];
            input[i]=rx.joined;
            peak[i]=rx.peak;
            if(residual) {
                auto expected=layer==0 && seg==0 ? rx.joined : add(r.residual,rx.joined);
                if(vectors) {
                    require(rx.residual==expected,"streamed residual");
                    inv[i]=1.f/std::sqrt(rx.squares/float(expected.size())+1.e-6f);
                }
                r.residual=vectors ? std::move(rx.residual) : std::move(expected);
                if(!vectors) input[i]=norm(r.residual,weights);
            }
        }
        if(vectors && residual) {
            // Second pass after the ordered sum. One chunk per clock.
            for(int j=0;j<4096;j+=64) {
                for(int i=0;i<nr;i++) for(int k=j;k<j+64;k++) {
                    float x=expand(ranks[i]->residual[k])*inv[i];
                    uint16_t w=bf(expand(bf(x))*expand(weights[k]));
                    input[i][k]=w;
                    peak[i]=std::max(peak[i],std::abs(expand(w)));
                }
                cycle(Phase::vectors);
            }
            for(int i=0;i<nr;i++)
                require(input[i]==norm(ranks[i]->residual,weights),"streamed norm");
        }
        // In the transfer-only variant, keep the 192-clock normalization
        // allowance. For FFN the first 96 clocks ran at the producer.
        if(!vectors && seg!=1) delay(Phase::vectors,192);
        for(int i=0;i<nr;i++) {
            auto &r=*ranks[i];
            if(vectors || seg==1) {
                r.factor=peak[i] ? peak[i]/32767.f : 1.f;
                r.codes.resize(input[i].size());
            } else r.quantize(input[i],r.stages[layer*4+seg]);
            r.next_row=0; r.seg_done=false; r.scaled.clear();
        }
        if(seg==1 || seg==2) open(layer,seg+1);
        if(seg==3 && layer+1<layers) open(layer+1,0);
        limit=layer*layer_beats+seg_end[seg];
        written.fill(0); consumed.fill(0);
        first_consume=-1; coincident=active_writes=0;
        int load_start=stats.clk;
        for(int c=0;c<chunks[seg];c++) {
            for(int i=0;i<nr;i++) {
                auto &r=*ranks[i];
                if(vectors || seg==1) for(int j=c*64;j<(c+1)*64;j++) {
                    r.codes[j]=int16_t(std::nearbyint(std::clamp(expand(input[i][j])/r.factor,-32767.f,32767.f)));
                    require(r.codes[j]==r.stages[layer*4+seg].act[j],"streamed activation mismatch");
                }
                auto &p=r.p;
                p.act_we=1; p.act_loaded=c+1==chunks[seg]; p.act_bank=seg%2; p.act_addr=c;
                std::memcpy(&p.act_wdata[0],r.codes.data()+64*c,128);
            }
#ifdef PREFIX_READER
            cycle(c==0 ? Phase::loading : Phase::projection);
#else
            cycle(Phase::loading);
#endif
        }
        for(auto &r:ranks) r->p.act_we=r->p.act_loaded=0;
        while(!std::all_of(ranks.begin(),ranks.end(),[](auto &r){return r->seg_done;}))
            cycle(Phase::projection);
        for(int i=0;i<nr;i++)
            require(written[i]==chunks[seg] && consumed[i]==chunks[seg]*rows[seg],"activation coverage");
        std::cerr<<"load,"<<layer<<','<<seg<<','<<load_start<<','<<first_consume<<','<<stats.clk<<','
                 <<active_writes<<','<<coincident<<'\n';
        if(seg==1) std::cout<<"handoff "<<layer<<" first_rank "<<first_attention<<" last_rank "<<last_attention
                       <<" first_o_mac "<<first_o_mac<<" gap "<<first_o_mac-last_attention<<std::endl;
        if(seg==3) for(auto &r:ranks) r->local=r->scaled;
    }
