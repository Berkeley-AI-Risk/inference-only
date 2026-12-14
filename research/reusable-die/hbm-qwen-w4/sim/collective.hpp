// Clocked model of one four-way collective. A row appears only after
// its producer's rising edge. A delivered flit is usable on the next edge.
struct Collective {
    struct Packet {
        int src, index, ready;
        std::array<uint16_t,128> data;
    };
    struct Flight { int dst, due; Packet packet; };
    struct Receiver {
        Words joined, residual;
        std::vector<bool> seen;
        std::deque<int> chunks_ready;
        int scanned=0;
        float squares=0, peak=0;
    };
    std::array<Receiver,nr> rx;
    std::array<std::deque<Packet>,nr> send;
    std::array<int,nr> queued{}, copies{}, next_ready{};
    std::deque<Flight> flights;
    int layer=0, target=0, width=0;
    int first=-1, last=-1, received=0, sent=0, early=0, sends_on_mac=0;
    int active_clocks=0, scan_clocks=0, this_clock=0;
    bool active=false, check_peak=false, check_sum=false, corrupt=false;

    void begin(int l,int s,bool stream,bool bad) {
        require(!active,"collective collision");
        *this=Collective{};
        active=true; layer=l; target=s; width=s==3?3072:1024;
        check_peak=s==1 || (stream && s==3);
        check_sum=stream && (s==0 || s==2);
        corrupt=bad && l==0 && s==0;
        for(auto &r:rx) {
            r.joined.resize(width*nr);
            r.seen.resize(width*nr/128);
            if(check_sum) r.residual.resize(width*nr);
        }
    }
    void publish(int src,int index,const uint16_t *data,int ready) {
        require(active && index==queued[src] && index<width/128,"collective producer order");
        require(ready>=next_ready[src],"vector producer busy");
        next_ready[src]=ready+(target==3 ? 4 : 0);
        ++queued[src];
        Packet p{src,index,ready,{}};
        std::copy_n(data,128,p.data.begin());
        send[src].push_back(p);
    }
    void deliver(int dst,const Packet &p) {
        auto &r=rx[dst];
        int n=p.src*(width/128)+p.index;
        require(!r.seen[n],"duplicate packet");
        r.seen[n]=true;
        std::copy(p.data.begin(),p.data.end(),r.joined.begin()+128*n);
        if(check_peak) {
            r.chunks_ready.push_back(128*n);
            r.chunks_ready.push_back(128*n+64);
        }
        ++received;
    }
    // One 64-word port per die. Absolute maximum can use arrival order.
    // Residual addition and the FP32 RMS reduction keep strict index order.
    bool scan(int i,const Words &previous) {
        auto &r=rx[i];
        if(r.scanned==width*nr) return false;
        if(check_peak && !r.chunks_ready.empty()) {
            int j=r.chunks_ready.front();
            r.chunks_ready.pop_front();
            for(int k=j;k<j+64;k++) r.peak=std::max(r.peak,std::abs(expand(r.joined[k])));
        } else if(check_sum && r.seen[r.scanned/128]) {
            bool start=layer==0 && target==0;
            require(start || previous.size()==r.joined.size(),"residual size");
            for(int k=r.scanned;k<r.scanned+64;k++) {
                auto w=r.joined[k];
                if(!start) w=bf(expand(previous[k])+expand(w));
                r.residual[k]=w;
                float x=expand(w);
                r.squares+=x*x;
            }
        } else return false;
        r.scanned+=64;
        return true;
    }
    bool complete() const { return received==nr*nr*(width/128); }
    bool reduced() const {
        return (!check_sum && !check_peak) ||
               std::all_of(rx.begin(),rx.end(),[&](auto &r){return r.scanned==width*nr;});
    }
    void advance(int t,bool producing) {
        this_clock=0;
        std::array<bool,nr> destinations{};
        // A permutation in each slot, even when ranks become ready at
        // different times. Each source visits all three peers in three slots.
        for(int i=0;i<nr;i++) {
            auto &queue=send[i];
            if(queue.empty() || queue.front().ready>t) continue;
            auto p=queue.front();
            int dst=(i+1+t%3)%nr;
            require(!destinations[dst],"receive port collision");
            destinations[dst]=true;
            if(!copies[i]) deliver(i,p);
            if(first<0) first=t;
            if(corrupt && i==0 && p.index==0 && copies[i]==0) p.data[0]^=1;
            flights.push_back({dst,t+300,p});
            if(++copies[i]==3) { queue.pop_front(); copies[i]=0; }
            ++this_clock; ++sent;
            if(producing) ++early;
        }
        if(this_clock) ++active_clocks;
        while(!flights.empty() && flights.front().due<=t) {
            const auto &f=flights.front();
            require(t==f.due,"wrong link delay");
            deliver(f.dst,f.packet);
            last=t;
            flights.pop_front();
        }
    }
    void finish(int l,int s,int now,const Words &reference) {
        require(active && l==layer && s==target && complete() && reduced(),"collective boundary");
        require(flights.empty() && sent==nr*3*width/128 && last<now,"collective drain");
        for(int i=0;i<nr;i++) {
            require(send[i].empty() && !copies[i] && queued[i]==width/128,"unsent packet");
            require(rx[i].joined==reference,"collective payload mismatch");
        }
        std::cerr<<"link,"<<l<<','<<s<<','<<first<<','<<last<<','<<now<<','<<sent<<','
                 <<early<<','<<sends_on_mac<<','<<active_clocks<<','<<scan_clocks<<'\n';
        active=false;
    }
};
