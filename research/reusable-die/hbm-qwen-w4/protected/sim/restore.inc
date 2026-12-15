// C++ simulator checkpoint only. No design port. No further state edits.
        auto top=d.__PVT__q533_card;
        Vq533_card_w4_history_guard* low[]={
            top->__PVT__dies__BRA__0__KET____DOT__u->__PVT__history->__PVT__protect0,
            top->__PVT__dies__BRA__1__KET____DOT__u->__PVT__history->__PVT__protect0,
            top->__PVT__dies__BRA__2__KET____DOT__u->__PVT__history->__PVT__protect0,
            top->__PVT__dies__BRA__3__KET____DOT__u->__PVT__history->__PVT__protect0
        };
        Vq533_card_w4_history_guard* high[]={
            top->__PVT__dies__BRA__0__KET____DOT__u->__PVT__history->__PVT__protect1,
            top->__PVT__dies__BRA__1__KET____DOT__u->__PVT__history->__PVT__protect1,
            top->__PVT__dies__BRA__2__KET____DOT__u->__PVT__history->__PVT__protect1,
            top->__PVT__dies__BRA__3__KET____DOT__u->__PVT__history->__PVT__protect1
        };
        insist(top->__PVT__service->count==0,"restore position");
        top->__PVT__service->count=4095;
        for(unsigned r=0;r<4;r++){
            for(auto g : {low[r], high[r]}) {
                insist(!g->frontier && !g->bound,"restore guard");
                g->owner=(uint64_t(0x88660001)<<2)|r;
                g->bound=1;
                g->frontier=4095;
            }
            ifstream file(ref+"/commit"+to_string(r)+".bin",ios::binary);
            for(int i=0;i<36*256;i++){
                auto g=(i&1) ? high[r] : low[r];
                int a=i>>1;
                auto& bank=(a&1) ? g->table_bank__BRA__1__KET____DOT__mem :
                                   g->table_bank__BRA__0__KET____DOT__mem;
                insist(bool(file.read((char*)&bank[a>>1][0],32)),"commitment file");
            }
            insist(file.peek()==EOF,"trailing commitment");
        }
        cerr<<"seeded 4095 previous positions and commitments on four dies"<<endl;
