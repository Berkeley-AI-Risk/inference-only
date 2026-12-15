// Four real peers. Delay each completed packet independently, leave stale
// upper halves in the unproduced rows and check every sealer handshake.
#include "Vstriped_tb.h"
#include "oracle.hpp"
#include <iostream>
using Top=Vstriped_tb;
static Key key[4][4];
static int groups,streamed,frames,digests,blocked,held,early,rejects,aborts;

static void tick(Top& t){t.clk=1;t.eval();t.clk=0;t.eval();}
static void wipe(Top& t){
    t.enable=1;t.wipe=1;t.start=t.tamper=t.hold_tx=t.hold_rx=t.bad_route=0;
    t.available=0;t.clk=0;t.eval();
    check(!t.commit && !t.vv && !t.wr_valid && !t.issued && !t.tx_valid,"wipe");
    tick(t);t.rst_n=1;t.wipe=0;t.eval();
    check(!t.commit && !t.rejected && !t.fault && !t.busy && !t.done,"clear");
}
static uint32_t word(int r,int row,int i){
    return 0x1461787u*(1+i+64*row+2048*r) ^ uint32_t(cases)*0x31893u;
}
static Frame plain(int r,int row,bool changed=false){
    Frame f{};
    for(int j=0;j<256;j++) f[j]=Byte(word(r,row,j/4)>>(8*(j%4)));
    if(changed)f[255]^=0x80;
    return f;
}
static void digest(Top& t,int rank,int ordinal,bool changed){
    int p=t.packets;
    check(ordinal<4*p,"extra view");
    int src=(rank+4-ordinal/p)%4,row=ordinal%p;
    uint64_t id=0x100000000ull|t.session;
    id=(id<<12)|t.position;id=(id<<6)|t.layer;id=(id<<4)|t.kind;
    id=(id<<2)|src;id=(id<<5)|row;id=(id<<2)|(p==1?0:p==8?1:2);
    Byte msg[264],hash[32];
    for(int i=0;i<8;i++)msg[i]=Byte(id>>(8*i));
    auto f=plain(src,row,changed);
    std::copy_n(f.begin(),256,msg+8);
    unsigned len=0;
    check(EVP_Digest(msg,264,hash,&len,EVP_sha3_256(),nullptr)==1 && len==32,"SHA3");
    for(int j=0;j<32;j++)
        check(Byte(t.hashes[8*rank+j/4]>>(8*(j%4)))==hash[j],"view");
}

enum Mode { READY, STREAM, TAG, REPLAY, WRONG_KEY, CHANGE, CANCEL, LATE };
static void trial(Top& t,int kind,int layer,Mode mode,int target=0){
    ++cases;
    int p=kind==2 ? 1 : kind==6 ? 24 : 8;
    // One position for the 147-group schedule. Extra tests use fresh addresses.
    t.packets=p;t.kind=kind;t.layer=layer;t.position=4095-std::max(0,cases-147);
    Frame refs[4][72];
    for(int r=0;r<4;r++)for(int n=0;n<3*p;n++){
        int dst=(r+1+n/p)%4;
        refs[r][n]=reference(key[r][dst],{t.session,r,dst,layer,kind,t.position,n%p},plain(r,n%p));
    }
    if(mode==REPLAY || mode==WRONG_KEY || mode==CHANGE){
        int src=3-target/p;
        auto replacement=mode==REPLAY ? refs[src][target-1] :
            reference(key[src][mode==WRONG_KEY?1:0],
                      {t.session,src,0,layer,kind,t.position,target%p},plain(src,target%p,mode==CHANGE));
        for(int i=0;i<80;i++){
            t.replay[i]=0;
            for(int j=0;j<4;j++)t.replay[i]|=uint32_t(replacement[4*i+j])<<(8*j);
        }
    }
    std::mt19937 rng(0x691000+cases);
    int starts[4],ready[4][24],issued[4]={},seen[4]={};
    for(int r=0;r<4;r++){
        starts[r]=mode==READY ? 0 : 11*r;
        int when=starts[r]+55;
        for(int n=0;n<p;n++){
            // Force mature ciphertext to wait for the final local snapshot.
            when+=2+rng()%26;
            if(n==p-1 && r==2)when+=400;
            ready[r][n]=mode==READY ? 0 : when;
        }
    }
    int sent=0,received=0,staged=0;
    bool altered=false,reported=false;
    for(int e=0;e<5000;e++){
        int available[4]={};
        t.start=t.available=t.hold_rx=t.hold_tx=t.tamper=0;
        for(int r=0;r<4;r++){
            if(e==starts[r])t.start|=1<<r;
            while(available[r]<p && ready[r][available[r]]<=e)++available[r];
            t.available|=available[r]<<(5*r);
        }
        if(mode!=READY){
            if(rng()%3==0)t.hold_tx=1u<<(rng()%4);
            if(rng()%4==0)t.hold_rx=1u<<(rng()%4);
        }
        if(received==target){
            if(mode==TAG)t.tamper=5;
            if(mode==REPLAY || mode==WRONG_KEY || mode==CHANGE)t.tamper=2;
        }
        t.eval();
        for(int r=0;r<4;r++){
            int row=(t.rd_index>>(5*r))&31;
            check(row<p,"read index");
            for(int i=0;i<64;i++){
                uint32_t data=word(r,row,i);
                if(row>=available[r] && (i>=32 || row>available[r]))data=~data;
                t.rd_data[64*r+i]=data;
            }
        }
        t.eval();
        check(!t.net_fault && t.keys_ready && !t.key_fault,"link or key");
        if(t.rejected){
            check(!t.commit && received>target,"premature rejection");
            if(mode==CHANGE)check(altered && reported && !t.fault,"agreement rejection");
            else check((mode==TAG || mode==REPLAY || mode==WRONG_KEY) &&
                       t.fault==1 && staged<=target,"record rejection");
            for(int i=0;i<5;i++){tick(t);check(t.rejected && !t.commit,"lost rejection");}
            wipe(t);++rejects;return;
        }
        check(!t.fault,"endpoint fault");
        if((mode==CANCEL && sent>0 && available[2]<p) || (mode==LATE && t.done==15)){
            check(!t.commit,"commit before cancellation");
            wipe(t);
            for(int i=0;i<380;i++){
                tick(t);
                check(!t.commit && !t.vv && !t.wr_valid && !t.rejected &&
                      !t.tx_valid && !t.received && !t.done,"late output");
            }
            ++aborts;return;
        }
        for(int r=0;r<4;r++){
            int bit=1<<r;
            if(issued[r]<p)check(!(t.rx_ready&bit),"opener before snapshot");
            if((t.busy&bit) && issued[r]<p && issued[r]==available[r]){
                check(!((t.offered|t.issued)&bit),"incomplete packet");
                if(mode==STREAM)++blocked;
            }
            if((t.offered|t.issued)&bit){
                int row=(t.rd_index>>(5*r))&31;
                check(issued[r]<3*p && row==issued[r]%p && row<available[r],"offer order");
            }
            if(t.issued&bit)++issued[r];
            if(t.tx_valid&bit){
                check(sent<issued[r] && ((t.tx_dst>>(2*r))&3)==unsigned((r+1+sent/p)%4),"destination");
                for(int j=0;j<320;j++)
                    check(Byte(t.tx_data[r*80+j/4]>>(8*(j%4)))==refs[r][sent][j],"wire image");
                if(mode==STREAM && !t.sent)++held;
            }
            if(t.vv&bit){
                bool changed=mode==CHANGE && !r && seen[r]==p+target;
                digest(t,r,seen[r]++,changed);
                reported|=changed;
            }
        }
        if(t.sent){
            check(t.sent==15 && sent<3*p,"partial send");
            if(mode==STREAM && available[2]<p)++early;
            ++sent;
        }
        if(t.received){check(t.received==15 && received<sent,"receive");++received;}
        if(t.wr_valid){
            check(t.wr_valid==15 && staged<received,"stage order");
            for(int r=0;r<4;r++){
                int src=(r+3-staged/p)%4;
                check(((t.wr_rank>>(2*r))&3)==unsigned(src) &&
                      ((t.wr_index>>(5*r))&31)==unsigned(staged%p),"stage descriptor");
                for(int i=0;i<64;i++){
                    uint32_t expected=word(src,staged%p,i);
                    if(mode==CHANGE && !r && i==63 && staged==target){
                        expected^=0x80000000u;altered=true;
                    }
                    check(t.wr_data[64*r+i]==expected,"staged plaintext");
                }
            }
            ++staged;
        }
        if(t.commit){
            check(mode==READY || mode==STREAM,"invalid commit");
            check(!t.busy && sent==3*p && received==sent && staged==sent,"incomplete commit");
            for(int r=0;r<4;r++)check(issued[r]==sent && seen[r]==4*p,"missing packet or view");
            if(mode==READY)check(e-1==(p==1?406:p==8?542:866),"ready latency");
            ++groups;streamed+=mode==STREAM;frames+=4*sent;digests+=16*p;
            tick(t);check(!t.commit,"duplicate commit");return;
        }
        tick(t);
    }
    check(false,"timeout");
}
int main(){
    Top t;t.rst_n=0;t.session=0x35ac0002;
    for(int i=0;i<8;i++){
        t.master[i]=0x137f3101+i;t.sample[i]=0x81480001+3*i;
        if(i<4)t.device_id[i]=0xb453213+i;
    }
    wipe(t);
    for(int i=0;i<1153;i++)tick(t);
    for(int r=0;r<4;r++)for(int d=0;d<4;d++)key[r][d]=kmac(t,4*r+d);
    trial(t,2,0,READY);trial(t,3,0,READY);
    for(int l=0;l<36;l++)for(int k=4;k<=7;k++)trial(t,k,l,k==4?READY:STREAM);
    trial(t,2,36,READY);
    check(groups==147 && streamed==108 && frames==20856 && digests==27808,"schedule coverage");
    check(blocked && held && early==72*7+36*23,"stall and overlap coverage");
    std::cout<<"groups="<<groups<<" streamed="<<streamed<<" openssl_frames="<<frames
             <<" staged="<<frames<<" sha3_views="<<digests<<std::endl;
    std::cout<<"incomplete_rank_clocks="<<blocked<<" held_rank_clocks="<<held
             <<" early_quartets="<<early<<std::endl;
    trial(t,6,0,READY);
    trial(t,5,2,TAG,0);trial(t,6,7,REPLAY,1);trial(t,7,11,WRONG_KEY,7);
    trial(t,5,13,CHANGE,9);trial(t,6,35,CHANGE,71);
    trial(t,6,16,CANCEL);trial(t,7,17,LATE);trial(t,6,18,STREAM);
    check(rejects==5 && aborts==2 && groups==149,"negative and restart coverage");
    std::cout<<"PASS ready_clocks=406,542,866 record_rejects=3 view_rejects=2 cancels=2 restart=1\n";
    t.final();
}
