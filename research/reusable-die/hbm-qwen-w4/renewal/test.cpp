// Real service, admission, session key ladder, one row engine and one guard.
// Compute and memory latencies are synthetic. No model data is needed.
#include "Vrenewal_test.h"
#include "issuer.hpp"
#include <iostream>

static constexpr uint64_t cap = 3600000000000ULL;
static uint32_t trial = 0;

struct Test {
    Vrenewal_test d;
    Issuer issuer;
    uint32_t sid;
    uint64_t clocks = 0;
    Key traffic{};

    void eval() { d.clk=0; d.eval(); }
    void tick() {
        eval();
        bool sampled=d.take;
        d.clk=1; d.eval();
        if(sampled) ++d.sample[0]; // Fresh simulated vault response on each take.
        eval();
    }
    void expect(bool ok, const char *what) {
        if (!ok) throw std::runtime_error("trial " + std::to_string(trial) +
            " age " + std::to_string(d.age) + " limit " + std::to_string(d.deadline) +
            " serial " + std::to_string(d.serial) + " " + what);
    }
    void quiet() {
        expect(!d.permit && !d.cmd_ready && !d.out_valid && !d.out_token &&
               !d.start && !d.retire, "activity outside permission");
    }
    Test() {
        // Separate synthetic key and epoch for each case, including policy mutations.
        ++trial;
        issuer.authority[1] += trial;
        std::copy_n(issuer.authority,8,&d.authority[0]);
        std::copy_n(issuer.device_id,4,&d.device_id[0]);
        std::fill_n(&d.sample[0],8,0);
        d.sample[0] = 0x4500+trial;
        d.boot_epoch=0x5000+trial;
        d.healthy=1;
        d.por_n=d.clear=d.revoke=d.grant_valid=d.cmd_valid=d.out_ready=0;
        d.link_fault=d.die_complete=d.die_fault=d.prediction=0;
        d.guard_on=d.row_valid=d.reading=d.flip_row=0;
        d.cmd=d.cmd_token=0;
        tick();
        d.por_n=1;
        ready(1);
    }
    void ready(unsigned gen) {
        eval();
        sid=(uint32_t(d.boot_epoch)<<16)|gen;
        for(unsigned i=0; i<4096; ++i) {
            quiet();
            expect(d.session==sid && d.admission_erase==i && !d.grant_ready,
                   "generation or admission scrub");
            if(i) expect(!d.position && !d.token, "old token survived scrub");
            tick();
        }
        for(int i=0; !d.grant_ready; ++i) {
            quiet();
            expect(i<1500, "key ladder not ready");
            tick();
        }
        expect(d.keys_ready && d.session==sid && !d.fault, "admission not ready");
        clocks=0;
    }
    void present(const Frame& f) {
        std::memcpy(&d.grant_data[0], f.data(), f.size());
        d.grant_valid=1; eval();
    }
    void send(const Frame& f) {
        present(f);
        expect(d.grant_ready, "grant handshake");
        if (d.permit) active(); else tick();
        d.grant_valid=0;
        eval();
    }
    void admit(uint64_t end) {
        send(issuer.issue({sid,0,0,end}));
        for(int i=0; !d.permit; ++i) {
            quiet();
            expect(i<32 && !d.fault, "initial verification");
            tick();
        }
        traffic=read_key(&d.observed_key[0]);
        expect(d.age==0 && d.deadline==end && !d.serial && d.cmd_ready &&
               d.grant_ready && !d.position && !d.token && !d.out_valid &&
               traffic!=Key{}, "initial binding");
    }
    void live() {
        expect(d.permit && !d.purge && !d.fault && d.keys_ready &&
               d.session==sid && d.age==clocks && read_key(&d.observed_key[0])==traffic,
               "interrupted context, key or timer");
    }
    void active() {
        eval(); live(); tick(); ++clocks;
    }
    void advance(unsigned count) {
        while(count--) active();
    }
    void renew(uint64_t proposed) {
        auto seq=d.serial+1;
        auto old=d.deadline;
        send(issuer.issue({sid,seq,old,proposed},clocks));
        for(int i=0;d.serial!=seq;++i) {
            expect(i<32 && d.deadline==old && !d.grant_ready, "non-atomic renewal");
            active();
        }
        live();
        expect(d.deadline==proposed && d.grant_ready, "wrong absolute deadline");
    }
    void command(unsigned cmd, unsigned token=0) {
        d.cmd=cmd; d.cmd_token=token; d.cmd_valid=1; eval();
        expect(d.cmd_ready && bool(d.start)==(cmd==1), "command handshake");
        active(); d.cmd_valid=0; eval();
    }
    void finish(unsigned prediction) {
        d.die_complete=15; d.prediction=prediction; eval();
        expect(d.retire, "lost active computation");
        active(); d.die_complete=0; eval();
        expect(d.out_valid && d.out_token==prediction, "unpublished prediction");
    }
    void reply(unsigned prediction) {
        d.out_ready=1; eval();
        expect(d.out_valid && d.out_token==prediction, "missing stalled prediction");
        active(); d.out_ready=0; eval();
        expect(!d.out_valid && !d.out_token, "duplicate publication");
    }
    void expire(uint64_t end) {
        expect(d.deadline==end && clocks<end, "expiration schedule");
        advance(unsigned(end-clocks-1));
        expect(d.permit && d.purge && d.age==end-1 && d.deadline==end, "final edge");
        tick(); quiet();
        expect(d.fault && d.session==sid+1 && !d.keys_ready, "expiration or key erasure");
    }
    void reject(const Frame& f) {
        send(f);
        for(int i=0;!d.fault;++i) {
            expect(i<32 && d.session==sid, "accepted invalid frame");
            if(d.purge) quiet();
            tick();
        }
        quiet();
        expect(d.session==sid+1 && !d.keys_ready, "invalid grant retained keys");
    }
    Frame row(const Frame& data, bool decrypt) {
        std::memcpy(&d.row_data[0],data.data(),data.size());
        d.reading=decrypt; d.row_valid=1; eval();
        expect(d.row_ready, "row unavailable");
        active(); d.row_valid=0;
        for(int i=0;!d.row_done;++i) {
            expect(i<32 && !d.row_fault, "row authentication");
            active();
        }
        Frame result{};
        std::memcpy(result.data(),&d.row_result[0],result.size());
        active();
        expect(d.guard_busy, "guard did not start");
        advance(80);
        return result;
    }
};

static void continuity(bool corrupt) {
    Test t; auto& d=t.d;
    t.admit(240);
    t.command(0,9707);
    t.command(1);
    d.guard_on=1;
    Frame plain{};
    for(unsigned i=0;i<256;i++) plain[i]=Byte(17*i+5);
    Frame sealed=t.row(plain,false);
    t.expect(sealed==reference(t.traffic,{t.sid,0,0,0,0,0,0},plain) &&
             !d.guard_busy && !d.guard_fault, "seal or guard");
    t.renew(400); // In flight, after sealing position zero.
    t.advance(110);
    t.expect(t.clocks>240 && d.token==9707 && !d.cmd_ready && !d.position,
             "STEP was interrupted");
    t.finish(11);
    t.renew(800); // Reply stalled. It must remain available exactly once.
    t.advance(160);
    t.expect(t.clocks>400 && d.position==1 && d.token==11, "stalled position");
    t.reply(11);
    t.command(1);
    d.flip_row=corrupt;
    Frame opened=t.row(sealed,true);
    t.expect(opened==plain && !d.row_fault && !d.guard_busy &&
             bool(d.guard_fault)==corrupt, "K/V continuity or guard comparison");
    if(corrupt) return; // The bench observes this guard directly.
    t.finish(358); t.reply(358);
    t.expect(d.position==2 && d.token==358 && d.serial==2, "dependent reply");
    t.expire(800);
    Key old=t.traffic;
    t.ready(2); t.admit(150);
    t.expect(t.traffic!=old, "key reused after readmission");
    t.command(0,170);
    t.expect(!d.position && d.token==170 && !d.out_valid, "context not cleared");
}

static void edges() {
    // 27 clocks include acceptance. The old terminal edge always wins.
    for(unsigned life : {26,27,28}) {
        Test t; t.admit(life);
        t.send(t.issuer.issue({t.sid,1,life,65}));
        if(life<28) t.expire(life);
        else {
            t.advance(26);
            t.expect(t.d.serial==1 && t.d.age==27, "last timely renewal");
            t.expire(65);
        }
    }
    for(unsigned wait : {0,54}) {
        Test t; t.admit(128);
        t.advance(wait); t.renew(200); t.expire(200);
    }
    // A stalled reply may transfer on the final permitted edge only.
    for(bool take : {false,true}) {
        Test t; auto& d=t.d; t.admit(36);
        t.command(0,42); t.command(1); t.finish(47);
        t.advance(32); d.out_ready=take; t.eval();
        t.expect(d.out_valid && d.out_token==47 && d.purge, "final output");
        t.expire(36);
    }
    Test t; t.admit(cap); t.advance(40); t.renew(cap+40);
    t.expect(t.d.deadline>UINT32_MAX, "long grant truncated");
}

static void invalid() {
    // Independently authenticated mutations, one isolated key per case.
    for(int at : {0,32,64,80,84,88,90,92,108,255}) {
        Test t; t.admit(150);
        t.reject(policy_fixture(t.issuer,{t.sid,1,150,250},at));
    }
    for(uint64_t limit : std::array<uint64_t,4>{149,150,cap+28,UINT64_MAX}) {
        Test t; t.admit(150);
        t.reject(policy_fixture(t.issuer,{t.sid,1,150,limit}));
    }
    for(uint64_t end : std::array<uint64_t,2>{0,cap+1}) {
        Test t; t.reject(policy_fixture(t.issuer,{t.sid,0,0,end}));
    }
    // Initial admissibility, including reserved bits and full identity.
    for(int at : {0,32,64,80,84,88,90,92,108,255}) {
        Test t; t.reject(policy_fixture(t.issuer,{t.sid,0,0,150},at));
    }
    for(int byte : {0,256,272,298,304}) {
        Test t; t.admit(150);
        Frame f=t.issuer.issue({t.sid,1,150,250});
        f[byte]^=1; t.reject(f);
    }
    {
        Test t; t.admit(150);
        t.reject(policy_fixture(t.issuer,{t.sid,2,150,250}));
    }
    {
        Test t; t.admit(150);
        Frame f=t.issuer.issue({t.sid,1,150,250});
        t.send(f); t.advance(27);
        t.expect(t.d.serial==1,"first renewal missing");
        t.reject(f);
    }
    {
        Test t; t.admit(50);
        Frame late=t.issuer.issue({t.sid,1,50,250});
        t.expire(50); t.ready(2); t.admit(50);
        t.reject(late);
    }
    {
        Test t; t.admit(150);
        t.reject(policy_fixture(t.issuer,{t.sid ^ 0x10000u,1,150,250}));
    }
}

// Repeat the public controller schedule. The first two delays and IDs are
// pinned to the recorded pair. Subsequent delays are optimistic queue floors.
static void schedule(bool extend) {
    Test t;
    t.admit(2000000);
    t.command(0,9707);
    const unsigned delay[]={515914,515790,493008,493008};
    const unsigned answers[]={11,358,100,101};
    for(unsigned i=0;i<4;++i) {
        t.expect(t.d.position==i && t.d.token==(i ? answers[i-1] : 9707),
                 "dependent input or position changed");
        uint64_t end=t.clocks+delay[i];
        t.command(1);
        if(i==3) {
            t.advance(unsigned(1900000-t.clocks));
            if(!extend) {
                t.expire(2000000);
                std::cout<<"PASS original deadline: 3 replies, fourth STEP interrupted"<<std::endl;
                return;
            }
            t.renew(2100000);
            t.expect(t.clocks==1900027, "renewal verification latency");
        }
        t.advance(unsigned(end-t.clocks-1));
        t.finish(answers[i]);
        if(!i) t.advance(8);
        t.reply(answers[i]);
        if(!i) t.advance(32);
    }
    t.expect(t.d.position==4 && t.clocks==2017765 && t.d.serial==1, "extended schedule");
    t.expire(2100000);
    std::cout<<"PASS renewal submitted at age 1900000, committed at 1900027: 4 replies by 2017765, expiry at 2100000"
             <<std::endl;
}

static void reject_stalled() {
    Test t; auto& d=t.d; t.admit(160);
    t.command(0,7); t.command(1); t.finish(9);
    t.send(policy_fixture(t.issuer,{t.sid,1,159,300}));
    t.advance(25);
    d.out_ready=1; t.eval();
    t.expect(d.purge, "no purge on wrong predecessor");
    t.quiet(); t.tick(); t.quiet();
    t.expect(d.fault && !d.keys_ready, "invalid extension kept a reply");
}

static void interrupts() {
    for(int event=0;event<7;event++) {
        Test t; auto& d=t.d;
        t.admit(160);
        t.command(0,7); t.command(1); t.finish(9);
        t.send(t.issuer.issue({t.sid,1,160,300}));
        t.advance(25);
        // Conflict on the verification edge with an output pending.
        d.out_ready=1;
        switch(event) {
            case 0: d.revoke=1; break;
            case 1: d.clear=1; break;
            case 2: d.por_n=0; break;
            case 3: d.healthy=0; break;
            case 4: d.die_fault=1; break;
            case 5: d.link_fault=1; break;
            case 6: ++d.boot_epoch; break;
        }
        t.eval();
        t.expect(!d.out_valid && !d.out_token && !d.cmd_ready, "output on interruption");
        t.tick(); t.quiet();
        if(event==4 || event==5) { t.tick(); t.quiet(); }
        t.expect(!d.keys_ready, "key survived interruption");
        d.revoke=d.clear=d.link_fault=d.die_fault=0;
        d.healthy=d.por_n=1;
        for(int i=0;i<32;i++) { t.tick(); t.quiet(); }
    }
}

// A renewal handshake is not a fresh admission. A coincident service
// fault must stay visible after the trip pulse even when no reply is due.
static void sticky_race() {
    for(int event=0;event<3;++event) {
        Test t; auto& d=t.d;
        t.admit(130);
        d.die_fault=event==0; d.link_fault=event==1;
        d.cmd_valid=event==2; d.cmd=3;
        t.present(t.issuer.issue({t.sid,1,130,250}));
        t.expect(d.grant_ready && (event!=2 || d.cmd_ready), "missing simultaneous input");
        t.tick();
        d.die_fault=d.link_fault=d.cmd_valid=d.grant_valid=0;
        t.eval(); t.quiet();
        for(int i=0;i<16;i++) {
            t.tick(); t.quiet();
            t.expect(d.fault && !d.keys_ready, "renewal masked sticky service fault");
        }
        d.clear=1; t.tick(); d.clear=0; t.eval();
        t.expect(!d.fault && !d.permit, "CLEAR did not acknowledge service fault");
    }
}

static void legacy() {
    struct Legacy { uint32_t session,device_id[4],grant_data[80],authority[8]; };
    for(bool duplicate : {false,true}) {
        Test t; Legacy f{};
        f.session=t.sid;
        std::copy_n(t.issuer.authority,8,f.authority);
        std::copy_n(t.issuer.device_id,4,f.device_id);
        frame(f,100);
        Frame sealed{};
        std::memcpy(sealed.data(),f.grant_data,320);
        t.send(sealed);
        for(int i=0;i<26;i++) t.tick();
        t.traffic=read_key(&t.d.observed_key[0]);
        t.expect(t.d.permit && !t.d.grant_ready && t.d.deadline==100, "legacy grant");
        if(!duplicate) t.expire(100);
        else {
            t.present(sealed); t.quiet(); t.tick(); t.quiet();
            t.expect(t.d.fault, "legacy duplicate");
        }
    }
}
int main(int argc, char **argv) try {
    test_issuer();
    std::cout<<"PASS issuer chains and three wire vectors"<<std::endl;
    continuity(false); continuity(true);
    std::cout<<"PASS two renewals, dependent 9707 -> 11 -> 358, K/V row and guard, scrub and fresh keys"<<std::endl;
    edges();
    std::cout<<"PASS expiration races, fixed deadlines, final transfer and 64-bit horizon"<<std::endl;
    invalid(); reject_stalled();
    std::cout<<"PASS replay, wrong generation, epoch, sequence, policy, integrity and deadline refusals"<<std::endl;
    interrupts(); sticky_race(); legacy();
    std::cout<<"PASS CLEAR, revoke, reset, health, epoch, die and link faults, nonrenewable v1"<<std::endl;
    if(argc==1) { schedule(false); schedule(true); }
    else if(argc!=2 || std::string(argv[1])!="--quick") throw std::invalid_argument("use check.py");
    std::cout<<"PASS "<<trial<<" independent simulation cases"<<std::endl;
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<std::endl;
    return 1;
}
