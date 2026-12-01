#ifdef QWEN_SIGNED_AUTHORITY
#include "field_fixture.hpp"
#ifdef QWEN_TOKEN_TAPE
#ifdef QWEN_CLOCKED
#include "Vqwen_clocked_serving_group.h"
using Device=Vqwen_clocked_serving_group;
#else
#include "Vqwen_serving_group.h"
using Device=Vqwen_serving_group;
#endif
#else
#include "Vauthorized_burst_qwen_group.h"
using Device=Vauthorized_burst_qwen_group;
#endif
#else
#include "Vqwen_burst_compute_group.h"
using Device=Vqwen_burst_compute_group;
#endif
#include "verilated.h"
#ifdef QWEN_FAULT_PROBE
#include "verilated_syms.h"
#endif
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#include <type_traits>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
// Labelled emulation seeds (card integrator k3 card run, 2026-11-30): bind_record_keys[256*r+:256] =
// SHA-256("LKA1 emulation host kv seed r/N"), bind_peer_key = SHA-256("LKA1 emulation host peer seed N") (N = RANKS),
// each digest read as a big-endian 256-bit number; word i below is bits 32*i+31:32*i. The die mixes
// bind_peer_key with its own label SHA-256("LKA1 emulation entropy seed p/N") (link_emulation_identity.svh).
// 16x4 (card integrator 2026-11-30): the same labels with N=16, r = 0..15 and "peer seed 16".
static const uint32_t LABELLED_RECORD_SEED_8[64]={0xc67cbdbfu,0xd4cd44c7u,0xa5dac501u,0x356ebc2cu,0xc40df228u,0xd5a7c3feu,0x925ce16fu,0xda34fbdeu,0x2f2c73eeu,0x57b7c887u,0x1ae7f260u,0x7e9eb4bau,0xab6474ecu,0xe7d293f1u,0xa11c4368u,0x891ea642u,0x207bbb27u,0x35eef82eu,0x6c4f0c8au,0x7c5f731bu,0x5cd047aau,0x81d54449u,0xf6a39ae7u,0xe26ca3c0u,0x0cda74f2u,0x2e8c176eu,0x5def6f1cu,0xca40c6beu,0x523e4733u,0x609d672cu,0x571ccf1bu,0x87feb973u,0xe2bc8e1cu,0x117f63bau,0x19e5f40bu,0xbde41455u,0xad33f3eeu,0xaf4e1050u,0xf07398a8u,0x13075b56u,0x1b34ef8fu,0x6b60f402u,0xe1f04af0u,0xf85c7f00u,0xdc6d1a45u,0xe540593au,0x3836d67cu,0x77ba8ac4u,0x7556634bu,0x5754b6bbu,0x74c164fbu,0x2491b97eu,0x9e76403bu,0x8e16577bu,0xbbb208f4u,0x3b74eef9u,0x7e525c19u,0x969d8253u,0xb9b3f900u,0x8eab0d39u,0x93fbd53cu,0x6f563383u,0xa3469175u,0xfdd7e113u};
static const uint32_t LABELLED_PEER_SEED_8[8]={0x54995c97u,0xd73fff9au,0x0c43f92du,0x931443d3u,0xb22992d0u,0x4f933493u,0x10e7e9e1u,0x9840d23cu};
static const uint32_t LABELLED_RECORD_SEED_16[128]={0xdd8038cdu,0xcf638311u,0xd5436d07u,0xc89cca5fu,0xd4cdcc79u,0xeac09e89u,0x4783bf97u,0x58d8ff0fu,0xe8e19065u,0xc7634718u,0xd6ec0f28u,0x967b88ccu,0x7d34635du,0xb1c5313du,0xaa85ecd2u,0xf6e9c78eu,0x6becda55u,0x5be07440u,0x4e426ab8u,0x4d55e729u,0xadd912eau,0x8c0a0de6u,0xa13cc620u,0x4103d05bu,0x6e16ae52u,0xa0c19f5eu,0x3a66a126u,0x194ddc03u,0x46dfd106u,0xf7350390u,0x1dabd459u,0x39a2b497u,0xd8201e36u,0xd0ed547cu,0x2064fe9fu,0x79999f91u,0x58367887u,0x4616550au,0x9c5ec5ecu,0xaad44ee2u,0x96c7977au,0x5ad35e15u,0x7968712au,0x25471254u,0x8725c785u,0xc297a94eu,0xa0e4321eu,0x8bb12377u,0xbd853724u,0xc692da63u,0x27a6c928u,0x314f03fdu,0x4b2759f3u,0x6d4e51feu,0x8f2d1019u,0xf9c7ab5au,0x71c6083bu,0xe7fc7554u,0xb0fb86f2u,0x3a44d4cdu,0xd5a66ab6u,0xb0a7f7e2u,0x9559f6f7u,0x4b968cbbu,0xa76f7ed2u,0x6ee8f714u,0x3dbe4eb8u,0xc6fd3b0bu,0xaba0ba15u,0x83564e38u,0x19f1a45bu,0x88c02706u,0x9e336bb3u,0x3202eb59u,0x757279b8u,0x065c0804u,0xe3f1cd81u,0xb5ec093eu,0xba1290c0u,0x27af8b07u,0x7121c924u,0xb75bd176u,0x00a16ac7u,0x31705204u,0xc45d9f8eu,0x438f2ab3u,0x76fad130u,0x04fbd745u,0x9f506626u,0x2799de16u,0x66204f19u,0x4175ebd6u,0x5c8c0a8du,0x110cf97bu,0x68658f37u,0x63230591u,0xd6af6a0fu,0x1b60ab75u,0x927e0c75u,0x3a620eb9u,0x90272bedu,0x999d1247u,0x0abdb471u,0x9cdf7633u,0x0b4e00eeu,0x32cf7ff7u,0xa8c701edu,0x69471820u,0xa1dd3116u,0x69d3c6b4u,0xd0ef1416u,0x80f256a4u,0x29826f37u,0x2311646au,0x798ceca4u,0x69bc0cb4u,0x43e21faeu,0x572c724au,0xb1e6fcbeu,0xacf266f6u,0x55ea683fu,0x01263931u,0xa80a345du,0x7e4c5ec9u,0xa1bcee33u,0xe8ce7936u,0x8aeb8d6du,0x5a56d7e7u};
static const uint32_t LABELLED_PEER_SEED_16[8]={0x13f7f320u,0x2d67cf88u,0xd9caa501u,0x403d611bu,0x9dcbfb9au,0xbe579ae1u,0x47294849u,0x94e98df7u};

namespace fs=std::filesystem;
using Flit=std::array<uint32_t,8>;
// Card shape: must equal the QWEN_CARD_RANKS and QWEN_CARD_BANKS the model was generated with
// (the constructor checks the port widths). The defaults are the original 8 x 8.
#ifndef CARD_RANKS
#define CARD_RANKS 8
#endif
#ifndef CARD_BANKS
#define CARD_BANKS 8
#endif
constexpr unsigned RANKS=CARD_RANKS,BANKS=CARD_BANKS,LANES=2*RANKS,PORTS=RANKS*BANKS;
constexpr unsigned KV_ADDRESS_BITS=31+(RANKS==16 ? 4 : 3);   // {rank, layer[5:0], position[14:0], 10'b0}
constexpr uint32_t RANK_MASK=(1u<<RANKS)-1;
static_assert((RANKS==8 || RANKS==16) && PORTS==64,"the harness drives 64 memory ports on 8 or 16 dies");
constexpr unsigned phase_flits(unsigned half_bytes){
    unsigned flits=0;
    for(unsigned at=0;at<half_bytes;at+=1024)flits+=1+(half_bytes-at<1024 ? half_bytes-at : 1024)/32;
    return flits;
}
constexpr unsigned layer_flits=(RANKS-1)*(3*phase_flits(4096/RANKS)+phase_flits(12288/RANKS)),winner_flits=2*(RANKS-1);
static_assert(RANKS!=8 || (layer_flits==707 && winner_flits==14),"eight-rank ring counts");
constexpr const char* rank_word=RANKS==8 ? "eight" : "sixteen";
// Bits [offset, offset+width) of a model port of any Verilator width class.
template<class V> static uint64_t field(const V& value,unsigned offset,unsigned width){
    if constexpr(std::is_integral_v<V>) return (uint64_t(value)>>offset)&((uint64_t(1)<<width)-1);
    else{
        uint64_t result=0;
        for(unsigned i=0;i<width;i++)result|=uint64_t((value[(offset+i)/32]>>((offset+i)%32))&1u)<<i;
        return result;
    }
}
using Packet=std::array<uint32_t,144>;
static void check(bool ok, const char* what) { if (!ok) throw std::runtime_error(what); }

struct Media {
    size_t size;
    const uint8_t* bytes;
    explicit Media(const char* path) {
        int fd=open(path,O_RDONLY);
        check(fd>=0,"open image");
        struct stat statbuf{};
        check(fstat(fd,&statbuf)==0,"image size"); size=statbuf.st_size;
        bytes=static_cast<const uint8_t*>(mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0));
        close(fd);check(bytes!=MAP_FAILED,"map image");
    }
    ~Media(){munmap(const_cast<uint8_t*>(bytes),size);}
    Media(const Media&)=delete;
    Media& operator=(const Media&)=delete;
};
static uint64_t packed(const uint32_t* words,unsigned index,unsigned bits) {
    unsigned start=bits*index;
    uint64_t pair=words[start/32];
    if(start%32+bits>32)pair|=uint64_t(words[start/32+1])<<32;
    return (pair>>(start%32))&((uint64_t(1)<<bits)-1);
}
struct Burst {
    bool live=false,root=false;
    uint64_t offset=0,earliest=0,serial=0;
    unsigned used=0;
    bool damaged=false;   // fault arm only: the first beat of this burst carries one flipped bit
};
struct Port {
    std::array<Burst,4> slots{};
    uint64_t raw=0,meta=0,sequence=0;
    unsigned selected=4;
};
struct Peer {bool full=false;Flit data{};};
enum class Phase {Idle,Write,Ack,Read};
struct History {
    std::map<uint64_t,Packet> rows;
    Packet packet{};
    uint64_t address=0;
    unsigned beat=0,writes=0,reads=0;
    Phase phase=Phase::Idle;
};
struct Group {
    static constexpr unsigned beat_bytes=sizeof(Device{}.rsp_data)/PORTS;
    static_assert(beat_bytes==32 || beat_bytes==64,"unsupported memory geometry");
    Device d;
    Media image,roots;
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
    Media sealed_image,tagged_roots;
    std::array<uint32_t,8> lab_content_key{};
    uint32_t keyed_ranks=0;
    std::array<uint64_t,PORTS> tag_bursts{};
#endif
    fs::path dest;
    uint64_t embedding,clock=0,flits=0,stale=0;
    // k3 (LKA1, card integrator 2026-11-30): each bind starts the eight-die link key agreement (die state
    // LINKING, once per bind), whose frames cross the counted ring lanes. They are counted from the bind on and
    // must total exactly LINK_SETUP_FLITS in the first STEP after the bind; layer traffic is checked net of them.
    // LKA1 frames per bind: each die port sends HELLO (hdr, n, E: 3 flits) and CONFIRM (1 flit) on its own lane
    // (link_key_agreement.sv:125-127); every die has two ports, so 4 flits on each of the LANES = 2*RANKS counted lanes.
    static constexpr uint64_t LINK_SETUP_FLITS=4*LANES;
    static_assert(LINK_SETUP_FLITS==(RANKS==8 ? 64 : 128),"link setup flits per shape");
    bool link_pending=false;uint64_t bind_flits=0;
    void bound_now(){link_pending=true;bind_flits=flits;}
    std::array<Port,PORTS> ports{};
    std::array<Peer,LANES> links{};
    std::array<History,RANKS> history{};
    bool damage=false,injected=false;
    unsigned position=0, second_prompt_token=0;
    bool prompt_pair=false, skip_prefix=false;
    bool stop_after_layer0=false,stopped=false;
    // FAULT AND CLEAR ARMS (card owner, 2026-11-29, internal review). QWEN_ARM selects one; unset,
    // nothing below acts and the harness is test_group.cpp. During layer ARM_LAYER of position 0:
    //   far-page   one bit of the first payload beat of the next weight burst on the last bank of die
    //              RANKS/2 (the die farthest round the ring from die 0) is flipped as it is delivered;
    //   clear-mid  the public client issues CLEAR.
    //   fault-zero (k3, QWEN_FAULT_PROBE builds) far-page's port error, plus the zero probe below;
    //   kv-zero    (k3, QWEN_FAULT_PROBE builds) one bit of beat 1 of the next K/V record read of die RANKS/2
    //              is flipped as it is delivered (a die-internal error: the die faults, which the card
    //              takes as arithmetic_error), plus the zero probe.
    // Zero probe: from 256 clocks after the fault until CLEAR, every 16 clocks, every weight port of die
    // RANKS/2 must hold zero opener key state (round_keys h h2 h3 h4 acc tag tag_mask setup_state aes) and
    // zero packed_data, with its permit down (whether the revocation latch or the card session end holds it is
    // recorded); after the rebind, revoked 0 and permit 1. Before the fault the same views must show live key state (non-vacuity).
    // Then: wait until no burst is outstanding and nothing has moved for 20,000 clocks, CLEAR (far-page),
    // wait for the automatic rebind, and replay APPEND + STEP of the same input to the layer-0 stop.
    enum class Arm {None,FarPage,ClearMid,FaultZero,KvZero};
    Arm arm=Arm::None;
    static constexpr unsigned ARM_LAYER=2;
    static constexpr uint64_t CLEAR_DELAY=50000;   // clear-mid: CLEAR this many clocks into layer ARM_LAYER
    uint64_t clear_at=0;
    static constexpr unsigned far_port=BANKS*(RANKS/2)+BANKS-1;
    bool arm_fired=false,far_armed=false,arm_done=false,kv_armed=false,kv_taken=false;
    static constexpr unsigned fault_die=RANKS/2;
    bool zero_arm() const {return arm==Arm::FaultZero || arm==Arm::KvZero;}
    bool fault_arm() const {return arm==Arm::FarPage || zero_arm();}
    const char* arm_name() const {return arm==Arm::FarPage ? "far-page" : arm==Arm::ClearMid ? "clear-mid" : arm==Arm::FaultZero ? "fault-zero" : "kv-zero";}
#ifdef QWEN_FAULT_PROBE
    struct ProbeVar{std::string scope,name;const uint8_t* p;size_t bytes;};
    std::vector<ProbeVar> keyvars;
    const uint8_t* revoked_p=nullptr;const uint8_t* permit_p=nullptr;
    uint64_t zero_checks=0,revoked_checks=0,session_ended_checks=0,live_low_at=0;
    void probe_init(){
        const std::string die=".compute.dies["+std::to_string(fault_die)+"].";
        static const char* opener[]={"round_keys","h","h2","h3","h4","acc","tag","tag_mask","setup_state","aes"};
        const auto* m=d.contextp()->scopeNameMap();
        check(m!=nullptr,"zero probe: no scope table");
        for(const auto& kv:*m){
            const std::string s=kv.first;
            if(s.find(die)==std::string::npos)continue;
            const auto* vars=kv.second->varsp();
            if(!vars)continue;
            auto ends=[&](const std::string& x){return s.size()>=x.size() && s.compare(s.size()-x.size(),x.size(),x)==0;};
            for(const auto& v:*vars){
                const std::string n=v.first;const VerilatedVar& var=v.second;
                size_t bytes=var.entSize();for(const auto& rg:var.unpackedRanges())bytes*=rg.elements();
                const auto* p=static_cast<const uint8_t*>(var.datap());
                bool key=ends(".decrypt") && std::find(std::begin(opener),std::end(opener),n)!=std::end(opener);
                if(key || (ends(".encrypted.port") && n=="packed_data"))keyvars.push_back({s,n,p,bytes});
                if(ends(".revocation") && n=="revoked")revoked_p=p;
                if(ends(".revocation") && n=="permit")permit_p=p;
            }
        }
        size_t total=0;for(const auto& v:keyvars)total+=v.bytes;
        std::cout<<"ARM_ZERO_VIEWS die "<<fault_die<<" vars "<<keyvars.size()<<" bytes "<<total<<std::endl;
        check(keyvars.size()==BANKS*11 && revoked_p && permit_p,"zero probe: views of the faulted die");
    }
    bool nonzero(const ProbeVar& v) const {for(size_t i=0;i<v.bytes;i++)if(v.p[i])return true;return false;}
    void probe_live(){
        unsigned live=0,keyed=0;
        for(const auto& v:keyvars){bool n=nonzero(v);live+=n;keyed+=n && v.name=="round_keys";}
        std::cout<<"ARM_ZERO_PRE at "<<clock<<" nonzero_vars "<<live<<" keyed_ports "<<keyed<<" revoked "<<unsigned(*revoked_p&1)<<" permit "<<unsigned(*permit_p&1)<<std::endl;
        check(keyed==BANKS && !(*revoked_p&1) && (*permit_p&1),"zero probe sees no live key state before the fault");
    }
    void probe_zero(const char* when){
        for(const auto& v:keyvars)if(nonzero(v)){
            std::cout<<"ARM_ZERO_FAIL "<<when<<" at "<<clock<<" "<<v.scope<<" "<<v.name<<std::endl;
            check(false,"key state or packed data not zero on the faulted die");
        }
        // The permit must stay down until CLEAR. Which mechanism holds it is recorded, not required: on this card a
        // die fault also ends the card session (rank_live low), which resets the revocation latch (z1 runs 42327381/2).
        if(*permit_p&1){
            std::cout<<"ARM_ZERO_FAIL "<<when<<" at "<<clock<<" revoked "<<unsigned(*revoked_p&1)<<" permit 1"<<std::endl;
            check(false,"permit not held down until CLEAR");
        }
        if(*revoked_p&1)++revoked_checks;
        if(!((d.probe_live>>fault_die)&1)){if(!live_low_at)live_low_at=clock;++session_ended_checks;}
        ++zero_checks;
    }
#endif
    uint64_t damage_clock=0,fault_clock=0,aborted_records=0;
    std::string capture_prefix;
    Group(char** args):image(args[1]),roots(args[2]),
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        sealed_image(args[8]),tagged_roots(args[9]),
#endif
        dest(args[3]),embedding(std::stoull(args[4])) {
        check(sizeof(d.write_data)==32*RANKS && sizeof(d.burst_address)==6*PORTS && sizeof(d.private_weight_keys)==32*RANKS,"harness card shape differs from the model");
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        check(image.size==sealed_image.size && roots.size==tagged_roots.size,"protected fixture sizes");
        std::ifstream keyfile(args[10],std::ios::binary);std::array<uint8_t,32> key{};
        check(bool(keyfile.read(reinterpret_cast<char*>(key.data()),32)) && keyfile.peek()==EOF,"protected fixture key");
        for(unsigned i=0;i<8;i++) {
            const auto* b=&key[28-4*i];
            lab_content_key[i]=uint32_t(b[0])<<24 | uint32_t(b[1])<<16 | uint32_t(b[2])<<8 | b[3];
        }
#endif
#ifdef QWEN_CLOCKED
        d.rank_clk=0;
#ifdef QWEN_SEEDED
        d.sample_seed_lo=0xea4c38bd9762501fULL;d.sample_seed_hi=0x31a25fde493bc806ULL;
        d.sample_temperature=2;
#endif
        d.weight_key_valid=0;std::fill_n(&d.private_weight_keys[0],8*RANKS,0);
#endif
        d.clk=0;d.rst_n=d.clear=d.result_ready=0;
#ifdef QWEN_TOKEN_TAPE
        d.command_valid=d.command=d.input_token=0;
        for(unsigned i=0;i<8*RANKS;i++)d.bind_record_keys[i]=RANKS==8 ? LABELLED_RECORD_SEED_8[i] : LABELLED_RECORD_SEED_16[i];
        for(unsigned i=0;i<8;i++)d.bind_peer_key[i]=RANKS==8 ? LABELLED_PEER_SEED_8[i] : LABELLED_PEER_SEED_16[i];
#else
        d.bind_valid=d.start=0;
#endif
        d.ack_error=d.read_error=0;
#ifdef QWEN_SIGNED_AUTHORITY
        d.production=d.clock_good=d.manifest_intact=d.nv_valid=1;
        d.tamper_trip=d.withdraw=d.nv_epoch=d.nv_allow=0;
        d.rank_online=RANK_MASK;
        std::fill_n(&d.load_nonce[0],4,0);d.load_nonce[0]=11;
        std::copy(field_fixture::model.begin(),field_fixture::model.end(),&d.nv_model[0]);
        std::copy(field_fixture::deployment.begin(),field_fixture::deployment.end(),&d.nv_deployment[0]);
        d.treaty_byte_valid=d.treaty_last=d.home_byte_valid=d.home_last=0;
#else
        d.permit=0;
#endif
        tick();tick();d.rst_n=1;
#ifndef QWEN_SIGNED_AUTHORITY
        d.permit=1;
#endif
        tick();
    }
    bool permitted()const {
#ifdef QWEN_SIGNED_AUTHORITY
        return d.protected_use;
#else
        return d.permit;
#endif
    }
    static unsigned sink(unsigned lane){return 2*((lane/2+(lane%2 ? RANKS-1 : 1))%RANKS)+lane%2;}
    bool busy()const {
        for(auto& p:ports)for(auto& t:p.slots)if(t.live)return true;
        return false;
    }
    bool rank_edge(unsigned rank)const {
#ifdef QWEN_CLOCKED
        if(clock<4)return true;
        if(before_first_grant)return false;
        // Rank clocks run at 23/31 to 30/31 of the management clock. Sixteen ranks span the same
        // range: ranks 2k and 2k+1 share the rate of eight-rank die k, at different phases.
        const unsigned rate=23+rank*8/RANKS;
        return (clock*rate+3*rank)%31<rate;
#else
        return true;
#endif
    }
#ifdef QWEN_CLOCKED
    bool before_first_grant=true;
#endif
    void drive() {
#ifdef QWEN_CLOCKED
        if(permitted())before_first_grant=false;
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        d.weight_key_valid=permitted() ? (~keyed_ranks & RANK_MASK) & d.weight_key_ready : 0;
        for(unsigned r=0;r<RANKS;r++){
            auto* bus=&d.private_weight_keys[8*r];
            if(d.weight_key_valid & (1u<<r))std::copy(lab_content_key.begin(),lab_content_key.end(),bus);
            else std::fill_n(bus,8,0);
        }
#endif
#endif
#ifdef QWEN_SIGNED_AUTHORITY
        // Model the trusted seconds input at 100 million simulated clocks per second.
        d.seconds_now=105+clock/100000000;
#endif
        d.burst_ready=d.phy_idle=d.rsp_valid=d.rsp_error=d.rsp_last=0;
        std::fill_n(&d.rsp_id[0],4,0);
        for(unsigned b=0;b<PORTS;b++) {
            uint64_t bit=uint64_t(1)<<b;
            auto& p=ports[b];p.selected=4;
            bool any=false;
            for(unsigned j=0;j<4;j++){
                const auto& t=p.slots[j];if(!t.live)continue;
                any=true;
                if((clock+b)%5!=4 && clock>=t.earliest &&
                   (p.selected==4 || t.serial>p.slots[p.selected].serial))p.selected=j;
            }
            if(!any)d.phy_idle|=bit;
            if((clock+b)%11!=1)d.burst_ready|=bit;
            if(p.selected==4)continue;
            auto& t=p.slots[p.selected];
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
            const auto& media=t.root ? tagged_roots : sealed_image;
#else
            const auto& media=t.root ? roots : image;
#endif
            d.rsp_valid|=bit;d.rsp_id[b/16]|=p.selected<<(2*(b%16));
            if(t.used==512-beat_bytes)d.rsp_last|=bit;
            std::memcpy(&d.rsp_data[beat_bytes/4*b],media.bytes+t.offset+t.used,beat_bytes);
            if(t.damaged && t.used==0)d.rsp_data[beat_bytes/4*b]^=0x00010000;
            if(damage && !injected && b==0 && !t.root && rank_edge(0)) {
                d.rsp_data[beat_bytes/4*b]^=0x00010000;injected=true;
            }
        }
#ifndef QWEN_CLOCKED
        d.tx_ready=d.rx_valid=0;
        for(unsigned i=0;i<LANES;i++) {
            if(!links[i].full) {
                if((clock+i)%7!=3)d.tx_ready|=1u<<i;
            }else{
                unsigned j=sink(i);d.rx_valid|=1u<<j;
                std::copy_n(links[i].data.begin(),8,&d.rx_data[j*8]);
            }
        }
        d.links_idle=std::none_of(links.begin(),links.end(),[](auto& l){return l.full;});
#endif
        d.record_idle=d.cmd_ready=d.write_ready=d.ack_valid=d.read_valid=d.read_last=0;
        for(unsigned r=0;r<RANKS;r++){
            auto& h=history[r];unsigned b=1u<<r;
            if(h.phase==Phase::Idle){d.record_idle|=b;if((clock+r)%7!=1)d.cmd_ready|=b;}
            if(h.phase==Phase::Write && (clock+r)%5!=1)d.write_ready|=b;
            if(h.phase==Phase::Ack && (clock+r)%3!=1)d.ack_valid|=b;
            if(h.phase==Phase::Read && (clock+r)%6!=2){
                d.read_valid|=b;if(h.beat==17)d.read_last|=b;
                std::copy_n(h.packet.data()+8*h.beat,8,&d.read_data[8*r]);
                if(kv_armed && !kv_taken && r==fault_die && h.beat==1)d.read_data[8*r]^=0x00010000;
            }
        }
        d.eval();
    }
    void edge() {
        for(unsigned b=0;b<PORTS;b++) {
            if(!rank_edge(b/BANKS))continue;
            uint64_t bit=uint64_t(1)<<b;auto& p=ports[b];
            if(p.selected<4 && (d.rsp_ready&bit)){
                auto& t=p.slots[p.selected];
                if(t.damaged && t.used==0){
                    damage_clock=clock;
                    std::cout<<"ARM_DAMAGE_TAKEN "<<b<<" at "<<clock<<std::endl;
                }
                t.used+=beat_bytes;
                if(t.root)p.meta+=beat_bytes;else p.raw+=beat_bytes;
#ifdef QWEN_CLOCKED
                if(d.abort_rank & (1u<<(b/BANKS)))++stale;
#else
                if(d.clear || !d.rst_n || !permitted() || d.abort_memory)++stale;
#endif
                if(t.used==512)t.live=false;
            }
            if(d.burst_valid & d.burst_ready & bit){
                unsigned tag=packed(&d.burst_id[0],b,2);
                bool root=d.burst_metadata&bit;
                uint64_t address=packed(&d.burst_address[0],b,48);
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
                check(keyed_ranks==RANK_MASK,"weight or metadata request before all rank key deliveries");
                if(root && address%65536>=32768)++tag_bursts[b];
#endif
                check(address%512==0 && address+512<=(root ? roots.size : image.size),"burst bounds");
                check(!p.slots[tag].live,"tag reused before final response");
                p.slots[tag]={true,root,address,clock+12,p.sequence++,0};
                if(far_armed && b==far_port && !root){
                    p.slots[tag].damaged=true;far_armed=false;
                    std::cout<<"ARM_DAMAGE_BURST "<<b<<" rank "<<b/BANKS<<" bank "<<b%BANKS<<" address "<<address<<" accepted "<<clock<<std::endl;
                }
            }
        }
        for(unsigned i=0;i<LANES;i++){
#ifdef QWEN_CLOCKED
            if(rank_edge(i/2) && (d.probe_sent & (1u<<i)))++flits;
#else
            if(d.tx_valid & d.tx_ready & (1u<<i)){
                check(!links[i].full,"link overflow");links[i].full=true;
                std::copy_n(&d.tx_data[8*i],8,links[i].data.begin());++flits;
            }else if(d.rx_valid & d.rx_ready & (1u<<sink(i)))links[i].full=false;
#endif
        }
        for(unsigned r=0;r<RANKS;r++){
            auto& h=history[r];unsigned b=1u<<r;
            if(!rank_edge(r))continue;
            if(arm!=Arm::None && (d.abort_rank & b) && h.phase!=Phase::Idle){
                // The record store drops a transaction its die has cancelled.
                h.phase=Phase::Idle;++aborted_records;continue;
            }
            if(d.cmd_valid & d.cmd_ready & b){
                check(h.phase==Phase::Idle,"record bus collision");
                bool write=d.cmd_write&b;
                uint64_t address=field(d.cmd_address,KV_ADDRESS_BITS*r,KV_ADDRESS_BITS);
                unsigned layer=write ? h.writes : h.reads/(position+1);
                unsigned row=write ? position : h.reads%(position+1);
                check(layer<36 && address==((uint64_t(r)*64+layer)*32768+row)*1024,"K/V owner address");
                h.address=address;h.beat=0;
                if(write){++h.writes;h.packet={};h.phase=Phase::Write;}
                else{++h.reads;h.packet=h.rows.at(address);h.phase=Phase::Read;}
            }else if(d.write_valid & d.write_ready & b){
                check(bool(d.write_last&b)==(h.beat==17),"record write last");
                std::copy_n(&d.write_data[8*r],8,h.packet.data()+8*h.beat);
                if(++h.beat==18){h.rows[h.address]=h.packet;h.phase=Phase::Ack;}
            }else if(d.ack_valid & d.ack_ready & b)h.phase=Phase::Idle;
            else if(d.read_valid & d.read_ready & b){
                if(kv_armed && !kv_taken && r==fault_die && h.beat==1){
                    kv_taken=true;damage_clock=clock;
                    std::cout<<"ARM_DAMAGE_TAKEN kv die "<<r<<" address "<<h.address<<" at "<<clock<<std::endl;
                }
                if(++h.beat==18)h.phase=Phase::Idle;
            }
        }
#ifdef QWEN_SIGNED_AUTHORITY
        bool commit=d.write_request;
        uint64_t epoch=d.write_epoch;
        bool allow=d.write_allow;
        if(commit)check(std::equal(field_fixture::model.begin(),field_fixture::model.end(),&d.write_model[0])
                    && std::equal(field_fixture::deployment.begin(),field_fixture::deployment.end(),&d.write_deployment[0]),
                    "unexpected durable record");
#endif
#ifdef QWEN_CLOCKED
        unsigned rising=0;
        for(unsigned r=0;r<RANKS;r++)if(rank_edge(r))rising|=1u<<r;
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        auto accepted=uint32_t(rising & d.weight_key_valid & d.weight_key_ready) & RANK_MASK;
        check(!accepted || (permitted() && d.rank_permitted==RANK_MASK),"key accepted outside grant");
        keyed_ranks|=accepted;
        if(accepted)std::cout<<"WEIGHT_KEYS "<<unsigned(accepted)<<" "<<unsigned(keyed_ranks)<<" "<<clock<<std::endl;
#endif
        d.rank_clk=rising;
#endif
        d.clk=1;d.eval();
#ifdef QWEN_SIGNED_AUTHORITY
        if(commit){d.nv_epoch=epoch;d.nv_allow=allow;}
#endif
#ifdef QWEN_CLOCKED
        d.rank_clk=0;
#endif
        d.clk=0;d.eval();++clock;
    }
    void tick(){drive();edge();}
#ifdef QWEN_SIGNED_AUTHORITY
    void signed_boot(){
        auto send=[&](unsigned offset, bool home){
            const auto& bytes=home ? field_fixture::home : field_fixture::treaty;
            unsigned length=home ? 1580 : 1581;
            check(offset+length<=bytes.size(),"fixture envelope range");
            for(unsigned i=0;i<length;i++){
                check(home ? d.home_byte_ready : d.treaty_byte_ready,"signed input backpressure");
                if(home){d.home_byte=bytes[offset+i];d.home_byte_valid=1;d.home_last=(i+1==length);}
                else{d.treaty_byte=bytes[offset+i];d.treaty_byte_valid=1;d.treaty_last=(i+1==length);}
                tick();
            }
            d.home_byte_valid=d.home_last=d.treaty_byte_valid=d.treaty_last=0;
            auto deadline=clock+2000000;
            while(!(home ? d.home_processed : d.treaty_processed)){
                check(clock<deadline && !d.result_valid && !d.burst_valid,"signed admission timeout or early transfer");
                tick();
            }
            if(home)check(d.home_accepted,"Home lease refused");
            tick();
        };
#ifdef QWEN_TOKEN_TAPE
        check(!permitted() && !d.command_ready,"command port open before signed boot");
#else
        check(!permitted() && !d.start_ready && !d.bind_ready,"open before signed boot");
#endif
        send(field_fixture::allow0,false);
        check(!d.treaty_current && !permitted(),"one treaty vote authorized use");
        send(field_fixture::allow1,false);
        check(d.treaty_current && d.nv_allow && d.nv_epoch==1 && !permitted(),"missing durable signed admission");
        for(unsigned rank=0;rank<RANKS;rank++){
            send(field_fixture::rank0+rank*1580,true);
            check(d.rank_permitted==((1u<<(rank+1))-1) && permitted()==(rank==RANKS-1),"rank lease ownership");
            std::cout<<"PASS signed Home lease "<<rank<<" at clock "<<clock<<std::endl;
        }
#ifdef QWEN_TOKEN_TAPE
        // k3 (LKA1): the automatic bind now includes the eight-die link key agreement, about 246k clocks.
        auto deadline=clock+4000000;const auto bind_from=clock;
        while(!d.command_ready) {check(!d.fault && clock<deadline,"automatic bind");tick();}
        std::cout<<"BIND_READY at "<<clock<<" after "<<clock-bind_from<<std::endl;
        bound_now();
#else
        bind(65537);
#endif
    }
#endif
#ifdef QWEN_TOKEN_TAPE
    void command(unsigned op,unsigned token) {
        d.command_valid=1;d.command=op;d.input_token=token;drive();
        check(d.command_ready && !d.fault,"token command not accepted");edge();
        d.command_valid=0;d.command=3;d.input_token=151935;drive();
        check(!d.rejected && !d.fault,"legal token command rejected");
        std::cout<<"COMMAND "<<op<<" "<<token<<" at "<<clock<<std::endl;
    }
    void start(unsigned token) {
        if(prompt_pair && position==1)return; // The active STEP advances to the second prompt token.
        if(position==0)command(0,token);
        if(prompt_pair)command(0,second_prompt_token);
        command(1,151935);
    }
#else
    void fence(){
        check(d.abort_memory && !d.burst_valid && !d.tx_valid && !d.result_valid &&
              !d.write_valid && !d.cmd_valid && !d.probe_embedding_fire,"work escaped refusal");
    }
    void bind(unsigned generation){
        uint64_t deadline=clock+10000;
        d.bind_generation=generation;d.bind_valid=1;
        for(unsigned i=0;i<8*RANKS;i++)d.bind_record_keys[i]=RANKS==8 ? LABELLED_RECORD_SEED_8[i] : LABELLED_RECORD_SEED_16[i];
        for(unsigned i=0;i<8;i++)d.bind_peer_key[i]=RANKS==8 ? LABELLED_PEER_SEED_8[i] : LABELLED_PEER_SEED_16[i];
        for(;;){
            drive();check(!d.fault && clock<deadline,"binding timeout or fault");
            bool accept=d.bind_ready;
            if(busy())check(!accept,"bound before old bursts drained");
            edge();if(accept)break;
        }
        d.bind_valid=0;
    }
    void start(unsigned token) {
        d.token=token;d.start=1;drive();check(d.start_ready && !d.fault,"refused legal token");
        edge();d.start=0;d.token=151935;
    }
    void controls(unsigned input){
        bind(1);start(input);
        while(!busy() && clock<10000)tick();
        check(busy(),"cancel fixture missed live requests");
        d.clear=1;drive();fence();edge();d.clear=0;bind(2);
        check(stale>0 && !flits,"missing canceled physical replies");
        std::cout<<"PASS CLEAR drained "<<stale<<" late beats before reuse"<<std::endl;
        damage=true;start(input);
        const uint64_t end=clock+150000;
        while(clock<end){
            drive();check(!d.result_valid && !d.probe_embedding_fire && !flits,"corrupt embedding reached arithmetic");
            if(d.fault){fence();edge();break;}
            edge();
        }
        check(injected && clock<end,"corruption test failed to fault");damage=false;
        d.clear=1;tick();d.clear=0;bind(65537);
        std::cout<<"PASS changed trained weight byte rejected, zero embedding operands"<<std::endl;
    }
#endif
    void clear_command(){
        // The public CLEAR command (qwen_token_tape: CLEAR has priority and is always ready).
        d.command_valid=1;d.command=2;d.input_token=151935;drive();
        check(d.command_ready,"CLEAR not accepted");
        const bool fault_during=d.fault;edge();
        d.command_valid=0;d.command=3;d.input_token=151935;
        std::cout<<"COMMAND 2 151935 at "<<clock<<std::endl;
        std::cout<<"ARM_CLEAR at "<<clock<<" fault_during_clear "<<fault_during<<std::endl;
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        // A cancelled rank session drops its weight key (qwen_rank_weight_key_gate); the trusted
        // provisioner offers it again whenever a fresh session raises weight_key_ready.
        keyed_ranks=0;
#endif
    }
    void arm_settle(bool faulted){
        uint64_t quiet=0,last_activity=clock,last_flits=flits,last_burst=0,last_record=0;
        const uint64_t deadline=clock+4000000,stale0=stale,records0=aborted_records;
        while(quiet<20000){
            drive();
            check(clock<deadline,"arm settle timeout");
            check(!d.result_valid,"result during the arm");
            check(faulted || !d.fault,"fault after CLEAR");
            const bool burst=d.burst_valid!=0,record=d.cmd_valid!=0 || d.write_valid!=0;
            if(burst)last_burst=clock;
            if(record)last_record=clock;
            const bool active=burst || record || busy();
            edge();
            if(active || flits!=last_flits){quiet=0;last_activity=clock;last_flits=flits;}else ++quiet;
#ifdef QWEN_FAULT_PROBE
            if(faulted && zero_arm() && clock>=fault_clock+256 && clock%16==0)probe_zero("hold");
#endif
        }
        std::cout<<"ARM_SETTLED at "<<clock<<" last_activity "<<last_activity<<" last_burst_command "<<last_burst
                 <<" last_record_command "<<last_record<<" stale_beats "<<stale-stale0<<" aborted_records "<<aborted_records-records0
                 <<" fault "<<unsigned(d.fault)<<" command_ready "<<unsigned(d.command_ready)<<std::endl;
    }
    void arm_recover(bool faulted){
        arm_settle(faulted);
        if(faulted){
            check(d.fault && !d.command_ready,"fault not held until CLEAR");
#ifdef QWEN_FAULT_PROBE
            if(zero_arm()){
                probe_zero("before-clear");
                std::cout<<"ARM_ZERO_OK die "<<fault_die<<" checks "<<zero_checks<<" window "<<clock-fault_clock-256<<" from "<<fault_clock+256<<" to "<<clock
                         <<" revoked_checks "<<revoked_checks<<" session_ended_checks "<<session_ended_checks<<" first_session_end_seen "<<live_low_at<<std::endl;
                check(zero_checks>=1000,"zero probe window too short");
            }
#endif
            clear_command();
        }
        // command_ready is re-evaluated with the CLEAR command withdrawn before it is read.
        const uint64_t deadline=clock+4000000;
        for(;;){
            drive();
            if(d.fault){std::cout<<"ARM_REFAULT at "<<clock<<std::endl;check(false,"fault after CLEAR");}
            if(d.command_ready)break;
            check(clock<deadline,"rebind after CLEAR");edge();
        }
        for(auto& h:history)check(h.phase==Phase::Idle,"record store busy after CLEAR");
        check(!busy(),"memory busy after CLEAR");
        std::cout<<"ARM_REBOUND at "<<clock<<std::endl;
        bound_now();
#ifdef QWEN_FAULT_PROBE
        if(zero_arm()){
            // k3 r3 (card integrator 2026-11-30): command_ready returns a few clocks after CLEAR, but the faulted
            // rank's permit (session_n = rank_live) returns only when the ring has run the ranks again. Wait for it,
            // bounded, before the replay STEP; revoked must stay 0 at every clock of the wait.
            const uint64_t rebound=clock,release_deadline=clock+200000;
            for(;;){
                check(!(*revoked_p&1),"revoked after CLEAR");
                if(*permit_p&1)break;
                check(clock<release_deadline,"revocation not released by CLEAR");
                drive();edge();
            }
            std::cout<<"ARM_ZERO_RELEASE_WAIT from "<<rebound<<" clocks "<<clock-rebound<<std::endl;
            std::cout<<"ARM_ZERO_RELEASED at "<<clock<<" revoked "<<unsigned(*revoked_p&1)<<" permit "<<unsigned(*permit_p&1)<<std::endl;
            check(!(*revoked_p&1) && (*permit_p&1),"revocation not released by CLEAR");
        }
#endif
        arm_done=true;
    }
    unsigned step(unsigned token,unsigned pos,unsigned expected){
        position=pos;
        for(auto& h:history){check(h.phase==Phase::Idle,"record not idle");h.reads=h.writes=0;}
        std::array<unsigned,RANKS> seen{},local{};
        std::array<std::ofstream,RANKS> outputs;
        for(unsigned r=0;r<RANKS;r++){
            outputs[r].open(dest/(capture_prefix+"position-"+std::to_string(pos)+"-rank-"+std::to_string(r)+".bin"),std::ios::binary);
            check(outputs[r].good(),"capture open");
        }
        const uint64_t began=clock, initial_flits=link_pending ? bind_flits : flits, link_setup=link_pending ? LINK_SETUP_FLITS : 0;
        
        if(link_pending)std::cout<<"LINK_SETUP counted from bind at flit "<<bind_flits<<" expected "<<link_setup<<std::endl;
        link_pending=false;
        std::array<uint64_t,PORTS> start_requests{};
        for(unsigned b=0;b<PORTS;b++)start_requests[b]=ports[b].sequence;
        uint64_t previous_raw=0,previous_metadata=0;
        for(const auto& port:ports){previous_raw+=port.raw;previous_metadata+=port.meta;}
        unsigned holds=0,selected=0;
        std::array<unsigned,RANKS> vocabulary_starts{};
        const bool prefix=prompt_pair && pos==0;
        unsigned reported_layers=0;
        bool accepted=false,embedded=false;
        uint64_t visible=0;
        start(token);
        while(clock-began<60000000){
            d.result_ready=(holds>=17);drive();
#ifdef QWEN_SIGNED_AUTHORITY
            check(permitted() && d.rank_permitted==RANK_MASK && d.treaty_current,"signed authority lost during trained STEP");
#endif
            if(arm_fired){
                check(!d.result_valid,"result after the arm");
                if(fault_arm() && d.fault){
                    check(damage_clock>0,"fault before the damaged beat was taken");
                    fault_clock=clock;
                    std::cout<<"ARM_FAULT at "<<clock<<" step clock "<<clock-began<<" after damage "<<clock-damage_clock<<std::endl;
                    arm_recover(true);return 0;
                }
                check(!fault_arm() || !damage_clock || clock-damage_clock<1000000,"damaged page did not fault");
                check(arm!=Arm::KvZero || kv_taken || clock-clear_at<4000000,"no K/V read on the fault die after the trigger");
                if(arm==Arm::ClearMid && !arm_done && clock>=clear_at){
                    unsigned live_ports=0,live_bursts=0,record_busy=0;
                    for(const auto& port:ports){
                        unsigned n=0;for(const auto& t:port.slots)n+=t.live;
                        live_bursts+=n;live_ports+=n>0;
                    }
                    for(const auto& h:history)record_busy+=h.phase!=Phase::Idle;
                    std::cout<<"ARM_CLEAR_STATE step clock "<<clock-began<<" ports_with_bursts "<<live_ports<<" bursts "<<live_bursts
                             <<" record_transactions "<<record_busy<<" local_words_die0 "<<local[0]<<std::endl;
                    edge();clear_command();arm_recover(false);return 0;
                }
            }
            check(!d.fault,"unexpected compute or transport error");
            for(unsigned r=0;r<RANKS;r++){
                if(!rank_edge(r))continue;
                if(d.probe_vocabulary_start & (1u<<r))++vocabulary_starts[r];
                if(d.probe_embedding_fire & (1u<<r)){
                    check(seen[r]<512 && !std::memcmp(&d.probe_operand[4*r],
                          image.bytes+embedding+uint64_t(token)*8192+16*seen[r],16),"incorrect embedding");
                    ++seen[r];
                }
                if(d.probe_local_fire & (1u<<r)){
                    check(field(d.probe_layer,6*r,6)==1+local[r]/512 && local[r]<35*512,"wrong internal layer");
                    outputs[r].write(reinterpret_cast<char*>(&d.probe_operand[4*r]),16);++local[r];
                }
            }
            if(reported_layers<35 && local[0]>=(reported_layers+1)*512 &&
               std::all_of(local.begin(),local.end(),[&](unsigned n){return n>=(reported_layers+1)*512;})){
                for(auto& output:outputs){output.flush();check(output.good(),"residual capture flush");}
                std::cout<<"BOUNDARY "<<pos<<" "<<reported_layers<<" "<<clock-began<<std::endl;
                ++reported_layers;
                if(arm!=Arm::None && !arm_fired && pos==0 && reported_layers==ARM_LAYER){
                    arm_fired=true;
                    std::cout<<"ARM_TRIGGER "<<arm_name()<<" layer "<<ARM_LAYER
                             <<" at "<<clock<<" step clock "<<clock-began<<std::endl;
#ifdef QWEN_FAULT_PROBE
                    if(zero_arm())probe_live();
#endif
                    if(arm==Arm::FarPage || arm==Arm::FaultZero)far_armed=true;
                    else if(arm==Arm::KvZero){kv_armed=true;clear_at=clock;}
                    else clear_at=clock+CLEAR_DELAY;
                }
                // LAYER-0 STOP (card owner, 2026-11-29, internal review): observation only. With
                // QWEN_STOP_AFTER_LAYER0 set, end the run once every die has taken back its complete
                // layer-1 input. Nothing driven into the design changes before the stop.
                if(stop_after_layer0){
                    uint64_t raw=0,metadata=0;unsigned writes=0,reads=0;
                    for(const auto& port:ports){raw+=port.raw;metadata+=port.meta;}
                    for(const auto& h:history){writes+=h.writes;reads+=h.reads;}
                    check(embedded && !d.result_valid,"layer-0 stop before the embedding or after a result");
                    std::cout<<"LAYER0_STOP "<<pos<<" "<<token<<" "<<clock-began<<" "<<flits-initial_flits-link_setup<<" "<<writes<<" "<<reads
                             <<" "<<raw-previous_raw<<" "<<metadata-previous_metadata<<std::endl;
                    stopped=true;return 0;
                }
            }
            if(!embedded && std::all_of(seen.begin(),seen.end(),[](unsigned n){return n==512;})){
                embedded=true;
                std::cout<<"PASS position "<<pos<<" authenticated 4096 embedding components on all "<<rank_word<<" dies at "
                         <<clock-began<<" clocks"<<std::endl;
            }
            if(d.result_valid){
                check(!prefix && embedded && d.result_token==expected && !accepted,"unexpected scalar output");
                if(!holds)visible=clock-began;
                if(d.result_ready){accepted=true;selected=d.result_token;}
                else ++holds;
            }
            bool finished=d.done;
#ifdef QWEN_TOKEN_TAPE
            if(d.probe_prefix_retire){
                check(prefix && !accepted && !holds && !d.result_valid && !d.done,"wrong private completion");
                finished=true;
            }
#endif
            if(finished){
                const unsigned heads=(prefix && skip_prefix) ? 0 : 1;
                check(embedded && (prefix ? !d.done : accepted && holds==17),"wrong public retirement");
                const unsigned final_gathers=
#ifdef QWEN_SEEDED
                    3;
#else
                    1;
#endif
                check(flits-initial_flits-link_setup==LANES*(36*layer_flits+winner_flits*heads*final_gathers),"incomplete authenticated ring");
                for(unsigned n:vocabulary_starts)check(n==heads,"unexpected vocabulary launch count");
                for(unsigned r=0;r<RANKS;r++){
                    auto& h=history[r];
                    check(local[r]==35*512 && h.writes==36 && h.reads==36*(pos+1),"missing decoder or K/V history");
                    outputs[r].close();check(outputs[r].good(),"capture write");
                }
                for(unsigned b=0;b<PORTS;b++)check(ports[b].sequence>start_requests[b],"unused model port");
                check(!busy(),"in-flight memory on completion");
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
                check(std::all_of(tag_bursts.begin(),tag_bursts.end(),[](uint64_t n){return n>0;}),
                      "encrypted weight port was unused");
#endif
                uint64_t raw=0,metadata=0;
                for(const auto& port:ports){raw+=port.raw;metadata+=port.meta;}
                if(prefix) {
                    std::cout<<"PREFIX "<<pos<<" "<<token<<" "<<clock-began<<" "<<heads*RANKS<<" "<<flits-initial_flits-link_setup
                             <<" "<<raw-previous_raw<<" "<<metadata-previous_metadata<<std::endl;
                    edge();return second_prompt_token;
                }
                std::cout<<"TOKEN "<<pos<<" "<<token<<" "<<selected<<" "<<visible<<" "<<clock-began
                         <<" "<<beat_bytes<<" "<<raw-previous_raw<<" "<<metadata-previous_metadata<<std::endl;
                edge();d.result_ready=0;return selected;
            }
            if((clock-began)%250000==0)std::cerr<<"position "<<pos<<" clock "<<clock-began
                <<" die-0 completed K/V writes "<<history[0].writes<<std::endl;
            edge();
        }
        throw std::runtime_error("trained group timed out");
    }
};
int main(int argc,char** argv){
    try {
#ifdef QWEN_CONFIDENTIAL_WEIGHTS
        const int required=11;
#else
        const int required=8;
#endif
        check(argc==required || argc==required+1,"usage: test_group IMAGE METADATA CAPTURE EMBED_OFFSET INPUT OUTPUT0 OUTPUT1");
        Verilated::threadContextp()->threads(4);
        auto g=std::make_unique<Group>(argv);
        unsigned first=std::stoul(argv[5]);
#ifdef QWEN_TOKEN_TAPE
        if(argc==required+1){
            std::string mode=argv[required];
            check(mode=="prompt-skip" || mode=="prompt-full","unknown prompt mode");
            g->prompt_pair=true;g->skip_prefix=mode=="prompt-skip";g->second_prompt_token=std::stoul(argv[6]);
        }
#else
        check(argc==8,"multi-token prompt requires the serving top");
#endif
#ifdef QWEN_SIGNED_AUTHORITY
        g->signed_boot();
#else
        g->controls(first);
#endif
        g->stop_after_layer0=std::getenv("QWEN_STOP_AFTER_LAYER0")!=nullptr;
        if(const char* a=std::getenv("QWEN_ARM")){
            std::string name=a;
            check(name=="far-page" || name=="clear-mid" || name=="fault-zero" || name=="kv-zero","unknown QWEN_ARM");
            check(!g->stop_after_layer0,"QWEN_ARM sets its own stop");
            g->arm=name=="far-page" ? Group::Arm::FarPage : name=="clear-mid" ? Group::Arm::ClearMid :
                   name=="fault-zero" ? Group::Arm::FaultZero : Group::Arm::KvZero;
#ifdef QWEN_FAULT_PROBE
            if(g->zero_arm())g->probe_init();
#else
            check(!g->zero_arm(),"zero arms need a QWEN_FAULT_PROBE build");
#endif
        }
        unsigned next=g->step(first,0,std::stoul(argv[6]));
        if(g->stopped)return 0;
        if(g->arm_done){
            // Replay of the same public input on the cleared, rebound card, to the layer-0 stop.
            g->stop_after_layer0=true;g->capture_prefix="rerun-";
            g->step(first,0,std::stoul(argv[6]));
            check(g->stopped,"replay after the arm did not reach the layer-0 stop");
            return 0;
        }
        g->step(next,1,std::stoul(argv[7]));
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
