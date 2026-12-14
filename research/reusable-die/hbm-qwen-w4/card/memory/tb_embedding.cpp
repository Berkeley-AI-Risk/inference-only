#include "Vq533_embedding.h"
#include <openssl/evp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <memory>
#include <stdexcept>
#include <vector>

using DUT = Vq533_embedding;
using Block = std::array<uint8_t,32>;
static void check(bool ok, const char *what) {
    if (!ok) throw std::runtime_error(what);
}
template<class Port> static void to_port(Port &port, const Block &src) {
    for (int i = 0; i < 8; ++i) {
        uint32_t w = 0;
        for (int j = 0; j < 4; ++j) w = (w << 8) | src[4*i+j];
        port[7-i] = w;
    }
}
struct Page {
    std::array<uint8_t,4096> plain{}, cipher{};
    std::array<uint8_t,64> tags{};
    Block key{}, model{}, layout{};
    Page(unsigned n) {
        for (unsigned i = 0; i < 32; ++i) {
            key[i] = i+13; model[i] = 3*i; layout[i] = 255-5*i;
        }
        for (unsigned i = 0; i < plain.size(); ++i)
            plain[i] = (i*7 + (i>>6)*29 + n*11 + (n>>8)) & 255;
        uint8_t iv[12] = {};
        uint32_t page = 0x80000000u + n;
        for (int i = 0; i < 4; ++i) iv[11-i] = page >> (8*i);
        const char prefix[] = "NDIE-IMMUTABLE-PAGE-v1";
        std::vector<uint8_t> aad(prefix,prefix+sizeof(prefix));
        aad.insert(aad.end(),model.begin(),model.end());
        aad.insert(aad.end(),layout.begin(),layout.end());
        aad.insert(aad.end(),iv,iv+12);
        using Guard = std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)>;
        Guard ctx(EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
        int len = 0;
        uint8_t tag[16];
        check(ctx && EVP_EncryptInit_ex(ctx.get(),EVP_aes_256_gcm(),nullptr,key.data(),iv)==1 &&
              EVP_EncryptUpdate(ctx.get(),nullptr,&len,aad.data(),int(aad.size()))==1 &&
              EVP_EncryptUpdate(ctx.get(),cipher.data(),&len,plain.data(),4096)==1 && len==4096 &&
              EVP_EncryptFinal_ex(ctx.get(),cipher.data()+len,&len)==1 && len==0 &&
              EVP_CIPHER_CTX_ctrl(ctx.get(),EVP_CTRL_GCM_GET_TAG,16,tag)==1,"AES-GCM generation");
        std::reverse_copy(tag,tag+16,tags.begin());
    }
};

static void tick(DUT &d) {
    d.clk = 0; d.eval(); d.clk = 1; d.eval(); d.clk = 0; d.eval();
}
static bool hidden(const DUT &d) {
    for (int i = 0; i < 512; ++i) if (d.shard[i]) return false;
    return true;
}
enum class Case { good, tag, early, last, rank, model, layout, replay, type,
                  invalid, second_start, deny, stray, wipe, reset };
static void run(DUT &d, unsigned token, Case mode) {
    Page page(token/2 + (mode==Case::replay));
    if (mode==Case::tag) page.tags[4] ^= 1;
    if (mode==Case::early) page.cipher[0] ^= 4;
    if (mode==Case::last) page.cipher[4095] ^= 4;
    if (mode==Case::rank) page.key[0] ^= 1;
    if (mode==Case::model) page.model[1] ^= 1;
    if (mode==Case::layout) page.layout[2] ^= 1;
    to_port(d.key,page.key); to_port(d.model_id,page.model); to_port(d.layout_id,page.layout);
    d.rst_n=1; d.wipe=0; d.enable=1; d.start=1; d.token=token;
    d.req_ready=0; d.rsp_valid=mode==Case::stray; d.rsp_tag=0;
    tick(d);
    d.start=0;
    d.token=token^1u; // request must use the token captured on start
    unsigned sent=0, received=0;
    std::deque<unsigned> eligible;
    bool canceled=false;
    for (unsigned clk=0; clk<1024 && !d.fault && !d.done; ++clk) {
        check(d.busy && hidden(d),"uncommitted plaintext visible");
        d.req_ready = clk%7!=3;
        d.rsp_valid = !eligible.empty() && eligible.front()<=clk && clk%4!=1;
        d.rsp_tag = received==0;
        if (d.rsp_valid) {
            const uint8_t *bytes=received ? page.cipher.data()+64*(received-1) : page.tags.data();
            if (mode==Case::type && received==11) d.rsp_tag=1;
            std::memcpy(&d.rsp_data[0],bytes,64);
            eligible.pop_front();
            ++received;
        }
        if (clk==84) {
            d.wipe = mode==Case::wipe;
            d.rst_n = mode!=Case::reset;
            d.enable = mode!=Case::deny;
            d.start = mode==Case::second_start;
            canceled = d.wipe || !d.rst_n;
        }
        d.eval();
        if (d.req_valid) {
            uint32_t group=903+token/2;
            check(d.req_tag==(sent==0) && d.req_addr==(sent ? group*256+sent-1 : group)
                  && sent<65,"request sequence");
            if (d.req_ready) { ++sent; eligible.push_back(clk+8); }
        }
        tick(d);
        if (canceled) break;
    }
    d.rsp_valid=0; d.start=0; d.enable=1; d.wipe=0; d.rst_n=1;
    if (mode==Case::good) {
        check(sent==65 && received==65 && !d.busy && d.done && !d.fault,"embedding did not commit");
        for (int hold=0; hold<4; ++hold) {
            check(!std::memcmp(&d.shard[0],page.plain.data()+2048*(token&1),2048),"shard mismatch");
            tick(d);
            check(!d.done && !d.fault,"done pulse");
        }
        return;
    }
    check(!d.done && !d.busy && hidden(d) && bool(d.fault)==!canceled,"rejection");
    tick(d);
    check(hidden(d) && bool(d.fault)==!canceled,"sticky fault");
    d.wipe=1; tick(d); d.wipe=0;
    check(!d.fault && !d.busy && !d.done && hidden(d),"wipe");
}

int main() {
    DUT d;
    d.rst_n=0; d.wipe=0; d.enable=0; d.start=0; d.rsp_valid=0;
    tick(d); tick(d);
    for (unsigned token : {0u,1u,9707u,11u,151934u,151935u}) run(d,token,Case::good);
    d.wipe=1; tick(d); d.wipe=0;
    check(hidden(d),"stale committed shard");
    for (Case mode : {Case::tag,Case::early,Case::last,Case::rank,Case::model,
                      Case::layout,Case::replay,Case::type,Case::second_start,
                      Case::deny,Case::stray,Case::wipe,Case::reset})
        run(d,9706,mode);
    run(d,151936,Case::invalid);
    run(d,262143,Case::invalid);
    run(d,9707,Case::good);
    d.final();
    std::puts("PASS embedding clean=7 malformed_or_denied=13 canceled=2 authenticated_bytes=28672");
}
