// Synthetic two-lane experiment. OpenSSL seals the delivered pages independently
// of the expected table. Only the test driver supplies the table verdicts.
#include "Vpage_check_top.h"
#include <openssl/evp.h>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>

constexpr unsigned LANES = 2, PAGES = 8, BEATS = 68, BYTES = BEATS * 64, RANK = 3;
struct Fixture {
    uint8_t model[32], layout[32], key[32], roots[PAGES * 32], plain[LANES][PAGES][BYTES];
};
struct Page { uint8_t cipher[BYTES], tag[16]; };
struct Request { bool tag; unsigned addr, due; };

static void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

static Page seal(const Fixture& f, unsigned lane, unsigned index) {
    Page page{};
    uint8_t nonce[12]{}, aad[99]{};
    const unsigned number = (RANK << 29) | (lane << 22) | index;
    std::memcpy(aad, "NDIE-IMMUTABLE-PAGE-v1", 23);
    std::memcpy(aad + 23, f.model, 32);
    std::memcpy(aad + 55, f.layout, 32);
    for (int i = 0; i < 4; ++i) aad[95+i] = nonce[8+i] = uint8_t(number >> (24 - i*8));
    std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> ctx(
        EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
    int n, end;
    check(ctx && EVP_EncryptInit_ex(ctx.get(), EVP_aes_256_gcm(), nullptr, f.key, nonce) == 1 &&
          EVP_EncryptUpdate(ctx.get(), nullptr, &n, aad, sizeof aad) == 1 &&
          EVP_EncryptUpdate(ctx.get(), page.cipher, &n, f.plain[lane][index], BYTES) == 1 &&
          EVP_EncryptFinal_ex(ctx.get(), page.cipher + n, &end) == 1 && n + end == BYTES &&
          EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_GCM_GET_TAG, 16, page.tag) == 1, "OpenSSL seal");
    return page;
}

template<class Bus>
static void put_be(Bus& bus, unsigned offset, const uint8_t* bytes, unsigned size) {
    for (unsigned i = 0; i < size; i += 4)
        bus[offset + (size-i)/4 - 1] = (uint32_t(bytes[i]) << 24) |
            (uint32_t(bytes[i+1]) << 16) | (uint32_t(bytes[i+2]) << 8) | bytes[i+3];
}

static uint32_t little_word(const uint8_t* p) {
    return uint32_t(p[0]) | (uint32_t(p[1]) << 8) | (uint32_t(p[2]) << 16) | (uint32_t(p[3]) << 24);
}

int main(int argc, char** argv) try {
    check(argc == 2, "run through check.py");
    bool reject = std::string(argv[1]) == "reject";
    check(reject || std::string(argv[1]) == "accept", "invalid expectation");
    Fixture f;
    std::ifstream in("fixture.bin", std::ios::binary);
    check(bool(in.read(reinterpret_cast<char*>(&f), sizeof f)) && in.peek() == EOF, "fixture");
    Page pages[LANES][PAGES];
    Vpage_check_top d;
    auto tick = [&]() { d.clk = 0; d.eval(); d.clk = 1; d.eval(); };
    d.rst_n = d.go = d.wipe = d.session_n = d.key_valid = d.load_valid = d.load_ok = d.admitted = 0;
    d.consume = d.mac_en = d.kind = d.walk_kind = d.desc_count = d.rsp_valid = d.rsp_tag = 0;
    d.rank = RANK;
    for (unsigned lane = 0; lane < LANES; ++lane) {
        d.walk_base[lane] = 0;
        d.walk_beats[lane] = PAGES * BEATS;
        for (unsigned i = 0; i < PAGES; ++i) pages[lane][i] = seal(f, lane, i);
    }
    put_be(d.private_key, 0, f.key, 32);
    for (unsigned i = 0; i < 4; ++i) tick();
    d.rst_n = d.session_n = 1;
    for (unsigned i = 0; i < PAGES / 2; ++i) {
        put_be(d.load_data, 0, f.roots + 64*i, 64);
        d.load_valid = 1;
        tick();
        if (i % 2 == 1) {  // Four roots per accepted block.
            d.load_valid = 0;
            tick();
            d.load_ok = 1;
            tick();
            d.load_ok = 0;
        }
    }
    tick();
    d.admitted = 1;
    tick();
    tick();
    check(d.table_ok && d.key_ready, "table or lane key not ready");
    d.key_valid = 1;
    tick();
    d.key_valid = 0;
    for (unsigned i = 0; i < 40; ++i) tick();
    d.desc_count = 1;
    d.go = 1;

    std::deque<Request> requests[LANES];
    unsigned consumed = 0, after_fault = 0;
    for (unsigned clk = 0; clk < 12000; ++clk) {
        d.rsp_valid = d.rsp_tag = 0;
        for (unsigned l = 0; l < LANES; ++l) {
            auto& q = requests[l];
            if (q.empty() || q.front().due > clk) continue;
            Request r = q.front();
            q.pop_front();
            d.rsp_valid |= 1u << l;
            if (r.tag) {
                d.rsp_tag |= 1u << l;
                unsigned first = r.addr >> 2, n = (r.addr & 3) + 1;
                check(first + n <= PAGES, "tag address");
                for (unsigned i = 0; i < n; ++i)
                    put_be(d.rsp_data, 16*l + 4*i, pages[l][first+i].tag, 16);
            } else {
                check(r.addr < PAGES * BEATS, "page address");
                auto p = pages[l][r.addr / BEATS].cipher + 64 * (r.addr % BEATS);
                for (unsigned w = 0; w < 16; ++w) d.rsp_data[16*l+w] = little_word(p + 4*w);
            }
        }
        d.clk = 0;
        d.eval();
        d.consume = d.mac_en = d.beat_avail == 3;
        d.first = consumed % 2 == 0;
        d.last = d.beat_idx = consumed % 2;
        d.eval();
        check(!d.lane_fault && !d.open_fault && d.table_ok, "opener, lane or table fault");
        if (reject && consumed >= 3*BEATS)
            check(!d.beat_avail, "an unapproved beat reached a lane output");
        if (d.consume) {
            check(consumed < PAGES*BEATS && consumed / BEATS < d.slices_granted,
                  "MAC enabled before independent grant");
            for (unsigned l = 0; l < LANES; ++l) {
                auto p = f.plain[l][consumed / BEATS] + 64 * (consumed % BEATS);
                for (unsigned w = 0; w < 16; ++w)
                    check(d.head_beat[16*l+w] == little_word(p + 4*w), "unexpected plaintext");
            }
            ++consumed;
        }
        for (unsigned l = 0; l < LANES; ++l)
            if (d.req_valid & (1u << l))
                requests[l].push_back({bool(d.req_tag & (1u << l)), d.req_addr[l], clk + 120 + 7*l});
        d.clk = 1;
        d.eval();
        if (d.check_fault) {
            check(reject && d.cause == 1, "unexpected check fault");
            if (++after_fault == 3000) break;
        }
        if (!reject && consumed == PAGES*BEATS) break;
    }
    unsigned allowed = reject ? 3 : PAGES;
    check(!d.open_fault && !d.lane_fault && d.table_ok && bool(d.check_fault) == reject &&
          after_fault == (reject ? 3000u : 0u) && d.slices_granted == allowed &&
          consumed == allowed*BEATS, "wrong verdict or MAC count");
    std::cout << "PASS open_fault=0 check_fault=" << int(d.check_fault)
              << " cause=" << int(d.cause) << " slices=" << d.slices_granted
              << " MAC beats per lane=" << consumed << std::endl;
    d.final();
    return 0;
} catch (const std::exception& error) {
    std::cerr << error.what() << std::endl;
    return 1;
}
