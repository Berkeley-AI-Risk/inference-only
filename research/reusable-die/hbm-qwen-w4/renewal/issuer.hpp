#pragma once
// Public simulation fixtures only. A deployment needs an authenticated
// device/session, a dedicated authority key per card and a durable, atomic
// high-water mark per key. Reserve each nonce before sealing, including
// across crashes and issuer replicas. Retransmit only the original bytes.
// Resetting this example or making a second Issuer starts a new test.
#include "oracle.hpp"
#include <stdexcept>

struct Grant {
    uint32_t session;   // boot epoch in bits 31:16, generation in 15:0
    uint32_t sequence;  // zero is admission
    uint64_t previous;  // previous absolute deadline, zero at admission
    uint64_t deadline;  // running clocks since admission
};

struct Issuer {
    // Synthetic test values, deliberately distinct from the v1 demo.
    uint32_t device_id[4] = {0x80604020, 0x17395b7d, 0xf8d6b492, 0x10213243};
    uint32_t authority[8];
    Issuer() {
        for (unsigned i = 0; i < 8; ++i) authority[i] = 0x52320001u + i;
    }
    Issuer(const Issuer&) = delete;
    Issuer& operator=(const Issuer&) = delete;
    // observed_age is a trusted lower bound on elapsed ACTIVE clocks.
    // Zero is conservative when no timing information is available.
    Frame issue(Grant g, uint64_t observed_age=0);

private:
    Grant last{};
};

namespace renewal_fixture {
inline void validate(Grant last, Grant g) {
    if (!(g.session >> 16) || !(g.session & 0xffffu) || g.session < last.session)
        throw std::invalid_argument("invalid or stale epoch/generation");
    if (g.session != last.session) {
        if (g.sequence || g.previous)
            throw std::invalid_argument("admission must start a new chain");
    } else if (last.sequence == UINT32_MAX || g.sequence != last.sequence + 1 ||
               g.previous != last.deadline) {
        throw std::invalid_argument("wrong predecessor or sequence");
    }
    // The card independently bounds the horizon against its live clock.
    if (g.deadline <= g.previous || g.deadline - g.previous > 3600000000000ULL)
        throw std::invalid_argument("invalid grant interval");
}

inline Frame seal(const Issuer& issuer, Grant g, int flip) {
    Frame p{};
    auto digest = [&](int offset, const std::string& hex) {
        for (int j = 0; j < 32; ++j)
            p[offset+j] = Byte(std::stoul(hex.substr(62-2*j, 2), nullptr, 16));
    };
    auto put = [&](int offset, uint64_t v, int bytes) {
        for (int j = 0; j < bytes; ++j) p[offset+j] = Byte(v >> (8*j));
    };
    digest(0,  "611c8b86025f279bd109b74eeacba9f799029661ce1000ac03a1ece93cce19df");
    digest(32, "47127659a112aa4911bfe17ccff569dbd47665eba7a983358a0f30d4fca90c0a");
    for (int j = 0; j < 4; ++j) put(64+4*j, issuer.device_id[j], 4);
    put(80, g.session, 4);
    put(84, g.sequence, 4);
    put(88, 0x00020001, 4);
    put(92, g.previous, 8);
    put(100, g.deadline, 8);
    if (flip < -1 || flip >= 256) throw std::invalid_argument("plaintext offset");
    if (flip >= 0) p[flip] ^= 1;
    Id id{g.session, 3, 3, 63, g.sequence ? 14 : 13,
          int(g.sequence >> 16), int(g.sequence & 0xffffu)};
    return reference(read_key(issuer.authority), id, p);
}
}  // namespace renewal_fixture

inline Frame Issuer::issue(Grant g, uint64_t observed_age) {
    renewal_fixture::validate(last, g);
    if ((g.sequence ? observed_age >= g.previous : observed_age != 0) ||
        g.deadline - observed_age > 3600000000000ULL)
        throw std::invalid_argument("outside live authorization horizon");
    last = g;
    return renewal_fixture::seal(*this, g, -1);
}

// Negative tests only. Use an isolated test identity for each altered
// message. Bypass chain checks to exercise the card's own policy checks.
inline Frame policy_fixture(const Issuer& issuer, Grant g, int byte_to_flip = -1) {
    return renewal_fixture::seal(issuer, g, byte_to_flip);
}

inline void test_issuer() {
    // SHA-256 of each complete 320-byte wire image. Independent vectors
    // use Node AES-256-GCM and a separate BigInt K14 computation.
    auto known = [](const Frame& wire, const char* expected) {
        Byte hash[32];
        unsigned size = 0;
        check(EVP_Digest(wire.data(), wire.size(), hash, &size, EVP_sha256(), nullptr) == 1
              && size == sizeof hash, "issuer SHA-256");
        std::string actual;
        for (Byte b : hash) {
            char pair[3];
            std::snprintf(pair, sizeof pair, "%02x", unsigned(b));
            actual += pair;
        }
        check(actual == expected, "issuer wire vector");
    };
    auto reject = [](auto attempt) {
        try { attempt(); }
        catch (const std::invalid_argument&) { return; }
        throw std::runtime_error("issuer accepted an invalid grant");
    };
    Issuer issuer;
    constexpr uint32_t s = 0x1234abcd;
    constexpr uint64_t a = 0x123456789ULL, b = 0x23456789aULL;
    auto invalid = [&](Grant g) { reject([&] { issuer.issue(g); }); };
    invalid({1, 0, 0, 1});                       // no epoch
    invalid({s & 0xffff0000u, 0, 0, 1});         // no generation
    invalid({s, 1, 0, a});                       // renewal before admission
    invalid({s, 0, 1, a});
    invalid({s, 0, 0, 0});
    invalid({s, 0, 0, 3600000000001ULL});
    known(issuer.issue({s, 0, 0, a}),
          "05fc39163e96d09d78537b95feb6bc058eb1a80129ad9d7e922a7673ec7f1ab5");
    invalid({s, 0, 0, a+1});                     // same nonce, different deadline
    invalid({s, 2, a, b});                       // skipped sequence
    invalid({s, 1, a-1, b});                     // wrong predecessor
    invalid({s, 1, a, a});
    invalid({s, 1, a, a-1});
    invalid({s, 1, a, a+3600000000001ULL});
    known(issuer.issue({s, 1, a, b}),
          "b2d611d53b428f94a42bdc820cffd80d8de2e665206d3d3988a183283edb650f");
    invalid({s, 1, a, b});
    invalid({s, 2, b, b+3600000000000ULL});
    reject([&] { issuer.issue({s, 2, b, b+1}, b); });
    issuer.issue({s, 2, b, 3600000000000ULL+a}, a);
    issuer.issue({s+1, 0, 0, 1});
    invalid({s, 0, 0, 1});                       // older generation
    issuer.issue({0x12350001, 0, 0, 1});
    invalid({0x1234ffff, 0, 0, 1});              // older epoch
    reject([&] { renewal_fixture::validate({s, UINT32_MAX, a, b}, {s, 0, b, b+1}); });
    reject([&] { renewal_fixture::validate({s, 1, a, UINT64_MAX}, {s, 2, UINT64_MAX, 0}); });

    // Both high and low sequence halves, 64-bit fields and a nonzero
    // reserved byte. This correctly sealed record must fail policy.
    Issuer isolated;
    constexpr uint64_t old = 0x0123456789abcdefULL;
    Grant altered{s, 0x11223344, old, old+123456};
    known(policy_fixture(isolated, altered, 108),
          "37330be4019473133e5a355db92ab6acb2dccb34f6c19d998f21866b1ccc7f9b");
    reject([&] { policy_fixture(isolated, altered, 256); });
}
