#pragma once
// Matched raw memory service for the authenticated bank simulators.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
constexpr unsigned PAGE = 65536, META = 32768, BURST = 512;
inline void demand(bool ok, std::string why) { if (!ok) throw std::runtime_error(why); }
inline Bytes read_at(std::ifstream &file, uint64_t address, size_t count) {
    Bytes result(count);
    file.seekg(address);
    demand(bool(file.read(reinterpret_cast<char *>(result.data()), count)), "short input");
    return result;
}

struct Return {
    Bytes data;
    std::array<uint8_t,256> assembled{};
    unsigned id=0, sent=0, used=0, issued=0, word;
    std::deque<uint64_t> due;
    explicit Return(unsigned word_bytes): word(word_bytes) {}
    bool active() const { return used < data.size(); }
    bool valid() const { return active() && sent == used+word; }
    bool last() const { return used+word == data.size(); }
    void begin(unsigned tag, Bytes bytes) {
        demand(!active() && due.empty(), "reusing a live read");
        id=tag; data=std::move(bytes); sent=used=issued=0;
    }
    bool issue(uint64_t cycle) {
        if (issued == data.size()) return false;
        due.push_back(cycle+12); issued+=BURST; return true;
    }
    unsigned transfer(unsigned word_bytes, uint64_t cycle) {
        if (due.empty() || due.front()>cycle || valid()) return 0;
        const unsigned moved=std::min({word_bytes, used+word-sent, BURST-sent%BURST});
        demand(moved==word_bytes, "unaligned transfer on the raw wire");
        std::memcpy(assembled.data()+sent-used, data.data()+sent, moved);
        sent+=moved;
        if (sent%BURST==0) due.pop_front();
        return moved;
    }
};
