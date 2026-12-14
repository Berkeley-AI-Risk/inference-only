// Read the generated frames using the actual RTL history opener. Compare
// all 128 words of each selected row to separately regenerated BF16 data.
#include "Vw4_record.h"
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

static void check(bool v, const char *message) {
    if (!v) throw std::runtime_error(message);
}
static void edge(Vw4_record &d) {
    d.clk=0; d.eval(); d.clk=1; d.eval(); d.clk=0; d.eval();
}
int main(int argc, char **argv) {
    check(argc==2,"supply history directory");
    std::array<std::ifstream,4> f;
    for (int i=0;i<4;++i) {
        f[i].open(std::string(argv[1])+"/history"+std::to_string(i)+".bin",std::ios::binary);
        check(bool(f[i]),"open");
    }
    Vw4_record d;
    d.rst_n=d.enable=d.wipe=d.in_valid=0;
    edge(d);
    unsigned char k[32];
    check(bool(std::cin.read(reinterpret_cast<char *>(k),32)),"test key");
    for (int i=0;i<8;++i) {
        uint32_t word=0;
        for (int j=0;j<4;++j) word=word*256+k[4*i+j];
        d.key[7-i]=word;
    }
    d.rst_n=d.enable=d.decrypt=d.out_ready=1;
    d.session=65537;
    uint32_t fields[4];
    int records=0;
    while (std::cin.read(reinterpret_cast<char *>(fields),sizeof(fields))) {
        auto [layer,rank,stream,pos]=fields;
        check(layer<36 && rank<4 && stream<4 && pos<4095,"probe address");
        char expected[256];
        check(bool(std::cin.read(expected,sizeof(expected))),"probe words");
        auto &src=f[rank];
        src.seekg(((layer*4+stream)*4096+pos)*320);
        check(bool(src.read(reinterpret_cast<char *>(&d.in_data[0]),320)),"frame");
        d.layer=layer; d.src=d.dst=rank; d.kind=stream/2; d.index=stream%2;
        d.position=pos; d.in_valid=1; d.eval();
        check(d.in_ready,"opening credit");
        edge(d);
        d.in_valid=0;
        for (int i=0;i<200 && !d.fault && !d.out_valid;++i) edge(d);
        check(d.out_valid && !d.fault,"authentication failed");
        check(std::memcmp(expected,&d.out_data[0],sizeof(expected))==0,"BF16 probe mismatch");
        ++records;
        edge(d);
    }
    check(records==36*4*4*4 && std::cin.eof() && !std::cin.gcount(),"probe count");
    d.final();
    std::cout<<"PASS history manifest=8 ranks=4 layers=36 streams=4 records="<<records
             <<" checked_bf16="<<records*128<<"\n";
}
