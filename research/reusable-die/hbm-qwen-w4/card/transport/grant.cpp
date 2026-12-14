// Simulation only. All key material is public. Do not issue different
// permissions under the same (boot epoch, generation) in real operation.
#include "demo_grant.hpp"
#include <charconv>
static uint32_t number(const char *arg,uint32_t lo,uint32_t hi) {
    auto end=arg+std::strlen(arg);
    uint32_t value=0;
    auto parsed=std::from_chars(arg,end,value,10);
    check(parsed.ec==std::errc() && parsed.ptr==end && value>=lo && value<=hi,"argument range");
    return value;
}
int main(int argc,char **argv) {
    if(argc!=4 && argc!=5) {
        std::fprintf(stderr,"usage: grant output.bin epoch generation [lifetime]\n");
        return 2;
    }
    uint32_t id=(number(argv[2],0,65535)<<16)|number(argv[3],1,65535);
    uint32_t budget=argc==5 ? number(argv[4],1,UINT32_MAX) : UINT32_MAX;
    auto w=grant_for(id,budget);
    auto *f=std::fopen(argv[1],"wbx");
    check(f && std::fwrite(w.data(),1,w.size(),f)==w.size() && std::fclose(f)==0,"new grant file");
    std::printf("demo grant session %u lifetime %u bytes %zu\n",id,budget,w.size());
}
