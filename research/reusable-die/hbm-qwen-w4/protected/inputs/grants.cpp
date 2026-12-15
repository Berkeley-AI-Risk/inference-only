// Offline oracle for two distinct simulated boots. These values are public.
#include "oracle.hpp"
#include <fstream>
#include <string>
struct Fixture {
    uint32_t session=0,device_id[4]={0x7118912a,0xa008163e,0xcf104155,0xf10fe894};
    uint32_t grant_data[80],authority[8],master[8]={731},sample[8]={521};
};
int main(){
    Fixture f;
    for(int i=0;i<8;i++) f.authority[i]=0xaf170401+i;
    for(int seed=0;seed<2;seed++){
        f.session=seed ? 0x88660001 : 0x88650001;
        frame(f,2000000);
        std::ofstream file(seed ? "long.bin":"short.bin",std::ios::binary);
        check(bool(file.write(reinterpret_cast<char*>(f.grant_data),320)), "grant write");
    }
    std::ofstream out("synthetic.bin",std::ios::binary);
    for(int r=0;r<4;r++){
        auto key=kmac(f,5*r);
        check(bool(out.write(reinterpret_cast<char*>(key.data()),32)), "fixture key write");
    }
}
