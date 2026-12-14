"""Derive the simulated HBM and handoff variants from one benchmark."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess

here = Path(__file__).resolve().parent


def replace(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Unexpected source at {before}")
    return text.replace(before, after)


def stage(dest, spread):
    dest.mkdir()
    for name in ("bench.cpp", "run.sh", "bus.hpp", "kv_position.hpp", "arbiter.hpp"):
        shutil.copyfile(here / name, dest / name)
    bus = dest / "bus.hpp"
    text = replace(bus.read_text(), "../wide/kv_position.hpp", "kv_position.hpp")
    if not spread:
        bus.write_text(text)
        return
    text = replace(text, "struct PC {", '#include "arbiter.hpp"\nstruct PC {\n    Arbiter arb;')
    text = replace(text, "struct Bus {", "struct Bus {\n    Policy policy=Policy::environment();")
    text = replace(text, "c.use_kv=k && (!w || c.prefer_kv);\n                c.prefer_kv=!c.use_kv;",
                   "c.use_kv=policy.grant(c,k,w,clk,layer);")
    text = replace(text, "c.service_at=clk+", "c.arb.misses+=c.row[bank]!=row;\n                c.service_at=clk+")
    if spread:
        # Exchange the lower and upper halves of the same 16 banks on
        # stream 1 of a pair. Grant selection must see the same mapping.
        arbiter = dest / "arbiter.hpp"
        arbiter.write_text(replace(arbiter.read_text(),
            "kv_position(r.stream,r.pos,context_len)/channels/6%16;",
            "(kv_position(r.stream,r.pos,context_len)/channels/6%16) ^ ((r.stream&1)<<3);"))
        text = replace(text, "bank=(local/6)%16;", "bank=Policy::bank_k(r);")
    bus.write_text(text)
    bench = dest / "bench.cpp"
    bench.write_text(replace(bench.read_text(), "contention+=r->bus.contested;", """contention+=r->bus.contested;
            if (std::getenv("QWEN_ARBITER_STATS")) {
                Arbiter sum;
                for(const auto &pc:r->bus.pc) {
                    const auto &a=pc.arb;
                    sum.max_burst=std::max(sum.max_burst,a.max_burst);
                    sum.max_bypass=std::max(sum.max_bypass,a.max_bypass);
                    sum.w_wins+=a.w_wins; sum.k_wins+=a.k_wins;
                    sum.reordered+=a.reordered; sum.misses+=a.misses;
                }
                require(sum.w_wins+sum.k_wins==r->bus.contested,"grant counts");
                std::cerr<<"arb,"<<(&r-&ranks[0])<<','<<sum.w_wins<<','<<sum.k_wins<<','
                         <<sum.max_burst<<','<<sum.reordered<<','<<sum.max_bypass<<','<<sum.misses<<'\\n';
            }"""))


def overlap(dest, reader):
    for name in ["collective.hpp", "schedule.inc"]:
        shutil.copyfile(here / name, dest / name)
    bench = dest / "bench.cpp"
    src = replace(bench.read_text(), "struct Bench {", '#include "collective.hpp"\nstruct Bench {')
    start = src.index("    // Four fully connected")
    end = src.index("    void attention()", start)
    src = src[:start] + '    #include "schedule.inc"\n' + src[end:]
    src = replace(src, "bool mac=false, starved=false;", """network();
        bool mac=false, starved=false;""")
    src = replace(src, "                        stats.attention_words+=1024;r.attention_done=true;r.local=r.att_output;",
               """                        stats.attention_words+=1024;r.attention_done=true;r.local=r.att_output;
                        for(int j=0;j<8;j++) link.publish(i,j,&r.att_output[128*j],stats.clk+1);""")
    src = replace(src, "p.eval(); mac|=p.consuming;", "p.eval(); observe(i,p); mac|=p.consuming;")
    src = replace(src, "++r.next_row;stats.rows_checked", "produced(i,r,r.next_row); ++r.next_row;stats.rows_checked")
    src = replace(src, "stats.mac+=mac;", """if(link.active && mac) link.sends_on_mac+=link.this_clock;
        if(ranks[0]->p.act_we) { ++active_writes; coincident+=mac; }
        stats.mac+=mac;""")
    src = replace(src, "for(auto &r:ranks)r->p.go=1;", """for(auto &r:ranks)r->p.go=1;
        std::string mode=std::getenv("QWEN_HANDOFF") ? std::getenv("QWEN_HANDOFF") : "";
#ifdef PREFIX_READER
        require(mode=="prefix","prefix build requires prefix schedule");
#else
        require(mode=="early" || mode=="vector","unrecognized handoff schedule");
#endif
        require(continuous && prefetch_values && stream_o && window==512,"unexpected configuration");
        vectors=mode!="early";
        open(0,0);
        for(int i=0;i<nr;i++) for(int j=0;j<8;j++)
            link.publish(i,j,&ranks[i]->local[128*j],0);""")
    start = src.index("            for(seg=0;seg<4;seg++){")
    end = src.index("            // Observe the decoded", start)
    src = src[:start] + "            for(seg=0;seg<4;seg++) operand();\n" + src[end:]
    bench.write_text(src)
    if reader:
        script = dest / "run.sh"
        text = replace(script.read_text(), ' -I"$p/obj"', ' -DPREFIX_READER -I"$READER/obj"')
        script.write_text(replace(text, '"$p/obj/Vhbm_die_stream__ALL.a"', '"$READER/obj/Vhbm_die_stream__ALL.a"'))


def build(work, mode):
    out = work / mode
    out.mkdir(exist_ok=True)
    src = out / "src"
    stage(src, mode in ("control", "base", "stream"))
    if mode in ("base", "stream"):
        overlap(src, mode == "stream")
    rank = {"original": "single", "dual": "dual"}.get(mode, "paired")
    env = dict(os.environ, VALUE_PREFETCH_BUILD=str(work / "window") if rank == "paired" else "",
               READER=str(work / "guard"))
    subprocess.run(["sh", src / "run.sh", work / "pod", work / rank, out / "bench"], env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("modes", nargs="+", choices=("original", "dual", "paired", "control", "base", "stream"))
    args = parser.parse_args()
    for mode in args.modes:
        build(args.work.resolve(), mode)
