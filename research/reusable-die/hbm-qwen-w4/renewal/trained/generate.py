"""Build a paired trained experiment from the protected simulator and renewal RTL."""
import argparse
import importlib.util
import os
from pathlib import Path
import shlex
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
RENEWABLE = "34b2b1e4603a249ebbc4be9ae86ccb802d42b3c174eedf5c77299db16ddaace7"


def module(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def prepare(card, scratch):
    stage = module(card / "renewal/stage.py")
    build = module(card / "protected/sim/build.py")
    stage.build(scratch / "rtl")
    build.RTL = scratch / "rtl"
    build.MANIFEST = RENEWABLE
    build.HOSTS = ("sim",)
    build.stage(scratch)
    sim = scratch / "sim"

    def edit(filename, before, after):
        path = sim / filename
        path.write_text(build.once(path.read_text(), before, after))

    edit("vault.sv", '''$test$plusargs("long") ? 16'h8866 : 16'h8865''',
         '''$test$plusargs("renew") ? 16'h8872 : 16'h8871''')
    edit("q533_card.sv", "endmodule", (HERE / "monitor.svh").read_text() + "\nendmodule")
    # Only the short path is reachable. Keep original memory and STEP accounting.
    edit("card.cpp", 'insist(seeded || mode=="short","scenario");',
         '''insist(!seeded && mode=="short","scenario");
    const bool renew = argc==5 && string(argv[4])=="+renew";''')
    edit("card.cpp", 'seeded ? argc==5 && string(argv[4])=="+long" : argc==4',
         'renew || argc==4')
    edit("card.cpp", 'cerr<<"admitted "', '''const auto admitted=clk;
    bool submitted=false;
    cerr<<"admitted "''')
    edit("card.cpp", 'while(!d.out_valid && !d.fault && clk-start<30000000) tick();',
         '''while(!d.out_valid && !d.fault && clk-start<2000000) {
            if(renew && clk-admitted==750000) {
                insist(step==1 && !submitted && d.grant_ready,"renewal handoff");
                insist(bool(g.read((char*)&d.grant_data[0],320)),"extension");
                d.grant_valid=1;
                submitted=true;
                cerr<<"extension at "<<clk<<endl;
            }
            tick();
            d.grant_valid=0;
        }''')
    edit("card.cpp", 'd.clear=1;tick();',
         '''insist(submitted==renew && g.peek()==EOF,"grant count");
    d.clear=1;tick();''')
    # Generate deterministic public test records. Only the host's timed handshake
    # delivers the second record. This does not exercise a remote issuing service.
    issuer = scratch / "issuer"
    issuer.mkdir()
    for src in (HERE / "grants.cpp", card / "renewal/issuer.hpp",
                card / "protected/inputs/oracle.hpp", card / "card/transport/gcm_reference.hpp"):
        shutil.copyfile(src, issuer / src.name)
    return build


def flags(option):
    return shlex.split(subprocess.check_output(["pkg-config", option, "libcrypto"], text=True))


def grants(scratch):
    folder = scratch / "issuer"
    subprocess.run(["c++", "-std=c++17", *flags("--cflags"), "grants.cpp",
                    *flags("--libs"), "-o", "fixture"], cwd=folder, check=True)
    subprocess.run([folder / "fixture"], cwd=folder, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--card", type=Path, default=HERE.parents[1])
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    folder = args.scratch.resolve()
    if any(c.isspace() for c in str(folder)):
        parser.error("use a new scratch directory without spaces")
    folder.mkdir()
    builder = prepare(args.card.resolve(), folder)
    if not args.stage_only:
        grants(folder)
        builder.compile_hosts(folder, int(os.environ.get("JOBS", "3")), 4)


if __name__ == "__main__":
    main()
