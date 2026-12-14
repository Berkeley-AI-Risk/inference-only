"""Run isolated vector checks using the public fixture and Verilator 5.050."""
import argparse
from pathlib import Path
import subprocess
import sys

import sources


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("public","fixture","out"):
        p.add_argument(arg,type=lambda x:Path(x).resolve())
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--alternate",type=lambda x:Path(x).resolve())
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    cases=a.out/"commands.bin"
    subprocess.run([sys.executable,"-B",sources.HERE/"cases.py",a.public,a.fixture,cases],check=True)
    with (a.out/"evidence.log").open("x") as log:
        for top,test,extra in [
            ("q533_ordered8","test_ordered.cpp",[]),
            ("q533_vector","test_vector.cpp",[cases]),
        ]:
            out=a.out/top
            files=sources.args(a.public)
            if a.alternate:
                files=[str(a.alternate/Path(f).name) if not f.startswith("-") and (a.alternate/Path(f).name).is_file() else f for f in files]
            cflags="-std=c++17 -ffp-contract=off"
            if a.alternate and (a.alternate/"q533_vector.sv").exists():
                cflags+=" -DQ533_DUAL_QK"
            if a.alternate and (a.alternate/"q533_norm.sv").exists():
                cflags+=" -DQ533_RETIMED_RMS"
            if top=="q533_ordered8":
                files=[f for f in files if not f.startswith("-G")]
            command=["verilator","--cc","--exe","--build","--top-module",top,"--Mdir",out,
                     "-O2","-Wno-fatal","-j",str(a.jobs),"-CFLAGS",cflags,
                     *files,sources.HERE/test]
            with (a.out/(top+".build.log")).open("x") as f:
                subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,check=True,cwd=a.out)
            run=subprocess.run([out/("V"+top),*extra],cwd=a.out,check=True,stdout=subprocess.PIPE,text=True)
            print(run.stdout,end="")
            log.write(run.stdout)


if __name__=="__main__":
    main()
