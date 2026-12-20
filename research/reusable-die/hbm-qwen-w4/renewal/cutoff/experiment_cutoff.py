"""Exercise withdrawal against the trained eight-prediction Qwen3-8B W8 fixture."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODES = ("expire", "verdict", "stall")


def setup(card):
    sys.path.insert(0, str(card / "renewal/eight"))
    import experiment
    generate, paired = experiment.helpers(card)
    return experiment, generate, paired


def stage(card, scratch):
    experiment, _, paired = setup(card)
    build = experiment.stage(card, scratch)
    paired.pinned(scratch, card)  # Check the original experiment before extending its testbench.

    def edit(name, old, new):
        path = scratch / name
        path.write_text(build.once(path.read_text(), old, new))

    # Keep the initial simulated sample. Supply distinct test samples after purge.
    edit("sim/vault.sv", "assign sample=256'd521;", """
    logic [255:0] test_sample;
    always @(posedge clk) begin
        if (!por_n) test_sample <= 256'd521;
        else if (take) test_sample <= test_sample + 1;
    end
    assign sample=test_sample;""")
    edit("issuer/grants.cpp", "    file.close();", """    if (renew) {
        write(i.issue({sid+1, 0, 0, 800000}));
        write(i.issue({sid+2, 0, 0, 800000}));
    }
    file.close();""")

    # Only the passive observer following the compute RTL is replaced.
    top = scratch / "sim/q533_card.sv"
    header, marker, body = top.read_text().partition("endtask\n")
    paired.require(marker and body.startswith("always @(posedge clk)"), "observer boundary")
    top.write_text(header + marker + (HERE / "observe.svh").read_text() + "\nendmodule\n")

    host = "sim/card.cpp"
    edit(host, 'insist(!seeded && mode=="short","scenario");',
         'insist(mode=="expire" || mode=="verdict" || mode=="stall","scenario");')
    edit(host, 'insist(renew || argc==4, "fixture selection");',
         'insist(renew, "fixture selection");')
    edit(host, '    for(int step=0;step<8;step++) {',
         (HERE / "stop.inc").read_text() + '    for(int step=0;step<6;step++) {')
    edit(host, 'if(renew && submitted<4 &&', '''if ((mode=="expire" && clk-admitted==2799999) ||
                (mode=="verdict" && clk-admitted==2750026)) return finish(step);
            if(submitted<(mode=="verdict" ? 3u : 2u) &&''')
    edit(host, '        d.out_ready=1;tick();d.out_ready=0;', '''        if(mode=="stall" && step==4) {
            for(int j=0;j<32;j++) {
                insist(!d.fault && d.out_valid && d.out_token==predicted && !d.out_ready,"stall");
                tick();
            }
            insist(d.out_valid && d.out_token==predicted,"unstable reply");
            cout<<"STOP stalled "<<clk<<" "<<predicted<<endl;
            return finish(step);
        }
        d.out_ready=1;tick();d.out_ready=0;''')
    path = scratch / host
    text = path.read_text()
    a = text.index("    insist(submitted==(renew ? 4u : 0u)")
    b = text.index("} catch(const exception", a)
    path.write_text(text[:a] + '    throw runtime_error("missing cutoff");\n' + text[b:])
    return build


def binding(scratch, card):
    _, _, paired = setup(card)
    original = json.loads((card / "renewal/eight/inputs.json").read_text())
    wire = (scratch / "issuer/renew.bin").read_bytes()
    paired.require(len(wire) == 7*320 and sha256(wire[:1600]).hexdigest() == original["grants"]["renew"],
                   "different renewal frames")
    return dict(sources=paired.sources(scratch, card), grants=sha256(wire).hexdigest(),
                installation=original["installation"], model=original["model"])


def check(scratch, card, data=None):
    _, _, paired = setup(card)
    pinned = json.loads((HERE / "inputs.json").read_text())
    paired.require(binding(scratch, card) == pinned, "changed simulation inputs")
    if data:
        subprocess.run([sys.executable, "-B", card / "protected/inputs/check.py", data], check=True)
        paired.require(paired.sha(data / "image/install.json") == pinned["installation"], "image")
    return dict(binding=paired.sha(HERE / "inputs.json"), binary=paired.sha(scratch / paired.EXECUTABLE))


def trial(scratch, card, data, mode):
    _, _, paired = setup(card)
    out = scratch / mode
    out.mkdir()
    before = check(scratch, card, data)
    (out / "start.json").write_text(json.dumps(before)+"\n")
    cmd = [scratch / paired.EXECUTABLE, mode, scratch / "issuer/renew.bin", data / "ref", "+renew"]
    with (out / "native.log").open("xb") as log, (out / "native.err").open("xb") as err:
        subprocess.run(cmd, cwd=data / "image", stdout=log, stderr=err, check=True)
    paired.require(check(scratch, card, data) == before, "inputs changed during simulation")
    (out / "finish.json").write_text(json.dumps(before)+"\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scratch", type=Path)
    p.add_argument("--card", type=Path, default=HERE.parents[1])
    p.add_argument("--run", choices=MODES)
    p.add_argument("--data", type=Path)
    p.add_argument("--stage-only", action="store_true")
    args = p.parse_args()
    card, b = args.card.resolve(), args.scratch.resolve()
    _, generate, paired = setup(card)
    if args.run:
        if not args.data or args.stage_only:
            p.error("use --run MODE --data DIRECTORY on a compiled build")
        trial(b, card, args.data.resolve(), args.run)
        return
    if any(c.isspace() for c in str(b)):
        p.error("choose fresh scratch without whitespace")
    b.mkdir()
    build = stage(card, b)
    generate.grants(b)
    paired.require(binding(b, card) == json.loads((HERE / "inputs.json").read_text()), "input pins")
    if not args.stage_only:
        build.compile_hosts(b, int(os.environ.get("JOBS", "3")), 4)
        check(b, card)


if __name__ == "__main__":
    main()
