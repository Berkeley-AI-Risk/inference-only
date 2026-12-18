"""Stage and run the eight-prediction experiment on the public renewable card."""
import argparse
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CARD = HERE.parents[1]
MODES = ("continuous", "renew")
POSITIONS = 8
SUBMIT = (750000, 1750000, 2750000, 3750000)
LIMITS = (800000, 1800000, 2800000, 3800000, 4800000)


def helpers(card):
    sys.path.insert(0, str(card / "renewal/trained"))
    import generate
    import paired
    # Use the eight-step experiment's pins with the existing two-process launcher.
    paired.HERE = HERE
    additions = ("renewal/trained/paired.py", "renewal/trained/generate.py",
                 "card/oracle/prepare.py", "card/oracle/history.py", "reference.py")
    paired.DEPENDENCIES = tuple(dict.fromkeys((*paired.DEPENDENCIES, *additions)))
    return generate, paired


def stage(card, scratch):
    """Extend the released paired test in scratch. Keep all computation RTL unchanged."""
    generator, _ = helpers(card)
    build = generator.prepare(card, scratch)

    def edit(file, old, new):
        path = scratch / file
        path.write_text(build.once(path.read_text(), old, new))

    # Different boot epochs from the two-step test and from each other.
    edit("sim/vault.sv", "16'h8872 : 16'h8871", "16'h8874 : 16'h8873")
    edit("issuer/grants.cpp", "0x88720001 : 0x88710001", "0x88740001 : 0x88730001")
    edit("issuer/grants.cpp", """    write(i.issue({sid, 0, 0, renew ? 800000u : 2000000u}));
    if (renew) write(i.issue({sid, 1, 800000, 2000000}, 750000));""",
         """    const uint64_t limits[] = {800000, 1800000, 2800000, 3800000, 4800000};
    write(i.issue({sid, 0, 0, limits[renew ? 0 : 4]}));
    if (renew) for (uint32_t j = 0; j < 4; ++j)
        write(i.issue({sid, j+1, limits[j], limits[j+1]}, limits[j]-50000));""")
    edit("sim/q533_card.sv", "if (age_seen == 800000)",
         "if (age_seen == 800000 || age_seen == 1800000 || age_seen == 2800000 || age_seen == 3800000)")
    host = "sim/card.cpp"
    edit(host, "bool submitted=false;", "unsigned submitted=0;")
    edit(host, "step<(seeded?1:2)", "step<8")
    edit(host, "renew && clk-admitted==750000",
         "renew && submitted<4 && clk-admitted==750000ULL+1000000ULL*submitted")
    edit(host, "step==1 && !submitted && d.grant_ready",
         "unsigned(step)==2*submitted+1 && d.grant_ready")
    edit(host, "submitted=true;", "++submitted;")
    edit(host, "submitted==renew &&", "submitted==(renew ? 4u : 0u) &&")
    # Read the winner on the wire. The independent reference is only used after execution.
    edit(host, '        insist(predicted==unsigned(seeded ? 9707 : step?358:11),"wrong greedy token");',
         '        insist(predicted<151936, "token out of range");')
    return build


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scratch", type=Path)
    ap.add_argument("--card", type=Path, default=CARD)
    options = ap.add_mutually_exclusive_group()
    options.add_argument("--stage-only", action="store_true")
    options.add_argument("--run", type=Path, help="prepared protected input directory")
    ap.add_argument("--parallel", action="store_true", help="run both trained trials at once")
    args = ap.parse_args()
    scratch, card = args.scratch.resolve(), args.card.resolve()
    generate, paired = helpers(card)
    if args.run:
        paired.run(scratch, card, args.run.resolve(), args.parallel)
        return
    if any(c.isspace() for c in str(scratch)):
        ap.error("use a fresh scratch directory without whitespace")
    scratch.mkdir()
    build = stage(card, scratch)
    if not args.stage_only:
        generate.grants(scratch)
        build.compile_hosts(scratch, int(os.environ.get("JOBS", "3")), 4)


if __name__ == "__main__":
    main()
