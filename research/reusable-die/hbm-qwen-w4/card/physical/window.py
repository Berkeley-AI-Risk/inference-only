"""Candidate address decoder for the current W4 geometry. No service change."""
import hashlib
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
BASELINE = "b82c998d21b2692cb7f73dcfeedf12e618ce4fd687b7838a2b6d80eab4401651"
BEFORE = "(addr < LAYERS * LAYER_BEATS) && (addr % LAYER_BEATS < RESIDENT_BEATS)"
AFTER = "resident(addr)"
FUNCTION = """
    function automatic resident(input logic [31:0] beat);
        reg [LAYERS-1:0] hit;
        integer k;
        begin
            for (k = 0; k < LAYERS; k = k + 1)
                hit[k] = beat >= k*LAYER_BEATS && beat < k*LAYER_BEATS + RESIDENT_BEATS;
            resident = |hit;
        end
    endfunction
"""


def candidate(text):
    if hashlib.sha256(text.encode()).hexdigest() != BASELINE or text.count(BEFORE) != 1:
        raise ValueError("unexpected adapter revision")
    marker = "    wire [N_LANES-1:0] bad, empty;"
    return text.replace(marker, FUNCTION + marker).replace(BEFORE, AFTER)


def prove(out):
    src = HERE.parent / "memory/q533_hbm.sv"
    patched = candidate(src.read_text())
    out.mkdir(parents=True)
    (out/"q533_hbm.sv").write_text(patched)
    (out/"predicate.sv").write_text(f"""module check(input wire [31:0] addr, output wire ok);
    localparam integer LAYERS=36, LAYER_BEATS=5888, RESIDENT_BEATS=1308;
    {FUNCTION}
    assign ok = ({BEFORE}) == ({AFTER});
endmodule
""")
    cmd = "read_verilog -sv predicate.sv; prep -top check; sat -verify -prove ok 1 -show addr"
    subprocess.run(["yosys", "-Q", "-p", cmd], cwd=out, check=True)
    mutant = (out/"predicate.sv").read_text().replace("beat < k*", "beat <= k*")
    (out/"mutant.sv").write_text(mutant)
    cmd = cmd.replace("predicate.sv","mutant.sv").replace("-verify","-falsify")
    subprocess.run(["yosys", "-Q", "-p", cmd], cwd=out, check=True)


if __name__ == "__main__":
    import sys
    prove(Path(sys.argv[1]))
