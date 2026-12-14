"""Compare the retimed A16 rounding stage and the specialized boundary adder."""
from hashlib import sha256
from pathlib import Path
import argparse
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from sources import source_dir, sources


def check(work, name, text, files="", options="", negative=False):
    (work / (name+".sv")).write_text(text)
    script = work / (name+".ys")
    script.write_text(f"""read_verilog -defer -sv -I. {files} {name}.sv
prep -top miter -flatten
opt -full
check -assert
sat -timeout 300 {"-falsify" if negative else "-verify"} {options} -prove mismatch 0 -show-inputs -show-outputs
""")
    result = work / (name+".log")
    subprocess.run(["yosys", "-Q", "-q", "-l", result.name, script.name], cwd=work, check=True)
    marker = ("SAT proof finished - model found: FAIL!" if negative else
              "SAT proof finished - no model found: SUCCESS!")
    if marker not in result.read_text():
        raise ValueError(f"No matching SAT result for {name}")
    print(name, "counterexample" if negative else "equivalent",
          "source_sha256="+sha256(text.encode()).hexdigest(), flush=True)


def quantizer(module, rtl):
    start = rtl.index("    genvar stage;")
    end = rtl.index("endmodule", start)
    tail = rtl[start:end].replace("for(stage=0;", "for(stage=15;")
    return f"""module {module}(input clk, rst_n, clear, sign, clip, input [23:0] rem, denom,
               input [15:0] q, output reg signed [15:0] code);
    reg [16:0] negative, clipped;
    reg [23:0] remainder [0:16];
    reg [23:0] denominator [0:16];
    reg [15:0] quotient [0:16];
    always @* begin
        negative[15] = sign;
        clipped[15] = clip;
        remainder[15] = rem;
        denominator[15] = denom;
        quotient[15] = q;
    end
{tail}
endmodule
"""


def prove_quantizer(work, public, alternate):
    name = "qwen_exact_activation_pipeline.sv"
    original = (source_dir(public)/name).read_text()
    candidate = (alternate/name).read_text()
    boundary = "    // N+1/2"
    if original.split(boundary)[0] != candidate.split(boundary)[0]:
        raise ValueError("unmatched divider or inputs")
    text = quantizer("base",original)+quantizer("alt",candidate)+"""
module miter(input clk, rst_n, clear, sign, clip, input [23:0] rem, denom,
             input [15:0] q, output mismatch);
    wire [15:0] a, b;
    base old(clk, rst_n, clear, sign, clip, rem, denom, q, a);
    alt updated(clk, rst_n, clear, sign, clip, rem, denom, q, b);
    assign mismatch = a!=b;
endmodule
"""
    # One edge for the last division step and one for code. All stage-15
    # inputs may change on each edge without constraints.
    opts = "-seq 3 -prove-skip 2"
    check(work, "quant", text, options=opts)
    broken = text.replace("negative[16]^round_up", "negative[16]")
    check(work, "quant_negative", broken, options=opts, negative=True)


def prove_boundary(work, public, alternate):
    original = (here.parent/"q533_fp.sv").read_text()
    candidate = (alternate/"q533_fp.sv").read_text()
    gold = original[original.index("    wire [32:0] a,b,sum;"):original.index("    wire [7:0] reject")]
    gold = gold.replace("terms[32*offset+:32]", "term")
    prefix = candidate[candidate.index("    wire [7:0] e=acc"):candidate.index("    wire [7:0] reject")]
    added = candidate[candidate.index("    wire [7:0] te=(term"):candidate.index("    always_comb begin\n        next_sum=")]
    if "next_sum={1'b0,out_e,out_frac};" not in candidate or "fault=&out_e;" not in candidate:
        raise ValueError("unrecognized adder outputs")
    text = """module miter(input [31:0] acc, term, output legal, mismatch);
""" + gold + prefix + added + """
    assign legal = !acc[31] && !term[31] && !(&acc[30:23]) && !(&term[30:23]);
    wire bad=|flags[4:2];
    assign mismatch = (bad!=(&out_e)) || (!bad && scalar!={1'b0,out_e,out_frac});
endmodule
"""
    files = " ".join(p.name for p in sources(public) if p.suffix==".v")
    opts = "-set legal 1"
    check(work, "boundary", text, files, opts)
    broken = text.replace("wire up=align_small[23]", "wire up=1'b0")
    check(work, "boundary_negative", broken, files, opts, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for p in ("public", "alternate", "work"):
        parser.add_argument(p, type=lambda arg: Path(arg).resolve())
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=False)
    for f in [*sources(args.public), *source_dir(args.public).glob("HardFloat_*.vi")]:
        if f.suffix in (".v", ".vi"):
            shutil.copyfile(f, args.work/f.name)
    prove_quantizer(args.work, args.public, args.alternate)
    prove_boundary(args.work, args.public, args.alternate)


if __name__ == "__main__":
    main()
