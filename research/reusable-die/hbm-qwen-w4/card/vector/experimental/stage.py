"""Stage isolated vector arithmetic and optional Q/K scheduling experiments."""
from pathlib import Path
import sys
import argparse
import subprocess
from hashlib import sha256

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("out",type=Path)
parser.add_argument("public",type=Path)
parser.add_argument("--dual-qk",action="store_true")
args=parser.parse_args()
out=args.out
out.mkdir(parents=True)
base=(here.parent/"q533_fp.sv").read_text()
start=base.index("module q533_ordered8 (")
end=base.index("endmodule",start)+len("endmodule")
alt=(here/"q533_ordered8_fast.sv").read_text().replace("module q533_ordered8_fast (","module q533_ordered8 (")
(out/"q533_fp.sv").write_text(base[:start]+alt+base[end:])

# The highest set bit of quotient[16], excluding bit zero, is already
# known in stage 15. For q==0 the original shift of 24 always produces 0.
# q==1 uses a shift of 23. A negative rounded code is either ~q or ~q+1.
sys.path.insert(0,str(here.parent))
from sources import sources
orig=next(p for p in sources(args.public) if p.name=="qwen_exact_activation_pipeline.sv")
text=orig.read_text()
start=text.index("    reg [4:0] epsilon_shift;")
end=text.index("    wire signed [25:0] delta=",start)
text=text[:start]+"""    reg [4:0] epsilon_shift;
    integer bit_index;
    always @* begin
        epsilon_shift=5'd23;
        for(bit_index=0;bit_index<14;bit_index=bit_index+1)
            if(quotient[15][bit_index]) epsilon_shift=5'(22-bit_index);
    end
    reg [23:0] pre_epsilon;
    reg no_high;
    always @(posedge clk) begin
        if(!rst_n || clear) begin pre_epsilon<=0; no_high<=0; end
        else begin
            pre_epsilon<=denominator[15] >> epsilon_shift;
            no_high<=!(|quotient[15][13:0]);
        end
    end
    wire [23:0] epsilon=(no_high && !quotient[16][0]) ? 24'b0 : pre_epsilon;
"""+text[end:]
start=text.index("    wire [15:0] magnitude=")
end=text.index("endmodule",start)
text=text[:start]+"""    wire [15:0] base=negative[16] ? ~quotient[16] : quotient[16];
    wire [15:0] plus_one=base+16'd1;
    wire [15:0] rounded=(negative[16]^round_up) ? plus_one : base;
    wire [15:0] sat=negative[16] ? 16'h8001 : 16'h7fff;
    always @(posedge clk) if(!rst_n || clear) code<=0;
        else code<=(clipped[16] || quotient[16]>=16'd32767) ? sat : rounded;
"""+text[end:]
(out/orig.name).write_text(text)

if args.dual_qk:
    rtl=here.parent/"q533_vector.sv"
    if sha256(rtl.read_bytes()).hexdigest()!="3775a9b35048dd9be750d631d6ad3fb11df77cbcf0b73881aa0dd4d8b49c9082":
        raise ValueError("original q533_vector.sv changed")
    target=out/rtl.name
    subprocess.run(["patch","-o",str(target),str(rtl)],
        input=(here/"dual-qk.patch").read_bytes(),check=True,capture_output=True)
    if sha256(target.read_bytes()).hexdigest()!="6e3f4a5298aaa528c46aa189f9320285f77cb4805d5f8477e79025ef72ad66c9":
        raise ValueError("unexpected Q/K variant")
