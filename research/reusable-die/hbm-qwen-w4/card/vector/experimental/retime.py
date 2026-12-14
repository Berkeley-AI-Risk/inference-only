"""Stage the isolated RMS tail register experiment and its timing wrapper."""
from pathlib import Path
from hashlib import sha256
import argparse

root = Path(__file__).resolve().parents[1]

# The final SUM clock already requires consumed == groups. The total cannot
# advance on that edge in a valid operation. Capture its scaled value then,
# and the epsilon-adjusted argument on the next (MEAN) edge.
registers = """
    logic [32:0] saved_mean;
    logic [31:0] saved_argument;
    always_ff @(posedge clk) begin
        if(!live) begin saved_mean<=0; saved_argument<=0; end
        else begin
            if(state==SUM) saved_mean<=rec_mean;
            if(state==MEAN) saved_argument<=argument;
        end
    end
"""


def stage(out):
    out.mkdir(parents=True, exist_ok=True)
    for source, pin in [
        (root/"q533_norm.sv", "77b69d587d90ceee7deaeea55878eec543fabdbd68a8524b8ab29fe20fae046e"),
        (root/"timing/mean.sv", "7450ce2b3f985de1333efec0556ae3c20470e0204866d970df053714b1ad4499"),
    ]:
        if sha256(source.read_bytes()).hexdigest()!=pin:
            raise ValueError(f"unexpected source {source.name}")
        text=source.read_text()
        pos=text.index("    wire [4:0] mul_flags")
        text=text[:pos]+registers+text[pos:]
        text=text.replace(".a(rec_mean),.b(rec_eps)",".a(saved_mean),.b(rec_eps)")
        text=text.replace(".a(state==ROOT ? argument", ".a(state==ROOT ? saved_argument")
        if source.name=="mean.sv":
            # The baseline timing wrapper starts at MEAN. Model the last
            # stable SUM edge before MEAN, as already present in q533_norm.
            text=text.replace("short_vector<=head; state<=MEAN;", "short_vector<=head; state<=SUM;")
            text=text.replace("                MEAN: begin", "                SUM: state<=MEAN;\n                MEAN: begin")
        with (out/source.name).open("x") as file:
            file.write(text)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    stage(parser.parse_args().out)
