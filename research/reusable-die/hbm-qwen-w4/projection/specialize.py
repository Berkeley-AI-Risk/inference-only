"""Replace only the lane instantiation with Verilator's compiled specialization."""
from pathlib import Path
import sys


def link(top, output):
    src = top.read_text()
    start = src.index("hbm_stream_lane #(")
    end = src.index(") lane (", start) + 1
    actual = "".join(src[start:end].split())
    expected = ("hbm_stream_lane#(.BUF_BEATS(BUF_BEATS),.PAGE_BEATS(PAGE_BEATS),"
                ".VERIFY_LAT(VERIFY_LAT),.ACC_BITS(ACC_BITS),.REAL_GCM(REAL_GCM))")
    if actual != expected:
        raise ValueError("Unexpected lane instantiation")
    output.write_text(src[:start]+"compiled_lane"+src[end:])


if __name__ == "__main__":
    link(Path(sys.argv[1]), Path(sys.argv[2]))
