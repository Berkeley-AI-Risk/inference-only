"""Regenerate both accessible SVGs for the four-die HBM benchmark."""
from html import escape
from pathlib import Path

here = Path(__file__).resolve().parent


def render(dark):
    palette = (["#0d1117", "#e6edf3", "#a6b6c8", "#294153", "#102b2c", "#55d6be",
                "#19233e", "#a1b6ff", "#212b39", "#697f98", "#13202d"] if dark else
               ["#ffffff", "#112c42", "#445e73", "#c8d7e3", "#e6f7f2", "#087360",
                "#eff2ff", "#485bab", "#f0f5f9", "#7992a8", "#f8fafc"])
    bg, ink, muted, line, chip, rtl, model, sim, stack, _, _ = palette
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="728" '
             'viewBox="0 0 1200 728" role="img" aria-labelledby="title desc">',
             '<title id="title">Qwen3-8B on four dies with high-bandwidth memory</title>',
             '<desc id="desc">Each die shares 128 memory channels between projection and attention. '
             'The four dies exchange rows as they finish. The benchmark combines simulated RTL with '
             'a software model of memory, vector operations and data transfer.</desc>']
    def box(x, y, w, h, fill, stroke="none", r=10):
        parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" '
                     f'fill="{fill}" stroke="{stroke}" stroke-width="1.6"/>')

    def label(x, y, text, size=20, color=ink, weight=400, anchor="middle"):
        parts.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
                     f'font-family="Helvetica Neue, Helvetica, Arial, sans-serif" '
                     f'font-weight="{weight}" text-anchor="{anchor}">{escape(text)}</text>')

    def path(data, color, width=2):
        parts.append(f'<path d="{data}" stroke="{color}" stroke-width="{width}" '
                     'stroke-linecap="round" stroke-linejoin="round" fill="none"/>')

    box(0, 0, 1200, 728, bg, r=0)
    label(32, 49, "Qwen3-8B  /  Four-die HBM design", 35, ink, 700, "start")
    label(33, 82, "All four dies work on the same token. Each owns one quarter of the rows in every projection.", 21, muted, 400, "start")
    for x, color, text in ((836, rtl, "Simulated RTL"), (1024, sim, "Modeled")):
        box(x, 30, 15, 15, color, r=3)
        label(x+23, 45, text, 19, color, 600, "start")
    for i in range(4):
        x = 165 + 290*i
        for j in range(4):
            a = x-105+j*55
            for k in (2, 1, 0):
                box(a, 112+6*k, 45, 20, stack if k else model, sim, 4)
        label(x, 171, "4 × HBM3E", 19, sim, 600)
        path(f"M{x} 181v28 m-6 -7l6 7 6 -7", sim, 2.5)
        box(x-133, 215, 266, 115, chip, rtl, 12)
        label(x, 249, f"Die {i+1}", 26, rtl, 700)
        label(x, 281, f"Query heads {8*i}–{8*i+7}", 20)
        label(x, 308, f"K/V heads {2*i}–{2*i+1}", 20)
        path(f"M{x} 337v31 m-6 -7l6 7 6 -7 M{x-6} 344l6 -7 6 7", sim, 2.5)
    box(32, 375, 1136, 84, model, sim, 12)
    label(600, 408, "Row exchange between all four dies", 25, sim, 700)
    label(600, 438, "Each die can send and receive 256 bytes per clock. Packets travel for 300 clocks.", 20)
    label(32, 506, "Inside each die", 26, ink, 700, "start")
    label(1167, 504, "128 HBM pseudo-channels shared by weights and attention", 20, sim, 500, "end")
    for j, (title, row1, row2, color, fill) in enumerate([
            ("Weight projections", "128 lanes with AES-GCM", "W8 × A16 dot products", rtl, chip),
            ("Attention", "Up to two positions per clock", "Ordered FP32 additions", rtl, chip),
            ("Vector operations", "Normalization, scaling,", "SiLU and quantization", sim, model)]):
        x = 32 + j*384
        box(x, 524, 368, 121, fill, line, 10)
        label(x+184, 560, title, 23, color, 700)
        label(x+184, 593, row1, 20)
        label(x+184, 621, row2, 20)
    label(32, 686, "Overlap", 21, ink, 700, "start")
    label(134, 686, "Finished rows travel while other rows compute. Each read waits for its own activation chunk.", 21, muted, 400, "start")
    parts.append("</svg>")
    (here / ("four-die-dark.svg" if dark else "four-die.svg")).write_text("\n".join(parts)+"\n")


if __name__ == "__main__":
    render(False)
    render(True)
