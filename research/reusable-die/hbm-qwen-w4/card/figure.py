"""Generate the two SVGs for the retimed four-die decoder. Standard library only."""
from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent


def render(dark):
    if dark:
        bg, text, dim, border = "#0d1117", "#edf5fb", "#b1c2d3", "#3c5162"
        core, ink, service = "#102d2c", "#58dec5", "#1a2736"
        model, blue = "#1c2343", "#adbfff"
    else:
        bg, text, dim, border = "#ffffff", "#132f43", "#405c70", "#bfd0dc"
        core, ink, service = "#eaf8f5", "#006b5b", "#f3f7fb"
        model, blue = "#f2f3ff", "#404ea1"

    items = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="702" '
             'viewBox="0 0 1200 702" role="img" aria-labelledby="title desc">',
             '<title id="title">Qwen3-8B on four dies</title>',
             '<desc id="desc">All four dies run every layer in parallel. Each die checks sealed '
             'weights and attention history. The dies exchange encrypted rows and agree on the '
             'next token before release. The external memory service is simulated in software.</desc>']

    def rect(x, y, w, h, fill, stroke="none", r=10):
        items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" '
                     f'fill="{fill}" stroke="{stroke}" stroke-width="1.6"/>')

    def label(x, y, s, size=18, color=text, bold=False, anchor="middle"):
        weight = 700 if bold else 400
        items.append(f'<text x="{x}" y="{y}" font-family="Arial, Helvetica, sans-serif" '
                     f'font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" '
                     f'fill="{color}">{escape(s)}</text>')

    def vertical(x, top, bottom, color):
        items.append(f'<path d="M{x} {top+6}V{bottom-6}" stroke="{color}" stroke-width="2.5"/>')
        for y, dy in [(top, 9), (bottom, -9)]:
            items.append(f'<path d="M{x} {y}l-6 {dy}h12Z" fill="{color}"/>')

    rect(0, 0, 1200, 702, bg)
    label(24, 42, "Qwen3-8B  /  Four-die inference card", 30, text, True, "start")
    label(1176, 40, "36 layers   ·   4,096 positions   ·   one sequence", 18, dim, False, "end")
    rect(24, 68, 1152, 82, service, border)
    label(48, 101, "Application", 20, text, True, "start")
    label(48, 129, "APPEND  /  STEP  /  CLEAR", 17, dim, False, "start")
    label(600, 101, "Fixed token controller", 22, ink, True)
    label(600, 129, "Checks a time-limited model grant", 18, text)
    label(1152, 101, "One greedy token", 20, text, True, "end")
    label(1152, 129, "Requires all four predictions to agree", 17, dim, False, "end")
    for x in (312, 780):
        items.append(f'<path d="M{x} 110h78m-9 -7l9 7 -9 7" fill="none" stroke="{ink}" stroke-width="2.5"/>')

    for rank in range(4):
        x = 24 + 292 * rank
        mid = x + 138
        vertical(mid, 153, 185, ink)
        rect(x, 188, 276, 226, core, ink)
        label(mid, 222, f"Die {rank}", 23, ink, True)
        label(mid, 253, "128 projection lanes", 19, text, True)
        label(mid, 281, "8 query heads · 2 K/V heads", 17)
        label(mid, 308, "37,984 vocabulary rows", 17)
        rect(x + 16, 327, 244, 71, bg, border, 7)
        label(mid, 355, "Verify pages and records", 17, ink, True)
        label(mid, 381, "4 MiB history + parity", 17, dim)
        vertical(mid, 417, 451, ink)
        # Route the memory line along the edge of each die, past the fabric.
        port = x + 14
        vertical(port, 417, 534, blue)
        rect(x, 537, 276, 103, model, blue)
        label(mid, 564, "Memory model", 17, blue, True)
        label(mid, 593, "128 HBM pseudo-channels", 17, blue, True)
        label(mid, 618, "Weights and K/V history", 17)

    # The horizontal fabric is an exchange among peers, not a memory controller.
    rect(24, 454, 1152, 56, core, ink)
    for j, segment in enumerate(("Inter-die exchange", "Authenticated rows", "320-byte packets", "300 clocks minimum")):
        label(172 + 292 * j, 489, segment, 19, ink, True)
    for rank in range(4):
        x = 38 + 292 * rank
        rect(x - 5, 450, 10, 64, bg, r=0)
        items.append(f'<path d="M{x} 448V516" stroke="{blue}" stroke-width="2.5"/>')
    label(600, 675, "Software models HBM timing and a local copy of 385.7 MB of encrypted weights per die. Physical memory interfaces remain open.", 17, dim)
    items.append("</svg>")
    return "\n".join(items) + "\n"


if __name__ == "__main__":
    for mode, name in [(False, "card.svg"), (True, "card-dark.svg")]:
        (HERE / name).write_text(render(mode))
