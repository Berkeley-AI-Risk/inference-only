"""Regenerate both diagrams of the protected Qwen3-8B card with Python 3."""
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

    items = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="865" '
             'viewBox="0 0 1200 865" role="img" aria-labelledby="title desc">',
             '<title id="title">Qwen3-8B W8 on four protected dies</title>',
             '<desc id="desc">Four dies split each layer and score separate vocabulary ranges. '
             'Each verifies weight and embedding pages and checks K/V history against local '
             'commitments. The package derives session keys, compares peer digests before '
             'gather and releases a token only if all four predictions match. The simulator '
             'models memory and supplies test secrets at the secure-store interface.</desc>']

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

    rect(0, 0, 1200, 865, bg)
    label(24, 42, "Qwen3-8B W8  /  Protected four-die card", 30, text, True, "start")
    label(1176, 40, "Four dies split each of 36 layers   ·   4,096 positions", 18, dim, False, "end")
    rect(24, 68, 1152, 82, service, border)
    label(48, 101, "Application", 20, text, True, "start")
    label(48, 129, "APPEND  /  STEP  /  CLEAR", 17, dim, False, "start")
    label(600, 101, "Fixed token controller", 22, ink, True)
    label(600, 129, "Checks a time-limited model grant", 18)
    label(1152, 101, "One greedy token", 20, text, True, "end")
    label(1152, 129, "All four predictions must agree", 17, dim, False, "end")
    for x in (312, 810):
        items.append(f'<path d="M{x} 110h78m-9 -7l9 7 -9 7" fill="none" stroke="{ink}" stroke-width="2.5"/>')

    rows = 37_984
    for rank in range(4):
        x = 24 + 292 * rank
        mid = x + 138
        first = rows * rank
        vertical(mid, 153, 185, ink)
        rect(x, 188, 276, 226, core, ink)
        label(mid, 222, f"Die {rank}", 23, ink, True)
        label(mid, 253, "128 projection lanes", 19, text, True)
        label(mid, 281, "8 query heads · 2 K/V heads", 17)
        label(mid, 308, "256 KiB buffer per lane", 17)
        rect(x + 16, 327, 244, 71, bg, border, 7)
        label(mid, 355, "Vocabulary rows", 17, ink, True)
        label(mid, 381, f"{first:,}–{first + rows - 1:,}", 17, dim)
        vertical(mid, 417, 451, ink)
        rect(x, 537, 276, 103, model, blue)
        label(mid, 566, "Modeled memory", 18, blue, True)
        label(mid, 594, "128 HBM pseudo-channels", 17)
        label(mid, 620, "385.7 MB of resident weights", 17)

    rect(24, 454, 1152, 56, core, ink)
    fabric = ("Inter-die exchange", "Authenticated rows", "320-byte packets", "4 pipelines each way")
    for j, segment in enumerate(fabric):
        label(172 + 292 * j, 489, segment, 19, ink, True)
    # Each memory path crosses the fabric without connecting to it.
    for rank in range(4):
        x = 38 + 292 * rank
        rect(x - 5, 450, 10, 64, bg, r=0)
        vertical(x, 417, 534, blue)

    rect(24, 663, 1152, 148, service, border)
    items.append(f'<path d="M600 681V793" stroke="{border}" stroke-width="1.6"/>')
    protections = (
        ("Weight and embedding pages", "Each die verifies tags and SHA3-256 digests before use."),
        ("Peer agreement", "All four dies must agree on packet digests before use."),
        ("K/V history", "Each die checks records against its local commitments."),
        ("Package key ladder", "KMAC256 derives session keys for K/V and peer traffic."),
    )
    for i, (name, detail) in enumerate(protections):
        x, y = 48 + 576 * (i % 2), 696 + 63 * (i // 2)
        label(x, y, name, 19, ink, True, "start")
        label(x, y + 25, detail, 17, text, False, "start")
    label(600, 845, "Memory holds encrypted weights and K/V history. The simulator supplies test secrets "
                    "at the package’s secure-store interface.", 17, dim)
    items.append("</svg>")
    return "\n".join(items) + "\n"


if __name__ == "__main__":
    for mode, name in [(False, "card.svg"), (True, "card-dark.svg")]:
        (HERE / name).write_bytes(render(mode).encode("utf-8"))
