"""Check the guarded G50 inventory offline. Optionally replay the pinned Gowin export."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
RELEASE = HERE.parents[1] / "demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded"
PINS = {
    "shared_product.fs": "0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f",
    "shared_product.vo": "3eb326c38c390e5107f2d06d83746da0b258105c9106f9ac11a0423fccb9b64f",
}
ROLES = {"fixed_add": "sha_add", "u_score_lane": "score", "u_value_lane": "value",
         "rmsnorm": "rms", "elementwise": "elementwise", "g_tile": "projection",
         "u_scale_low": "scale_low", "u_scale_high": "scale_high",
         "metadata_reader": "metadata", "u_group_stream": "stream", "embedding": "embedding"}
SUPPLIES = {"GND": "0", "VCC": "1"}
OUTPUTS = {"DOUT", "SOA", "CASO"}
PORT_WIDTH = {"A": 27, "B": 18, "C": 48, "D": 26, "SIA": 27, "CASI": 48,
              "DOUT": 48, "SOA": 27, "CASO": 48, "CLK": 2, "CE": 2, "RESET": 2,
              "ADDSUB": 2, "ASEL": 1, "PADDSUB": 1, "ACCSEL": 1, "CASISEL": 1,
              "PSEL": 1, "CSEL": 1}
SMALL_WIDTH = {"A": 12, "B": 12, "DOUT": 24, "CLK": 2, "CE": 2, "RESET": 2}
# The exporter uses one instance header and one named port per line.
HEADER = re.compile(r"^(\w+) +(\S+) +\($")
PORT = re.compile(r"^\s*\.(\w+)\((.*)\),?$")
PARAM = re.compile(r"^defparam +(\S+) +\.(\w+)\s*=\s*([^;]+);$")
# A bracket inside an escaped identifier is part of its name, not a subscript.
TOKEN = re.compile(r"(\\\S+|[A-Za-z_]\w*)\s*(?:\[(\d+)(?::(\d+))?\])?")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def expand(expr):
    """Expand MSB-first named connections into (wire, bit number or None)."""
    if expr.startswith("{") and expr.endswith("}"):
        expr = expr[1:-1]
    for item in expr.split(","):
        match = TOKEN.fullmatch(item.strip())
        check(match, f"Unsupported connection {item!r}")
        wire, top, bottom = match.groups()
        if top is None:
            yield wire, None
        else:
            high, low = int(top), int(bottom or top)
            check(high >= low, "Unexpected range order")
            for bit in range(high, low - 1, -1):
                yield wire, bit


def read_dsps(net):
    dsps, params, cells = {}, defaultdict(dict), Counter()
    with net.open(encoding="latin1") as f:
        for line in f:
            header = HEADER.match(line)
            if header:
                cell, name = header.groups()
                cells[cell] += 1
                if cell.startswith("MULT"):
                    check(name not in dsps, "Duplicate instance")
                    check(cell in ("MULT12X12", "MULTALU27X18"), cell)
                    pins = {}
                    for line in f:
                        if line.strip() == ");":
                            break
                        match = PORT.match(line)
                        check(match, f"Bad port on {name}")
                        key, expr = match.groups()
                        check(key not in pins, "Duplicate port")
                        pins[key] = list(expand(expr))
                    widths = SMALL_WIDTH if cell == "MULT12X12" else PORT_WIDTH
                    check({k: len(v) for k, v in pins.items()} == widths, f"Width mismatch {name}")
                    dsps[name] = (cell, pins)
            elif line.lstrip().startswith("MULT"):
                raise ValueError("Missed primitive")
            elif line.startswith("defparam "):
                match = PARAM.match(line)
                if match and match[1] in dsps:
                    _, key, value = match.groups()
                    p = params[match[1]]
                    check(key not in p, "Duplicate parameter")
                    p[key] = value.strip('"')
    check(len(dsps) == 102 and cells["MULT12X12"] == 3, "DSP count")
    for name, (cell, _) in dsps.items():
        expected = 13 if cell == "MULT12X12" else 78
        check(len(params[name]) == expected, f"{name}: {len(params[name])} parameters")
    return dsps, params, cells


def output_pin(cell, port):
    if cell.startswith("MULT"):
        return port in OUTPUTS
    if cell.startswith(("LUT", "MUX2_LUT")):
        return port in {"F", "O"}
    if cell.startswith("DFF"):
        return port == "Q"
    if cell.startswith(("RAM", "SDP", "pROM")):
        return port == "DO"
    if cell == "ALU":
        return port in {"SUM", "COUT"}
    if cell == "INV":
        return port == "O"
    raise ValueError(f"Unclassified adjacent cell {cell}.{port}")


def adjacency(net, dsps):
    """Full second scan, retaining only immediate operand drivers and output loads."""
    watched = {bit for _, ports in dsps.values() for key, bus in ports.items()
               if key in OUTPUTS | {"A", "B", "C", "CASI"}
               for bit in bus if bit[0] not in SUPPLIES}
    drivers, uses = {}, defaultdict(list)
    ties = set()
    with net.open(encoding="latin1") as f:
        cell = None
        for line in f:
            if not cell:
                header = HEADER.match(line)
                if header:
                    cell, name = header.groups()
                check(not line.lstrip().startswith("assign "), "Untraced alias")
            elif line.strip() == ");":
                cell = None
            else:
                closed = line.rstrip().endswith("));")
                match = PORT.match(line.rstrip()[:-2] if closed else line)
                check(match, f"Unparsed port {line[:60]}")
                port, expr = match.groups()
                if cell in SUPPLIES and (cell, port, expr) in {
                        ("GND", "G", "GND"), ("VCC", "V", "VCC")}:
                    ties.add(cell)
                for bit in expand(expr) if expr else ():
                    if bit in watched:
                        endpoint = cell, name, port
                        if output_pin(cell, port):
                            check(bit not in drivers, f"Multiple drivers {bit}")
                            drivers[bit] = endpoint
                        else:
                            uses[bit].append(endpoint)
                if closed:
                    cell = None
    check(ties == set(SUPPLIES), "Tie source")
    check(watched == drivers.keys(), f"Missing drivers {len(watched - drivers.keys())}")
    return drivers, uses


def signal_info(bus, drivers):
    signals = [b for b in bus if b[0] not in SUPPLIES]
    if not signals:
        return str(int("".join(SUPPLIES[b[0]] for b in bus), 2))
    counts = Counter(drivers[b][0] for b in set(signals))
    return f"signal {len(signals)}/{len(set(signals))} " + summary(counts)


def summary(counts):
    return " ".join(f"{k}={counts[k]}" for k in sorted(counts))


def label(name, cell):
    role = next(k for token, k in ROLES.items() if token in name)
    if role == "stream":
        role = "layer_stride" if cell == "MULTALU27X18" else "group_stride"
    return role


def profile_id(params):
    return hashlib.sha256(json.dumps(params, sort_keys=True).encode()).hexdigest()[:10]


def inventory(net):
    check(digest(net) == PINS["shared_product.vo"], "Wrong shared_product.vo digest")
    dsps, params, cells = read_dsps(net)
    drivers, uses = adjacency(net, dsps)
    numbers = {name: i for i, name in enumerate(dsps, 1)}
    rows, profiles, links = [], {}, Counter()
    buses, controls = defaultdict(list), {}

    def control(bit):
        if bit[0] in SUPPLIES:
            return SUPPLIES[bit[0]]
        if bit[0] == "core_clk":
            return "core_clk"
        return controls.setdefault(bit, f"net{len(controls)+1}")

    for name, (cell, pins) in dsps.items():
        p = params[name]
        for key in ("D", "SIA", "ADDSUB", "ASEL", "PSEL", "ACCSEL", "PADDSUB"):
            check(all(b[0] == "GND" for b in pins.get(key, [])), "Unexpected auxiliary input")
        profile = profile_id(p)
        check(profiles.setdefault(profile, p) == p, "Profile hash collision")
        role = label(name, cell)
        active = []
        for key, value in sorted(p.items()):
            if key.endswith("_CLK") and value != "BYPASS":
                reg = key[:-4]
                selections = []
                for field in ("CLK", "CE", "RESET"):
                    selected = p[reg + "_" + field]
                    index = int(selected.removeprefix(field))
                    bit = pins[field][-1-index]
                    selections.append(selected + "=" + control(bit))
                active.append(reg + "(" + ",".join(selections) + ")")
        row = dict(id=str(numbers[name]), instance=name.lstrip("\\"), cell=cell, role=role,
                   parameters=profile, registered=" ".join(active) or "bypass")
        row["CSEL"] = control(pins["CSEL"][0]) if "CSEL" in pins else "-"
        for key in ("A", "B", "C", "CASI"):
            row[key] = signal_info(pins[key], drivers) if key in pins else "-"
            if key in {"A", "B"} and row[key].startswith("signal"):
                buses[tuple(pins[key])].append(f"{numbers[name]}.{key}")
        other_dsp = Counter()
        for key in sorted(OUTPUTS):
            bus = pins.get(key, [])
            loads = Counter()
            for bit in bus:
                for kind, target, pin in uses[bit]:
                    loads[kind + "." + pin] += 1
                    if target in numbers:
                        other_dsp[f"{key}->{numbers[target]}.{pin}"] += 1
                        links[key + "->" + pin] += 1
            row[key] = (f"{sum(bool(uses[b]) for b in bus)}/{len(bus)} " +
                        summary(loads)).strip() if bus else "-"
        row["DSP_links"] = summary(other_dsp)
        rows.append(row)
    both = sum(r["A"].startswith("signal") and r["B"].startswith("signal") for r in rows)
    return rows, dict(sha256=PINS, instances=len(rows), signal_on_both=both,
                      at_least_one_tie=len(rows)-both, roles=Counter(r["role"] for r in rows),
                      identical_signal_buses=[ids for ids in buses.values() if len(ids) > 1],
                      primitive_counts=cells, dsp_pin_links=links, parameters=profiles)


def check_tables(rows, details):
    release = json.loads((RELEASE / "RELEASE.json").read_bytes())
    image = RELEASE / "project/impl/pnr/shared_product.fs"
    check(details["sha256"] == PINS, "Input hashes changed")
    check(release["image"]["sha256"] == digest(image) == PINS["shared_product.fs"]
          and release["placement_option"] == 4
          and release["clock_domains"]["inference_clk25"]["MHz"] == 25,
          "Expected the released 25 MHz placement-4 image")
    check(len(rows) == len({r["instance"] for r in rows}) == details["instances"] == 102,
          "Expected 102 distinct instances")
    cells = Counter(r["cell"] for r in rows)
    check(cells == {"MULTALU27X18": 99, "MULT12X12": 3}
          and all(details["primitive_counts"][k] == n for k, n in cells.items()),
          "Primitive totals differ")
    profiles = details["parameters"]
    check(profiles.keys() == {r["parameters"] for r in rows}
          and all(profile_id(p) == k for k, p in profiles.items()), "Parameter profile mismatch")
    roles, links, tied = Counter(), Counter(), {}
    for i, row in enumerate(rows, 1):
        check(row["id"] == str(i) and row["role"] == label(row["instance"], row["cell"]),
              f"Unexpected row number or role at {i}")
        roles[row["role"]] += 1
        for key in ("A", "B"):
            value = row[key]
            if value.isdecimal():
                tied[i, key] = int(value)
            else:
                check(value.startswith("signal "), f"Missing signal or tie at {i}.{key}")
        for link in row["DSP_links"].split():
            src, dst, port, count = re.fullmatch(r"(\w+)->(\d+)\.(\w+)=(\d+)", link).groups()
            check(1 <= int(dst) <= len(rows) and rows[int(dst)-1][port].startswith("signal "),
                  f"Unknown link target at {i}")
            links[f"{src}->{port}"] += int(count)
    check(roles == details["roles"], "Role totals differ")
    check(links == details["dsp_pin_links"], "Inter-primitive link totals differ")
    expected = {(i, "B"): 1 for i in range(1, 73)}
    expected.update({(74, "A"): 7, (74, "B"): 304, (77, "B"): 11432, (79, "B"): 304})
    check(tied == expected and roles["sha_add"] == 72
          and all(r["role"] == "sha_add" for r in rows[:72]), "Unexpected A/B ties")
    count = len({i for i, key in tied})
    check(count == details["at_least_one_tie"] == 75
          and len(rows) - count == details["signal_on_both"] == 27, "A/B totals differ")
    # Only the optional replay can establish equality of the actual wires.
    check(details["identical_signal_buses"] == [
        ["80.B", "81.B", "82.B", "83.B"], ["84.B", "85.B"],
        [f"{i}.A" for i in range(88, 103, 2)]], "Unexpected shared bus groups")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=Path, help="Compare every field to shared_product.vo")
    args = parser.parse_args()
    with (HERE / "inventory.csv").open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    details = json.loads((HERE / "profiles.json").read_bytes())
    check_tables(rows, details)
    print("Checked image and tables: 102 instances, 75 with a tied input, 27 with signals on both.")
    if args.netlist:
        generated, profiles = inventory(args.netlist)
        check(generated == rows, "Regenerated inventory.csv differs")
        check(profiles == details, "Regenerated profiles.json differs")
        print("Pinned netlist replay matched every CSV and JSON field.")
    else:
        print("Netlist replay omitted. Supply --netlist for a wiring check.")


if __name__ == "__main__":
    main()
