#!/usr/bin/env python3
"""Check the released ACL2 bindings against the exact mapped fit14 netlist."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPLAY = HERE.parent
SOURCES = REPLAY.parent / "sources"
NETLIST = REPLAY.parent / "netlist/stories260k.vg"
PREPARE = runpy.run_path(str(REPLAY / "prepare-hardware.py"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def constants(source):
    """Read the generated ACL2 table format without evaluating Lisp."""
    lexer = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|[()\']|[^\s()"\';]+')
    tokens = iter(x for x in lexer.findall(source) if not x.startswith(";"))

    def read(token):
        if token == "(":
            fields = []
            for item in tokens:
                if item == ")":
                    return fields
                fields.append(read(item))
            raise ValueError("Unclosed ACL2 list")
        if token == "'":
            return ["quote", read(next(tokens))]
        if token.startswith('"'):
            return json.loads(token)
        if token.startswith("#x"):
            return int(token[2:], 16)
        return int(token) if token.isdecimal() else token

    result = {}
    for token in tokens:
        form = read(token)
        if form == ["in-package", "ACL2"]:
            continue
        require(len(form) == 3 and form[0] == "defconst" and form[2][0] == "quote",
                "Expected a quoted constant")
        require(form[1] not in result, f"Duplicate constant {form[1]}")
        result[form[1]] = form[2][1]
    return result


def load(filename):
    return constants((SOURCES / filename).read_text())


def path_keys(path):
    if isinstance(path, str):
        return (path,)
    name, dot, tail = path
    require(dot == ".", "Expected a dotted hierarchical path")
    return (name, *path_keys(tail))


def split_net(expr):
    # An escaped identifier can contain brackets. A select follows a space.
    if expr.startswith("\\"):
        match = re.fullmatch(r"\\(\S+)(?:\s+\[(\d+)\])?", expr)
    else:
        match = re.fullmatch(r"(\w+)(?:\[(\d+)\])?", expr)
    require(match, f"Unrecognized net spelling: {expr}")
    return match[1], int(match[2]) if match[2] else None


class Circuit:
    def __init__(self, modules):
        self.modules = modules

    def module(self, path):
        module = self.modules["stories260k_service"]
        for name in path:
            module = self.modules[module["cells"][name]["type"]]
        return module

    def common_bit(self, scope, bit):
        """Resolve wires on a named module port to the parent module."""
        while scope and isinstance(bit, int):
            module = self.module(scope)
            parent = self.module(scope[:-1])["cells"][scope[-1]]
            aliases = []
            for name, port in module["ports"].items():
                if bit in port["bits"]:
                    aliases.append(parent["connections"][name][port["bits"].index(bit)])
            if not aliases:
                break
            require(len(set(aliases)) == 1, f"Conflicting port aliases: {scope}")
            bit, scope = aliases[0], scope[:-1]
        return (scope, bit) if isinstance(bit, int) else ((), bit)

    def lookup(self, path, bit_index=None):
        scope, name = path[:-1], path[-1]
        module = self.modules["stories260k_service"]
        for index, name0 in enumerate(scope):
            cell = module["cells"][name0]
            if cell["type"] not in self.modules:
                require(index == len(scope) - 1, f"Path continues past a primitive: {path}")
                bits = cell["connections"][name]
                require(bit_index is not None or len(bits) == 1, f"Expected a scalar terminal: {path}")
                return self.common_bit(scope[:-1], bits[0 if bit_index is None else bit_index])
            module = self.modules[cell["type"]]
        net = module["netnames"][name]
        bits = net["bits"]
        require(bit_index is not None or len(bits) == 1, f"Expected a scalar net: {path}")
        index = 0 if bit_index is None else bit_index - net.get("offset", 0)
        require(0 <= index < len(bits), f"Bad bit index in {path}: {bit_index}")
        return self.common_bit(scope, bits[index])

    def label(self, name):
        if name == "uart_tx":
            name = "chip/service/uart_tx_d"
        require(name.startswith("chip/service/"), f"Unexpected contact label {name}")
        *scope, signal = name[len("chip/service/"):].split("/")
        wire, index = split_net(signal)
        # Primitive terminals use a final port name with the bit in its label.
        return self.lookup((*scope, wire), index)

    def leaves(self, module_name="stories260k_service", scope=()):
        for name, cell in self.modules[module_name]["cells"].items():
            path = (*scope, name)
            if cell["type"] in self.modules:
                yield from self.leaves(cell["type"], path)
            else:
                yield path, cell

    def pin(self, path, cell, name, index=0):
        return self.common_bit(path[:-1], cell["connections"][name][index])


def elaborate(netlist):
    with tempfile.TemporaryDirectory(prefix="fit14-binding-") as tmp:
        scratch = Path(tmp)
        shutil.copyfile(netlist, scratch / "fitted.v")
        subprocess.run(["yosys", "-Q", "-q", "-p",
                        "read_verilog fitted.v; hierarchy -top stories260k_board; write_json fitted.json"],
                       cwd=scratch, check=True)
        return Circuit(json.loads((scratch / "fitted.json").read_text())["modules"])


def vendor_widths(path):
    text = PREPARE["checked_input"](path, PREPARE["VENDOR"])
    module_body = PREPARE["module_body"]
    prom = module_body(text, "pROM")
    init = re.search(r"reg\s*\[16383:0\]\s*ram_MEM\s*=\s*\{([^}]+)\};", prom)
    require(init and re.findall(r"INIT_RAM_[A-F0-9]{2}", init[1]) ==
            [f"INIT_RAM_{i:02X}" for i in reversed(range(64))], "Unexpected vendor pROM order")
    defaults = re.findall(r"parameter\s+INIT_RAM_([A-F0-9]{2})\s*=\s*256'h0+\s*;", prom)
    require(set(defaults) == {f"{i:02X}" for i in range(64)}, "Unexpected pROM defaults")
    widths = {}
    for kind, selectors in (("pROM", ("dwidth",)), ("SDPB", ("bit_width_d0", "bit_width_d1")),
                            ("SDPX9B", ("bit_width_d0", "bit_width_d1"))):
        body = module_body(text, kind)
        for index, selector in enumerate(selectors):
            param = "BIT_WIDTH" if kind == "pROM" else f"BIT_WIDTH_{index}"
            field = "awidth" if kind == "pROM" else f"bit_width_a{index}"
            require(re.search(rf"integer\s+{selector}\s*=\s*{param}\b", body),
                    f"Unmatched vendor selector: {kind}.{selector}")
            cases = re.search(rf"case\(\s*{selector}\s*\)(.*?)endcase", body, re.S)
            require(cases, f"Unmatched vendor address modes: {kind}.{field}")
            widths[kind, field] = {int(width): int(address) for width, address in
                                   re.findall(rf"(\d+):\s*(?:begin\s*)?{field}\s*=\s*(\d+);", cases[1])}
    return widths


def check_static(circuit, rows, widths):
    actual = {}
    sizes = Counter()
    for path, cell in circuit.leaves():
        kind = cell["type"]
        params = cell["parameters"]
        if kind == "pROM":
            data_width = int(params["BIT_WIDTH"], 2)
            actual[(*path, "awidth")] = widths[kind, "awidth"][data_width]
            actual[(*path, "ram_MEM")] = sum(
                int(params.get(f"INIT_RAM_{i:02X}", "0"), 2) << (256 * i) for i in range(64))
            sizes[kind] += 1
        elif kind in {"SDPB", "SDPX9B"}:
            for port in (0, 1):
                data_width = int(params[f"BIT_WIDTH_{port}"], 2)
                field = f"bit_width_a{port}"
                actual[(*path, field)] = widths[kind, field][data_width]
                actual[(*path, f"bit_width_d{port}")] = data_width
            sizes[kind] += 1
    expected = {}
    for name, dot, value in rows:
        key = path_keys(name)
        require(dot == "." and key not in expected, f"Malformed or duplicate binding {key}")
        expected[key] = value
    require(len(actual) == len(expected) == 690, "Unexpected number of static bindings")
    require(actual.keys() == expected.keys(), f"Static binding paths differ: {actual.keys() ^ expected.keys()}")
    for key, value in actual.items():
        require(value == expected[key], f"Wrong static value at {'/'.join(key)}")
    return {"bindings": len(actual), "primitives": dict(sorted(sizes.items()))}


def qualified_labels(value):
    if isinstance(value, str) and (value.startswith("chip/service/") or value == "uart_tx"):
        yield value
    if isinstance(value, list):
        for item in value:
            yield from qualified_labels(item)


def check_contacts(circuit, native):
    counts = {}
    observed = set()
    for phase in ("pre", "post"):
        rows = native[f"*s14-physical-{phase}-contacts*"]
        labels = set()
        for name, path, index in rows:
            require(name not in labels, f"Repeated {phase} contact: {name}")
            actual = circuit.label(name)
            require(circuit.lookup(path_keys(path), index) == actual,
                    f"Wrong {phase} contact path: {name}")
            labels.add(name)
        counts[phase] = len(labels)
        observed.update(labels)
    require(counts == {"pre": 3379, "post": 1808}, "Unexpected probe counts")
    for filename in ("event-inputs.lisp", "issue-contacts.lisp", "polarity-inputs.lisp"):
        labels = {label for table in load(filename).values() for label in qualified_labels(table)}
        require(labels <= observed, f"Unbound labels in {filename}: {labels - observed}")
        for label in labels:
            circuit.label(label)
        counts[filename] = len(labels)
    polarity = load("polarity-inputs.lisp")
    contacts = dict(polarity["*s14-multiply-polarity-contacts*"])
    for role, width in (("select", 64), ("carry", 1)):
        net, = contacts[role + "-net"]
        pins = contacts[role]
        require(len(set(pins)) == width, f"Unexpected {role} polarity fanout")
        for pin in pins:
            require(circuit.label(pin) == circuit.label(net), f"Wrong {role} polarity alias: {pin}")

    core = circuit.module(("core",))
    gates = {}
    for name, cell in core["cells"].items():
        if cell["type"] == "LUT4":
            gates[circuit.pin(("core", name), cell, "F")] = (name, cell)
    for output, init, *inputs in polarity["*s14-multiply-polarity-gates*"]:
        name, cell = gates[circuit.lookup(("core", output))]
        require(int(cell["parameters"]["INIT"], 2) == init, f"Wrong polarity LUT contents: {name}")
        for index, expr in enumerate(inputs):
            wire, bit = split_net(expr)
            require(circuit.pin(("core", name), cell, f"I{index}") == circuit.lookup(("core", wire), bit),
                    f"Wrong polarity LUT operand: {name}.I{index}")
    return counts


def check_coverage(circuit):
    events = load("event-inputs.lisp")
    lanes = {(row[0], row[1]): row[2:4] for row in events["*s14-native-event-lanes*"]}
    controls = dict(events["*s14-native-event-control*"])
    issues = dict(load("issue-contacts.lisp")["*s14-physical-issue-pins*"])
    known_counts = {"pROM": 169, "SDPB": 87, "SDPX9B": 1, "RAM16SDP4": 22,
                    "MULT27X36": 2, "MULTALU27X18": 1, "MULT12X12": 1}
    leaves = list(circuit.leaves())
    board_primitives = {path for path, cell in circuit.leaves("stories260k_board") if cell["type"] in known_counts}
    service_primitives = {("chip", "service", *path) for path, cell in leaves if cell["type"] in known_counts}
    require(board_primitives == service_primitives, "Fitted board has memory or DSP instances outside the service")
    constants_bits = {
        circuit.pin(path, cell, port): value for path, cell in leaves
        for kind, port, value in (("GND", "G", 0), ("VCC", "V", 1)) if cell["type"] == kind
    }
    constants_bits.update({((), "0"): 0, ((), "1"): 1})
    counts = Counter()
    clock_ports = {
        "pROM": ("CLK",), "SDPB": ("CLKA", "CLKB"), "SDPX9B": ("CLKA", "CLKB"),
        "RAM16SDP4": ("CLK",), "MULT27X36": ("CLK",), "MULTALU27X18": ("CLK",),
    }
    for path, cell in leaves:
        kind = cell["type"]
        if kind not in known_counts:
            continue
        counts[kind] += 1
        name = path[-1]
        scope = "/".join(path)
        params = cell["parameters"]

        def terminal(port, label, index=0):
            require(circuit.pin(path, cell, port, index) == circuit.label(label),
                    f"Unmatched observer connection: {scope}.{port}[{index}]")

        for port in clock_ports.get(kind, ()):
            terminal(port, "chip/service/core_clk")
        if kind in {"pROM", "SDPB", "SDPX9B"}:
            require(constants_bits.get(circuit.pin(path, cell, "OCE")) == 0, f"{scope}.OCE must be tied low")
        if kind == "pROM":
            if name == "rotary_rom":
                bank = (":rotary", 0)
            elif path[:-1] == ("core", "exponential"):
                bank = (":exp", 0)
            else:
                depth = re.fullmatch(r"weight_rom_weight_rom_(\d+)_\d+_s", name)
                require(depth, f"Unclassified ROM: {scope}")
                bank = (":weights", 16384 * int(depth[1]))
            terminal("CE", lanes[bank][0])
        elif kind in {"SDPB", "SDPX9B", "RAM16SDP4"}:
            cache = re.fullmatch(r"([kv]c)_mem_bank\[([01])\]\.plane\[\d+\]\.cell_ram", name)
            bank = (":" + cache[1], 16384 * int(cache[2])) if cache else (":" + name.split("_mem_")[0], 0)
            bank = (":tape", 0) if kind == "SDPX9B" and path == ("tape_ram",) else bank
            read, write = lanes[bank]
            if kind == "RAM16SDP4":
                terminal("WRE", write)
            else:
                terminal("CEA", write)
                terminal("CEB", read)
        elif kind == "MULT12X12":
            require(path == ("core", "n4045_s") and
                    all(v == "BYPASS" for k, v in params.items() if k.endswith("_CLK")),
                    f"Unexpected clocked address multiplier: {scope}")
            b = [constants_bits.get(circuit.pin(path, cell, "B", i)) for i in range(12)]
            require(b == [(172 >> i) & 1 for i in range(12)], f"Unexpected multiplier stride: {scope}")
        else:
            stages = {key for key, value in params.items() if key.endswith("_CLK") and value != "BYPASS"}
            require(stages == {"AREG_CLK", "BREG_CLK"} and
                    all(params[f"{p}_CLK"] == "CLK0" and params[f"{p}_CE"] == "CE0" for p in ("AREG", "BREG")),
                    f"Unexpected multiplier capture: {scope}")
            terminal("CE", controls[":general" if kind == "MULT27X36" else ":trained"][0])
            family = scope[len("core/"):]
            for port in ("A", "B"):
                labels = issues[f"formal/{family}/{port}"]
                require(len(labels) == len(cell["connections"][port]), f"Incomplete {scope}.{port}")
                for index, label in enumerate(labels):
                    terminal(port, label, index)

    require(counts == known_counts, f"Unexpected fitted primitive inventory: {counts}")
    for bank, width in (("max", 48), ("sum", 40)):
        scope = ("core",)
        q = {circuit.lookup((*scope, bank + "_q"), index) for index in range(width)}
        capture = set()
        for path, cell in leaves:
            if path[:-1] == scope and cell["type"].startswith("DFF") and "Q" in cell["connections"]:
                bit = circuit.pin(path, cell, "Q")
                if bit in q:
                    require(circuit.pin(path, cell, "CLK") == circuit.label("chip/service/core_clk"),
                            f"Wrong distributed-memory capture clock: {path}")
                    require(circuit.pin(path, cell, "CE") == circuit.label(lanes[(":" + bank, 0)][0]),
                            f"Wrong distributed-memory capture enable: {path}")
                    require(bit not in capture, f"Duplicate {bank} read capture")
                    capture.add(bit)
        require(capture == q, f"Incomplete distributed-memory read capture: {bank}")
    return dict(sorted(counts.items()))


def classify_cone(circuit, log):
    text = log.read_text()
    require(":FIT14-CONE-AUDIT-PASSED" in text and "******** FAILED ********" not in text,
            "ACL2 dependency audit did not complete")
    state, deps, both, excluded, external = map(int, re.search(
        r"FIT14-CONE (\d+) (\d+) (\d+) (\d+) (\d+)", text).groups())
    require(state == both + excluded and deps == both + external, "Inconsistent dependency totals")
    paths = [
        tuple(json.loads(name) for name in re.findall(r'"(?:\\.|[^"\\])*"', row))
        for row in re.findall(r"^FIT14-EXCLUDED\s+\(([^)]+)\)", text, re.M)
    ]
    require(len(paths) == excluded, "Incomplete ACL2 out-of-cone state listing")
    primitives = {path: cell["type"] for path, cell in circuit.leaves()}
    primitive_keys = Counter()
    remaining = set()
    for path in paths:
        *scope, signal = path
        kind = primitives.get(tuple(scope))
        if kind:
            primitive_keys[kind] += 1
        else:
            require(signal in circuit.module(tuple(scope))["netnames"], f"Unplaced state key: {path}")
            remaining.add("/".join(path))
    return {"state": state, "dependencies": deps, "state_in_cone": both, "state_outside_cone": excluded,
            "nonstate_dependencies": external, "outside_by_primitive_type": dict(sorted(primitive_keys.items())),
            "other_outside_keys_in_netlist": sorted(remaining)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=Path, default=NETLIST)
    parser.add_argument("--primitives", type=Path, help="pinned vendor library for the static binding check")
    parser.add_argument("--cone-log", type=Path, help="ACL2 output from running state-cone.lsp")
    args = parser.parse_args()
    PREPARE["checked_input"](args.netlist, PREPARE["NETLIST"])
    circuit = elaborate(args.netlist)
    native = load("native-machine-inputs.lisp")
    report = {"contacts": check_contacts(circuit, native), "coverage": check_coverage(circuit)}
    if args.primitives:
        report["static"] = check_static(circuit, native["*s14-native-static-paths*"], vendor_widths(args.primitives))
    else:
        report["static"] = "skipped: supply --primitives to check the 690 ROM and width bindings"
    if args.cone_log:
        report["cone"] = classify_cone(circuit, args.cone_log)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
