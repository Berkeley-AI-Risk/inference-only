"""Recreate the exact fit14 digital netlist used by ACL2 from two pinned inputs."""
import argparse
import hashlib
from itertools import product
from pathlib import Path
import itertools
import json
import re

HERE = Path(__file__).resolve().parent
NETLIST = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
VENDOR = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"


def module_body(source, name):
    match = re.search(rf"^module {name}\b.*?^endmodule\b", source, re.S | re.M)
    if match is None:
        raise ValueError(f"Missing vendor module {name}")
    return match.group()


def calls(body):
    return [(kind, [pin.strip() for pin in args.split(",")])
            for kind, args in re.findall(r"^\s*(mux2|MUX\d+)\s+\w+\s*\(([^;()]*)\)\s*;", body, re.M)]


def check_vendor_muxes(source):
    udp = re.search(r"^primitive mux2\b.*?endprimitive", source, re.S | re.M).group()
    rows = re.findall(r"^\s*([?01x])\s+([?01x])\s+([?01x])\s*:\s*([01x])\s*;", udp, re.M)
    for a, b, sel in itertools.product("01", repeat=3):
        outputs = {out for x, y, z, out in rows if all(pattern in ("?", bit)
                   for pattern, bit in zip((x, y, z), (a, b, sel)))}
        if outputs != {b if sel == "1" else a}:
            raise ValueError("Vendor UDP differs from a Boolean mux")
    families = ("MUX2", "MUX2_LUT5", "MUX2_LUT6", "MUX2_LUT7", "MUX2_LUT8")
    for kind in families:
        if calls(module_body(source, kind)) != [("mux2" if kind == "MUX2" else "MUX2", ["O", "I0", "I1", "S0"])]:
            raise ValueError(f"Vendor {kind} has different pin ordering")
    tables = {n: calls(module_body(source, f"MUX{n}")) for n in (4, 8, 16)}

    def select(n, input_labels, selector):
        if n == 2:
            return input_labels[selector[0]]
        env = {f"I{i}": label for i, label in enumerate(input_labels)}
        env.update({f"S{i}": bit for i, bit in enumerate(selector)})
        for kind, pins in tables[n]:
            size = int(kind[3:])
            env[pins[0]] = select(size, [env[p] for p in pins[1:1 + size]],
                                  [env[p] for p in pins[1 + size:]])
        return env["O"]
    for width in range(1, 5):
        n = 2 ** width
        outputs = [f"INIT[{i}]" for i in range(n)]
        expected = ["F", *outputs, *[f"I{i}" for i in range(width)]]
        if calls(module_body(source, f"LUT{width}")) != [(f"MUX{n}", expected)]:
            raise ValueError(f"LUT{width} INIT order changed")
        for i in range(n):
            if select(n, outputs, [(i >> k) & 1 for k in range(width)]) != outputs[i]:
                raise ValueError(f"Vendor LUT{width} selects wrong INIT bit at {i}")


def lower_parameters(source):
    parameter = re.compile(r"^defparam (\S+?)\s*\.(\w+)\s*=([^;]+);\s*$", re.M)
    literal = re.compile(r"""(?:\d+|\d+'[bdh][0-9a-fA-FxXzZ]+|"[.A-Z0-9_]+")""")
    count = 0

    def lower_module(module):
        nonlocal count
        body = module[0]
        instances = {}
        for instance, key, value in parameter.findall(body):
            values = instances.setdefault(instance, {})
            if not literal.fullmatch(value) or key in values:
                raise ValueError(f"Invalid override at {instance}.{key}")
            values[key] = value
            count += 1
        body = parameter.sub("", body)
        if "defparam" in body:
            raise ValueError("Unparsed module parameter")

        def bind(match):
            kind, name = match.groups()
            values = instances.pop(name, {})
            overrides = ", ".join(f".{key}({value})" for key, value in values.items())
            options = f" #({overrides})" if values else ""
            return f"  {kind}{options} {name} ("

        body = re.sub(r"^  (\w+) (\S+)\s+\($", bind, body, flags=re.M)
        if instances:
            raise ValueError(f"Unbound instance {next(iter(instances))}")
        return body

    result = re.sub(r"^module \w+\b.*?^endmodule", lower_module, source, flags=re.M | re.S)
    if count != 18258:
        raise ValueError(f"Expected 18258 fitted overrides, found {count}")
    return result


def check_vendor_unknown_mux(vendor):
    """Validate the native UDP on each 0, 1 and X input triple."""
    mux = re.search(r"^primitive mux2\b.*?endprimitive", vendor, re.S | re.M)
    if mux is None:
        raise ValueError("Missing vendor mux2 primitive")
    rows = re.findall(r"^\s*([?01x])\s+([?01x])\s+([?01x])\s*:\s*([01x])\s*;",
                      mux[0], re.M)
    for low, high, select in product("01x", repeat=3):
        matching = {out for *pattern, out in rows
                    if all(wild in ("?", bit) for wild, bit in zip(pattern, (low, high, select)))}
        expected = low if select == "0" or low == high else high if select == "1" else "x"
        if matching != {expected}:
            raise ValueError(f"Unexpected vendor mux output at {(low, high, select)}")


def lut_mux_tree(input_index, address=0):
    if input_index < 0:
        return f"INIT[{address}]"
    high = lut_mux_tree(input_index - 1, address + (1 << input_index))
    low = lut_mux_tree(input_index - 1, address)
    return f"(I{input_index} ? {high} : {low})"


def native_primitives(vendor, vendor_mux=False):
    check_vendor_muxes(vendor)
    if vendor_mux:
        check_vendor_unknown_mux(vendor)
    modules = []
    for width in range(2, 5):
        pins = [f"I{i}" for i in range(width)]
        address = ", ".join(reversed(pins))
        selected = lut_mux_tree(width - 1) if vendor_mux else f"INIT[{{{address}}}]"
        modules.append(f"module LUT{width} #(parameter [{2**width-1}:0] INIT=0)(output F, input "
                       + ", ".join(pins) + f"); assign F={selected}; endmodule")
    for width in (5, 6, 7):
        modules.append(f"module MUX2_LUT{width}(output O,input I0,I1,S0); assign O=S0 ? I1 : I0; endmodule")
    for kind in ("ALU", "VCC", "GND", "INV", "IBUF", "OBUF", "RAM16SDP4", "pROM",
                 "SDPB", "SDPX9B", "MULT12X12", "MULT27X36", "MULTALU27X18"):
        modules.append(module_body(vendor, kind).replace("GSR.GSRO", "1'b1"))

    # VL represents reset and preset by clocked processes. Global configuration
    # reset is released throughout the digital service's qualified history.
    for kind, pin, asynchronous, value in (("DFFRE", "RESET", False, 0), ("DFFSE", "SET", False, 1),
                                           ("DFFCE", "CLEAR", True, 0), ("DFFPE", "PRESET", True, 1)):
        body = module_body(vendor, kind)
        required = ["wire gsrt = GSR.GSRO;", "deassign Q_reg;", "assign Q = Q_reg;",
                    "always @(posedge CLK)", "Q_reg <= D;"]
        if asynchronous:
            required.extend([f"else if({pin})", f"assign Q_reg = 1'b{value};"])
        else:
            required.extend([f"if ({pin})", f"Q_reg <= 1'b{value};"])
        if any(token not in body for token in required):
            raise ValueError(f"Unrecognized vendor register {kind}")
        sensitivity = " or posedge " + pin if asynchronous else ""
        modules.append(f"module {kind} #(parameter INIT=1'b{value})(output reg Q,input D,CLK,CE,{pin}); "
                       f"always @(posedge CLK{sensitivity}) begin if({pin}) Q<=1'b{value}; "
                       "else if(CE) Q<=D; end endmodule")

    pll = module_body(vendor, "PLL")
    declarations = re.findall(r"^(?:input|output|parameter)\b[^;\n]+;", pll, re.M)
    modules.append(pll.split(";", 1)[0] + ";\n" + "\n".join(declarations) + "\nendmodule")
    modules.append("module GSR(input GSRI); endmodule")
    return "\n".join(modules) + "\n"


def checked_input(path, expected):
    contents = path.read_bytes()
    if hashlib.sha256(contents).hexdigest() != expected:
        raise ValueError(f"Input differs from the accepted fit14 digest: {path}")
    return contents.decode("utf-8", errors="replace")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=Path, default=HERE.parent / "netlist/stories260k.vg")
    parser.add_argument("--primitives", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="a new directory for the two ACL2 inputs")
    args = parser.parse_args()
    netlist = checked_input(args.netlist, NETLIST)
    vendor = checked_input(args.primitives, VENDOR)
    outputs = {
        "mapped.v": lower_parameters(netlist).encode(),
        "native-primitives.sv": native_primitives(vendor, vendor_mux=True).encode(),
    }
    manifest = json.loads((HERE / "source-map.json").read_text())
    for name, contents in outputs.items():
        if hashlib.sha256(contents).hexdigest() != manifest["external_inputs"][name]:
            raise ValueError(f"Generated {name} differs from the accepted ACL2 input")
    args.output.mkdir(parents=True, exist_ok=False)
    for name, contents in outputs.items():
        (args.output / name).write_bytes(contents)
    print("Both fitted ACL2 inputs match the accepted SHA-256 digests.")


if __name__ == "__main__":
    main()
