"""Prepare the exact HDL and include files read by the greedy fit14 ACL2 ancestry."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
NATIVE = runpy.run_path(str(HERE / "prepare-hardware.py"))


def checked_bytes(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return data


def instance_parameters(source):
    """Lower each immediate instance's constant defparams to named overrides."""
    pattern = re.compile(r"^\s*defparam (\w+)\.(\w+)\s*=\s*([^;]+);", re.M)
    instances = {}
    for instance, name, value in pattern.findall(source):
        if not re.fullmatch(r'(?:"[A-Z0-9.]*"|[0-9]+(?:\'[bdh][0-9a-fA-FxXzZ]+)?)', value):
            raise ValueError(f"Nonconstant parameter {instance}.{name}")
        values = instances.setdefault(instance, {})
        if name in values:
            raise ValueError(f"Duplicate override of {instance}.{name}")
        values[name] = value
    result = pattern.sub("", source)
    if not instances or "defparam" in result:
        raise ValueError("Incomplete PLL parameter conversion")
    for instance, values in instances.items():
        options = ", ".join(f".{name}({value})" for name, value in values.items())
        prefix = rf"^(\s*\w+)\s+{re.escape(instance)}\s*\("
        result, count = re.subn(prefix, rf"\1 #({options}) {instance} (", result, flags=re.M)
        if count != 1:
            raise ValueError(f"Unresolved immediate instance {instance}")
    return result


def split_signal(expr):
    """Expand one fitted port expression into bits, most significant first."""
    if expr.startswith("{"):
        return [bit for item in expr[1:-1].split(",") for bit in split_signal(item.strip())]
    vector = re.fullmatch(r"(\w+)\[(\d+):(\d+)\]", expr)
    if vector:
        name, high, low = vector.groups()
        return [f"{name}[{i}]" for i in range(int(high), int(low) - 1, -1)]
    return [expr]


def macro_interfaces(library):
    dff = library.split("module DFFRE (", 1)[1].split("endmodule", 1)[0]
    edge = re.search(r"always @\(posedge CLK\) begin.*?\nend\b", dff, re.S)
    if edge is None or "assign Q = Q_reg;" not in dff:
        raise ValueError("Unexpected DFFRE output binding")
    ports = ", ".join(f"parameter [255:0] INIT_RAM_{i:02X}=0" for i in range(64))
    return (
        'module pROM #(parameter BIT_WIDTH=16,READ_MODE=0,RESET_MODE="SYNC",' + ports
        + ')(input CLK,CE,OCE,RESET,input [13:0] AD,output [31:0] DO); endmodule\n'
        + 'module SDPB #(parameter BIT_WIDTH_0=1,BIT_WIDTH_1=1,READ_MODE=0,'
        + 'RESET_MODE="SYNC",BLK_SEL_0=0,BLK_SEL_1=0)(input CLKA,CLKB,CEA,CEB,OCE,'
        + 'RESET,input [13:0] ADA,ADB,input [31:0] DI,input [2:0] BLKSELA,BLKSELB,'
        + 'output [31:0] DO); endmodule\n'
        + 'module DFFRE(input D,CLK,CE,RESET,output reg Q);\n'
        + edge.group().replace("Q_reg", "Q") + '\nendmodule\n'
    )


def vendor_outputs(vendor):
    def module(name):
        return NATIVE["module_body"](vendor, name)

    def released(name):
        return module(name).replace("GSR.GSRO", "1'b1")

    interface = macro_interfaces(vendor)
    capture = "module DFFRE(" + interface.split("module DFFRE(", 1)[1]
    pll = module("PLL")
    pll_interface = pll.split(";", 1)[0] + ";\n"
    pll_interface += "\n".join(re.findall(r"^(?:input|output|parameter)\b[^;\n]+;", pll, re.M))
    board = [pll_interface + "\nendmodule", released("pROM"), released("SDPB"), released("SDPX9B"), capture]
    return {
        "native-primitives.sv": NATIVE["native_primitives"](vendor, vendor_mux=True),
        "macro-interfaces.sv": interface,
        "board-primitives.sv": "\n".join(board),
        "observer-vendor.sv": module("ALU") + "\n",
        "prom-vendor.sv": released("pROM") + "\n",
        "stride-vendor.sv": released("MULT12X12") + "\n",
        "kv-vendor.sv": released("SDPB") + "\n" + module("ALU") + "\n",
        "scratch-vendor.sv": released("SDPB") + "\n" + module("RAM16SDP4") + "\n",
        "tape-vendor.sv": released("SDPX9B") + "\n" + module("ALU") + "\n",
        "routed-product-vendor.sv": released("MULT27X36") + "\n" + released("MULTALU27X18") + "\n",
    }


def routed_product_wrapper(netlist):
    """Re-create the three probe instances using their original port and parameter order."""
    lines = ["module s14_routed_dsp;", "wire clk, ce;", "wire [26:0] a;", "wire [35:0] b;"]
    devices = [("MULT27X36", "mult_89052_0_s", "lower"),
               ("MULT27X36", "mult_89053_0_s", "upper"),
               ("MULTALU27X18", "w10_product_0_s", "trained")]
    for kind, instance, label in devices:
        cell, = re.findall(rf"^  {kind} {instance} \(\s*(.*?)^\);", netlist, re.M | re.S)
        ports = []
        for name, expression in re.findall(r"\.(\w+)\(([^()]*)\)", cell):
            bits = split_signal(expression.strip())
            if name == "A":
                signal = "a"
            elif name == "B":
                signal = "b[17:0]" if label == "trained" else "b"
            elif name in ("DOUT", "CASO", "SOA"):
                signal = f"{label}_{name.lower()}"
                lines.append(f"wire [{len(bits)-1}:0] {signal};")
            elif name == "CLK" and bits == ["GND", "core_clk"]:
                signal = "{1'b0,clk}"
            elif name == "CE" and len(bits) == 2 and bits[0] == "VCC":
                signal = "{1'b1,ce}"
            elif set(bits) == {"GND"}:
                signal = str(len(bits)) + "'b0"
            else:
                raise ValueError(f"Unexpected fitted port {instance}.{name}")
            ports.append(f".{name}({signal})")
        settings = re.findall(rf"^defparam {instance}\.(\w+)=(.*?);", netlist, re.M)
        parameters = [f".{name}({value})" for name, value in settings]
        lines.append(kind + " #(\n" + ",\n".join(parameters) + "\n) " + label + "(\n" + ",\n".join(ports) + "\n);")
    return "\n".join([*lines, "endmodule", ""])


def pll_source(name, args, manifest):
    """Accept the fitted PLL inputs, or apply fit14's settings to the pinned board example."""
    digest = manifest["external_sources"][name]
    if args.pll_dir is not None:
        return checked_bytes(args.pll_dir / name, digest)
    entry = manifest["board_examples"]["files"][name]
    source = checked_bytes(args.board_examples / entry["path"], entry["sha256"])
    if name == "pll_init.v":
        return source
    text = source.decode().replace("\r\n", "\n")
    settings = [("MULTI_FAC = 16;", "MULTI_FAC = 28;")]
    if name == "gowin_pll_mod.v":
        fields = [("IDIV_SEL", "1", "2"), ("MDIV_SEL", "16", "28"), ("ODIV0_SEL", "2", "26"),
                  ("CLKOUT1_EN", '"TRUE"', '"FALSE"'), ("CLKOUT2_EN", '"TRUE"', '"FALSE"')]
        settings = [(f"PLL_inst.{field} = {old};", f"PLL_inst.{field} = {new};")
                    for field, old, new in fields]
    for old, new in settings:
        if text.count(old) != 1:
            raise ValueError(f"Unexpected PLL parameter in {name}: {old}")
        text = text.replace(old, new)
    source = text.encode()
    if hashlib.sha256(source).hexdigest() != digest:
        raise ValueError(f"Board example settings differ from fit14 for {name}")
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--netlist", type=Path, default=HERE.parent / "netlist/stories260k.vg",
                        help="fit14 synthesis output (default: netlist shipped with the proof)")
    parser.add_argument("--primitives", required=True, type=Path, help="Gowin GW5A prim_sim.v")
    pll = parser.add_mutually_exclusive_group(required=True)
    pll.add_argument("--pll-dir", type=Path, help="directory with three original fit14 PLL/IP files")
    pll.add_argument("--board-examples", type=Path, help="pinned Sipeed TangMega-138K-example checkout")
    parser.add_argument("--output", required=True, type=Path, help="new directory for the 34 checked inputs")
    args = parser.parse_args()
    manifest = json.loads((HERE / "ancestor-hardware.json").read_text())
    pins = manifest["external_sources"]
    netlist = checked_bytes(args.netlist, pins["stories260k.vg"]).decode()
    vendor = checked_bytes(args.primitives, pins["prim_sim.v"]).decode(errors="replace")
    outputs = {name: text.encode() for name, text in vendor_outputs(vendor).items()}
    outputs["mapped.v"] = NATIVE["lower_parameters"](netlist).encode()
    outputs["routed-product-wrap.sv"] = routed_product_wrapper(netlist).encode()
    for name in ("gowin_pll.v", "gowin_pll_mod.v", "pll_init.v"):
        source = pll_source(name, args, manifest)
        outputs[name] = source if name == "pll_init.v" else instance_parameters(source.decode()).encode()
    for name, item in manifest["files"].items():
        if item["source"] == "ancestor-rtl/" + name:
            outputs[name] = checked_bytes(HERE / item["source"], item["sha256"])
    if outputs.keys() != manifest["files"].keys():
        raise ValueError("Generated set of HDL inputs differs from manifest")
    for name, contents in outputs.items():
        if hashlib.sha256(contents).hexdigest() != manifest["files"][name]["sha256"]:
            raise ValueError(f"Reconstructed HDL differs from the proof input {name}")
    args.output.mkdir(parents=True, exist_ok=False)
    for name, contents in outputs.items():
        (args.output / name).write_bytes(contents)
    print(f"Prepared all {len(outputs)} HDL inputs with their accepted SHA-256 digests.")


if __name__ == "__main__":
    main()
