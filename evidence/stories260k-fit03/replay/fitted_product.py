"""Extract fit03's branch of the sampler that updates the high product."""
import argparse
import hashlib
from pathlib import Path
import re
import runpy

from exp_mapped import lisp
from mapped_luts import flatten


HERE = Path(__file__).resolve().parent
GOWIN = runpy.run_path(str(HERE.parents[1] / "stories260k-fit14/replay/prepare-hardware.py"))
module_body = GOWIN["module_body"]

NETLIST = "aaf25d2b1725743742035d20daa80d8540b840515b7a71cf379322cffbbfc25f"
PRIMITIVES = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"


def authenticate(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"wrong SHA-256 digest for {path}")
    return data.decode("latin-1")


def extract(netlist, primitives):
    source = authenticate(netlist, NETLIST)
    vendor = authenticate(primitives, PRIMITIVES)
    alu = module_body(vendor, "ALU")
    if not all(s in alu for s in ("parameter ADD = 0;", "assign SUM = S ^ CIN;",
                                    "assign COUT = S? CIN : C;", "S = I0 ^ I1;", "C = I0;")):
        raise ValueError("unknown Gowin ALU add primitive")
    register = module_body(vendor, "DFFRE")
    if not all(s in register for s in ("always @(posedge CLK)", "if (RESET)",
                                        "Q_reg <= 1'b0;", "else if (CE)", "Q_reg <= D;")):
        raise ValueError("unknown Gowin DFFRE clock transition")
    modules, gates, flops = flatten(source, "stories260k_sampler", muxes=True)
    module = modules["stories260k_sampler"]
    body = module_body(source, module.name)
    for kind, name, pins, _ in module.cells:
        if kind == "ALU" and name.startswith("product_step_"):
            if (f"defparam {name}.ALU_MODE=0;" not in body or pins.get("I3") != "VCC"
                    or set(pins) != {"SUM", "COUT", "I0", "I1", "I3", "CIN"}):
                raise ValueError(f"unexpected instantiated ALU at {name}")
            # In ADD mode these are parity and majority for pin order I0 I1 CIN.
            for output, table in (("SUM", 0x96), ("COUT", 0xe8)):
                net = pins[output]
                if net in gates or net in flops:
                    raise ValueError(f"multiple drivers of {net}")
                gates[net] = table, [pins[pin] for pin in ("I0", "I1", "CIN")]
    outputs = []
    controls = set()
    for bit in range(40):
        kind, pins = flops[f"target_work[{bit}]"]
        if kind != "DFFRE" or pins["CLK"] != "core_clk":
            raise ValueError(f"wrong product state clock on bit {bit}")
        controls.add((pins["CE"], pins["RESET"]))
        outputs.append(pins["D"])
    if len(controls) != 1:
        raise ValueError("product-state bits disagree on their clock enable or reset")
    enable, restart = controls.pop()
    leaves = {f"{name}[{index}]": (name, index)
              for name in ("total", "target_work") for index in range(40)}
    leaves["draw_bits[0]"] = ("random_bit", 0)
    phases = ("phase_0", "phase_1[1]", "phase_1[2]", "phase_3")
    control_leaves = {"service_rst_n": ("reset_n", 0), "opcode[1]": ("op_bit", 0),
                      "n13682_5": ("command_decode", 0)}
    for index, phase in enumerate(phases):
        if phase not in flops:
            raise ValueError(f"expected an actual phase flop at {phase}")
        control_leaves[phase] = ("phase", index)
    registered_inputs = set(leaves)
    used, inputs, rows = set(), [], []

    def visit(net):
        if net in used:
            return
        used.add(net)
        if net in leaves:
            if net in registered_inputs and net not in flops:
                raise ValueError(f"expected an actual flop at {net}")
            inputs.append([net, *leaves[net]])
        else:
            init, pins = gates[net]
            for pin in pins:
                visit(pin)
            rows.append([net, init, *pins])

    for net in outputs:
        visit(net)
    data_rows, data_inputs = rows, inputs
    rows, inputs, used = [], [], set()
    leaves = control_leaves
    module_inputs = {bit for direction, bits in module.ports.values()
                     if direction == "input" for bit in bits}
    if set(control_leaves).difference(phases) - module_inputs:
        raise ValueError("a product control is neither a sampler input nor a phase flop")
    control_outputs = [enable, restart]
    for net in control_outputs:
        visit(net)
    return data_rows, data_inputs, outputs, rows, inputs, control_outputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("netlist", "primitives", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with args.output.open("x") as out:
        print('(in-package "SV")', file=out)
        values = extract(args.netlist, args.primitives)
        names = ("gates", "cuts", "d-pins", "control-gates", "control-cuts", "controls")
        for name, val in zip(names, values):
            print(f"(defconst *ts-product-{name}* '{lisp(val)})", file=out)
