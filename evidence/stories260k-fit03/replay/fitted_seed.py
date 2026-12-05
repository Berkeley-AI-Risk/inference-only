"""Extract the configured seed, live generator, and command controls from fit03."""
import argparse
from pathlib import Path

from fitted_product import NETLIST, PRIMITIVES, authenticate, flatten, lisp, module_body


PHASE = ["phase[0]", "sampler/phase_1[1]", "sampler/phase_1[2]", "phase[3]"]
ROW = [f"sampler/row_0[{i}]" if i != 1 else "row[1]" for i in range(9)]
CRC_CELLS = {"n43_s0", "n44_s0", "n469_s0", "n470_s0",
             "n471_s0", "n472_s0", "n473_s0", "n474_s0"}


def bus(name, width):
    return [f"{name}[{bit}]" for bit in range(width)]


def service_gates(source, vendor, *, include_adders=False):
    alu = module_body(vendor, "ALU")
    if not all(token in alu for token in ("parameter NE = 3;", "assign SUM = S ^ CIN;",
                                          "assign COUT = S? CIN : C;", "NE: begin",
                                          "S = I0 ^ ~I1;", "C = 1'b1;")):
        raise ValueError("unrecognized vendor inequality ALU")
    for kind, pin, value in (("DFFRE", "RESET", 0), ("DFFSE", "SET", 1)):
        if not all(token in module_body(vendor, kind)
                   for token in ("always @(posedge CLK)", f"if ({pin})",
                                 f"Q_reg <= 1'b{value};", "else if (CE)", "Q_reg <= D;")):
            raise ValueError(f"unrecognized synchronous {kind}")
    if "assign O = !I;" not in module_body(vendor, "INV"):
        raise ValueError("unrecognized vendor inverter")
    modules, gates, flops = flatten(source, "stories260k_service", muxes=True)
    service = modules["stories260k_service"]
    service_src = module_body(source, service.name)
    for kind, name, pins, _ in service.cells:
        if kind == "ALU" and name in CRC_CELLS:
            if (f"defparam {name}.ALU_MODE=3;" not in service_src
                    or pins["I3"] != "GND" or pins["COUT"] in gates):
                raise ValueError(f"unrecognized CRC comparator cell {name}")
            # In this mode COUT is (I0 != I1) || CIN.
            gates[pins["COUT"]] = 0xf6, [pins["I0"], pins["I1"], pins["CIN"]]
        if include_adders and kind == "ALU" and name not in CRC_CELLS:
            if (f"defparam {name}.ALU_MODE=0;" not in service_src
                    or "parameter ADD = 0;" not in alu or "S = I0 ^ I1;" not in alu
                    or "C = I0;" not in alu):
                raise ValueError(f"unexpected service ALU mode at {name}")
            for port, table in (("SUM", 0x96), ("COUT", 0xe8)):
                if pins[port] in gates:
                    raise ValueError(f"ambiguous adder output {pins[port]}")
                gates[pins[port]] = table, [pins[k] for k in ("I0", "I1", "CIN")]
        if kind == "INV":
            if pins["O"] in gates:
                raise ValueError(f"ambiguous inverter at {name}")
            gates[pins["O"]] = 1, [pins["I"]]
    rx = modules["fixed_uart_rx"]
    _, _, inv, _ = next(cell for cell in rx.cells if cell[:2] == ("INV", "n6_s2"))
    _, _, rx_ports, _ = next(cell for cell in service.cells if cell[:2] == ("fixed_uart_rx", "rx"))
    gates[rx_ports[inv["O"]]] = 1, [rx_ports[inv["I"]]]
    return service, gates, flops


def register_posts(qbits, flops, gates, *, set_low=False):
    outputs = []
    for bit, q in enumerate(qbits):
        kind, pins = flops[q]
        preset = bit == 0 and set_low
        if kind != ("DFFSE" if preset else "DFFRE") or pins["CLK"] != "core_clk":
            raise ValueError(f"unexpected fitted register {q}")
        reset = pins["SET" if preset else "RESET"]
        inner, after = "when-enabled/" + q, "next/" + q
        gates[inner] = 0xca, [q, pins["D"], pins["CE"]]
        gates[after] = 0xca, [inner, "VCC" if preset else "GND", reset]
        outputs.append(after)
    return outputs


def extract_groups(gates, flops, fields, groups, *, memory_outputs=()):
    leaves = {net: (name, bit) for name, bits in fields for bit, net in enumerate(bits) if net is not None}
    if set(leaves) - set(flops) != {"service_rst_n", *memory_outputs}:
        raise ValueError("a sampled state cut is neither a register nor the qualified reset input")
    rows, inputs, seen = [], [], set()

    def visit(net):
        if net in seen:
            return
        seen.add(net)
        if net in leaves:
            inputs.append([net, *leaves[net]])
        elif net in gates:
            init, pins = gates[net]
            for pin in pins:
                visit(pin)
            rows.append([net, init, *pins])
        else:
            raise ValueError(f"unbound fitted signal {net}")

    for group in groups:
        for net in group:
            visit(net)
    return rows, inputs, groups


def extract(netlist, primitives):
    source = authenticate(netlist, NETLIST)
    vendor = authenticate(primitives, PRIMITIVES)
    service, gates, flops = service_gates(source, vendor)
    fields = [(name, bus(name, width)) for name, width in
              (("rx_index", 5), ("opcode", 8), ("low_byte", 8), ("high_byte", 8),
               ("rx_byte", 8), ("checksum", 8), ("length", 8), ("pending_seed", 128))]
    fields += [(name, [name]) for name in ("rx_valid", "sending", "core_busy", "service_rst_n")]
    fields += [("phase", PHASE), ("row", ROW)]
    stored = [(name, bus("sampler/" + name, 64)) for name in
              ("seed_lo", "seed_hi", "state_lo", "state_hi")]
    fields += stored
    kind, _, tape_pins, _ = next(cell for cell in service.cells if cell[1] == "tape_ram")
    if kind != "SDPX9B" or tape_pins["CLKA"] != "core_clk":
        raise ValueError("unexpected physical tape write port")
    groups = [["n2748_5", "n4146_9", "done_Z", tape_pins["CEA"]]]
    groups += [register_posts(bits, flops, gates, set_low=name in ("seed_lo", "state_lo"))
               for name, bits in stored + [("pending_seed", bus("pending_seed", 128))]]
    return extract_groups(gates, flops, fields, groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("netlist", "primitives", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    values = extract(args.netlist, args.primitives)
    with args.output.open("x") as out:
        print('(in-package "SV")', file=out)
        for name, value in zip(("gates", "cuts", "groups"), values):
            print(f"(defconst *ts-seed-{name}* '{lisp(value)})", file=out)
