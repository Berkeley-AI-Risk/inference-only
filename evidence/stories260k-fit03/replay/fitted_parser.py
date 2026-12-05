"""Extract fit03 parser, deadline, response discriminator and tape counters."""
import argparse
from pathlib import Path

from fitted_seed import (
    NETLIST, PRIMITIVES, PHASE, ROW, authenticate, bus, extract_groups, lisp,
    register_posts, service_gates,
)


def extract(netlist, primitives):
    source = authenticate(netlist, NETLIST)
    vendor = authenticate(primitives, PRIMITIVES)
    _, gates, flops = service_gates(source, vendor, include_adders=True)
    stored = [(name, bus(name, width)) for name, width in (
        ("rx_index", 5), ("opcode", 8), ("low_byte", 8), ("high_byte", 8),
        ("checksum", 8), ("wait_clocks", 14), ("length", 8), ("cached", 7),
    )]
    # The fitted status has five stored bits. Bits 4 and 5 are zero;
    # the serializer derives bit 2 from bit 3 for the protocol's status codes.
    active_kind_bits = {0, 1, 3, 6, 7}
    kind_bits = [f"response_kind[{bit}]" if bit in active_kind_bits else None for bit in range(8)]
    kind_stored = [bit for bit in kind_bits if bit is not None]
    groups = [["respond"]]
    groups += [register_posts(bits, flops, gates) for _, bits in stored]
    new_kind = iter(register_posts(kind_stored, flops, gates))
    groups.append([next(new_kind) if bit in active_kind_bits else "GND" for bit in range(8)])
    fields = stored + [("rx_byte", bus("rx_byte", 8)), ("phase", PHASE), ("row", ROW)]
    fields += [(name, [name]) for name in ("service_rst_n", "rx_valid", "sending", "core_busy")]
    # Keep the fitted indices even though three bits lack physical flops.
    fields.append(("response_kind", kind_bits))
    return extract_groups(gates, flops, fields, groups)


def write_parser_inputs(netlist, primitives, output):
    values = extract(netlist, primitives)
    with output.open("x") as out:
        print('(in-package "SV")', file=out)
        for name, value in zip(("gates", "cuts", "groups"), values):
            print(f"(defconst *ts-parser-{name}* '{lisp(value)})", file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("netlist", "primitives", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    write_parser_inputs(args.netlist, args.primitives, args.output)
