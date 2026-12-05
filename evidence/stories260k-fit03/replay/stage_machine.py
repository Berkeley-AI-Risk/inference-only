"""Stage the authenticated fit03 machine for ACL2 VL and SVEX."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess

from fitted_product import GOWIN, NETLIST, PRIMITIVES, authenticate

native_primitives = GOWIN["native_primitives"]


def lisp_path(parts):
    path = json.dumps(parts[-1])
    for name in reversed(parts[:-1]):
        path = "(" + json.dumps(name) + " . " + path + ")"
    return path


def lower_overrides(source):
    """Preserve each vendor override while moving it to its cell instance."""
    count = 0

    def module(match):
        nonlocal count
        values = defaultdict(dict)

        def collect(override):
            nonlocal count
            cell, key, value = override.groups()
            if key in values[cell]:
                raise ValueError(f"duplicate parameter {cell}.{key}")
            values[cell][key] = value
            count += 1
            return ""

        def bind(cell):
            kind, name = cell.groups()
            params = values.pop(name, {})
            overrides = ", ".join(f".{key}({value})" for key, value in params.items())
            return f"  {kind}{' #(' + overrides + ')' if params else ''} {name} ("

        body = re.sub(r"^defparam (\S+?)\s*\.(\w+)=([^;]+);\s*$", collect, match[0], flags=re.M)
        out = re.sub(r"^  (\w+) (\S+)\s+\($", bind, body, flags=re.M)
        if values or "defparam" in out:
            raise ValueError("unbound fitted parameter")
        return out

    lowered = re.sub(r"^module \w+\b.*?^endmodule", module, source, flags=re.M | re.S)
    if count != 20220:
        raise ValueError(f"expected 20,220 fitted overrides; found {count}")
    return lowered


def immutable_fields(modules, name, path=()):
    """Bind memory initializers and the vendor's derived address widths."""
    for instance, cell in modules[name]["cells"].items():
        child = (*path, instance)
        kind = cell["type"]
        params = cell["parameters"]
        if kind in modules:
            yield from immutable_fields(modules, kind, child)
        elif kind == "pROM":
            width = int(params["BIT_WIDTH"], 2)
            if width not in (1, 2, 4, 8, 16, 32):
                raise ValueError(f"unexpected fitted pROM width at {child}")
            yield child + ("awidth",), 15 - width.bit_length()
            words = [int(params.get(f"INIT_RAM_{i:02X}", "0"), 2) for i in range(64)]
            yield child + ("ram_MEM",), sum(word << (256 * i) for i, word in enumerate(words))
        elif kind in ("SDPB", "SDPX9B"):
            widths = ({9: 11, 18: 10, 36: 9} if kind == "SDPX9B"
                      else {1: 14, 2: 13, 4: 12, 8: 11, 16: 10, 32: 9})
            for i in (0, 1):
                width = int(params[f"BIT_WIDTH_{i}"], 2)
                yield child + (f"bit_width_a{i}",), widths[width]
                yield child + (f"bit_width_d{i}",), width


def row_memory_contacts():
    for plane in range(2):
        path = ["sampler", f"rows_rows_0_{plane}_s"]
        for port in ("CEA", "CEB"):
            yield f"row_memory_{plane}_{port}", [*path, port], 0
        for port, first, width in (("ADA", 5, 9), ("ADB", 5, 9), ("DI", 0, 32), ("DO", 0, 32)):
            for bit in range(width):
                yield f"row_memory_{plane}_{port}[{bit}]", [*path, port], first + bit


def probability_rom_contacts():
    for bank in range(8):
        path = ["sampler", f"exp_rom_exp_rom_0_{bank}_s"]
        for port in ("CE", "RESET"):
            yield f"probability_rom_{bank}_{port}", [*path, port], 0
        for port, first, width in (("AD", 2, 12), ("DO", 0, 4)):
            for bit in range(width):
                yield f"probability_rom_{bank}_{port}[{bit}]", [*path, port], first + bit
    for bit in range(31):
        yield f"sampler_mass[{bit}]", ["sampler", "mass"], bit


def sampler_transfer_contacts():
    yield "sampler_store_score", ["sampler", "rows_276"], 0
    yield "sampler_store_mass", ["sampler", "rows_275"], 0
    for bit in range(40):
        yield f"sampler_row_data[{bit}]", ["sampler", "row_data"], bit


def stage(netlist, primitives, work, *, row_memory=False, probability_rom=False, sampler_transfers=False):
    source = authenticate(netlist, NETLIST)
    vendor = authenticate(primitives, PRIMITIVES)
    work.mkdir(parents=True, exist_ok=False)
    (work / "original.v").write_text(source)
    (work / "mapped.v").write_text(lower_overrides(source))
    (work / "native-primitives.sv").write_text(native_primitives(vendor, vendor_mux=True))
    designs = []
    for name in ("original", "mapped"):
        subprocess.run(["yosys", "-Q", "-q", "-p",
                        f"read_verilog {name}.v; hierarchy -top stories260k_board; write_json {name}.json"],
                       cwd=work, check=True)
        designs.append(json.loads((work / f"{name}.json").read_text())["modules"])
    modules, normalized = designs
    if set(modules) != set(normalized):
        raise ValueError("parameter lowering changed the fitted hierarchy")
    for name, original in modules.items():
        adapted = normalized[name]
        if original["ports"] != adapted["ports"] or set(original["cells"]) != set(adapted["cells"]):
            raise ValueError(f"parameter lowering changed the fitted interface of {name}")
        for cell, spec in original["cells"].items():
            if any(spec[key] != adapted["cells"][cell][key] for key in ("type", "parameters", "connections")):
                raise ValueError(f"parameter lowering changed the fitted cell {name}.{cell}")
    contacts = [
        ("uart_tx", ["uart_tx_d"], 0), ("reset_n", ["service_rst_n"], 0),
        ("rx_valid", ["rx_valid"], 0), ("core_busy", ["core_busy"], 0),
        ("sending", ["sending"], 0), ("phase[0]", ["phase"], 0),
        ("phase[1]", ["sampler", "phase_1"], 1), ("phase[2]", ["sampler", "phase_1"], 2),
        ("phase[3]", ["phase"], 3),
        ("seed_write", ["n4146_9"], 0), ("commit", ["done_Z"], 0),
        ("cancel_or_reset", ["n2748_5"], 0), ("tape_write", ["n197_10"], 0),
        ("product_enable", ["sampler", "n2810_8"], 0),
        ("product_restart", ["sampler", "n2454_25"], 0),
    ]
    contacts.extend((f"row[{i}]", ["row"] if i == 1 else ["sampler", "row_0"], i)
                    for i in range(9))
    for name, width in (("rx_index", 5), ("opcode", 8), ("length", 8), ("rx_byte", 8),
                        ("checksum", 8), ("low_byte", 8), ("high_byte", 8),
                        ("tape_write_data", 9), ("pending_seed", 128)):
        contacts.extend((f"{name}[{i}]", [name], i) for i in range(width))
    for name, width in (("target_work", 40), ("total", 40), ("draw_bits", 64),
                        ("seed_lo", 64), ("seed_hi", 64), ("state_lo", 64), ("state_hi", 64)):
        contacts.extend((f"{name}[{i}]", ["sampler", name], i) for i in range(width))
    if row_memory:
        contacts.extend(row_memory_contacts())
    if probability_rom:
        contacts.extend(probability_rom_contacts())
    if sampler_transfers:
        contacts.extend(sampler_transfer_contacts())
    fields = list(immutable_fields(modules, "stories260k_service"))
    if len(fields) != 714 or len({path for path, _ in fields}) != len(fields):
        raise ValueError(f"unexpected immutable field inventory: {len(fields)}")
    with (work / "fitted-machine-inputs.lisp").open("x") as book:
        book.write('(in-package "ACL2")\n(defconst *ts-machine-contacts* \'(\n')
        for name, path, bit in contacts:
            book.write(f"  ({json.dumps(name)} {lisp_path(path)} {bit})\n")
        book.write("))\n(defconst *ts-machine-static* '(\n")
        for path, word in fields:
            book.write(f" ({lisp_path(path)} . #x{word:x})\n")
        book.write("))\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("netlist", "primitives", "work"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    stage(args.netlist, args.primitives, args.work.resolve())
