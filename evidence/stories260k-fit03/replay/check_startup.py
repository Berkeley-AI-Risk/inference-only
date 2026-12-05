"""Bind the sampled image's startup cut to the certified fit14 boundary."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


BASE = Path(__file__).resolve().parents[2] / "stories260k-fit14"
NETLIST = "aaf25d2b1725743742035d20daa80d8540b840515b7a71cf379322cffbbfc25f"
TABLE = "30108fd8fd05c24036102444629f2732c83a9cd35ba783949387aab3a5fdb7cd"


def check(netlist, primitives):
    extract = runpy.run_path(str(BASE / "replay/bindings/extract_powerup.py"))
    audit = runpy.run_path(str(BASE / "replay/bindings/check_powerup_binding.py"))
    vendor = runpy.run_path(str(BASE / "replay/bindings/check_vendor_startup.py"))
    src = extract["verified"](netlist, NETLIST)
    table = audit["read_table"](extract["verified"](BASE / "sources/powerup-netlist.lisp", TABLE))
    lib = extract["verified"](primitives, extract["PRIMITIVES_SHA256"])
    actual = extract["ast"](src)
    # Other consumer connections in the service changed. Only the clock and
    # reset into the core, and clock/reset/output into TX, are in this cut.
    projected = {
        "core": ("core_clk", "service_rst_n"),
        "tx": ("core_clk", "n6_6", "uart_tx_d"),
    }
    with tempfile.TemporaryDirectory(prefix="sampled-startup-") as tmp:
        work = Path(tmp)
        shutil.copyfile(netlist, work / "actual.v")
        subprocess.run(
            ["yosys", "-Q", "-q", "-p",
             "read_verilog actual.v; hierarchy -top stories260k_board; write_json actual.json"],
            cwd=work, check=True,
        )
        modules = json.loads((work / "actual.json").read_text())["modules"]
        checked = 0
        for name, cells in table.items():
            module = modules[name]
            if extract["SELECTION"][name] is None and set(module["cells"]) != set(cells):
                raise ValueError(f"changed complete module {name}")
            for instance, (kind, pins, params) in cells.items():
                actual_kind, actual_pins, actual_params = actual[name][instance]
                audit["compare_cell"](module, instance, (actual_kind, actual_pins, actual_params))
                fields = projected.get(instance) if name == "stories260k_service" else None
                if fields:
                    pins = {pin: pins[pin] for pin in fields}
                    actual_pins = {pin: actual_pins[pin] for pin in fields}
                if (actual_kind, actual_pins, actual_params) != (kind, pins, params):
                    raise ValueError(f"changed startup binding {name}.{instance}")
                checked += 1
        print(f"Checked {checked} startup cells against the fit14 table and independent elaboration.")
        regs, *units = vendor["extract"](src, lib)
        vendor["check_transitions"](regs)
        for mutation in (None, "outlut", "gsr", "regclock", "unsettled_clock"):
            vendor["sim"](*units, lib, work, mutation)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("netlist", type=Path)
    parser.add_argument("primitives", type=Path)
    args = parser.parse_args()
    check(args.netlist, args.primitives)
