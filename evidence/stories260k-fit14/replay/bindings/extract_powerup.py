#!/usr/bin/env python3
"""Emit module-local fit14 startup cells from authenticated Gowin inputs."""
import argparse
import hashlib
import re
from pathlib import Path

NETLIST_SHA256 = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
PRIMITIVES_SHA256 = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"
# Whole board and boundary. For the remaining modules select only instances
# that drive, transport or sample the clock, reset, raw RX and TX startup cut.
SELECTION = {
    "stories260k_board": None,
    "stories260k_boundary": None,
    "Gowin_PLL": ("u_pll", "u_pll_init"),
    "Gowin_PLL_MOD": ("PLL_inst",),
    "PLL_INIT": ("O_LOCK_s1", "state_0_s0", "state_1_s0", "state_2_s0"),
    "stories260k_service": ("rx", "tx", "core"),
    "fixed_uart_rx": ("n6_s2", "serial_meta_q_s0", "serial_sync_q_s0"),
    "fixed_uart_tx": ("busy_q_s2", "shift_q_0_s1", "uart_tx_d_s"),
}
# Module-local data remains in fitter order. The two keys compare identity and
# reject silently dropped overrides or alternate drivers if the parser changes.
INPUTS = {
    "stories260k_board": ("clk_50mhz", "reset_button", "uart_rx"),
    "stories260k_boundary": ("reset_button_d", "core_clk", "pll_lock", "O_LOCK_3", "uart_rx_d"),
    "stories260k_service": ("core_clk", "service_rst_n", "uart_rx_d"),
}
MODULE = re.compile(r"^module\s+(\w+)\s*\(.*?^endmodule\b", re.M | re.S)
INSTANCE = re.compile(r"^  (\w+) (\S+)[ \t]+\(\s*\n(.*?)^\);", re.M | re.S)
PARAM = re.compile(r"^defparam (\S+)\.(\w+)=([^;]+);", re.M)
PIN = re.compile(r"\.(\w+)\(([^()]*)\)")

def verified(path, sha):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        raise ValueError("SHA-256 mismatch for " + str(path))
    return data.decode("latin-1")

def literal(value):
    if value.isdecimal():
        return int(value)
    number = re.fullmatch(r"(\d+)'([bdh])([\da-fA-F]+)", value)
    if number:
        return int(number[3], {"b": 2, "d": 10, "h": 16}[number[2]])
    # Preserve unspecialized and non-binary PLL configuration literals verbatim.
    return value

def ast(source):
    modules = {}
    interface = {}
    for mod in MODULE.finditer(source):
        name, body = mod[1], mod[0]
        if name not in SELECTION:
            continue
        if name in modules:
            raise ValueError("Ambiguous module " + name)
        wanted = SELECTION[name]
        param = {}
        for inst, key, value in PARAM.findall(body):
            if wanted is None or inst in wanted:
                pairs = param.setdefault(inst, {})
                if key in pairs:
                    raise ValueError("Duplicate parameter " + inst + "." + key)
                pairs[key] = literal(value)
        rows = {}
        for kind, inst, raw in INSTANCE.findall(body):
            if wanted is not None and inst not in wanted:
                continue
            conns = dict(PIN.findall(raw))
            if inst in rows or len(conns) != len(PIN.findall(raw)) or PIN.sub("", raw).strip(" ,\n\r\t"):
                raise ValueError("Ambiguous cell or ports " + name + "." + inst)
            rows[inst] = (kind, conns, param.pop(inst, {}))
        if param or (wanted is not None and set(wanted) != set(rows)):
            raise ValueError("Missing cells or unbound parameter in " + name)
        modules[name] = rows
        interface[name] = tuple(re.findall(r"^input (?:\[[^\]]+\] )?(\w+);", body, re.M))
    if set(modules) != set(SELECTION):
        raise ValueError("Missing startup module")
    for name, expected in INPUTS.items():
        if interface[name] != expected:
            raise ValueError("Unexpected input interface for " + name)
    return modules

def string(s):
    return '"' + s.replace('\\','\\\\').replace('"','\\"') + '"'

def pairs(a):
    return "(" + " ".join("(" + string(k) + " . " + (str(v) if isinstance(v,int) else string(v)) + ")" for k,v in a.items()) + ")"

def render(modules):
    lines = ['(in-package "ACL2")',"(defconst *fit14-powerup-netlist*", "  '("]
    for name in SELECTION:
        lines.append("    (" + string(name))
        for inst, (kind, pins, params) in modules[name].items():
            lines.append("      (" + string(kind) + " " + string(inst) + " " + pairs(pins) + " " + pairs(params) + ")")
        lines.append("    )")
    return "\n".join(lines + ["  ))", ""])

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("netlist",type=Path)
    p.add_argument("primitives",type=Path)
    p.add_argument("output",type=Path)
    args = p.parse_args()
    source = verified(args.netlist,NETLIST_SHA256)
    verified(args.primitives,PRIMITIVES_SHA256)
    modules = ast(source)
    args.output.write_text(render(modules),encoding="ascii")
    print(str(sum(map(len,modules.values())))+" cells in "+str(len(modules))+" fitted modules")
if __name__ == "__main__":
    main()
