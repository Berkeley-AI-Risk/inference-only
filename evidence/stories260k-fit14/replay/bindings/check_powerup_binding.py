#!/usr/bin/env python3
"""Cross-check the emitted ACL2 table against an independent Yosys elaboration.

Usage: python3 check_powerup_binding.py original.vg powerup-netlist.lisp
Requires Yosys on PATH. No project Python modules or fixture files are used.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

PINNED_NET = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
COVERAGE = {
    "stories260k_board": None,
    "stories260k_boundary": None,
    "Gowin_PLL": {"u_pll","u_pll_init"},
    "Gowin_PLL_MOD": {"PLL_inst"},
    "PLL_INIT": {"O_LOCK_s1","state_0_s0","state_1_s0","state_2_s0"},
    "stories260k_service": {"rx","tx","core"},
    "fixed_uart_rx": {"n6_s2","serial_meta_q_s0","serial_sync_q_s0"},
    "fixed_uart_tx": {"busy_q_s2","shift_q_0_s1","uart_tx_d_s"},
}

def require(ok, what):
    if not ok:
        raise ValueError(what)

def read_table(text):
    """Parse this generated file's two top-level ACL2 forms."""
    scanner = re.compile(r'\s*("(?:\\.|[^"\\])*"|[()\']|[^\s()"\']+)')
    tokens = []
    pos = 0
    while pos < len(text.rstrip()):
        match = scanner.match(text, pos)
        require(match is not None, "Invalid Lisp token")
        tokens.append(match[1])
        pos = match.end()
    tokens.reverse()
    def expr():
        t = tokens.pop()
        if t == "(":
            fields = []
            while tokens[-1] != ")":
                fields.append(expr())
            tokens.pop()
            return fields
        if t == "'":
            return ["quote",expr()]
        if t.startswith('"'):
            return json.loads(t)
        return int(t) if t.isdecimal() else t
    require(expr()==["in-package","ACL2"],"Package name")
    tag, name, quoted = expr()
    require(not tokens and [tag,name,quoted[0]]==["defconst","*fit14-powerup-netlist*","quote"],"Expected table constant")
    def alist(items):
        require(all(len(x)==3 and x[1]=="." for x in items),"Malformed dotted alist")
        pairs={x[0]:x[2] for x in items}
        require(len(pairs)==len(items),"Repeated key")
        return pairs
    result = {}
    for module,*cells in quoted[1]:
        require(module not in result,"Repeated module")
        result[module]={}
        for kind,inst,pins,params in cells:
            require(inst not in result[module],"Repeated instance")
            result[module][inst]=[kind,alist(pins),alist(params)]
    return result

def netbits(expr,module):
    """Resolve concatenations, packed ranges and bit selects in Yosys's LSB order."""
    if expr.startswith("{") and expr.endswith("}"):
        return [bit for part in reversed(expr[1:-1].split(",")) for bit in netbits(part,module)]
    match=re.fullmatch(r"(\w+)(?:\[(\d+)(?::(\d+))?\])?",expr)
    require(match and match[1] in module["netnames"],"Unknown fitted net "+expr)
    wire=module["netnames"][match[1]]
    require(not wire.get("upto",0),"Unexpected ascending packed bus")
    bits=wire["bits"]
    if match[2] is None: return bits
    high=int(match[2])-wire.get("offset",0)
    low=high if match[3] is None else int(match[3])-wire.get("offset",0)
    require(0<=low<=high<len(bits),"Invalid slice "+expr)
    return bits[low:high+1]

def same_param(actual,yosys):
    if isinstance(actual,int):
        return re.fullmatch("[01]+",yosys) is not None and actual==int(yosys,2)
    if actual.startswith('"') and actual.endswith('"'):
        return actual[1:-1]==yosys
    match=re.fullmatch(r"(\d+)'b([01xXzZ]+)",actual)
    return match is not None and int(match[1])==len(yosys) and match[2].lower()==yosys

def compare_cell(module,inst,row):
    kind,pins,params=row
    actual=module["cells"][inst]
    require(kind==actual["type"], "Cell type "+inst)
    require(set(pins)==set(actual["connections"]),"Pin names "+inst)
    require(set(params)==set(actual["parameters"]),"Parameter names "+inst)
    for name,value in pins.items():
        require(netbits(value,module)==actual["connections"][name],"Connection "+inst+"."+name)
    for name,value in params.items():
        require(same_param(value,actual["parameters"][name]),"Parameter "+inst+"."+name)

def reject(module,inst,row):
    try:
        compare_cell(module,inst,row)
    except ValueError:
        return
    raise ValueError("Missed altered field of "+inst)

def audit(fitted,table):
    require(set(table)==set(COVERAGE),"Module coverage")
    kinds=pins=params=0
    for name,expected in COVERAGE.items():
        module=fitted[name]
        cells=table[name]
        require(set(cells)==(set(module["cells"]) if expected is None else expected),"Coverage in "+name)
        for inst,row in cells.items():
            compare_cell(module,inst,row)
            kind,connections,parameters=row
            reject(module,inst,["OBUF" if kind!="OBUF" else "IBUF",connections,parameters])
            kinds+=1
            for pin,value in connections.items():
                # Use a different real net in this module. This tests actual bit
                # bindings, including a single wrong pad or flipped clock path.
                original=netbits(value,module)
                other=next(w for w in module["netnames"] if w.isidentifier() and netbits(w,module)!=original)
                reject(module,inst,[kind,dict(connections,**{pin:other}),parameters])
                pins+=1
            for param,value in parameters.items():
                other=1^value if isinstance(value,int) else 0
                reject(module,inst,[kind,connections,dict(parameters,**{param:other})])
                params+=1
    print(f"Yosys matched all {kinds} cell kinds, {pins} connections and {params} fitted parameters.")
    print(f"All {kinds+pins+params} independently altered fields were rejected against the unmodified elaboration.")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("netlist",type=Path)
    p.add_argument("table",type=Path)
    args=p.parse_args()
    require(hashlib.sha256(args.netlist.read_bytes()).hexdigest()==PINNED_NET,"Netlist digest")
    table=read_table(args.table.read_text())
    with tempfile.TemporaryDirectory(prefix="fit14-yosys-") as tmp:
        scratch=Path(tmp)
        shutil.copyfile(args.netlist,scratch/"actual.v")
        subprocess.run(["yosys","-Q","-q","-p","read_verilog actual.v; hierarchy -top stories260k_board; write_json actual.json"],cwd=scratch,check=True)
        actual=json.loads((scratch/"actual.json").read_text())["modules"]
    audit(actual,table)
if __name__=="__main__":
    main()
