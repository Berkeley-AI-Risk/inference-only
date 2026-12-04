"""Independently inspect fit14's configuration/startup cut. No project imports.

Usage: python3 check.py /path/to/fit14-exact.vg /path/to/prim_sim.v
Writes generated simulation inputs and executables only in a fresh temp directory.
"""
import hashlib
import itertools
import re
import subprocess
import sys
import tempfile
from pathlib import Path

NET = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
LIB = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"

def read_checked(path, digest):
    data = Path(path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest, path
    return data.decode("latin-1")

def unit(src, name, kind="module"):
    result = re.findall(r"^" + kind + r" " + name + r"\b.*?^end" + kind, src, re.S | re.M)
    assert len(result) == 1, (name, len(result))
    return result[0]

def instances(src):
    cells = {}
    for kind, name, raw in re.findall(r"^  (\w+) (\w+) \(\n(.*?)^\);", src, re.S | re.M):
        pins = re.findall(r"\.(\w+)\(([^()]*)\)", raw)
        assert len(pins) == len(dict(pins)) and name not in cells
        cells[name] = (kind, dict(pins))
    return cells

def cell(src, name, kind, **pins):
    actual_kind, actual = instances(src)[name]
    assert kind == actual_kind and all(actual[k] == v for k, v in pins.items()), (name, actual)

def ports(src):
    return re.findall(r"^(input|output) (?:\[.*?\] )?(\w+);$", src, re.M)

def parameters(src):
    return dict(re.findall(r"^defparam (\w+)\.INIT=([^;]+);", src, re.M))

def bit(x):
    return {"1'b0": 0, "1'b1": 1}[x]

def extract(src, vendor):
    board, bound, service, tx, rx, wrapper, pll, init = (
        unit(src, n) for n in ["stories260k_board", "stories260k_boundary", "stories260k_service",
        "fixed_uart_tx", "fixed_uart_rx", "Gowin_PLL", "Gowin_PLL_MOD", "PLL_INIT"])
    assert dict((n,d) for d,n in ports(board)) == dict(clk_50mhz="input",reset_button="input",uart_rx="input",uart_tx="output")
    assert set(instances(board)) == {"clk_50mhz_ibuf","reset_button_ibuf","uart_rx_ibuf","uart_tx_obuf","pll","chip","VCC_cZ","GND_cZ","GSR"}
    for name in ["clk_50mhz","reset_button","uart_rx"]:
        cell(board,name+"_ibuf","IBUF",I=name,O=name+"_d")
    cell(board,"uart_tx_obuf","OBUF",I="uart_tx_d",O="uart_tx")
    cell(board,"GSR","GSR",GSRI="VCC")
    cell(board,"VCC_cZ","VCC",V="VCC")
    cell(board,"GND_cZ","GND",G="GND")
    cell(board,"pll","Gowin_PLL",clk_50mhz_d="clk_50mhz_d",pll_lock="pll_lock",core_clk="core_clk",O_LOCK_3="O_LOCK_3")
    cell(wrapper,"u_pll","Gowin_PLL_MOD",clk_50mhz_d="clk_50mhz_d",pll_lock="pll_lock",core_clk="core_clk")
    cell(wrapper,"u_pll_init","PLL_INIT",O_LOCK_3="O_LOCK_3",pll_lock="pll_lock",clk_50mhz_d="clk_50mhz_d")
    cell(pll,"PLL_inst","PLL",CLKOUT0="core_clk",CLKIN="clk_50mhz_d",LOCK="pll_lock",ENCLK0="VCC",PLLPWD="GND")
    cell(init,"O_LOCK_s1","LUT3",F="O_LOCK_3",I0="state[0]",I1="state[1]",I2="state[2]")
    assert parameters(init)["O_LOCK_s1"] == "8'h7F"
    boundary_pins = dict.fromkeys(["reset_button_d","core_clk","pll_lock","O_LOCK_3","uart_rx_d","uart_tx_d"])
    cell(board,"chip","stories260k_boundary",**{k:k for k in boundary_pins})
    assert {n for _,n in ports(bound)} == set(boundary_pins)
    service_pins = set(["core_clk","service_rst_n","uart_rx_d","uart_tx_d"])
    assert {n for _,n in ports(service)} == service_pins
    cell(bound,"service","stories260k_service",**{k:k for k in service_pins})
    cell(bound,"n9_s2","INV",I="core_clk",O="n9_6")
    cell(bound,"VCC_cZ","VCC",V="VCC")
    cell(bound,"GND_cZ","GND",G="GND")
    regs = {}
    for name,(kind,pins) in instances(bound).items():
        if kind in ["INV","VCC","GND","stories260k_service"]: continue
        assert kind in ["DFFRE","DFFSE","DFFCE"] and pins["CE"] == "VCC"
        regs[pins["Q"]] = (kind,pins,bit(parameters(bound)[name]))
    assert len(regs)==7
    assert set(regs) == {"lock_sync[0]","lock_sync[1]","button_sync[0]","button_sync[1]","button_sync_Z[0]","button_sync_Z[1]","service_rst_n"}
    assert {n for n,(_,p,_) in regs.items() if p["CLK"]=="n9_6"}=={"service_rst_n"}
    assert all(p["CLK"]=="core_clk" for n,(_,p,_) in regs.items() if n!="service_rst_n")
    cell(service,"rx","fixed_uart_rx",core_clk="core_clk",uart_rx_d="uart_rx_d",service_rst_n="service_rst_n",n6_6="n6_6")
    cell(service,"tx","fixed_uart_tx",core_clk="core_clk",n6_6="n6_6",uart_tx_d="uart_tx_d")
    cell(rx,"n6_s2","INV",I="service_rst_n",O="n6_6")
    cell(tx,"busy_q_s2","DFFCE",CLK="core_clk",CLEAR="n6_6",Q="busy_q")
    cell(tx,"shift_q_0_s1","DFFPE",CLK="core_clk",PRESET="n6_6",Q="shift_q[0]")
    cell(tx,"uart_tx_d_s","LUT2",F="uart_tx_d",I0="shift_q[0]",I1="busy_q")
    assert (parameters(tx)["busy_q_s2"],parameters(tx)["shift_q_0_s1"]) == ("1'b0","1'b1")
    assert parameters(tx)["uart_tx_d_s"] == "4'hB"
    assert all(s in unit(vendor,k) for k,s in [("VCC","assign V = 1'b1"),("GND","assign G = 1'b0"),("GSR","assign GSRO = GSRI"),("IBUF","buf IB (O, I);"),("OBUF","buf OB (O, I);"),("INV","assign O = !I;")])
    for kind in ("DFFRE","DFFSE","DFFPE","DFFCE"):
        source = unit(vendor,kind)
        assert all(s in source for s in ["initial Q_reg = INIT;","wire gsrt = GSR.GSRO;","always @(posedge CLK)","assign Q = Q_reg;","assign Q_reg = INIT;"])
    return regs,board,bound,service,rx,tx

def check_transitions(regs):
    names=list(regs)
    reset_index=names.index("service_rst_n")
    start=tuple(regs[n][2] for n in names)
    assert start[reset_index] == 0
    def advance(st,phase,button,lock,cal_gate):
        values=dict(zip(names,st),reset_button_d=button,pll_lock=lock,O_LOCK_3=cal_gate,GND=0,VCC=1)
        out=[]
        for k in names:
            kind,p,_=regs[k]
            key,val={"DFFCE":("CLEAR",0),"DFFSE":("SET",1),"DFFRE":("RESET",0)}[kind]
            active=phase==("fall" if p["CLK"]=="n9_6" else "rise")
            forced=values[p[key]] and (active or kind=="DFFCE")
            out.append(val if forced else values[p["D"]] if active else values[k])
        return tuple(out)
    controls=list(itertools.product(range(2),repeat=3))
    for c in controls: assert advance(start,"fall",*c)==start
    # Compare independent closed equations with ALL binary assignments of the seven fitted registers.
    count=0
    for st,c,phase in itertools.product(itertools.product(range(2),repeat=len(regs)),controls,["fall","rise"]):
        actual=dict(zip(names,advance(st,phase,*c))); old=dict(zip(names,st)); b,l,g=c
        expected=old.copy()
        if phase=="rise": expected.update({"button_sync[0]":b,"button_sync[1]":old["button_sync_Z[0]"],"button_sync_Z[0]":b,"button_sync_Z[1]":old["button_sync_Z[0]"],"lock_sync[0]":int(l and not g),"lock_sync[1]":old["lock_sync[0]"]})
        else: expected.update(service_rst_n=int(old["lock_sync[1]"] and not old["button_sync_Z[1]"]))
        assert actual==expected,(st,c,phase)
        count+=1
    reached={start}
    for n in range(1,4):
        assert {s[reset_index] for s in reached}==({0} if n<=2 else {0,1})
        rising={advance(s,"rise",*c) for s in reached for c in controls}
        assert all(any(advance(s,"rise",*c)[reset_index]==s[reset_index] for c in controls) for s in reached)
        reached={advance(s,"fall",*c) for s in rising for c in controls}
    print("Exhaustive boundary transitions:",count,"; optional first fall preserves INIT; first two rises see reset=0, third may see 1.")

TB="""
module tb;
reg button=0,rx=0,osc=0,edgeclk=1'bx,lock=0,cal=0;
wire tx;
stories260k_board top(.clk_50mhz(osc),.reset_button(button),.uart_rx(rx),.uart_tx(tx));
reg [1:0] b=2'b11,l=2'b00; reg rst=0;
reg [31:0] pattern=32'h3e8b47c1;
integer i;
initial begin
 force top.core_clk=edgeclk; force top.pll_lock=lock; force top.O_LOCK_3=cal;
 #2;
 $display("initial tx=%b reset=%b gsr=%b shift=%b busy=%b async=%b",tx,top.chip.service_rst_n,top.GSR.GSRO,top.chip.service.tx.shift_q[0],top.chip.service.busy_q,top.chip.service.n6_6);
 if (tx!==1'b1 || top.chip.service_rst_n!==0 || top.GSR.GSRO!==1) $fatal(1,"settled configured block");
 #1; edgeclk=0; #1;
 if(top.chip.service_rst_n!==0) $fatal(1,"initial fall after settle");
 for(i=0;i<256;i=i+1) begin
    pattern=pattern*32'd1664525+32'd1013904223;
    {button,rx,lock,cal}=pattern[31:28];
    #1;
    if(top.chip.service_rst_n!==rst) $fatal(1,"setup reset");
    if(!rst && tx!==1'b1) $fatal(1,"idle high while reset");
    edgeclk=1; #1;
    l={l[0],(lock && !cal)}; b={b[0],button};
    if(top.chip.service_rst_n!==rst || top.chip.lock_sync!==l || top.chip.button_sync_Z!==b) $fatal(1,"rise %0d",i);
    {button,rx,lock,cal}=~{button,rx,lock,cal};
    #1; edgeclk=0; #1; rst=(l[1]&&!b[1]);
    if(top.chip.service_rst_n!==rst) $fatal(1,"fall %0d",i);
 end
 $display("PASS vendor-model slice: initial TX, GSR, boundary and distributed UART reset plus 256 rising/falling edges");
 $finish;
end
endmodule
"""
def sim(board,bound,service,rx,tx,vendor,work,mutation=None):
    # Retain whole fitted TX/RX. Keep original service placement statements and
    # signal declarations but omit the parser/core, which cannot enter our cut.
    prefix=service[:re.search(r"^  \w+ \S+ \(\n",service,re.M).start()]
    for label in ["fixed_uart_rx rx","fixed_uart_tx tx"]:
        prefix+=re.search(r"^  "+label+r" \(\n.*?^\);",service,re.S|re.M)[0]+"\n"
    stub_service=prefix+"endmodule\n"
    # The PLL hard macro's outputs and the calibration-gate output are
    # overapproximated by independent binary values driven by the test bench.
    stub_pll="module Gowin_PLL(input clk_50mhz_d, output pll_lock,core_clk,O_LOCK_3); endmodule\n"
    design="\n".join([board,bound,stub_service,rx,tx,stub_pll])
    if mutation=="outlut": design=design.replace("uart_tx_d_s.INIT=4'hB","uart_tx_d_s.INIT=4'h0")
    if mutation=="gsr": design=design.replace(".GSRI(VCC)",".GSRI(GND)")
    if mutation=="regclock":
        design=design.replace(".CLK(n9_6)",".CLK(core_clk)")
    bench=TB
    # A time-zero X->0 drive can race INIT propagation in vendor simulation.
    # Record the observed extra event as a counterexample to a stronger scope.
    if mutation=="unsettled_clock":
        bench=bench.replace("edgeclk=1'bx", "edgeclk=0")
    src=work/"demo.v"
    src.write_text("\n".join([design,bench]+[unit(vendor,k) for k in "GSR IBUF OBUF INV VCC GND DFFRE DFFSE DFFCE DFFPE LUT2 LUT3 LUT4 MUX2 MUX4 MUX8 MUX16 ALU".split()]+[unit(vendor,"mux2","primitive")]))
    out=work/"compiled"
    subprocess.run(["iverilog","-g2012","-s","tb","-o",str(out),str(src)],check=True)
    p=subprocess.run(["vvp",str(out)],capture_output=True,text=True)
    assert (p.returncode != 0) == bool(mutation),(mutation,p.stdout,p.stderr)
    print(mutation or "unmodified",p.stdout.strip())
def main():
    src=read_checked(sys.argv[1],NET); vendor=read_checked(sys.argv[2],LIB)
    regs,*args=extract(src,vendor)
    check_transitions(regs)
    # A mutant setting the qualified reset's initial DFF to one must be caught
    # even if an optional first falling edge could conceal the wrong initial value.
    bad=regs.copy(); k,p,_=bad["service_rst_n"]; bad["service_rst_n"]=(k,p,1)
    try: check_transitions(bad)
    except AssertionError: print("Rejected mutated service_rst_n INIT=1")
    else: raise AssertionError("undetected mutation")
    work=Path(tempfile.mkdtemp(prefix="fit14-startup-sim-"))
    for m in [None,"outlut","gsr","regclock","unsettled_clock"]: sim(*args,vendor,work,m)
if __name__=="__main__": main()
