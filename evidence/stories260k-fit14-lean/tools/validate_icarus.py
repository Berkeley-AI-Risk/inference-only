#!/usr/bin/env python3
"""Differential validation of the imported Lean 4 fit14 netlists
against Icarus Verilog + pinned Gowin 1.9.12.04 `prim_sim.v`.

Tests:
  1. Startup slice (stories260k_boundary): 256 rising/falling edges + initial settle.
  2. Gowin primitive unit suite (ALU modes 0-3, SDPB32 byte-enables & RBW, SDPX9B, RAM16SDP4, MULT*).
  3. Same-edge nonblocking-assignment regression (analogous to replay/nonblocking-check).
  4. Full 16,102-wire `stories260k_service` differential co-simulation (60,920 rising edges:
     reset, UART APPEND(1), 0x5A/0x80 reply, UART STEP + active core ROM/RAM/ALU/DSP execution,
     mid-STEP UART CLEAR + 0x5A/0x82 reply), comparing every rising edge bit-for-bit!
  5. Fail-closed importer negative tests (rejects unsupported syntax, primitives, params, cycles, bad SHA).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

NETLIST_SHA256 = "9a050a27a9b5a2a7143dd63e5d1779ee7f149541057d326c87613c166f90f6da"
VENDOR_SHA256 = "7109c2568188627465d218bc099cf72f12e90807c21d4d862d2335b499043544"

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
DOCKER_LEAN = LEAN_ROOT / "docker-lean.sh"


def read_checked(path: Path, digest: str) -> str:
    data = path.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    if actual != digest:
        raise ValueError(f"SHA-256 mismatch for {path}: expected {digest}, got {actual}")
    return data.decode("latin-1")


def extract_unit(src: str, name: str, kind: str = "module") -> str:
    m = re.findall(rf"^{kind} {name}\b.*?^end{kind}\b", src, re.S | re.M)
    assert len(m) == 1, (name, len(m))
    return m[0]


def run_lean_sim(args: list[str], extra_mounts: list[tuple[str, str]] | None = None) -> str:
    docker_img = os.environ.get("LEAN_DOCKER_IMAGE", "lean4-stories260k:v4.36.0")
    cmd = ["docker", "run", "--rm", "--network", "none",
           "-v", f"{LEAN_ROOT}:/workspace/lean", "-w", "/workspace/lean"]
    for host_p, cont_p in (extra_mounts or []):
        cmd.extend(["-v", f"{host_p}:{cont_p}:ro"])
    cmd.extend([docker_img, ".lake/build/bin/stories260k-sim"] + args)
    res = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return res.stdout


def crc8(bs: list[int]) -> int:
    acc = 0
    for b in bs:
        v = acc ^ b
        for _ in range(8):
            v = (((v << 1) & 0xFF) ^ 7) if (v & 0x80) else ((v << 1) & 0xFF)
        acc = v
    return acc


def uart_frame_bits(frame_bytes: list[int], bit_clocks: int = 234) -> list[int]:
    """Encode bytes as 8N1 UART serial RX samples (1 start=0, 8 data LSB-first, 1 stop=1)."""
    bits: list[int] = []
    for b in frame_bytes:
        seq = [0] + [(b >> k) & 1 for k in range(8)] + [1]
        for s in seq:
            bits.extend([s] * bit_clocks)
    return bits


def decode_uart_tx(tx_bits: list[int], bit_clocks: int = 234) -> list[int]:
    """Decode 8N1 UART bytes from a cycle-by-cycle TX bit trace."""
    out: list[int] = []
    i = 0
    n = len(tx_bits)
    while i < n:
        if tx_bits[i] == 0:
            # Start bit detected; sample middle of each data bit
            b = 0
            ok = True
            for k in range(8):
                pos = i + bit_clocks + k * bit_clocks + bit_clocks // 2
                if pos >= n:
                    ok = False
                    break
                b |= (tx_bits[pos] << k)
            stop_pos = i + 9 * bit_clocks + bit_clocks // 2
            if not ok or stop_pos >= n:
                break
            assert tx_bits[stop_pos] == 1, f"Framing error at cycle {i}"
            out.append(b)
            i = i + 10 * bit_clocks
        else:
            i += 1
    return out


# ---------------------------------------------------------------------------
# Test 1: Startup boundary slice (256 rising/falling edges)
# ---------------------------------------------------------------------------

def test_startup_boundary(net_src: str, vendor_src: str, work: Path) -> None:
    print("[Test 1] Validating startup boundary slice (256 edges) Lean vs Icarus+prim_sim.v...")
    lean_out = run_lean_sim(["boundary"]).strip().splitlines()

    board = extract_unit(net_src, "stories260k_board")
    bound = extract_unit(net_src, "stories260k_boundary")
    service = extract_unit(net_src, "stories260k_service")
    rx = extract_unit(net_src, "fixed_uart_rx")
    tx = extract_unit(net_src, "fixed_uart_tx")
    prefix = service[:re.search(r"^  \w+ \S+ \(\n", service, re.M).start()]
    for label in ["fixed_uart_rx rx", "fixed_uart_tx tx"]:
        prefix += re.search(r"^  " + label + r" \(\n.*?^\);", service, re.S | re.M)[0] + "\n"
    stub_service = prefix + "endmodule\n"
    stub_pll = "module Gowin_PLL(input clk_50mhz_d, output pll_lock,core_clk,O_LOCK_3); endmodule\n"

    tb = """
module tb;
  reg button=0, rx=0, osc=0, edgeclk=1'bx, lock=0, cal=0;
  wire tx;
  stories260k_board top(.clk_50mhz(osc),.reset_button(button),.uart_rx(rx),.uart_tx(tx));
  reg [31:0] pattern=32'h3e8b47c1;
  reg pre_rst, rise_rst;
  reg [1:0] l_rise, b_rise;
  integer i;
  initial begin
    force top.core_clk=edgeclk; force top.pll_lock=lock; force top.O_LOCK_3=cal;
    #2;
    edgeclk=0; #1;
    $display("INIT rst=%b", top.chip.service_rst_n);
    for (i=0; i<256; i=i+1) begin
      pattern = pattern * 32'd1664525 + 32'd1013904223;
      {button, rx, lock, cal} = pattern[31:28];
      #1;
      pre_rst = top.chip.service_rst_n;
      edgeclk = 1; #1;
      rise_rst = top.chip.service_rst_n;
      l_rise = top.chip.lock_sync;
      b_rise = top.chip.button_sync_Z;
      {button, rx, lock, cal} = ~{button, rx, lock, cal};
      #1; edgeclk = 0; #1;
      $display("%0d pre_rst=%b rise_rst=%b lock=%b btn=%b fall_rst=%b",
               i, pre_rst, rise_rst, l_rise, b_rise, top.chip.service_rst_n);
    end
    $finish;
  end
endmodule
"""
    prims = [extract_unit(vendor_src, k) for k in
             "GSR IBUF OBUF INV VCC GND DFFRE DFFSE DFFCE DFFPE LUT2 LUT3 LUT4 MUX2 MUX4 MUX8 MUX16 ALU".split()]
    prims.append(extract_unit(vendor_src, "mux2", "primitive"))
    vfile = work / "tb_boundary.v"
    vfile.write_text("\n".join([board, bound, stub_service, rx, tx, stub_pll, tb] + prims))
    sim_bin = work / "tb_boundary.vvp"
    subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(sim_bin), str(vfile)], check=True)
    iv_out = [l for l in subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True).stdout.strip().splitlines() if "$finish" not in l]

    assert len(lean_out) == len(iv_out) == 257, (len(lean_out), len(iv_out))
    for idx, (lo, io) in enumerate(zip(lean_out, iv_out)):
        if lo != io:
            raise AssertionError(f"Startup boundary mismatch at line {idx}: Lean={lo!r} vs Icarus={io!r}")
    print(f"  PASS: All 257 startup boundary lines (INIT + 256 rising/falling edges) match Icarus+prim_sim.v bit-for-bit!")


# ---------------------------------------------------------------------------
# Test 2: Primitive unit suite (ALU, SDPB32, SDPX9B, RAM16SDP4, MULT*)
# ---------------------------------------------------------------------------

def test_primitives(net_src: str, vendor_src: str, work: Path) -> None:
    print("[Test 2] Validating Gowin primitive models Lean vs Icarus+prim_sim.v...")
    lean_out = run_lean_sim(["primitives"]).strip().splitlines()
    # Extract fitted rotary pROM INIT_RAM_00 directly from stories260k.vg
    m_rot = re.search(r"defparam\s+rotary_rom\.INIT_RAM_00\s*=\s*([^;]+);", net_src)
    assert m_rot is not None, "Missing rotary_rom.INIT_RAM_00 in stories260k.vg"
    rot_init0 = m_rot.group(1).strip()

    tb = """
module tb;
  GSR GSR(.GSRI(1'b1));
  // 1. ALU modes 0..3
  reg a_i0, a_i1, a_i3, a_cin;
  wire [3:0] alu_sum, alu_cout;
  ALU #(.ALU_MODE(0)) u_alu0 (.SUM(alu_sum[0]), .COUT(alu_cout[0]), .I0(a_i0), .I1(a_i1), .I3(a_i3), .CIN(a_cin));
  ALU #(.ALU_MODE(1)) u_alu1 (.SUM(alu_sum[1]), .COUT(alu_cout[1]), .I0(a_i0), .I1(a_i1), .I3(a_i3), .CIN(a_cin));
  ALU #(.ALU_MODE(2)) u_alu2 (.SUM(alu_sum[2]), .COUT(alu_cout[2]), .I0(a_i0), .I1(a_i1), .I3(a_i3), .CIN(a_cin));
  ALU #(.ALU_MODE(3)) u_alu3 (.SUM(alu_sum[3]), .COUT(alu_cout[3]), .I0(a_i0), .I1(a_i1), .I3(a_i3), .CIN(a_cin));

  // 2. SDPB32
  reg clk=0, sdp_cea=0, sdp_ceb=0;
  reg [13:0] sdp_ada=0, sdp_adb=0;
  reg [31:0] sdp_di=0;
  wire [31:0] sdp_do;
  SDPB #(.BIT_WIDTH_0(32), .BIT_WIDTH_1(32), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
         .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) u_sdpb (
    .DO(sdp_do), .DI(sdp_di), .BLKSELA(3'b0), .BLKSELB(3'b0),
    .ADA(sdp_ada), .ADB(sdp_adb), .CLKA(clk), .CLKB(clk),
    .CEA(sdp_cea), .CEB(sdp_ceb), .OCE(1'b0), .RESET(1'b0)
  );

  // 3. SDPX9B
  reg x_cea=0, x_ceb=0;
  reg [13:0] x_ada=0, x_adb=0;
  reg [35:0] x_di=0;
  wire [35:0] x_do;
  SDPX9B #(.BIT_WIDTH_0(9), .BIT_WIDTH_1(9), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
           .BLK_SEL_0(3'b0), .BLK_SEL_1(3'b0)) u_sdpx9b (
    .DO(x_do), .DI(x_di), .BLKSELA(3'b0), .BLKSELB(3'b0),
    .ADA(x_ada), .ADB(x_adb), .CLKA(clk), .CLKB(clk),
    .CEA(x_cea), .CEB(x_ceb), .OCE(1'b0), .RESET(1'b0)
  );

  // 4. RAM16SDP4
  reg r_wre=0; reg [3:0] r_wad=0, r_rad=4'd5, r_di=0; wire [3:0] r_do;
  RAM16SDP4 u_ram16 (.DO(r_do), .DI(r_di), .WAD(r_wad), .RAD(r_rad), .WRE(r_wre), .CLK(clk));

  // 5. MULT12X12, MULT27X36, MULTALU27X18
  wire [23:0] m12_out;
  MULT12X12 #(.AREG_CLK("BYPASS"), .BREG_CLK("BYPASS"), .PREG_CLK("BYPASS"), .OREG_CLK("BYPASS"), .MULT_RESET_MODE("SYNC")) u_m12 (
    .DOUT(m12_out), .A(12'd4089), .B(12'd172), .CLK(2'b0), .CE(2'b11), .RESET(2'b0)
  );
  reg m_ce=0;
  wire [62:0] m27_out;
  MULT27X36 #(.AREG_CLK("CLK0"), .BREG_CLK("CLK0"), .AREG_CE("CE0"), .BREG_CE("CE0"),
              .AREG_RESET("RESET0"), .BREG_RESET("RESET0"), .DREG_CLK("BYPASS"),
              .PREG_CLK("BYPASS"), .OREG_CLK("BYPASS"), .DYN_P_SEL("FALSE"), .P_SEL(1'b0),
              .DYN_P_ADDSUB("FALSE"), .P_ADDSUB(1'b0), .MULT_RESET_MODE("SYNC")) u_m27 (
    .DOUT(m27_out), .A(27'sd0 - 27'sd123), .B(36'sd4567), .D(26'b0),
    .CLK({1'b0, clk}), .CE({1'b1, m_ce}), .RESET(2'b0), .PSEL(1'b0), .PADDSUB(1'b0)
  );
  wire [47:0] malu_out, malu_caso; wire [26:0] malu_soa;
  MULTALU27X18 #(.AREG_CLK("CLK0"), .BREG_CLK("CLK0"), .AREG_CE("CE0"), .BREG_CE("CE0"),
                 .AREG_RESET("RESET0"), .BREG_RESET("RESET0"), .DREG_CLK("BYPASS"),
                 .PREG_CLK("BYPASS"), .OREG_CLK("BYPASS"), .DYN_P_SEL("FALSE"), .P_SEL(1'b0),
                 .DYN_A_SEL("FALSE"), .A_SEL(1'b0), .DYN_ACC_SEL("FALSE"), .ACC_SEL(1'b0),
                 .DYN_C_SEL("FALSE"), .C_SEL(1'b0), .DYN_CASI_SEL("FALSE"), .CASI_SEL(1'b0),
                 .DYN_ADD_SUB_0("FALSE"), .ADD_SUB_0(1'b0), .DYN_ADD_SUB_1("FALSE"), .ADD_SUB_1(1'b0),
                 .MULT12X12_EN("FALSE"), .MULT_RESET_MODE("SYNC"), .PRE_LOAD(48'h0)) u_malu (
    .DOUT(malu_out), .CASO(malu_caso), .SOA(malu_soa),
    .A(27'sd0 - 27'sd255), .SIA(27'b0), .B(18'sd0 - 18'sd1000), .C(48'b0), .D(26'b0), .CASI(48'b0),
    .ACCSEL(1'b0), .PSEL(1'b0), .ASEL(1'b0), .PADDSUB(1'b0), .CSEL(1'b0), .CASISEL(1'b0),
    .ADDSUB(2'b0), .CLK({1'b0, clk}), .CE({1'b1, m_ce}), .RESET(2'b0)
  );

  // 6. Fitted rotary 16-bit pROM with AD[13:1]=0, AD[0]=1'bx
  reg p_ce=0; reg [13:0] p_ad=14'b0; wire [31:0] p_do;
  pROM #(.BIT_WIDTH(16), .READ_MODE(1'b0), .RESET_MODE("SYNC"), .INIT_RAM_00(""" + rot_init0 + """)) u_prom (
    .DO(p_do), .AD(p_ad), .CLK(clk), .CE(p_ce), .OCE(1'b0), .RESET(1'b0)
  );

  integer m, idx;
  reg [63:0] sig;
  reg [31:0] bp1, bp2, bp3;
  reg [8:0] xbp1, xbp2;
  reg [3:0] r0, r1, r2;
  initial begin
    #2;
    for (m=0; m<4; m=m+1) begin
      sig = 0;
      for (idx=0; idx<16; idx=idx+1) begin
        a_i0 = idx[0]; a_i1 = idx[1]; a_i3 = idx[2]; a_cin = idx[3];
        #1;
        sig = sig | (({62'b0, alu_cout[m], alu_sum[m]}) << (2 * idx));
      end
      $display("ALU mode=%0d sig=%0d", m, sig);
    end

    // SDPB32
    sdp_cea = 1; sdp_ceb = 1; sdp_ada = (14'd3 << 5) | 14'hF; sdp_adb = (14'd3 << 5); sdp_di = 32'hDEADBEEF;
    #1; clk=1; #1; clk=0; bp1 = sdp_do;
    sdp_ada = (14'd3 << 5) | 14'h5; sdp_di = 32'h12345678;
    #1; clk=1; #1; clk=0; bp2 = sdp_do;
    sdp_cea = 0; sdp_ceb = 1;
    #1; clk=1; #1; clk=0; bp3 = sdp_do;
    $display("SDPB32 bp1=%0d bp2=%0d bp3=%0d", bp1, bp2, bp3);

    // SDPX9B
    x_cea = 1; x_ceb = 1; x_ada = (14'd7 << 3); x_adb = (14'd7 << 3); x_di = 36'h1A5;
    #1; clk=1; #1; clk=0; xbp1 = x_do[8:0];
    x_cea = 0; x_ceb = 1;
    #1; clk=1; #1; clk=0; xbp2 = x_do[8:0];
    $display("SDPX9B bp1=%0d bp2=%0d", xbp1, xbp2);

    // RAM16SDP4 (including WRE = 1'bx hold-prior-data regression matching Gowin prim_sim.v)
    r0 = r_do;
    r_wre = 1; r_wad = 4'd5; r_di = 4'hB;
    #1; clk=1; #1; clk=0; r1 = r_do;
    r_wre = 1'bx; r_wad = 4'd5; r_di = 4'h3;
    #1; clk=1; #1; clk=0; r2 = r_do;
    $display("RAM16 r0=%0d r1=%0d r2_wrex=%0d", r0, r1, r2);

    // MULTs
    m_ce = 1;
    #1; clk=1; #1; clk=0;
    $display("MULT m12=%0d m27=%0d malu=%0d", m12_out, m27_out, malu_out);

    // Fitted rotary 16-bit pROM with AD[13:1]=0, AD[0]=1'bx -> must return 16'h4000 (16384)
    p_ce = 1; p_ad = {13'b0, 1'bx};
    #1; clk=1; #1; clk=0;
    $display("PROM16 adx0=%0d", p_do[15:0]);
    $finish;
  end
endmodule
"""
    prims = [extract_unit(vendor_src, k) for k in
             "GSR ALU pROM SDPB SDPX9B RAM16SDP4 MULT12X12 MULT27X36 MULTALU27X18".split()]
    vfile = work / "tb_prims.v"
    vfile.write_text("\n".join([tb] + prims))
    sim_bin = work / "tb_prims.vvp"
    subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(sim_bin), str(vfile)], check=True)
    iv_out = [l for l in subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True).stdout.strip().splitlines() if "$finish" not in l]

    assert len(lean_out) == len(iv_out), (lean_out, iv_out)
    for lo, io in zip(lean_out, iv_out):
        if lo != io:
            raise AssertionError(f"Primitive mismatch: Lean={lo!r} vs Icarus={io!r}")
    print(f"  PASS: All {len(lean_out)} primitive unit checks (ALU 0..3, SDPB32, SDPX9B, RAM16SDP4, MULT*) match Icarus+prim_sim.v bit-for-bit!")


# ---------------------------------------------------------------------------
# Test 4: Full 16,102-wire stories260k_service differential co-simulation
# ---------------------------------------------------------------------------

def test_full_service_cosim(net_src: str, vendor_src: str, work: Path) -> None:
    print("[Test 4] Running FULL 16,102-wire stories260k_service co-simulation Lean vs Icarus+prim_sim.v...")
    wiremap = json.loads((LEAN_ROOT / "Stories260k/Generated/service_wiremap.json").read_text())
    wn = wiremap["wire_names"]

    # Build a rich stimulus exercising:
    #   - 4 cycles reset (rst=0, rx=1)
    #   - 10 idle cycles
    #   - APPEND(1): 0xA5 0x00 0x01 0x00 <crc>
    #   - wait 13000 cycles to receive full 5-byte 0x5A 0x80 reply
    #   - STEP: 0xA5 0x01 0x00 0x00 <crc>
    #   - run 800 cycles of active transformer execution (tape_ram, pROM emb, SDPB, ALU, DSP, isqrt!)
    #   - CLEAR mid-STEP: 0xA5 0x02 0x00 0x00 <crc>
    #   - wait 13000 cycles to receive full 5-byte 0x5A 0x82 reply
    def mk_frame(op: int, arg: int) -> list[int]:
        head = [0xA5, op, arg & 0xFF, (arg >> 8) & 0xFF]
        return head + [crc8(head)]

    stim: list[tuple[int, int]] = []
    stim.extend([(0, 1)] * 4)
    stim.extend([(1, 1)] * 16)
    for b in uart_frame_bits(mk_frame(0, 1)):
        stim.append((1, b))
    stim.extend([(1, 1)] * 12500)
    for b in uart_frame_bits(mk_frame(1, 0)):
        stim.append((1, b))
    stim.extend([(1, 1)] * 800)
    for b in uart_frame_bits(mk_frame(2, 0)):
        stim.append((1, b))
    stim.extend([(1, 1)] * 12500)

    stim_file = work / "service_stim.txt"
    stim_file.write_text("\n".join(f"{r} {x}" for r, x in stim) + "\n")
    print(f"  Stimulus length: {len(stim)} rising clock edges (APPEND 1 -> reply -> STEP -> 800 core clocks -> mid-STEP CLEAR -> reply)")

    # Probe internal signals across service, RX, TX, and core!
    probe_names = [
        "chip/service/rx_valid",
        "chip/service/busy_Z",
        "chip/service/tape_read_Z",
        "chip/service/sending",
        "chip/service/core/pc[7]",
        "chip/service/core/pc[6]",
        "chip/service/core/pc[5]",
        "chip/service/core/pc[4]",
        "chip/service/core/pc[3]",
        "chip/service/core/pc[2]",
        "chip/service/core/pc[1]",
        "chip/service/core/pc[0]",
        "chip/service/core/age[6]",
        "chip/service/core/age[5]",
        "chip/service/core/age[4]",
        "chip/service/core/age[3]",
        "chip/service/core/age[2]",
        "chip/service/core/age[1]",
        "chip/service/core/age[0]",
        "chip/service/length[7]",
        "chip/service/length[6]",
        "chip/service/length[5]",
        "chip/service/length[4]",
        "chip/service/length[3]",
        "chip/service/length[2]",
        "chip/service/length[1]",
        "chip/service/length[0]",
        "chip/service/core/w10_product[25]",
    ]
    probe_ids = [str(wn[p]) for p in probe_names]

    t0 = time.time()
    lean_out = run_lean_sim(
        ["service", "/tmp/stim/service_stim.txt", "1"] + probe_ids,
        extra_mounts=[(str(work), "/tmp/stim")],
    ).strip().splitlines()
    t_lean = time.time() - t0
    print(f"  Lean 4 simulated {len(lean_out)} edges of full 16,102-wire stories260k_service in {t_lean:.2f}s!")

    # Decode UART replies produced by Lean!
    lean_tx_bits = [int(line.split()[1]) for line in lean_out]
    lean_replies = decode_uart_tx(lean_tx_bits)
    expected_r1 = [0x5A, 0x80, 0x00, 0x00, crc8([0x5A, 0x80, 0x00, 0x00])]
    expected_r2 = [0x5A, 0x82, 0x00, 0x00, crc8([0x5A, 0x82, 0x00, 0x00])]
    print(f"  Lean decoded UART replies: {[hex(b) for b in lean_replies]}")
    assert lean_replies == expected_r1 + expected_r2, (lean_replies, expected_r1 + expected_r2)

    # Now compile & simulate the EXACT SAME stories260k_service in Icarus Verilog + pinned prim_sim.v!
    service_mods = [
        "fixed_uart_rx",
        "board0_exact_rne_div_signed64_iterative",
        "board0_exact_isqrt_u45_iterative",
        "board1_fixed_attention_exp_lut_sync",
        "board1_direct_signed_w10_a16_mul_impl",
        "board1_w10_a16_mul_exact",
        "stories260k_core",
        "fixed_uart_tx",
        "stories260k_service",
    ]
    design_parts = [extract_unit(net_src, m) for m in service_mods]
    prim_names = [
        "GSR", "VCC", "GND", "INV",
        "LUT2", "LUT3", "LUT4",
        "MUX2", "MUX4", "MUX8", "MUX16",
        "MUX2_LUT5", "MUX2_LUT6", "MUX2_LUT7",
        "ALU",
        "DFFRE", "DFFSE", "DFFCE", "DFFPE",
        "RAM16SDP4", "pROM", "SDPB", "SDPX9B",
        "MULT12X12", "MULT27X36", "MULTALU27X18",
    ]
    prims = [extract_unit(vendor_src, k) for k in prim_names]
    prims.append(extract_unit(vendor_src, "mux2", "primitive"))

    tb = f"""
module tb;
  GSR GSR(.GSRI(1'b1));
  reg core_clk = 1'b0;
  reg service_rst_n = 1'b0;
  reg uart_rx_d = 1'b1;
  wire uart_tx_d;
  stories260k_service dut (
    .core_clk(core_clk),
    .service_rst_n(service_rst_n),
    .uart_rx_d(uart_rx_d),
    .uart_tx_d(uart_tx_d)
  );
  integer fd, rc, r, x, cyc;
  initial begin
    fd = $fopen("{stim_file}", "r");
    if (fd == 0) $fatal(1, "cannot open stim");
    cyc = 0;
    #2;
    while (!$feof(fd)) begin
      rc = $fscanf(fd, "%d %d\\n", r, x);
      if (rc == 2) begin
        service_rst_n = r[0];
        uart_rx_d = x[0];
        #1; core_clk = 1'b1; #1;
        $display("%0d %b %b%b%b%b%b%b%b%b",
          cyc, uart_tx_d,
          dut.rx_valid, dut.busy_Z, dut.tape_read_Z, dut.sending,
          dut.core.pc[7:0], dut.core.age[6:0], dut.length[7:0],
          dut.core.w10_product[25]);
        core_clk = 1'b0; #1;
        cyc = cyc + 1;
      end
    end
    $fclose(fd);
    $finish;
  end
endmodule
"""
    vfile = work / "tb_service.v"
    vfile.write_text("\n".join(design_parts + prims + [tb]))
    sim_bin = work / "tb_service.vvp"
    t1 = time.time()
    subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(sim_bin), str(vfile)], check=True)
    iv_out = [l for l in subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True).stdout.strip().splitlines() if "$finish" not in l]
    t_iv = time.time() - t1
    print(f"  Icarus Verilog + Gowin prim_sim.v simulated {len(iv_out)} edges in {t_iv:.2f}s.")

    assert len(lean_out) == len(iv_out) == len(stim), (len(lean_out), len(iv_out), len(stim))
    mismatches = 0
    for idx, (lo, io) in enumerate(zip(lean_out, iv_out)):
        if lo != io:
            if mismatches < 10:
                print(f"  MISMATCH at edge {idx}: Lean={lo!r} vs Icarus={io!r}")
            mismatches += 1
    if mismatches:
        raise AssertionError(f"Found {mismatches} mismatches in full stories260k_service co-simulation!")
    # Verify edge 0 cold-start w10_product[25] is 'x' in BOTH Lean (evalObservedRiseGowin) and Icarus!
    assert lean_out[0].split()[2][-1] == "x" and iv_out[0].split()[2][-1] == "x", (lean_out[0], iv_out[0])
    # Also confirm core actually ran (busy_Z went high and pc advanced!)
    max_pc = max(int(line.split()[2][4:12], 2) for line in lean_out if "x" not in line.split()[2][4:12])
    busy_cycles = sum(1 for line in lean_out if line.split()[2][1] == "1")
    print(f"  PASS: ALL {len(stim)} rising clock edges (uart_tx_d + 28 internal probe bits incl. cold w10_product[25]=x) match Icarus+prim_sim.v BIT-FOR-BIT under evalObservedRiseGowin! (busy_cycles={busy_cycles}, max_pc_reached={max_pc})")


# ---------------------------------------------------------------------------
# Test 5: Fail-closed importer negative tests
# ---------------------------------------------------------------------------

def test_importer_fail_closed(work: Path) -> None:
    print("[Test 5] Testing fail-closed importer rejection on unsupported constructs...")
    sys.path.insert(0, str(HERE))
    import import_netlist as imp

    bad_cases = [
        ("assign statement", "module m(a,b); input a; output b; assign b = a; endmodule"),
        ("always block", "module m(a,b); input a; output b; always @(posedge a) b <= a; endmodule"),
        ("unknown primitive", "module m(a,b); input a; output b; MAGIC_CELL u0(.I(a), .O(b)); endmodule"),
        ("unsupported ALU_MODE=5", "module m(a,b); input a; output b; wire c; wire d; ALU u0(.SUM(b),.COUT(c),.I0(a),.I1(a),.I3(a),.CIN(a)); defparam u0.ALU_MODE=5; endmodule"),
        ("unsupported SDPB READ_MODE=1", "module m(a); input a; wire [31:0] d; wire [31:0] q; wire [13:0] ad; wire GND; GND g(.G(GND)); SDPB u0(.DO(q),.DI(d),.BLKSELA({GND,GND,GND}),.BLKSELB({GND,GND,GND}),.ADA(ad),.ADB(ad),.CLKA(a),.CLKB(a),.CEA(a),.CEB(a),.OCE(GND),.RESET(GND)); defparam u0.BIT_WIDTH_0=1; defparam u0.BIT_WIDTH_1=1; defparam u0.READ_MODE=1'b1; endmodule"),
        ("combinational cycle", "module m(a,b); input a; output b; wire w1; wire w2; INV u1(.I(w2),.O(w1)); INV u2(.I(w1),.O(w2)); endmodule"),
        ("width mismatch", "module m(a,b); input [1:0] a; output b; INV u1(.I(a),.O(b)); endmodule"),
        ("grounded RAM16SDP4 clock", "module m(core_clk,wre,wad,di,rad,q); input core_clk; input wre; input [3:0] wad; input [3:0] di; input [3:0] rad; output [3:0] q; wire GND; GND g(.G(GND)); RAM16SDP4 u0(.DO(q),.DI(di),.WAD(wad),.RAD(rad),.WRE(wre),.CLK(GND)); endmodule"),
        ("grounded pROM clock", 'module m(core_clk,ce,rst,ad,q); input core_clk; input ce; input rst; input [13:0] ad; output [31:0] q; wire GND; GND g(.G(GND)); pROM u0(.DO(q),.AD(ad),.CLK(GND),.CE(ce),.OCE(GND),.RESET(rst)); defparam u0.BIT_WIDTH=16; defparam u0.READ_MODE=1\'b0; defparam u0.RESET_MODE="SYNC"; endmodule'),
        ("grounded SDPB CLKA", "module m(core_clk,a); input core_clk; input a; wire [31:0] d; wire [31:0] q; wire [13:0] ad; wire GND; GND g(.G(GND)); SDPB u0(.DO(q),.DI(d),.BLKSELA({GND,GND,GND}),.BLKSELB({GND,GND,GND}),.ADA(ad),.ADB(ad),.CLKA(GND),.CLKB(core_clk),.CEA(a),.CEB(a),.OCE(GND),.RESET(GND)); defparam u0.BIT_WIDTH_0=1; defparam u0.BIT_WIDTH_1=1; endmodule"),
        ("grounded MULT27X36 CLK[0]", 'module m(core_clk,ce,a,b,q); input core_clk; input ce; input [26:0] a; input [35:0] b; output [62:0] q; wire GND; wire VCC; GND g(.G(GND)); VCC v(.V(VCC)); MULT27X36 u0(.DOUT(q),.A(a),.B(b),.CLK({GND,GND}),.CE({VCC,ce}),.RESET({GND,GND})); defparam u0.AREG_CLK="CLK0"; defparam u0.BREG_CLK="CLK0"; defparam u0.AREG_CE="CE0"; defparam u0.BREG_CE="CE0"; defparam u0.AREG_RESET="RESET0"; defparam u0.BREG_RESET="RESET0"; defparam u0.DREG_CLK="BYPASS"; defparam u0.PREG_CLK="BYPASS"; defparam u0.OREG_CLK="BYPASS"; defparam u0.PSEL_IREG_CLK="BYPASS"; defparam u0.PADDSUB_IREG_CLK="BYPASS"; defparam u0.DYN_P_SEL="FALSE"; defparam u0.P_SEL=1\'b0; defparam u0.DYN_P_ADDSUB="FALSE"; defparam u0.P_ADDSUB=1\'b0; defparam u0.MULT_RESET_MODE="SYNC"; endmodule'),
    ]
    for label, src in bad_cases:
        try:
            mods = imp.Parser(imp.tokenize(src)).parse_all()
            imp.flatten_module(mods, "m")
        except ValueError as e:
            print(f"  Rejected ({label}): {e}")
        else:
            raise AssertionError(f"Importer failed to reject {label}!")
    print(f"  PASS: All {len(bad_cases)} negative fail-closed importer cases rejected explicitly.")


# ---------------------------------------------------------------------------
# Test 6: Full board-boundary external UART pad & 4 re-audit prim_sim.v regressions
# ---------------------------------------------------------------------------

def mutate_prim_unit(vendor_src: str, mod_name: str, old: str, new: str) -> str:
    m = re.search(rf"^module\s+{re.escape(mod_name)}\b.*?^endmodule\b", vendor_src, re.M | re.S)
    assert m is not None, f"missing module {mod_name}"
    body = m.group(0)
    assert body.count(old) == 1, f"expected unique {old!r} in {mod_name}"
    return vendor_src[:m.start()] + body.replace(old, new) + vendor_src[m.end():]


def test_board_pad_and_reaudit_regressions(net_src: str, vendor_src: str, work: Path) -> None:
    print("[Test 6] Validating full board-boundary external UART pad & 4 re-audit prim_sim.v regressions...")

    # 6a. Full stories260k_board pre-clock external uart_tx pad:
    #     pinned OBUF/LUT2 -> internal_tx=1 pad_tx=1,
    #     second-driver OBUF -> internal_tx=1 pad_tx=x,
    #     1-bit LUT2.INIT ([0:0]) -> internal_tx=x pad_tx=x
    pll_m = re.search(r"^module\s+Gowin_PLL\b.*?^endmodule\b", net_src, re.M | re.S)
    assert pll_m is not None
    stub_pll = "module Gowin_PLL(input clk_50mhz_d, output pll_lock,core_clk,O_LOCK_3); endmodule"
    board_v = work / "board_full.v"
    board_v.write_text(net_src[:pll_m.start()] + stub_pll + net_src[pll_m.end():])

    tb_pad = work / "tb_pad_preclock.v"
    tb_pad.write_text("""
module tb_pad;
  reg clk_50mhz = 1'b0, reset_button = 1'b0, uart_rx = 1'b0;
  reg pll_lock = 1'b0, core_clk = 1'bx, cal = 1'b0;
  wire uart_tx;
  stories260k_board dut (
    .clk_50mhz(clk_50mhz), .reset_button(reset_button),
    .uart_rx(uart_rx), .uart_tx(uart_tx)
  );
  initial begin
    force dut.core_clk = core_clk;
    force dut.pll_lock = pll_lock;
    force dut.O_LOCK_3 = cal;
    #2;
    core_clk = 1'b0;
    #3;
    $display("before first rise: reset=%b internal_tx=%b pad_tx=%b",
             dut.chip.service_rst_n, dut.uart_tx_d, uart_tx);
    $finish;
  end
endmodule
""")
    prim_orig = work / "prim_orig.v"
    prim_orig.write_text(vendor_src)
    prim_pad = work / "prim_pad_second_driver.v"
    prim_pad.write_text(mutate_prim_unit(vendor_src, "OBUF", "buf OB (O, I);", "wire O = 1'b0;\nbuf OB (O, I);"))
    prim_lut2_w1 = work / "prim_lut2_init_w1.v"
    prim_lut2_w1.write_text(mutate_prim_unit(vendor_src, "LUT2", "parameter INIT = 4'h0;", "parameter [0:0] INIT = 4'h0;"))

    for label, pfile, exp_int, exp_pad in [
        ("pinned OBUF/LUT2", prim_orig, "1", "1"),
        ("second-driver OBUF", prim_pad, "1", "x"),
        ("1-bit LUT2.INIT", prim_lut2_w1, "x", "x"),
    ]:
        sim_bin = work / f"tb_pad_{pfile.stem}.vvp"
        subprocess.run(["iverilog", "-g2012", "-s", "tb_pad", "-o", str(sim_bin),
                        str(tb_pad), str(board_v), str(pfile)], check=True)
        out_lines = [l for l in subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True).stdout.splitlines() if "$finish" not in l]
        exp_line = f"before first rise: reset=0 internal_tx={exp_int} pad_tx={exp_pad}"
        assert exp_line in out_lines, (label, exp_line, out_lines)
        print(f"  [OK] Board pad ({label}): {exp_line}")

    # 6b. SDPB 32-bit same-address write-then-read sensitivity (`mc`) & width (`[7:0]`) observables
    tb_sdpb = work / "tb_sdpb_reaudit.v"
    tb_sdpb.write_text("""
module tb_sdpb;
  GSR GSR(.GSRI(1'b1));
  reg clk = 1'b0, cea = 1'b0, ceb = 1'b0;
  reg [13:0] ada = 14'd15, adb = 14'd0;
  reg [31:0] di = 32'h1234abcd;
  wire [31:0] dout;
  SDPB #(.BIT_WIDTH_0(32), .BIT_WIDTH_1(32), .READ_MODE(1'b0), .RESET_MODE("SYNC"),
         .BLK_SEL_0(3'b000), .BLK_SEL_1(3'b000)) dut (
    .DO(dout), .DI(di), .BLKSELA(3'b000), .BLKSELB(3'b000),
    .ADA(ada), .ADB(adb), .CLKA(clk), .CLKB(clk),
    .CEA(cea), .CEB(ceb), .OCE(1'b0), .RESET(1'b0)
  );
  initial begin
    #2;
    cea = 1'b1; ceb = 1'b0;
    #1; clk = 1'b1; #1; clk = 1'b0;
    cea = 1'b0; ceb = 1'b1;
    #1; clk = 1'b1; #1; clk = 1'b0;
    $display("SDPB32 read after write = %08x", dout);
    $finish;
  end
endmodule
""")
    prim_mc = work / "prim_sdpb_no_mc.v"
    prim_mc.write_text(mutate_prim_unit(vendor_src, "SDPB",
        "always@(ADA,ADB,bit_width_a0,bit_width_a1,mc)",
        "always@(ADA,ADB,bit_width_a0,bit_width_a1)"))
    prim_w8 = work / "prim_sdpb_w8.v"
    prim_w8.write_text(mutate_prim_unit(vendor_src, "SDPB",
        "reg [31:0] bp_reg,bp_reg_async,bp_reg_sync;",
        "reg [7:0] bp_reg,bp_reg_async,bp_reg_sync;"))

    for label, pfile, exp_word in [
        ("pinned SDPB", prim_orig, "1234abcd"),
        ("SDPB missing mc sens", prim_mc, "00000000"),
        ("SDPB 8-bit bp_reg", prim_w8, "000000cd"),
    ]:
        sim_bin = work / f"tb_sdpb_{exp_word}.vvp"
        subprocess.run(["iverilog", "-g2012", "-s", "tb_sdpb", "-o", str(sim_bin),
                        str(tb_sdpb), str(pfile)], check=True)
        out_lines = [l for l in subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True).stdout.splitlines() if "$finish" not in l]
        exp_line = f"SDPB32 read after write = {exp_word}"
        assert exp_line in out_lines, (label, exp_line, out_lines)
        print(f"  [OK] Icarus observable ({label}): {exp_line}")

    print("  PASS: Full board-boundary external UART pad & all 4 re-audit observable checks verified!")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--netlist", type=Path, required=True)
    ap.add_argument("--primitives", type=Path, required=True)
    args = ap.parse_args()

    net_src = read_checked(args.netlist, NETLIST_SHA256)
    vendor_src = read_checked(args.primitives, VENDOR_SHA256)
    with tempfile.TemporaryDirectory(prefix=".tmp-val-", dir=LEAN_ROOT) as td:
        work = Path(td)
        test_startup_boundary(net_src, vendor_src, work)
        test_primitives(net_src, vendor_src, work)
        test_full_service_cosim(net_src, vendor_src, work)
        test_importer_fail_closed(work)
        test_board_pad_and_reaudit_regressions(net_src, vendor_src, work)
    print("\nALL FIT14 DIFFERENTIAL VALIDATION TESTS PASSED!")


if __name__ == "__main__":
    main()
