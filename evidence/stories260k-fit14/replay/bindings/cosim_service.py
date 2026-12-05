#!/usr/bin/env python3
"""Compare the raw Gowin service simulation with the certified ACL2 machine."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
FIT = HERE.parent.parent
PREPARE = runpy.run_path(str(HERE.parent / "prepare-hardware.py"))
CLOCKS_PER_BIT = 234
CORE = "chip/service/core/"
PRE = ("chip/service/busy_Z", "chip/service/respond", "chip/service/done_Z",
       CORE + "simple_value_63_12", CORE + "mul_a_46_13", CORE + "x_re_20", CORE + "x_mem_9",
       "chip/service/n135_3", "chip/service/tape_read_Z")
POST = ("uart_tx", "chip/service/busy_Z")


def packet(opcode, token, bad_crc=False, *, sync=0xA5):
    body = [sync, opcode, token & 255, token >> 8]
    crc = 0
    for byte in body:
        crc ^= byte
        for _ in range(8):
            crc = ((crc << 1) & 255) ^ (7 if crc & 128 else 0)
    return (*body, crc ^ bad_crc)


def pin_history(short):
    pins = [(0, 1)] * 16 + [(1, 1)] * 40
    if short:
        return pins + [(1, bit) for bit in (0, 1) for _ in range(CLOCKS_PER_BIT)] + [(0, 1)] * 16

    def send(opcode, token, bad_crc=False):
        for byte in packet(opcode, token, bad_crc):
            for bit in (0, *((byte >> i) & 1 for i in range(8)), 1):
                pins.extend([(1, bit)] * CLOCKS_PER_BIT)

    send(0, 1, bad_crc=True)
    pins.extend([(1, 1)] * 12300)
    send(0, 1)
    pins.extend([(1, 1)] * 12300)
    send(1, 0)
    pins.extend([(1, 1)] * 800)
    send(2, 0)
    pins.extend([(1, 1)] * 12300)
    pins.extend([(0, 1)] * 16)
    return pins


def verilog_signal(name):
    return "dut.uart_tx_d" if name == "uart_tx" else "dut." + name[len("chip/service/"):].replace("/", ".")


def testbench(count):
    pre = ", ".join(verilog_signal(name) for name in PRE)
    post = ", ".join(verilog_signal(name) for name in POST)
    return f"""`timescale 1ns/1ps
module fit14_test;
  reg clk = 0, reset_n = 1, rx = 1;
  wire tx;
  reg [1:0] pins [0:{count-1}];
  integer out, i;
  GSR GSR (.GSRI(1'b1));
  stories260k_service dut (.core_clk(clk), .service_rst_n(reset_n), .uart_rx_d(rx), .uart_tx_d(tx));
  initial begin
    $readmemb("pins.mem", pins);
    out = $fopen("verilog.trace", "w");
    for (i = 0; i < {count}; i = i + 1) begin
      {{reset_n, rx}} = pins[i];
      clk = 0;
      #5;
      $fwrite(out, "%b", {{{pre}}});
      clk = 1;
      #5;
      $fwrite(out, "%b\\n", {{{post}}});
    end
    $fclose(out);
    $finish;
  end
endmodule
"""


def lisp_str(value):
    return json.dumps(str(value))


def acl2_input(book, pins):
    base = book.with_suffix("")
    pre, post = (" ".join(map(lisp_str, names)) for names in (PRE, POST))
    rows = "\n".join(" ".join(f"({rst} {rx})" for rst, rx in pins[i:i + 80])
                      for i in range(0, len(pins), 80))
    return (f'(include-book "centaur/sv/portcullis" :dir :system :uncertified-okp nil :ttags :all)\n'
            '(acl2::set-slow-alist-action nil)\n'
            f'(include-book {lisp_str(base)} :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)\n'
            + (HERE / "service-cosim.lsp").read_text()
            + f"(sv::fit14-cosim-write '(\n{rows}\n) '({pre}) '({post}) \"acl2.trace\" state)\n(good-bye 0)\n")


def transmitted_bytes(rows):
    tx = [row[-2] for row in rows]
    data = []
    index = 1
    while index < len(tx):
        if tx[index - 1:index + 1] != ["1", "0"]:
            index += 1
            continue
        mid_bit = index + CLOCKS_PER_BIT // 2
        stop = mid_bit + 9 * CLOCKS_PER_BIT
        if stop >= len(tx) or tx[stop] != "1":
            raise ValueError(f"UART frame without a valid stop bit at edge {index}")
        data.append(sum(int(tx[mid_bit + (bit + 1) * CLOCKS_PER_BIT]) << bit for bit in range(8)))
        index = stop + 1
    return data


def compare(work, pins, short):
    actual = (work / "verilog.trace").read_text().splitlines()
    expected = (work / "acl2.trace").read_text().splitlines()
    if len(actual) != len(pins) or len(expected) != len(pins):
        raise ValueError(f"Incomplete traces: {len(actual)} / {len(expected)}, expected {len(pins)}")
    for index, (verilog, acl2) in enumerate(zip(actual, expected, strict=True)):
        # Start comparison after the compulsory reset edge. The simulation
        # language starts writable memories in X and ACL2 starts them at zero.
        if index > 0 and (verilog != acl2 or set(acl2) - {"0", "1"} or len(acl2) != len(PRE) + len(POST)):
            raise ValueError(f"Different or unknown contact at edge {index}: Verilog {verilog}, ACL2 {acl2}")
    report = {"cycles": len(pins), "compared": len(pins) - 1, "pre": list(PRE), "post": list(POST),
              "trace_sha256": hashlib.sha256((work / "acl2.trace").read_bytes()).hexdigest()}
    if not short:
        replies = transmitted_bytes(expected)
        wanted = [byte for kind in (0xCF, 0x80, 0x82) for byte in packet(kind, 0, sync=0x5A)]
        if replies != wanted:
            raise ValueError(f"Unexpected UART replies: {bytes(replies).hex()}")
        active = [i for i, row in enumerate(expected) if row[-1] == "1"]
        if not active or active[-1] >= len(pins) - 17 or not any(expected[i][PRE.index("chip/service/tape_read_Z")] == "1" for i in active):
            raise ValueError("Trace did not exercise tape fetch and cancellation during STEP")
        report["uart_reply_hex"] = bytes(replies).hex()
        report["busy_cycles"] = len(active)
    return report


def run(args, work):
    book = args.machine_book.resolve(strict=True)
    if book.read_bytes() != (FIT / "sources/native-machine.lisp").read_bytes():
        raise ValueError("The certified machine source differs from the released fit14 source")
    if (book.parent / "native-machine-inputs.lisp").read_bytes() != (FIT / "sources/native-machine-inputs.lisp").read_bytes():
        raise ValueError("The certified contact table differs from the released fit14 table")
    netlist = FIT / "netlist/stories260k.vg"
    PREPARE["checked_input"](netlist, PREPARE["NETLIST"])
    vendor = args.primitives.resolve(strict=True)
    PREPARE["checked_input"](vendor, PREPARE["VENDOR"])
    pins = pin_history(args.smoke)
    (work / "pins.mem").write_text("".join(f"{rst}{rx}\n" for rst, rx in pins))
    (work / "testbench.sv").write_text(testbench(len(pins)))
    (work / "acl2.in").write_text(acl2_input(book, pins))
    with (work / "iverilog.log").open("w") as log:
        subprocess.run(["iverilog", "-g2012", "-s", "fit14_test", "-o", "service.vvp",
                        "testbench.sv", str(netlist), str(vendor)], cwd=work, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
        subprocess.run(["vvp", "service.vvp"], cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
    with (work / "acl2.in").open() as script, (work / "acl2.log").open("w") as log:
        subprocess.run([str(args.acl2.resolve(strict=True))], cwd=work, stdin=script,
                       env=dict(os.environ, ACL2_CUSTOMIZATION="NONE"), stdout=log, stderr=subprocess.STDOUT, check=True)
    log_text = (work / "acl2.log").read_text()
    if ":FIT14-ACL2-TRACE-COMPLETE" not in log_text or "ACL2 Error" in log_text or "FAILED" in log_text:
        raise ValueError("ACL2 trace replay failed. See acl2.log.")
    print(json.dumps(compare(work, pins, args.smoke), indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acl2", type=Path, required=True)
    parser.add_argument("--machine-book", type=Path, required=True, help="certified stage-02 native-machine.lisp")
    parser.add_argument("--primitives", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="new directory for logs and traces")
    parser.add_argument("--smoke", action="store_true", help="exercise reset and a short serial prefix")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    run(args, work)


if __name__ == "__main__":
    main()
