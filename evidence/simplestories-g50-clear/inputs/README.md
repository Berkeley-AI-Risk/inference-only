# G50 parser inputs

To inspect the inputs separately, run the following from this directory.
The script takes an existing empty cache directory and writes the relative
paths used by [the ACL2 pin list](../books/g50-input-pins.lisp).

```sh
cache="$(mktemp -d)"
python3 -I -S -B stage.py "$cache"
```

The [guarded release record](../../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/RELEASE.json)
pins the original hardware inventory. Each of the 71 SystemVerilog basenames
selects one file from that inventory. The synthesis header comes from
`project/defines.v`. The script checks all 72 source hashes, applies the
[one-line reset guard](../../simplestories-tang-reset-guard/kv-read-reset.patch)
and checks the guarded datapath hash before adapting any of its text for VL.
No vendor files or FPGA tools are required.

The parser sees `SYNTHESIS` defined as 1. The elaboration book also sets
`VERILATOR`. The script removes `default_nettype` directives, retaining blank
lines except in five UART files. It moves two declarations ahead of their
uses in `shared_token_probe.sv`, names 14 SHA adder arguments with 32-bit
wires and inlines the UART bridge's eight `prepare_response` calls.
It checks all resulting SHA-256 hashes against the pin list before writing.

The ACL2 results concern these parser inputs. The hashes establish byte
identity. Semantic preservation of the source adaptations and correspondence
between the RTL and the programmed FPGA remain assumptions.
