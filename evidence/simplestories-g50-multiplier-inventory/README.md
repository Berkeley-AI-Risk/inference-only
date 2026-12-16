# Preliminary G50 multiplier inventory

The [reset-guarded four-bank SimpleStories-V2-5M image](../../demos/simplestories-v2-5m/prebuilt/kv-protected-reset-guarded/RELEASE.json)
for the Tang Mega 138K has **102 mapped multiplier instances**. At least
one entire multiplicand port is tied to a constant on **75** of them.
The remaining **27** have at least one signal wire on each of A and B.
Several lanes share the same operand bus.

This counts each `MULTALU27X18` (99 instances) and `MULT12X12` (3 instances)
once in the 25 MHz design. G50 refers here to this particular guarded
build, routed with Gowin V1.9.11.03 Education (81398), placement option 4.
The [board measurements and timing qualifications](../simplestories-tang-reset-guard/README.md)
cover the same image.

## Where the multipliers go

| Rows in [inventory.csv](inventory.csv) | Role | At least one tied port | Signals on both ports |
| --- | --- | ---: | ---: |
| 1–72 | SHA addition, 18 per bank | 72 | 0 |
| 73 | Embedding | 0 | 1 |
| 74, 79 | Metadata addressing | 2 | 0 |
| 75–76 | RMSNorm | 0 | 2 |
| 77–78 | Layer and group address strides | 1 | 1 |
| 80–83 | Projection | 0 | 4 |
| 84–85 | Low and high parts of one scale calculation | 0 | 2 |
| 86 | Elementwise product | 0 | 1 |
| 87, 89, …, 101 | Attention score | 0 | 8 |
| 88, 90, …, 102 | Attention value | 0 | 8 |
| **Total** | | **75** | **27** |

The SHA adders have B tied to 1 and receive a second addend on C.
The other three tied instances have B set to 304 (rows 74 and 79)
or 11,432 (row 77). Row 74 also has A set to 7, so it counts once
despite having two tied ports. These values describe port wiring.
An internal register can retain an older value or reset.

All eight value lanes share A, the four projection lanes share B,
and the two scale fragments share B. Row 84 also feeds C of row 85.
The score lanes combine results through cascade and sum inputs. Counting
eight score primitives therefore tells us little about how many separate
products a user could read.

The role labels follow instance names and the intended datapath. This
preliminary scan stops at immediate drivers and loads. It leaves open
which operands can vary independently, when operations issue, and which
results can be recovered or reused. It excludes arithmetic in the FPGA
fabric and provides no RTL-to-route equivalence proof or bound on
[useful training throughput](../../demos/simplestories-v2-5m/TRAINING-CAPACITY.md).

## Reading the tables

* A decimal value in A, B, C or CASI means every bit connects directly to
  GND or VCC. `signal 27/10 LUT4=10` means 27 positions reference 10
  distinct signal bits driven by LUT4 cells. A wire may repeat, for
  example through sign extension. A dash marks an absent port.
* DOUT, CASO and SOA show the number of bits with at least one load over
  the port width, then load counts by cell and pin. `DSP_links` traces
  direct connections to other rows. For example, `CASO->89.CASI=48`
  means 48 pin connections to the cascade input of row 89.
* `registered` lists enabled register stages with clock, enable and reset
  selections. Equal `netN` labels identify the same control wire. `CSEL`
  reports the pin connection. `parameters` indexes the full parameter
  sets in [profiles.json](profiles.json), which also lists identical
  A/B buses and aggregate counts.

## Check the inventory

From the repository root, run the [checker](check_inventory.py) with
Python 3.12 and the standard library.

```sh
python3.12 -I -S -B evidence/simplestories-g50-multiplier-inventory/check_inventory.py
```

This offline check hashes the released bitstream, checks the placement
and clock in the release record, and recounts the CSV rows, ties, roles
and direct inter-primitive connections. It checks the parameter identifiers
and the recorded groups of shared buses. The tables alone cannot establish
the underlying wire connections.

| Input | SHA-256 |
| --- | --- |
| Released `shared_product.fs` | `0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f` |
| Placement export `shared_product.vo` | `3eb326c38c390e5107f2d06d83746da0b258105c9106f9ac11a0423fccb9b64f` |

The vendor netlist is omitted from this release. If you have that exact
export, add its path to regenerate and compare every CSV and JSON field.

```sh
python3.12 -I -S -B evidence/simplestories-g50-multiplier-inventory/check_inventory.py --netlist /path/to/shared_product.vo
```

The parser checks the netlist hash before scanning its named ports and
parameters. A second pass checks supply ties, finds direct drivers and
counts output loads. The shared bus comparison uses the complete ordered
bit connections. A fresh route may produce different wiring. The hashes
identify the two archived files, and their pairing relies on the build record.
