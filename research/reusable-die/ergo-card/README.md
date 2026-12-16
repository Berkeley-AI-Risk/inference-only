# Eight-die Ergo inference card

<a href="ergo-card.svg#gh-light-mode-only"><img src="ergo-card.svg#gh-light-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>
<a href="ergo-card-dark.svg#gh-dark-mode-only"><img src="ergo-card-dark.svg#gh-dark-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>

The synthesizable card top instantiates eight copies of the [revision-3 die](../moe-die-ergo-r3/README.md). Each rank computes one eighth of the output rows of the matrix multiplications. Each rank holds 1,024 channels of every token embedding. In each routed layer the ranks each supply 32 candidate scores, select the same eight experts from the 256 scores, and compute their local rows. A shared input token, position and session generation serve one active user. The card joins two directions of authenticated die links and implements a barrier across all eight ranks. Its external interfaces expose weight-read and fenced K/V ports. The target memory capacity is four 24 GB HBM3E stacks per die, 32 stacks across the card. Physical HBM controllers and PHYs are outside the top.

## What has been exercised

The card port checker verifies ring wiring, eight distinct rank bindings, the collective barrier and the connection of every die port. It also checks the absence of a board weight-write port and an external K/V-fence override. Run it from this directory.

```sh
python3 -B sim/check_card_ports.py rtl ../moe-die-ergo-r3/rtl
```

In an eight-real-die RTL simulation on an earlier integrated die revision, the early-token case passed through two collectives. At two layers, the first token matched the expected ID 229311 on all eight ranks in 160,863 clocks. All 38 collectives agreed on their transmitted and received payloads. All eight ranks released the token on the same clock. This short run exercises the real links and barrier. The 64-layer speed estimate in the [die guide](../moe-die-ergo-r3/README.md) comes from one real die and seven reference peers. The card has yet to supply a full-depth measured decode rate.

## HBM and communication timing

At an assumed 565 MHz, one 64-layer decode step on the released die projects to **237.58 tokens/s** with nominal HBM timing and seven reference peers. The same test projects to 258.37 tokens/s with the original memory model. Neither includes the extra link delay below.

In a two-layer simulation with eight ranks, alternating clock phases and a registered commit signal added **39 clocks per collective** to each rank’s request-to-grant interval. Applying that delay to an earlier die revision with nominal HBM reduced the projection from 237.50 to 232.04 tokens/s across two dependent tokens. The [timing study](timing/README.md) explains how the experiments differ and estimates the area and power of the links.

## Progress toward emulating one Ergo die on four FPGAs

Vivado 2025.2 placed and routed four emulator partitions separately for AMD VU47P devices. The partitions use 512-bit interfaces. All four passed the internal setup, hold and pulse-width checks under the assumptions below. The fabric and scan clocks each had a 25 ns timing constraint (40 MHz target). Board frequency and token rate remain unmeasured.

| Partition | Fully routed nets / routable nets | Worst setup slack | Worst hold slack |
| --- | ---: | ---: | ---: |
| 0 | 1,253,971 / 1,253,971 | +2.354 ns | +0.009 ns |
| 1 | 771,938 / 771,938 | +0.713 ns | +0.007 ns |
| 2 | 759,089 / 759,089 | +13.034 ns | +0.010 ns |
| 3 | 1,326,258 / 1,326,258 | +5.710 ns | +0.004 ns |

The controller must stop all clocks for at least 1 µs when changing domains. The slow clock period must be at least 40 µs. Paths between domains have a 100 ns data delay budget. The analysis excludes hold checks between clocks, external I/O timing and the AWS shell. Gated-clock warnings remain.

In RTL simulation, the four connected partitions matched the reference for 8,399 consecutive 64-bit digests of selected port signals during reset, wipe and schedule loading. That comparison stopped before model admission. A separate synthetic test used a scripted rank 0 and seven simulated peer stubs. Each peer accepted four admission beats from the test host and reached its key gate. The test stopped before link binding.

### Clock and host interface test on one FPGA

[M] A counter design running in the AWS Small Shell on **one physical F2 FPGA** completed all 26 host commands. The host verified 1,025 FAST, 1,207 SCAN and 4 SLOW clock acknowledgments. It wrote 11,268 input words and checked all 5,040 output words across seven snapshots. Each word was 32 bits. The outputs matched the expected counters, marker, XOR of input data and padding.

The counter exercised the clock controls and host interface. It ran no Ergo partition and measured no clock frequency or token rate. Running all four partitions together on hardware, checking authenticated K/V traffic and comparing a full-size token with the reference remain open.

Run `python3 -I -S -B timing/check.py` from this directory to check the [aggregate results](timing/fpga.json) and timing calculations. The checker reconstructs the command, clock and word totals from the recorded workload. It cannot replay the board test or verify individual output values.

## Simulation input identity

The [fixture identity check](../moe-die-ergo-r3/IDENTITY.md) binds the
indexed rank images and numerical layout before page sealing. Earlier
timings used fixed test labels. The ordinary build still trusts the sealer
to select approved bytes. The admission roots in the functional simulation
are synthetic.
