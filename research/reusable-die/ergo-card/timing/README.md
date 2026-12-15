# Ergo timing and link costs

**The released die misses the 4 ms budget under both timed HBM profiles.** With nominal memory timing, the first token takes 2,378,114 simulated clocks. That puts it 118,114 clocks over the 2,260,000 available for 250 tokens/s at an assumed 565 MHz, even before the extra communication cost studied below. The clock frequency and the memory and link timings are engineering assumptions. Physical card throughput remains unknown.

## One decode step with four memory models

We held the [revision-3 die](../../moe-die-ergo-r3/README.md), workload and peer responses fixed. Verilator simulated rank 0 with seven reference peer sequencers, batch size one, position zero, 16-bit non-expert weights and the output head enabled. The 64-layer workload reuses layer 1 tensors for layers 2–63. Initialization precedes the measured interval. Each rate is 565,000,000 divided by the clocks from token input to output.

| Memory service | Clocks | Time at 565 MHz | Projected tokens/s | Transferred TB/s per die |
| --- | ---: | ---: | ---: | ---: |
| Original, fixed 20-clock reads | 2,186,754 | 3.870 ms | 258.37 | 2.053 |
| Finite adapter, fixed 20-clock service | 2,232,819 | 3.952 ms | 253.04 | 2.010 |
| Adapter with nominal HBM timing | 2,378,114 | 4.209 ms | 237.58 | 1.888 |
| Adapter with conservative HBM timing | 2,936,824 | 5.198 ms | 192.38 | 1.529 |

The adapter connects 128 lanes of 64 bytes to four modeled stacks of 32 pseudo-channels each. The timed controller issues the oldest eligible command subject to bank ordering and timing. It models activation, precharge, read latency, bus turnaround and refresh. Nominal and conservative are two scenarios, with no confidence interval implied.

| Controller assumption | Nominal | Conservative |
| --- | ---: | ---: |
| Outstanding entries per lane | 32 | 16 |
| Beat interval | 1,707 ps | 2,134 ps |
| Refresh pause / interval, all lanes in phase | 350 ns / 3.90 µs | 450 ns / 1.95 µs |
| Raw bandwidth per die | 4.799 TB/s | 3.839 TB/s |

Each run transferred 7,945,199,616 bytes including authentication traffic. All returned token 85,542 for input 2 and matched all 242,207 incoming peer words. The simulator matched exchanges by identity because 882 of the 1,650 exchanges differed in order from the reference file. It recorded no missing exchanges, reads outside the permitted region, K/V writes outside the fence or requests without run permission. These observations cover the simulated workload only.

**Where did the extra clocks go?** The adapter added 46,065 clocks over the original model. Nominal service added another 145,295. Of the total 191,360, the intervals between the stage 2 and stage 3 requests in the mixture-of-experts layers accounted for 161,961 (84.6%). These intervals include computation and memory service. Collective durations stayed fixed at a combined 1,111,263 clocks. Simultaneous stalls on different lanes cannot be summed as elapsed time.

[HBM settings and totals](hbm.json) identify the released source and controller parameters. [Per-exchange counters](requests.csv) give the request clock relative to token input under each model and the common request-to-completion duration. The interval totals group time by the request ending each interval and assign the output tail to the final group. Changing the core frequency requires rerunning the timed model because it schedules memory in picoseconds.

## How much time do the links and commit signal add?

**Eight ranks, two layers.** A separate simulation exercised eight instances of the control and gather logic with recorded arithmetic outputs, emulated session setup and one representative memory lane per rank. The phased configuration shifted odd ranks by half a period and modeled eight lanes per direction at 25 Gb/s per lane, a 54 mm board route, one extra 640 ps raw word per direction and a registered commit hub. The comparison assumes coordinated reset, fixed trained phases and stable preparation signals. Retraining, in-flight aborts and physical timing remain open.

Across 38 collectives and eight ranks, all **304** request-to-grant intervals increased by **39 clocks**. The interval from the earliest request to the last grant increased by 39.5 clocks. The last prepare to last grant changed from 1 to 8.5 clocks. That change is already included in the measured delay. The full two-layer timeline went from 157,376 to 158,857.5 periods. [Rank timestamps](phases.csv) are in half-periods from the earliest token input in each run.

**One computing rank, 64 layers, earlier RTL.** A second experiment used the descriptor reader that preceded the released revision, nominal HBM and seven reference peers. It applied the 39-clock delay once per collective after all ranks prepared, with computation and memory service continuing. Each run generated two dependent tokens and matched all 484,414 peer words. The totals include one clock of feedback between steps.

| Earlier build | First step | Second step | Total clocks | Projected tokens/s at 565 MHz |
| --- | ---: | ---: | ---: | ---: |
| Direct | 2,378,114 | 2,379,779 | 4,757,894 | 237.50 |
| With calibrated delay | 2,435,045 | 2,434,867 | 4,869,913 | 232.04 |

The [3,300 paired exchanges](feedback.csv) give durations in clocks from request. Each delayed duration equals time to all prepared plus the hold and one completion clock. The delay adds 1,650 × 39 = 64,350 collective clocks per step. Overlap reduces the net increases to 56,931 and 55,088 clocks. The direct comparison came from a separate run. A zero-hold control with the delayed simulator also matched the first 38 exchanges. The **232.04** estimate applies only to this earlier experiment. A combined test on the released RTL with eight independently computing ranks remains open.

A separate aligned-clock sensitivity test added seven clocks per exchange for one more forward clock and zero for one more credit-return clock across the tested message sizes. The [communication summary](communication.json) lists these cases separately. They do not add to the 39-clock calibration.

## Illustrative area and power

For scale, [Poulton et al. (2019), figures 10 and 17](https://research.nvidia.com/sites/default/files/pubs/2019-01_A-1.17-pJ/b%2C-25-Gb/s/pin/JSSCC_2019_GRS_FINAL.pdf) report a 16 nm link operating at 25 Gb/s per pin. Scaling four I/O blocks per die gives 4 × 0.403 × 0.202 ≈ **0.326 mm²** of circuitry inside a 4 × 0.686 × 0.565 ≈ **1.55 mm²** bump footprint. These areas overlap.

At full activity, two neighbors × eight outbound lanes × 25 Gb/s × 1.17 pJ/bit gives **0.468 W per die**. The energy per bit includes both ends of a transfer, so this counts each directed transfer once. Eight dies give 3.744 W. A separate predictive ASAP7 mapping estimates 0.00737 mm² at 60% utilization and 0.01204 W per die for 8,320 bits of receive storage. Together these give an illustrative **3.84 W for the ring**.

This subtotal mixes processes and excludes framing, gearboxes, global clocks, board control and power conversion. It cannot establish target-process area, board power or a working physical channel.

## Check the published figures

From the repository root, run with Python 3.9 or later.

```sh
python3 -I -S -B research/reusable-die/ergo-card/timing/check.py
```

The [checker](check.py) reconciles the counters with the [published layer counts](../../moe-die-ergo-r3/evidence/bf16-word-counts.md), reconstructs the timing and cost calculations and checks the [FPGA aggregates](fpga.json) described in the [card guide](../README.md). It checks consistency of the supplied numbers. It cannot reconstruct output words, digest values or implementation reports from counts alone.

The [die replay guide](../../moe-die-ergo-r3/REPLAY.md) covers the original simulation. The timed memory and communication experiments require additional harnesses outside this release. This update leaves the released RTL unchanged.
