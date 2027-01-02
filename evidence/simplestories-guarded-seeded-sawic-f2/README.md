# Reset-guarded SimpleStories S-AWIC with seeded sampling on AWS F2

On one AWS F2 card, the reset-guarded S-AWIC admitted signed SimpleStories-V2-5M model A and renewed its authorization during inference. Two trials at temperature 1 with the same 128-bit seed produced all 128 expected tokens, including the repeat after CLEAR. Greedy decoding on the same image also matched all 128 expected tokens. All three trials used prompt token 378. The chip encrypts K/V with AES-SIV before they leave it for the card's memory, and checks them when they return. The keys are public demonstration keys. All trials used unaltered memory. [Token IDs and checked reply times](checked-token-replies.json)

| Decoding | Reference matches | Time to first checked token after STEP starts | Cached tokens/s |
| --- | ---: | ---: | ---: |
| Seeded, first trial | 128/128 | 77.1 ms | 10.79 |
| Seeded, second trial | 128/128 | 76.7 ms | 10.79 |
| Greedy control | 128/128 | 76.3 ms | 10.83 |

The README reports **10.79 cached tokens/s**. The host used a monotonic clock to timestamp each checked token reply. Each seeded trial contributes 127 intervals, from its first checked token to its last. Divide 254 by the sum of those two durations in seconds. The first token and the greedy control are outside that calculation. To check all 384 returned IDs against the public numerical references and recompute the table, run `python3 -I -B tools/fpga_speed_benchmark.py --check` from the repository root. [Seeded reference](../../demos/simplestories-v2-5m/reference/seeded-sampling/goldens/around128-t2-seed-a.json) · [Greedy reference](../../demos/simplestories-v2-5m/reference/seeded-sampling/goldens/around128-t0-seed-a.json)

The private image routed all 205,002 nets. Worst setup slack was +0.034 ns and worst hold slack was +0.010 ns. The routed clocks were 75 MHz for inference, 250 MHz for the host interface and 125 MHz for the HBM interface. The card SDK did not provide a clock readback. The timing and token comparison above cover this image and prompt. The six-prompt greedy campaign used a different image. [Six-prompt board evidence](../simplestories-combined-sawic-f2/README.md)
