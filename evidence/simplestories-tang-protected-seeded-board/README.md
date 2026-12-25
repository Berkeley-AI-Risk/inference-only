# Protected seeded SimpleStories on Tang Mega

The protected seeded image `490a5852` ran on a Tang Mega 138K Basic.
The [release](../../demos/simplestories-v2-5m/prebuilt/protected-seeded-sampling/README.md)
pairs authenticated external K/V with a seeded token selector.

| Exercise | Recorded UART result |
| --- | --- |
| Seeded image default | Prompt 378 returned 200, 15, 103 and then 200 after CLEAR and a fresh prompt. |
| Temperature 1 and the public seed | SETTINGS acknowledged with `0x83/2`. The three sampled tokens were 357, 3898, 104. |
| SETTINGS on a nonempty tape | The second 20-byte SETTINGS request returned `0xc3/0`. |
| Replay after CLEAR | The same prompt yielded 357, 3898, 104 again with the retained settings. Final CLEAR acknowledged. |

## 128-output benchmark

The same 25 MHz protected seeded image averaged **7.03152 cached tokens/s** over two 128-output trials. Both used prompt token 378, temperature 1, and public seed 0x99aabbccddeeff001122334455667788. Every output matched the independent scalar reference. Trial 2 replayed the sequence after CLEAR with the retained settings.

| Trial | Matched outputs | First STEP | Cached reply intervals | Cached tokens/s |
| --- | ---: | ---: | ---: | ---: |
| Fresh SETTINGS | 128 | 102.004 ms | 127 | 7.02820 |
| CLEAR replay | 128 | 102.040 ms | 127 | 7.03485 |

The pooled rate counts 254 intervals over 36.123035209 seconds between
validated replies. [Timed UART capture](COMMON-SPEED.json) · [Common benchmark results](../../benchmarks/fpga-speed/results.json)

## Check the captured exchanges

Run the following from the repository checkout with Python 3.12 or newer.

```sh
python3 -I -S -B tools/check_protected_seeded_capture.py
```

The checker pins the [raw trace](UART-TRACE.json), [image record](IMAGE-SOURCE.json)
and timed capture. It checks the 21 exchanges from the two seeded-image
phases, including both SETTINGS commands. It checks the matching model and
[SETTINGS codec](../../demos/simplestories-v2-5m/reference/seeded-sampling/settings_codec.py)
against their captured hashes. The [host protocol](../../demos/simplestories-v2-5m/host-app/sampling_protocol.py)
uses that codec at its new location. Other phases of the raw session supply
no result here.

## Timing and observation scope

The reported inference setup and hold slack were +0.409 ns and +0.170 ns. The vendor DDR timing report still lists 145 setup or recovery and eight hold or removal endpoints with negative slack. The board observation covers clean token generation, SETTINGS and CLEAR. The K/V guard is documented by the source and native reports. Fault injection and internal tag comparisons were outside this UART observation. [Timing and source identities](IMAGE-SOURCE.json)

See the [seeded-generation guide](../../demos/simplestories-v2-5m/STOCHASTIC-GENERATION.md) and [SimpleStories model attribution](../../demos/simplestories-v2-5m/README.md).
