# Vector alternatives

These experiments leave the baseline vector sources and public arithmetic in place. Each uses the [same component tests](../README.md#checks-and-reproduction), ports and reset requirements. The cycle counts below cover one QKV command after the start clock. No inter-die, memory-service, or card throughput is inferred.

| Clocks between 128-row bursts | Baseline clocks | Two heads at a time | Clocks saved |
| ---: | ---: | ---: | ---: |
| 16 | [2,609](../evidence.log) | [1,250](dual-qk.log) | 1,359 |
| 64 | [3,137](baseline-64.log) | [1,298](dual-qk-64.log) | 1,839 |

For an additional slow-input case at 160 clocks between bursts, the [paired design](dual-qk-160.log) completed in 1,784 clocks, 23 clocks after the last burst. That case tests the wait for V. All runs matched 663,552 output words on 136 commands, including synthetic head tests. The 64-clock and 16-clock trials also matched the baseline latency of every command other than QKV at the same spacing.

## Arithmetic

The [alternative ordered accumulator](q533_ordered8_fast.sv) propagates the running parity separately for halfway rounding. It forms eight candidate sums in parallel and selects the longest prefix that remains in the current exponent bin. An addition that crosses an exponent boundary executes on a separate path specialized for nonnegative finite operands. Keeping the 24 aligned low bits is sufficient for rounding even if the sum carries into the next bin. An exponent difference above 24 makes the smaller term strictly less than half the current spacing. The caller squares its inputs and rejects nonfinite squares before accepting a result.

The [alternate activation quantizer](stage.py) computes the halfway correction in the penultimate division stage. All quotient bits used in selecting the shift except the lowest are available there. When only the low bit can be set, it computes the shift for quotient one and replaces that result with zero if the last bit is zero. The signed rounding stage chooses between a base and its increment, with the base complemented on negative inputs. Saturation is unchanged. Neither arithmetic change adds a pipeline clock.

The [arithmetic-only replay](arith.log) has exactly the same command times and output checks as the baseline. The alternative sum was compared with sequential FP32 addition on 100,000 groups. See [local timing](../timing/README.md) for which arithmetic paths have been routed.

### Arithmetic equivalence

[Two Yosys SAT checks](prove.py) isolate the changed rounding operations. The first compares the last divider step and the registered output of the staged activation lane for arbitrary stage-15 state, reset and clear over two register transfers. The inputs and preceding division logic are checked for source identity. The second compares the scalar boundary path with the FP32 HardFloat adder over every pair of finite nonnegative binary32 encodings with zero sign bits. It checks overflow detection and, in the absence of overflow, the entire result. The negative controls omit the A16 rounding decision or the scalar rounding increment. Both produce counterexamples. The [results](proof-results.log) give the hashes of the generated comparison circuits. Prefix selection, scheduling and the rest of the card remain outside those proofs.

## Pair scheduling

[The QKV alternative](dual-qk.patch) adds a second RMS unit and eight rotary pairs so that adjacent Q heads or the two K heads run together. As soon as all 32 octets of a pair have been scaled and written, its normalization can begin. Later projections continue while that pair normalizes and rotates. A separate 20-chunk buffer stores the rotated heads. This avoids contention with the row writes and preserves the read order. Completion requires all five pairs and both value heads. Mismatched valid signals or result indices between RMS units cause a fault.

The [memory test](../test_vector.cpp) seeded the second norm unit's two arrays, its head buffer and the rotated array in addition to the original 13 arrays. After 512 clocks of reset, CLEAR or revoked permission, all 35,264 32-bit words checked were zero. The new schedule has additional memory and arithmetic costs. The timing slices exercise individual arithmetic blocks and omit the doubled read paths, fanout and scheduling logic.

## Optional RMS register placement

[An isolated retiming experiment](retime.py) splits the path from the ordered total to the iterative square root. It captures the scaled total into a 33-bit HardFloat register during SUM, then captures the 32-bit epsilon-adjusted result during MEAN. A successful last SUM clock requires `consumed == groups`. At that point no more inputs can retire and the total is stable. The MEAN state checks the same flags. ROOT uses the saved argument. The controller and its retirement windows stay unchanged.

The [two retimed builds](retime-results.json) matched every tested word and command clock count of their respective controls, one on the baseline and one on the paired Q/K design. The test also set the new registers to all ones and checked them for zeros on every clock of each erase sequence. These are isolated experiments. A full-card configuration needs an explicit source substitution to select them.

## Reproduce

Run from `card/vector` with the [baseline fixture and tools](../README.md#checks-and-reproduction), Yosys 0.68+post c12172f, standard `patch`, and fresh absolute scratch paths without spaces.

```sh
python3 -B experimental/stage.py "$SCRATCH/arith" "$PUBLIC"
python3 -B experimental/stage.py "$SCRATCH/dual" "$PUBLIC" --dual-qk
python3 -B experimental/prove.py "$PUBLIC" "$SCRATCH/dual" "$SCRATCH/sat" > "$SCRATCH/sat.log"
cmp experimental/proof-results.log "$SCRATCH/sat.log"
python3 -B replay.py "$PUBLIC" "$FIXTURE" "$SCRATCH/base" --jobs 1
cmp evidence.log "$SCRATCH/base/evidence.log"
for variant in arith dual; do
    python3 -B replay.py "$PUBLIC" "$FIXTURE" "$SCRATCH/$variant-build" \
        --jobs 1 --alternate "$SCRATCH/$variant"
done
cmp experimental/arith.log "$SCRATCH/arith-build/evidence.log"
cmp experimental/dual-qk.log "$SCRATCH/dual-build/evidence.log"
"$SCRATCH/base/q533_vector/Vq533_vector" "$SCRATCH/base/commands.bin" 64 > "$SCRATCH/base64.log"
cmp experimental/baseline-64.log "$SCRATCH/base64.log"
for gap in 64 160; do
    "$SCRATCH/dual-build/q533_vector/Vq533_vector" "$SCRATCH/dual-build/commands.bin" "$gap" \
        > "$SCRATCH/dual-$gap.log"
    cmp "experimental/dual-qk-$gap.log" "$SCRATCH/dual-$gap.log"
done
```

The generated arithmetic sources replace `q533_fp.sv` and `qwen_exact_activation_pipeline.sv` by basename. With `--dual-qk`, also replace `q533_vector.sv`. Compile one version of each source.

For the optional timing change, generate a separate directory for each comparison. The generated `q533_norm.sv` is the decoder source. `mean.sv` is only the local timing wrapper.

```sh
python3 -B experimental/stage.py "$SCRATCH/retimed-dual" "$PUBLIC" --dual-qk
for variant in retimed retimed-dual; do
    python3 -B experimental/retime.py "$SCRATCH/$variant"
    python3 -B replay.py "$PUBLIC" "$FIXTURE" "$SCRATCH/$variant-build" \
        --jobs 1 --alternate "$SCRATCH/$variant"
done
cmp evidence.log "$SCRATCH/retimed-build/evidence.log"
cmp experimental/dual-qk.log "$SCRATCH/retimed-dual-build/evidence.log"
```
