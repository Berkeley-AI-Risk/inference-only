# Evidence

This directory holds board records, simulations and proofs.

The [proof replay tables](../docs/PROOF-REPLAYS.md) show which results
were checked, when and on which machines. CI compares the recorded
inputs without rerunning these proofs.

- **stories260K** · [greedy](stories260k-fit14/README.md) and [temperature-one](stories260k-fit03/README.md) board tests and proofs.
- **SimpleStories** · the [reset-guarded Tang board](simplestories-tang-reset-guard/README.md), the [seeded Tang board](simplestories-tang-protected-seeded-board/README.md), the [greedy](simplestories-combined-sawic-f2/README.md) and [seeded](simplestories-guarded-seeded-sawic-f2/README.md) F2 boards, and the partial proofs listed in the [verification scope](../demos/simplestories-v2-5m/FORMAL-STATUS.md).
- **SimpleStories simulations** · the [four-bank prompt replay](simplestories-protected-prompt378-uart/README.md) and the [shared K/V cipher with two signed models](simplestories-combined-shared-kv/README.md). These are not board results.
- **TLM26** · the [five-layer protected K/V board](tlm26-tang-five-layer-kv-board/README.md).
- **GPU reference** · the [H100 measurements](qwen-h100-2026-10-25/README.md).

More records sit with each demonstration, for example [Qwen3-1.7B](../demos/qwen3-1.7b/evidence/).

The [common FPGA benchmark](../docs/benchmarks/FPGA-SPEED-BENCHMARK.md) specifies
how selected model records produce the overview table.
