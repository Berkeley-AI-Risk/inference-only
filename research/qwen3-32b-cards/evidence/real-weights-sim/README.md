# Real-weight simulation receipts: Qwen3-32B card 0 and the card hand-off

Simulations of the 8x8 Qwen3-32B cards with the real stage images, sealed under the published demonstration key,
in Verilator 5.050 on a compute cluster (2026-12-01 UTC). The numbers in the folder names are the cluster job IDs.
`check_sim_receipts.py` checks this folder (step `sim-receipts` in `../../REPRODUCE-STEPS.json`).

| Folder | Run | Runner logs |
|---|---|---|
| `step-a-42412598/` | card 0 to the end of layer 0, with the Qwen3-8B and Mistral-7B identity control | `runner-card0-layer0.log` |
| `step-b-42418348/` | card 0, layers 0–3 and layers 0–15 | `runner-card0-layers0-3.log`, `runner-card0-layers0-15.log` |
| `handoff-42424206/` | one-layer card 0, card OUT in plaintext (its card-1 half failed on a runner-script error before simulating and was rerun as 42424484) | `runner-card0-out.log` |
| `handoff-link-42429660/` | one-layer card 0, card OUT over the card link | `runner-card0-out.log` |
| `handoff-42424484/` | card 1's first layer, card IN in plaintext | `runner-card1-in.log` |
| `handoff-link-42424483/` | card 1's first layer, card IN over the card link (its card-0 half failed on a harness error and was rerun as 42429660) | `runner-card1-in.log` |

**What a folder contains.**
- `runner-*.log`: the simulation runner's log. Two are rewritten in one place: the first line of
  `handoff-42424484/runner-card1-in.log` and of `handoff-link-42424483/runner-card1-in.log` names the card-IN file
  by its cluster path, written here as `CLUSTER/<run>/card-in-c1`; the rest of those two logs and the other five
  logs are as written. The runner admits the signed start-up fixtures, issues
  the commands, and after every layer reads each die's copy of the residual. It prints `STAGE_BOUNDARY_OK <layer>
  <clock> <sha256>` (or `PROFILE_HANDOFF_OUT_OK <die> ...` for card OUT) only if every die's copy has the reference
  sha256, and stops with an error otherwise.
- `RESULT-LINES.txt`: the job's result lines (table, build and run status lines), copied from the job output.
  Cluster paths in them are written `CLUSTER/<run>/...` (the scratch root and the project folder removed);
  nothing else was changed.

**Failed halves.** Two hand-off jobs ran two halves each, and one half of each failed for a test-harness reason:
- 42424206: the card-1 half stopped before simulating anything, because the runner script looked up a reference
  token that card 1's reference file does not have (`KeyError: 'token'`; card 1 has no head). Its result lines
  record `HANDOFF_CARD_IN_FAILED`. Job 42424484 reran that half after the runner was corrected, and passed.
- 42424483: the card-0 half stopped after the card retired, because the harness counted a held done signal as a
  second retirement (`HANDOFF_LINK_CARD_OUT_FAILED`). Job 42429660 reran that half after the harness was
  corrected, and passed.

**`REFERENCE.json`.** The dense reference: the sha256 of the BF16 residual (5,120 values) after each of the 64
layers for token 9707 at position 0, grouped by card, with each stage image's sha256 and layout sha256, each card's
input (the previous card's output), the embedding's sha256, the reference token (25), and the name, size and sha256
of the 25 upstream files of `Qwen/Qwen3-32B` at revision `9216db5781bf21249d130ec9da846c4624c16137`. It holds hashes
only, no tensors.

**Not included.** The 32B die source, the stage images (sealed or not), the dense reference tool and its outputs,
the simulation binaries and the wire logs. The receipts therefore show what was compared and the result; they
cannot be rerun from this repository.
