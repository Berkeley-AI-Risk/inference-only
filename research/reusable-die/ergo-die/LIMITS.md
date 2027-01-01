# Limits of the Ergo die

The [main page](README.md#two-kinds-of-protection) says which protections need a secret inside the chip. This page lists what else is missing.

## Not built

- A random source on the chip.
- Private storage for the die's identity and its link keys, and a real key for the lease authority.
- The permanent memory cell behind the fault count.
- The on-chip clock reference. It should notice when the board runs the clock too fast. The model here follows the board's clock, so it notices nothing.
- Sensors for voltage, temperature, clock or tampering, and protective packaging.
- A way for a die to prove remotely which chip it is.
- The controller that reads the fingerprint table from memory. In simulation the test supplies the table.
- An encrypted path for loading the weight key.

## What an observer can learn

- **The weight key**, from the pins that carry it.
- **Everything the board can compute from its own seeds.** In this release that includes the K/V key, so it includes the contents of the attention cache.
- **Which experts the model uses.** The die's page requests show it, and the choice of experts depends on the text. An optional setting (`EXPERT_HIDE = 2`) reads every expert in a fixed order, but the timing on the links between dies still reveals the choice. It's off by default.
- **Every token.** The board supplies each input token and receives each output token.
- **A little about the input token, from timing.** The length of a step depends slightly on which token goes in. In our runs the difference was up to 42 clocks. The board already has the token, but someone who can only time the steps could learn a little about the text. We know how to repair this, but the repair isn't in these files.
- **Progress.** These outputs show how far the die is: `erased`, `erased_b`, `admitted`, `adm_busy`, `keyed`, `linked`, `link_busy`, `sched_done`, `desc_done`, `run_done`, `starved`, `ctx_full`, `kv_ctx_full`, `col_prepared`, `lp_lease_no`, `done_idx`, `done_role`, `vec_pc` and `vec_layer`. Handshake signals on the other ports show timing too.

## What the checks don't cover

- A lane does not recheck stored weights when it reads them. A changed bit can affect a calculation.
- A die that reports a wrong result of its own, or two dishonest dies on both ways around the ring.
- Someone who opens the chip and changes its circuits.
- The weights themselves. The die runs what was approved. It doesn't judge whether the approval was sound.
- Availability. Whoever controls the board can stop the die at any time, withhold a page, or use up the fault count.

## What stays after an erase

The erase at the end of a session clears the keys that were in use, the attention rows, the working memory and the decrypted pages. Some things stay on the chip until new data replaces them or the power goes off. Someone who opened the chip might read them. We looked for them in the source and, for most blocks, in an elaborated netlist with the erase held on.

**From the last request:**

- **Activations.** The [link share check](rtl/link_share_bind_ov.sv) keeps words from the last exchanges between dies, up to 8 KB. The die also keeps hashes and short check values of them.
- **Tokens.** The same check has a queue that can keep the numbers of up to four tokens.

The die marks both as empty and doesn't use them again.

**From the weights:** the last weight scales, 256 bytes in each memory lane, and hashes of the last pages.

**From memory traffic:** the last pages and attention records as they arrived, still encrypted, with their page numbers and positions. The page numbers can show which experts were used last.

**On purpose:**

- The fault count, the count of K/V key setups and a 64-bit check value of the last K/V key. The die uses the last two to avoid repeating a key.
- The state of the random generators, for the same reason.
- A new K/V key, which the die draws during the erase for the next session. It hasn't encrypted anything yet.

## What has been tested

All of this is simulation:

- **One complete die after the start and K/V changes.** Die 3 ran with real weights for layers 0 and 1 and seven stand-ins. It used four attention positions per clock (`AP=4`), a 4,096-token context limit, emulated link identities and a start deadline of 655,360 clocks set by the bench. The two outputs, 229311 and 134352, matched the [software model](golden/die_model.py). Across 76 exchanges, 14,826 received words and 378,496 pages, the bench reported no differences and no fault. In the control, one changed page stopped the die before a token left. These are results for the two-layer model only.
- **[Eight complete dies together](../ergo-card/README.md).** Four earlier simulations cover the clean case, a changed weight page, a wrong slot and a wrong key. The later K/V change was tested on one die only.
- **Weight pages.** The real decryption and page check run on a few lanes, with honest, altered and moved pages.
- **Layout.** Every change we tried to a schedule word or a setting is refused.
- **Controls.** Eight copies of the control block run on one ring. The tests cover start-up, leases, token release, fault counts and single-bit upsets.
- **Attention history.** The K/V path runs with eight lanes and a short context. A changed row is refused even when it is encrypted again with the correct key. So is an old row that becomes valid again after a power cycle with the same seed.
- **Division.** Division in attention takes the same time for every input.

[Replay](REPLAY.md) gives the die commands, except for the one-die changed-page control. The [card bench](../ergo-card/README.md#run-the-full-card-bench) includes its own changed-page test.

## What hasn't been shown

- **All 64 layers.** This release does not report all 64 layers on one die or on eight dies. [Replay](REPLAY.md#a-full-depth-build) says what such a build must set.
- **Eight dies together with the later K/V change.** That test used one active die and seven stand-ins.
- **Speed, area and power.**
- **Resistance to power measurement.** The ciphers have no masking.
- **Resistance to deliberate faults.** Some single upsets are tested in simulation. Protections that use two copies hold only if the design tools keep both. In our test maps some copies merged, and this release has no complete list of the settings that prevent it. The circuit as laid out hasn't been tested.
- **Proof.** No theorem covers the whole die.
- **How much training an owner could do.** The die has no certified residual training factor. The [methodology](../../../docs/analysis/RESIDUAL-TRAINING-METHODOLOGY.md) for assigning one is itself research in progress.
