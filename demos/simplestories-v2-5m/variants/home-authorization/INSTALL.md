# Run the periodic-reauthorization demonstration

## Fresh signing trial with disposable test roots

For an offline trial, run this from the directory containing this guide with
Python 3.10+ on macOS. It needs no board, model package or existing signer state.

```sh
python3 -I -S -B tests/test_disposable_signer.py -v
```

The [test](tests/test_disposable_signer.py) chooses two distinct random public
demo authority numbers in the upper half of the 32-bit range. For each trial it
derives the 56-byte LMS public key with `DemoAuthority(number).public_key`,
selects the same number when constructing `HomeBase`, and binds `BootDevice`
to that key. Each authority has one state file in a temporary directory.
Both roots must differ from each other and from the stock home root. These
reproducible public fixtures provide no secrecy or guarantee of uniqueness
across independent runs.

Expect both tests to pass. The signer uses leaves 0–30, reopens the same
state, signs with leaf 31 and refuses a fresh request even after another
restart. The replacement starts at leaf 0 under its own root and state. Each
verifier accepts its intended grant and rejects the other signer's grant for
the identical challenge. The tests discard the trial state and retire both
test authorities together. They use a synthetic admitted model commitment and
exercise the Python verifier only.

## Board replay with the shared public fixture

The prebuilt image binds authority 17 through `HOME_KEY_ID` and `HOME_KEY_ROOT`
in [top.sv](hardware/project/top.sv). Independent copies of the service starting
at zero reuse the same one-time signing keys under that root, even on different
hosts. A local counter cannot establish global one-time use. Treat this path
as isolated fixture replay only. See [RFC 8554 §1](https://www.rfc-editor.org/rfc/rfc8554.html#section-1).

Use the Tang Mega 138K Basic / GW5AST-138C, the enclosing demo's [programming guide](../../PROGRAMMING.md), and the [signed-update installation workflow](../signed-update/tang/REPRODUCE.md#offline-flash-data-and-board-qualification). The board needs the signed base-model flash data at the existing signed-update addresses. Preserve independently checked recovery backups before any model installation. This variant changes the SRAM configuration, not the flash layout.

Use Python 3.10+ on the tested macOS host. Set `HOME_DEMO` to this directory's absolute path, `SIGNED_MODEL` to the verified base `.swic` package, and `RUN` to a fresh directory outside the repository. The model weights are the enclosing demo's existing base assets; the package CLI and flash planner are in the signed-update integration. No production key is required or included.

Use one service and one durable `HOME_SIGNER_STATE` outside changing `RUN`
directories. Only for a first isolated replay with no prior local grants may
you let the service create a file at the first reservation. An example path is

```sh
HOME_SIGNER_STATE="$HOME/.local/state/inference-only/home-authority-17.json"
```

### Check capacity before signing

H5 has 32 slots. Budget one per new grant including renewals and allow for
interrupted runs. The signer saves the incremented counter before signing,
so even a failed delivery may cost a slot. Only an identical request still
in the service cache can reuse its previous grant. Restarting clears that cache.

After any reservation, set `HOME_SIGNER_STATE` to the same existing file on
every launch. With the service stopped, check it before proceeding. Replace
8 with the number of new grants you need, including a margin for retries.

```sh
python3 -I -S -B "$HOME_DEMO/tools/check_signer_capacity.py" \
  --state "${HOME_SIGNER_STATE:?set the existing state path}" --required 8
```

The check reads the file, validates the stock key fingerprint and counter,
and reports `32 - next_leaf`. It reserves nothing and exits unsuccessfully
on missing, invalid, mismatched or insufficient state. Stop if the check
fails or if the file could be stale. Never rewind, duplicate, replace or
reconstruct a counter for the same key. The service can silently start at
zero if pointed at a missing file.

Keep all archived evidence immutable. The [archived snapshot](evidence/repair-board-2026-11-05/SIGNER-END.json)
recorded `next_leaf = 31`, leaving at most one slot in that snapshot. The
[recorded campaign](evidence/repair-board-2026-11-05/EVIDENCE-AUDIT.json) used
eight distinct leaves. Never restore the snapshot as signer state. It says
nothing about any current signer or production key.

At exhaustion, retire the authority and retain its final state. For a new
trial, use the disposable procedure above. A board trial with a replacement
root would require a matching service and a separately rebuilt and qualified
image with the new LMS identifier (public key bytes `[8:24]`) and root
(`[24:56]`). Changing the state path cannot change the prebuilt verifier.

### Start the board replay

Create a policy for the exact signed model and start the loopback authorization service with that persistent path.

```sh
python3 -I -B "$HOME_DEMO/tools/setup_policy.py" --package "$SIGNED_MODEL" --policy "$RUN/policy.json"
python3 -I -B "$HOME_DEMO/reference/home_server.py" --policy "$RUN/policy.json" \
  --signer-state "${HOME_SIGNER_STATE:?set the persistent path for this authority}" --port 8765
```

Keep the service running. Its policy is read on every request. Deployment requires separately provisioned private keys, matching trusted roots in the chip, sufficient signing capacity and durable state management.

In a second terminal, open the UART relay **before** loading the image. `MODEL_ROOT` is the commitment printed by setup; `UART` is the serial device identified by the programming guide:

```sh
python3 -I -B "$HOME_DEMO/tools/relay.py" --device "$UART" --model-root "$MODEL_ROOT" \
  --smoke --output "$RUN/smoke"
```

In a third terminal, select the board/cable/location as described by the programming guide, check the [bitstream hash](prebuilt/README.md), and load only volatile SRAM:

```sh
"$PROGRAMMER" --device GW5AST-138C --cable-index "$CABLE_INDEX" \
  --location "$LOCATION" --frequency 0.9MHz --operation_index 2 \
  --fsFile "$HOME_DEMO/prebuilt/home_product.fs"
```

The relay waits up to three minutes for autonomous model admission and the first challenge. Its base-model smoke check verifies `[108,32]`, then CLEAR. It handles home grants in 16-byte chunks with 3 ms gaps, waits 0.5 seconds after a grant and avoids the final 0.5 seconds before a renewal handover. Do not share the UART with the browser app or another reader. Each new session needs a fresh challenge; start the relay before loading again.

For a renewal/revocation inspection, omit `--smoke` and keep the relay running. To revoke the model, atomically replace `policy.json` with a policy removing its commitment. The relay reports a denial, and the hardware stops by its permission deadline. An unavailable service also stops operation. This demo's 10-second permission period is configurable in hardware; it is not a wall-time guarantee under clock tampering.

To install a replacement, sign compatible weights under the separate model-update policy, prepare/check the flash data using the signed-update guide, and add the replacement commitment to home policy. The old commitment can remain withdrawn. Install through the deployment host, start the relay with the replacement commitment and reload SRAM for a fresh session. The base `[108,32]` smoke expectation applies only to the base fixture. There is no automatic network-push agent or preservation of the old model's context.

After testing, close the relay, restore `../signed-update/tang/prebuilt/swic_product.fs` into SRAM and verify its baseline using the signed-update UART checker. The restored image does not require home authorization. None of the commands above writes FPGA configuration flash; model-data changes use the separately documented flash procedure.
