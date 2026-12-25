# Local FPGA story app

This app tokenizes a prompt, sends `APPEND`, `STEP` and `CLEAR` to the FPGA,
and displays text and timings. For the protected seeded image, it
also sets a bounded temperature and seed at the start of each generation.
Inference runs on the board. There is no
software-model fallback, weight upload, memory/arithmetic command, programming
button or automatic retry. The restriction is in the frozen FPGA design,
not in this editable application.

The app accepts a local profile for reset-guarded greedy decoding,
encrypted memory or protected seeded sampling. Each checks the model weights
and the external K/V cache. Register the exact SRAM image you loaded.

The encrypted-memory image retains K/V integrity/replay protection and encrypts
both weights and K/V with public demonstration keys. It needs its matching
ciphertext flash payload. The other two images use plaintext model flash.

All three profiles support up to 2,048 prompt tokens, 128 new tokens and 2,049
combined tokens, within 32,768 input characters. A long prompt can take many
minutes before the first output. Stop lets an active hardware STEP finish,
then drains its reply, clears the tape and releases USB; it cannot interrupt
that hardware command.

The app keeps a healthy USB connection open between successful runs. Each run
still clears the tape; it does not reuse another run's prompt or answers.
Keep the host awake during measurements. Host sleep can delay serial handling
and invalidate elapsed-time comparisons. Cached streaming rate, per-command
latency and browser time to first output are different timing scopes.

The tested host is macOS. Complete vendor-DDR timing and physical-security
certification remain open; finite tests do not establish every possible prompt.

## Install

From this directory, using Python 3.12:

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B fetch_tokenizer.py
.venv/bin/python -B -m unittest discover -v
```

The exact tokenizer is included in `assets/`; the fetch command verifies its
hash and downloads nothing when the file matches. It never fetches a software
LLM. The tests use offline fixtures and never open a physical UART. Streamlit
is pinned to 1.64.0, checked on 2026-09-16; see
[the package release](https://pypi.org/project/streamlit/1.64.0/).
Use a separate environment; do not upgrade a running demo in place.

## Program, then register your board

First follow [the programming and recovery guide](../PROGRAMMING.md).
It preserves the factory configuration, installs the model in flash and loads
the inference circuit into SRAM. **Ordinary use needs no compiler:** the
configuration and its maintainer build receipt are included under `prebuilt/`.
For optional source rebuilding, see [VENDOR-SETUP.md](../VENDOR-SETUP.md).

Keep the programmed board powered and wait at least 120 seconds after the
actual SRAM load completes. Stop all other serial/JTAG tools and apps.
Identify your board's actual serial path and set `FPGA_UART` to that device.
For the [reset-guarded greedy image](../prebuilt/kv-protected-reset-guarded/README.md),
run this command from the host-app directory.

```sh
.venv/bin/python -B qualify_board.py \
  --image-receipt ../prebuilt/kv-protected-reset-guarded/RELEASE.json \
  --device "$FPGA_UART" --confirm-loaded-image --acknowledge-unqualified-timing
```

For the **protected seeded-sampling** image, follow the
[prebuilt release guide](../prebuilt/protected-seeded-sampling/README.md).
The registration command uses
`--image-receipt ../prebuilt/protected-seeded-sampling/RELEASE.json` and
`--confirm-loaded-image`.

For encrypted memory use the [matching flash and SRAM guide](../ENCRYPTED-MEMORY.md#install-or-restore).
Replace the image receipt option with `--build-receipt ../prebuilt/encrypted-memory/BUILD.json`
and confirm the loaded file with `--confirm-loaded-source-build`.

For both greedy images this is a seven-command hardware test, including
CLEAR at both ends. It
discards the current conversation, appends token 378 (`around`) and requires
exactly `[200, 15, 103, 157]`. Success creates a local board profile and raw
serial record. The timing acknowledgement permits exploratory use; it does
not assert that timing passed. No reset, reflash or retry follows a fault.

If a profile exists, `--replace-profile` preserves and invalidates it before
retesting; a failed retest cannot leave the old profile apparently valid.
Profiles and logs are local deployment guards, not security roots.
Requalify after power cycling, reprogramming, replacing the board or an
unexplained fault. Never edit a profile to bypass a failed check.

To switch between the plaintext model configurations, stop the app,
explicitly load the other image into SRAM using the programming guide,
and rerun this check with its matching receipt and `--replace-profile`.
These configurations use the same plaintext model in flash.

Switching to or from `encrypted-memory` also requires the **matching flash
contents**, not just an SRAM reload. Follow the
[encrypted-memory installation/restoration instructions](../ENCRYPTED-MEMORY.md#install-or-restore),
then requalify with the matching receipt and `--replace-profile`.
Use `--build-receipt ../prebuilt/encrypted-memory/BUILD.json` for that
configuration. All three use the same tokenizer. The browser cannot
switch variants or program the board.

## Start and use

```sh
.venv/bin/python -B start_local_server.py
```

Open **http://127.0.0.1:8507**. The server listens only on loopback and refuses
an occupied port. Hot reload is disabled. The local launch record identifies
the server PID. Before programming or requalifying, follow
[Stop the server](#stop-the-server) below.

Generate clears the tape, uploads your prompt and streams tokens. Stop lets
the in-flight command finish, then clears the tape; successful completion
also clears it. A successful run retains its exclusive connection to avoid
repeating the one-second startup listen. Before reuse, the app rechecks the
profile and device and rejects pending or unexpected bytes without flushing
them. Errors close the session and prevent automatic reuse or retry. Stop
releases the connection after the in-flight command and final CLEAR finish.
Use **Disconnect USB** while idle to release it for another program, or stop
the server before programming/requalifying the board. A newly opened
connection always performs the original startup check.
One cached controller owns the board across browser tabs.
A second tab cannot view another tab's prompt/output. Opening the page alone
does not begin inference.

With the **protected seeded** profile, the page also shows temperature and seed
controls. Temperature defaults to **0**, which always picks the highest-scoring token. Positive
temperatures are **0.5, 1 and 2**. Choose an automatic seed for a fresh
continuation or supply a 128-bit seed to reproduce one. The last-run display
and downloadable record retain the actual seed and temperature used.
Each Generate clears the tape, applies the chosen settings, appends your
prompt and streams tokens; completion and Stop finish with CLEAR. Repeating
the same prompt, temperature and seed replays the same continuation. These
controls appear only for a seeded profile; they do not reprogram another image.

Streaming tokens/s excludes the first token. Time to first token includes
connection checking, prompt upload and prompt evaluation. Per-STEP times and
a downloadable run record are available. Logs include prompts and raw replies;
keep them private. No prompts are sent to an online model.

The configuration lives in **volatile SRAM**. After power loss, reload the
inference bitstream and requalify before starting the app. The model remains
in flash; reinstalling it each time is unnecessary. The app itself cannot
reload the FPGA or restore a factory demo.

## Stop the server

The launcher starts a detached server: closing the terminal or browser tab
does **not** stop it. Before switching configurations or requalifying:

1. If generation is active, click **Stop** and wait for the in-flight command
   and CLEAR to finish. While idle, click **Disconnect USB** if a connection
   is still retained. Do not reprogram during an unfinished command.
2. Find the `pid` and `argv` in the launch record printed when you started
   this server, also saved as `runtime/server-<launch-id>.json`. Use that
   launch's record, not a guessed PID or an unrelated Python process.
3. Replace `YOUR_SERVER_PID` below with the positive PID from that record:

   ```sh
   ps -p YOUR_SERVER_PID -o pid=,command=
   ```

   Confirm that the process is running this checkout's `streamlit_app.py`
   on port 8507 and matches the recorded command. If it is absent or different,
   do not send it a signal; a stopped server's PID can be reused.
4. Only after that check, request a graceful shutdown of the same process:

   ```sh
   kill -TERM YOUR_SERVER_PID
   ```

5. Check that the app port is no longer listening:

   ```sh
   lsof -nP -iTCP:8507 -sTCP:LISTEN
   ```

   No output means no listener was found. If a listener remains, investigate
   it before programming or requalifying; do not kill every Python process.

Stopping the server does not reset the FPGA, change flash or reload its
configuration. Keep the board powered if you want to keep the current SRAM
configuration.
