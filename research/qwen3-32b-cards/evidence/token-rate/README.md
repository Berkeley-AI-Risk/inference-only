# Checking one connected Qwen3-32B prediction

[The four-card simulation](../../README.md#token-rate) used real W8 stage images,
public demonstration keys and one request. Card 0 accepted STEP with prompt 9707 at
position 0 and published token **25** at **45,727,903 management clocks**.

Run this from [the Qwen3-32B folder](../../README.md) with standard-library Python 3.
Choose an output path outside the evidence folder.

```sh
python3 -I -B evidence/token-rate/check_token_rate.py evidence/token-rate --json token-rate.json
```

A successful check prints `Q32_TOKEN_RATE CONNECTED PASS`. The JSON output separates
the measured STEP from a hypothetical four-tape estimate. These checks compare
recorded events and hashes. They cannot regenerate activations or establish
how the simulator was wired independently of the records.

## Reading the records

- [fabric.log](connected/fabric.log) gives the global edge index. The link network
  advances on every edge, including the waits for all eight receivers at a cut.
  `ENABLE` and `GATE` bound each card's active interval. `CUT_AUTH` marks the time
  when all eight vectors are available. `CUT_CONSUMED` gives the final receive edge.
  `CARD3_ACCEPT`, `RETURN_AUTH` and `PUBLISH` track the collective decision back to card 0.
- The [card 0](connected/card0.log), [card 1](connected/card1.log),
  [card 2](connected/card2.log) and [card 3](connected/card3.log) logs use local
  clocks. APPEND takes one edge immediately before the local STEP. Subtract one
  from an elapsed boundary count and add the card's enable edge to express it on
  the global timeline. Rank clocks run at fractions 23/31 through 30/31 of the
  active management clock. The checker also tests the rank enables on the last
  transmit edges. The final result was held under backpressure for 17 clocks.
- The four `c*/boundaries.sha256` files give one digest for each internal
  layer and rank. The `c*/wire.sha256` files give whole-rank digests and the
  output and consumed input digests at each cut. The checker compares 480
  internal digests and 24 pairs of cut digests with the existing
  [dense references](../real-weights-sim/REFERENCE.json). The raw 10,240-byte
  vectors were also compared byte for byte at the simulation site.
- [status.txt](connected/status.txt) contains the job ID, state and exit code
  extracted from accounting, image and layout hashes from the verified inputs,
  and the process exits and completion lines from the job log. The five
  processes were four compute groups and the shared link network.
  [result.json](connected/result.json) is the original simulation summary.
- [TOKEN-RATE.json](TOKEN-RATE.json) reports reciprocal latency for the
  connected STEP and a separate **four-tape estimate**. The latter assumes
  perfect overlap and no additional overhead. Its inputs are the final timing
  lines from [four independent stage runs](isolated-stages.txt), in card order.
  The counts start immediately before APPEND. Cards 1–3 in those runs used
  dense reference inputs. The first three lines use the fourth field and
  the final line uses the sixth field. The original isolated card 3 harness
  exited with an error after printing its token. The line here comes from
  the successful corrected repeat, which reproduced both the token and the
  counter. None of these four lines contributes to the connected latency.

The folder's `SHA256SUMS` covers the checker, this guide and all the records.
The repository's release contract covers that inventory and the reference file.
