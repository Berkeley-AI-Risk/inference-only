# Eight-die Ergo card

[The card](rtl/ergo_card.sv) connects eight copies of the [Ergo die](../ergo-die/README.md) in a ring. Each holds one eighth of the weights. Each token requires all eight dies to exchange intermediate results. With the barrier enabled, the card tells the dies to commit an exchange only when all eight report that they are ready.

<a href="ergo-card.svg?v=46ffb8766a43#gh-light-mode-only"><img src="ergo-card.svg?v=46ffb8766a43#gh-light-mode-only" alt="Eight Ergo dies form a two-way encrypted ring. In a mixture-of-experts layer, each die scores 32 of 256 experts. The dies exchange scores and compute their rows for the same top eight and the shared expert. Each die checks each weight page against a built-in fingerprint before storing it for use. In simulation, one die ran all 64 layers and eight dies together ran the first two. The 768 GB of memory is planned." width="840"></a>
<a href="ergo-card-dark.svg?v=220af10fb651#gh-dark-mode-only"><img src="ergo-card-dark.svg?v=220af10fb651#gh-dark-mode-only" alt="Eight Ergo dies form a two-way encrypted ring. In a mixture-of-experts layer, each die scores 32 of 256 experts. The dies exchange scores and compute their rows for the same top eight and the shared expert. Each die checks each weight page against a built-in fingerprint before storing it for use. In simulation, one die ran all 64 layers and eight dies together ran the first two. The 768 GB of memory is planned." width="840"></a>

The board should wait for all eight `run_enable` pins before sending a token and drop `live` on all eight dies if any reports a fault. The wrong-neighbor tests below deliberately break that rule to see which dies can still run.

## Four card simulations

We used real weights for layers 0 and 1 of Ergo, a context limit of 4,096 tokens, 128 memory lanes per die and four attention positions per clock (`AP=4`, `ACH=8`). Each die used 16 link units plus one for binding. The barrier, page checks and layout checks were on. Expert choices were visible (`EXPERT_HIDE=0`). The bench set the start deadline to 655,360 clocks and used emulated identities. It applied the [gather lane patch](../ergo-die/sim/patch_gather_lane.py) and fixed the attention value module at `P=4` in the build copy.

| Run | Input or change | Observed result |
| --- | --- | --- |
| Clean | Feed token IDs 2 and 251413 in order | All eight dies returned 229311 on the same clock, then 134352 on the same clock. Both matched the two-layer software model. No fault was reported. |
| Wrong page | On die 3, change one bit of page 0 in lane 1 and seal it again with the correct test key | The seal passed. The fingerprint check stopped die 3 first. The other seven timed out waiting for the exchange. No token left any die. |
| Wrong slot | Give die 4 the identity of slot 6 | Only dies 0, 1 and 7 linked. No exchange completed and no token left. |
| Wrong key | Give die 4 the test key pair of slot 6 under slot 4's name | Only dies 0, 1, 2 and 7 linked. No exchange completed and no token left. |

The clean run completed all 76 exchanges. The 16,944 words loaded by the dies matched the [software reference](../ergo-die/golden/die_model.py). All 135,552 words read back matched the words sent. The eight dies asked for each exchange on the same clock. The longest wait was 1,633 clocks against a timeout of 65,536.

The three controls used the same executable as the clean run and offered one input token each. The bench watched for another 200,000 clocks after the first stop in the page test or the forced input in the two neighbor tests. The page test doesn't establish whether a word reached a multiplier before the stop.

**A wrong neighbor keeps that die and its two neighbors from linking.** Dies 3, 4 and 5 never linked. None got permission to run or requested memory. Others may also fail to link. When the bench sent a token anyway, the dies that linked could read pages until the exchange timeout stopped them.

## Which version was tested

The four full-card runs used an earlier commit of the die. For their two-layer test setting, the card and the die with the start-deadline repair compile to the same simulation program except for one source line number in assertion messages.

The [later K/V change](../ergo-die/KV.md) was tested in the [two-layer run of one die](../ergo-die/LIMITS.md#what-has-been-tested), not on the card or in the 64-layer run. The commands below build the sources here, which include that change.

The [start check](../ergo-die/rtl/ergo_controls.sv) rejects a deadline too short for the fingerprint table and the other start-up work. The default deadline is 4,194,304 clocks. The card tests and the two-layer test of one die used shorter deadlines. The 64-layer test used the default. See the [table and deadline settings](../ergo-die/REPLAY.md#a-full-depth-build) before changing the depth.

## Limits

These tokens are for two layers. They do not predict the output of the full model. [One die has run all 64 layers](../ergo-die/LIMITS.md#what-has-been-tested), with stand-ins for the other seven. We have no demonstration of 64 layers on eight complete dies, timing after layout or a fabricated chip. The simulated memory and links omit the physical interfaces. The counts above measure the behavior of the test, not hardware speed.

The simulation uses public test keys and seeds. It can't establish a neighbor's physical identity, protect the cache from the board or show secure provisioning. The weight key enters unencrypted. The [die's other limits](../ergo-die/LIMITS.md) apply to each copy.

## Check the wiring

Run from this directory with Python 3. The first command checks the card's ports, parameter defaults, guards and wiring against the die header. The second must fail on a deliberately changed copy in memory.

```sh
python3 -ISB sim/check_card_ports.py rtl ../ergo-die/rtl
python3 -ISB sim/check_card_ports.py rtl ../ergo-die/rtl --mutant bad_ring
```

## Run the full card bench

**We haven't run this command sequence from start to finish.** The four recorded runs used the earlier die commit and our own cluster scripts.

This is a large Linux x86-64 simulation. It needs the [Ergo weights and die prerequisites](../ergo-die/REPLAY.md#one-complete-die-with-real-weights), Python 3 with NumPy and cryptography, Bash 4 or later, Verilator 5.050, Clang 17 with C++17, GNU make and linker, and libatomic. Allow space for eight plaintext images, eight sealed images, one changed copy and the generated C++. Set `WEIGHTS` to the absolute path of the weights and `W` to a new absolute path without spaces or colons outside the checkout.

```bash
set -euo pipefail
: "${WEIGHTS:?set the weights directory}" "${W:?set a new work path}"
mkdir "$W"
mkdir "$W/images"
die=../ergo-die
python3 -B "$die/golden/router_tables.py" lut "$W/sigmoid_q32.hex"
python3 -B "$die/golden/die_model.py" --wdir "$WEIGHTS" --ids "$die/sim/ids8.txt" \
    --tokens 8 --layers 2 --out "$W/stream"
for rank in {0..7}; do
    python3 -B "$die/sim/build_image.py" --die "$rank" --experts all \
        --stream "$W/stream/die_stream.npz" --wdir "$WEIGHTS" --out "$W/images"
done
bash sim/prepare.sh "$W/card" "$W/images" "$W/sigmoid_q32.hex"
bash sim/build_card.sh "$W/card" 2
bash sim/run_card.sh "$W/card" "$W/stream"
```

The reference contains eight inputs. Only the first two enter the clean test. The last argument of `build_card.sh` sets the number of parallel build jobs. The [driver](sim/tb_card.cpp) uses eight instances of one compiled die model, with one thread per die. It settles the unregistered connections between the card and the dies before advancing the clock. The memory model uses a latency of 20 clocks and a rate of 1.04 beats of 64 bytes per lane per clock.

The run script checks the executable's hash before each case and stops on a failed run. Keep the logs and traces in `$W/card/results`. Each case needs both the bench's pass verdict and a pass from [the log checker](sim/check_card.py). The checker requires the recorded token and word counts for the clean case, a wait below the timeout, the fingerprint stop for the page case and no link or memory requests on dies 3, 4 and 5 for the neighbor cases. A missing verdict never counts as a pass.
