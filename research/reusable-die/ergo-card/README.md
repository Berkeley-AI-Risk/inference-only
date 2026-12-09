# Eight-die Ergo inference card

<a href="ergo-card.svg#gh-light-mode-only"><img src="ergo-card.svg#gh-light-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>
<a href="ergo-card-dark.svg#gh-dark-mode-only"><img src="ergo-card-dark.svg#gh-dark-mode-only" alt="Eight Ergo dies share an encrypted ring. Each die has four planned 24 GB HBM3E stacks, for 768 GB across the card." width="1180"></a>

The synthesizable card top instantiates eight copies of the [revision-3 die](../moe-die-ergo-r3/README.md). Each rank computes one eighth of the output rows of the matrix multiplications. Each rank holds 1,024 channels of every token embedding. In each routed layer the ranks each supply 32 candidate scores, select the same eight experts from the 256 scores, and compute their local rows. A shared input token, position and session generation serve one active user. The card joins two directions of authenticated die links and implements a barrier across all eight ranks. Its external interfaces expose weight-read and fenced K/V ports. The target memory capacity is four 24 GB HBM3E stacks per die, 32 stacks across the card. Physical HBM controllers and PHYs are outside the top.

## What has been exercised

The card port checker verifies ring wiring, eight distinct rank bindings, the collective barrier and the connection of every die port. It also checks the absence of a board weight-write port and an external K/V-fence override. Run it from this directory.

```sh
python3 -B sim/check_card_ports.py rtl ../moe-die-ergo-r3/rtl
```

In an eight-real-die RTL simulation on an earlier integrated die revision, the early-token case passed through two collectives. At two layers, the first token matched the expected ID 229311 on all eight ranks in 160,863 clocks. All 38 collectives agreed on their transmitted and received payloads. All eight ranks released the token on the same clock. This short run exercises the real links and barrier. The 64-layer speed estimate in the [die guide](../moe-die-ergo-r3/README.md) comes from one real die and seven reference peers. The card has yet to supply a full-depth measured decode rate.
