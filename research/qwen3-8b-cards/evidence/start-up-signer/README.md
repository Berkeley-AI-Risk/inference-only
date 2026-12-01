# Signed start-up fixtures: the demonstration signer

The card build compiles eight signed start-up fixture files. They hold the treaty votes and the Home leases,
for the 8x8 card and for the 16x4 card:

| File (under `rtl/card/integrated/treaty/`) | sha256 |
|---|---|
| `fixtures/envelopes.hex` | `45bbea290c626cf311b620e613f228cd679efe731b3573f6ba5924cccdbb1b64` |
| `fixtures/fixture_params.svh` | `447b1b6f83f5651a836856e8f00819e07563c46e36ea6fc004a7093c3550ba8b` |
| `home-fixtures/leases.hex` | `16a5cc8db4ea00902571101e870cfb9a27efe6c6837f1716ec80fef21b911a07` |
| `home-fixtures/home_params.svh` | `bce975d3265e05bea6698c47d2f8b6b2ada77b14f20f7c4f4222fac0b1b07d45` |
| `fixtures-16/envelopes.hex` | `d551bc53a9f91b7107cad0f5ff5e82f240a40abf462b0466cdb9e1e7104c9c1a` |
| `fixtures-16/fixture_params.svh` | `90d83a1441a8ccce67ea4ed342197981f129eba3429819cffab47ba5a5dbeb24` |
| `home-fixtures-16/leases.hex` | `23a90e5944d5066c2c6f816b67f12f08c060235f1eb2afbf724f97c8d6e66bca` |
| `home-fixtures-16/home_params.svh` | `ba146c053264a0c8e8f780de199bf64ffe50ae956c7ca69539a154b7529a6432` |

These are the hashes pinned in `rtl/card/SOURCES.json`, and the same files were compiled into the tested card
runs.

**Demonstration signer.** The treaty votes and Home leases are signed by a demonstration signer. Its private
keys are derived from public strings (`signed_update.py`, `DemoAuthority`), so anyone can sign as it. It shows
the start-up protocol only. Never use it, or keys derived this way, for a real authority.

## Reproduce the eight fixtures

From the card guide directory, run the `start-up-signer` step in `REPRODUCE-STEPS.json` with the public LMS reference. The checker runs the published treaty and Home fixture generators for both card shapes in a fresh output directory. It compares all eight generated files byte for byte with the distributed copies and checks their hashes against `rtl/card/SOURCES.json`.
