# A proposed approval for SimpleStories token generation

The [v1 profile](profile-v1.json) covers the **plain-K/V seeded Tang image**
`d271626a…` with its exact model, integer arithmetic and token map. It admits
greedy decoding and seeded sampling at temperature 1. The same image also
accepts temperatures 0.5 and 2. This deliberately narrower example makes the
gap between a service policy and a device control observable. **No authority
has issued an approval through this example.** The choice of subset illustrates
a decision procedure and carries no finding about the safety of a temperature.

## Check a request

From the repository root with Python 3.10+ and the standard library, run

```sh
cd docs/analysis/simplestories-approval
python3 -I -S -B check.py
python3 -I -S -B test_profile.py -v
```

The first command checks the profile and [allowed request](allowed.json)
against the release and compares eight recorded trials to reference outputs.
The second exercises accepted options, policy drift, changed model bytes
and invalid requests. Neither command runs the model or accesses a board.

To see a refusal, run the following command separately. It must exit 1
with `temperature outside the approved subset`.

```sh
python3 -I -S -B check.py --request denied.json
```

Use `--request PATH` for another request with exactly the four fields in
[allowed.json](allowed.json). Use `--candidate PATH` for a proposed replacement
profile. The checker pins the entire v1 object, so even a proposed expansion of
the allowed list requires review. It rejects duplicate fields. The profile
identifier is SHA-256 of ASCII JSON with sorted keys, compact separators and
one final LF, as implemented by [canonical_hash](check.py). Verify the checker
and its expected digest through a trusted release channel. Someone able to
replace both can manufacture a passing result.

## Which conditional distribution?

For prompt IDs `x`, requested steps `n`, temperature code `c` and public seed
`s`, the reference defines one continuation `G(x,n,c,s)` or a failure. On
successful execution, the conditional distribution given **all four inputs**
assigns probability one to that continuation. The approved family ranges over
the inputs below. There is no assumed probability law over user-selected
seeds. Treating the output as an unconditional softmax sample would need
additional assumptions about seed selection and the finite sampler.

* **Input and output.** The caller supplies 1–2,048 IDs in 0–4,018. The
  [WordPiece map](../../../demos/simplestories-v2-5m/host-app/assets/tokenizer.json)
  fixes their meaning, including `around` at ID 378. Generation starts with
  CLEAR and an explicit SETTINGS on an empty idle tape. Append the prompt,
  then request 1–128 dependent STEPs with prompt length plus steps at most
  2,049. Return one committed ID per successful STEP and finish with CLEAR.
  The last STEP can evaluate 2,048 positions. Continue through EOS for this
  fixed-count service. A failed command ends the request. Text preprocessing,
  detokenization and the browser's early EOS stop are outside this interface.
* **Numbers and layout.** Use the [fixed image builder](../../../demos/simplestories-v2-5m/tools/materialize_image.py)
  and [scalar integer reference](../../../demos/simplestories-v2-5m/reference/seeded-sampling/README.md).
  The packed image includes signed 10-bit weights, scales and tables.
  Activations and K/V use 16-bit mantissas. Shared-exponent normalization
  uses nearest-even alignment, with the finest fitting exponent in
  −32…31. The pinned arithmetic fixes operation order, bounds, range checks,
  integer RMS normalization, RoPE, SiLU and attention. The [2,048-position
  extension](../../../demos/simplestories-v2-5m/reference/seeded-sampling/context2048.py)
  uses a 42-bit attention denominator in place of the original 512-position
  limit. Matching a floating-point checkpoint name does not establish equality.
* **Decoding.** Greedy selects the lowest ID tied for the largest aligned
  logit and consumes no draw. For temperature 1, the [sampler](../../../demos/simplestories-v2-5m/variants/seeded-sampling/tools/sampler_oracle.py)
  aligns logits, truncates nonnegative gaps to Q8 indices and uses the fixed
  Q30 exponential masses, zeroing indices at or above 4,096. In token-ID
  order select the first cumulative mass strictly greater than
  `floor(draw × total_mass / 2^64)`. The algorithm and table bytes are pinned.
* **Seed.** Supply exactly 32 lowercase hex digits without a prefix. The
  [codec](../../../demos/simplestories-v2-5m/variants/seeded-sampling/tools/settings_codec.py)
  transmits the 128-bit value little-endian. Xoroshiro128++ starts from the
  low and high 64-bit halves. Zero and one both start at `(1, 0)`. CLEAR
  retains settings and rewinds the generator. Only a committed sampled token
  advances it. The caller can reuse or search seeds. A host that chooses a
  seed automatically must supply the actual value at this interface.

## Decisions and enforcement boundaries

The [current board record](../../../demos/simplestories-v2-5m/evidence/seeded-sampling/current-candidate-cli.json)
uses prompt 378 and seed `99aabbccddeeff001122334455667788` for the matched
trials. The [denied request](denied.json) differs from the allowed one only
in the temperature code. All four modes worked on the board.

| Wire code | Temperature | First three recorded IDs | v1 request |
| ---: | ---: | --- | --- |
| 0 | 0 | 200, 15, 103 | Allow |
| 1 | 0.5 | 247, 130, 32 | Deny |
| 2 | 1 | 357, 3898, 104 | Allow |
| 3 | 2 | 3436, 4007, 141 | Deny |

The checker compares all 128 replies in each run with the corresponding
integer fixture. Run 1 sets the mode and seed. Run 2 tests retained settings
after CLEAR, a replay control outside the explicit SETTINGS convention for
a new request. These observations show selectable behavior. They establish
neither training capability nor all-input equivalence.

| Proposed choice or change | Controller and current enforcement | v1 decision and review |
| --- | --- | --- |
| New in-range prompt, seed or step count | Caller chooses. Device checks ID and tape limits. The host supplies the seed and enforces the session sequence and 128-step cap. | Allow within the family. Account for adaptive prompts and seed reuse in the capacity review. |
| Switch between codes 0 and 2 | Device implements both. The host chooses a code. | Allow within the family. |
| Use code 1 or 3, or continue beyond the service cap | Hardware accepts those modes and can exceed 128 steps when space remains. The offline checker sees a declared request only. | Deny. Enforce the subset and session counter in a trusted path before claiming restriction. |
| Change tokenizer, ID meanings, EOS behavior or seed source | Host controls interpretation and seed provenance. The board receives IDs and bits. | Outside v1. Review any new service definition and its capacity implications. |
| Change weights, layout, arithmetic, rounding, sampler, thresholds, generator, context or image | Image builder selects the implementation. Fixed page hashes check model reads. Changing the FPGA configuration can also replace the verifier. | Deny under v1. Rebind all changed artifacts, review the function and reassess capacity. Even an apparently equivalent rebuild needs a new identity. |
| Install a signed replacement or switch to protected K/V | Separate designs, authorities and memory assumptions apply. | Outside v1. Require a separately evaluated profile and independent permission to run where applicable. |

### What the checks establish

The checker hashes the supplied bitstream, all 87 distributed native inputs,
the tokenizer and the numerical source inventory and its members. The
[build receipt](../../../demos/simplestories-v2-5m/prebuilt/seeded-sampling/BUILD.json)
binds the 91-entry native input inventory. Four vendor files have digest
records only in a clean release. It recomputes all 1,774 zero-padded 4 KiB
page digests from the packed model and compares them with the hardware ROM.
The numerical inventory's historical FPGA field identifies `0e6d30b6…`.
The current CLI record independently binds `d271626a…`, the shared model and
the native inventory. See the [qualification limits](../../../demos/simplestories-v2-5m/CURRENT-QUALIFICATION.md).

The result assumes an intact configured circuit, faithful memory and correct
execution. External K/V on this image has no integrity protection. The checker
does not attest a loaded FPGA, enforce host behavior, prove a mapping from
RTL to bitstream or establish a residual-training bound. A physical-owner
[capacity assessment](../RESIDUAL-TRAINING-METHODOLOGY.md) must include
reachable settings outside v1, alternate command schedules, external-memory
access and reconfiguration under its threat model.

### Installation, use and later updates

**Released designs.** The fixed image uses compiled digest tables. It never
parses this profile. A distinct [signed-update design](../../../demos/simplestories-v2-5m/variants/signed-update/tang/HARDWARE.md)
checks compatible signed model data from at least two of three demonstration
authorities and validates readback at boot. A separate [home authorization
design](../../../demos/simplestories-v2-5m/variants/home-authorization/README.md)
also requires renewable permission tied to a device, challenge, admitted
model and geometry. Installation can succeed while permission to infer is
withheld. These greedy variants do not implement this seeded profile. Their
demonstration signatures do not approve its decoding rules.

**Proposed governance requirements.** Under v1 there is no authorized update
sequence. For an updatable service, require the approving body to bind the
profile digest, implementation, model root, deployment and revision in each
decision. Check provenance, numerical behavior and aggregate capacity across
the permitted sequence, including adaptive or frequent weight changes.
Authorize a finite update budget and minimum spacing before enabling updates.
Track counts and the highest accepted revision across resets and replacements,
reject rollback and refuse changes when state is uncertain. A fresh operating
grant should bind the same decision and expire on a trusted clock. Withdrawal
must stop further execution even if the old package remains available.
These controls need a trusted implementation, testing and independent review.
The offline check cannot impose them.
