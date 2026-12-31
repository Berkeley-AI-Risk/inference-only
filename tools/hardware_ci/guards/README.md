# Four short RTL checks

Run from the repository root with Python 3, a C++ compiler, Make and
[Verilator 5.050](../toolchain.json). Choose a new output directory.

```sh
python3 -I -S -B tools/hardware_ci/guards/run.py --output ../short-guards
```

The [RTL workflow](../../../.github/workflows/rtl-checks.yml) runs the same
command in the pinned image. Add `--case page`, `--case opcode`,
`--case root` or `--case expiry` to run one test.

Each test builds the released component and a temporary copy with one
comparison removed. Both must accept the genuine input. The released
component must reject the second input. The same test on the copy must
stop at the named assertion. A timeout, compiler error or unrelated
assertion fails the run. The log directory holds the tool version, eight
build logs and sixteen simulation logs. Four of the logs end in the
expected assertion failures.

| Test | Genuine input | Changed input and required behavior | Assertion on the copy |
| --- | --- | --- | --- |
| [Weight page](test_page.sv) | Read word 0 of the first [TLM26](../../../demos/tlm26-moe/README.md) model page. | Flip one bit in the last of 128 beats. The page reader must signal an error and withhold the requested word. | `PAGE_ACCEPTED_ALTERED` |
| [Serial opcode](test_opcode.sv) | Send STEP over the UART. The test service returns token 7. | Send opcode 03 with a valid CRC. Require the complete error frame and no command or CLEAR. | `OPCODE_DISPATCHED` |
| [Model root](test_root.sv) | Admit the signed [SimpleStories model A](../../../demos/simplestories-v2-5m/variants/combined-security-simulation/README.md) boot frame. | Flip the low bit of the last metadata byte while retaining the signed manifest. Admission must fail with no model commitment or image digest visible. | `ROOT_ACCEPTED_ALTERED` |
| [Grant expiry](test_expiry.sv) | Present a token and memory response one tick before expiry. | Present them at the deadline with Home still enabled. The guard must withhold the token, close the runtime and count the discarded response. | `EXPIRED_PERMISSION_LIVE` |

The page test uses the released model and the five-layer image's digest
table. The model test reconstructs the simulation's boot frame with its
demo signers and checks the reference image and root against model A.
The expiry test supplies an already verified grant and a trusted time
input. It isolates the local deadline check from upstream verification.
These tests cover four specific component behaviors. They make no claim
about a physical board, a deployed key or the accuracy of a clock.
