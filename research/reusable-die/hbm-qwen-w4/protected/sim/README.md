# Protected card simulator

Run these commands from `protected/` with Python 3, Verilator 5.050, make and
a C++17 compiler on a little-endian Unix host. Use an absolute scratch path
without spaces. The build creates `sim-src/`, `sim/` and `restart-sim/` there.
Those three directories must be new. No model files are needed to compile.

```sh
b=$(mktemp -d /tmp/qwen-sim.XXXXXXXX)
JOBS=3 THREADS=4 sh sim/build.sh "$b"
python3 -B sim/check_staged.py "$b"
```

For a source check alone, add `--stage-only` to the build command in a fresh
directory. The build verifies the released [RTL manifest](../rtl/sources.sha256)
and two shared files from [card/sim](../../card/sim), the memory pin adapter
and the cycle profile. The checker compares 116 staged inputs across the
two hosts and four libraries with the recorded build. It excludes Verilator's
generated objects and DPI wrappers, which contain build-specific identifiers.

The lane library selects one of 512 root ROMs on the first live clock because
DPI inputs are unavailable at initialization. The attention library uses
local names for its multiply and division modules. The vector and top-level
observers log scores, residuals, occupancy, cycle counts and overlap.
All changes are confined to scratch copies.

Run the binaries from the prepared `image/` directory so the relative ROM
and rank filenames resolve. Use only the matching disposable simulation data.
Both vaults are deterministic test doubles for the secure-store black box.

| Binary under `$b` | Arguments | Behavior |
| --- | --- | --- |
| `sim/obj/Vq533_card` | `short SHORT_GRANT REF` | Two dependent steps |
| `sim/obj/Vq533_card` | `long LONG_GRANT REF +long` | One step after restoring 4,095 positions and guard commitments |
| `restart-sim/obj/Vq533_card` | `MODE SHORT_GRANT REF` | Fault and restart controls |

Use absolute paths for the grant files and reference directory. The long
checkpoint uses Verilator accessors absent from the hardware interface.
The restart vault advances the sample on each take and changes the epoch
after power reset. The `+repeat` mode deliberately holds the sample constant
during the bad-page test to check lockout.
