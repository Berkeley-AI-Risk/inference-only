"""Cross-check trained scores/sampling in ACL2 and generate a UART pin workload."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess

from oracle import draw, fresh_logits, initial, masses, sample
from reference import EXP_PATH, greedy, load_rom


HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "proof/sampled-reference"


def crc(data):
    acc = 0
    for byte in data:
        acc ^= byte
        for _ in range(8):
            acc = ((acc << 1) ^ (7 if acc & 128 else 0)) & 255
    return acc


def frame(magic, code, data):
    payload = bytes([magic, code]) + data
    return payload + bytes([crc(payload)])


def words(numbers):
    return "(" + " ".join(str(int(n)) for n in numbers) + ")"


def check(checkpoint, directory, acl2):
    rom = load_rom(checkpoint, EXP_PATH)
    table = rom["exp"][0, 0]
    directory.mkdir(parents=True, exist_ok=False)
    book_dir = directory / "sampled"
    book_dir.mkdir()
    books = [(directory, name) for name in ("program", "service", "service-v2")]
    books += [(book_dir, name) for name in ("sampler", "product", "cdf", "service", "controls", "seed-history")]
    for dest, name in books:
        source_dir = BASE if dest == directory else BASE / "sampled"
        shutil.copyfile(source_dir / (name + ".lisp"), dest / (name + ".lisp"))
    forms = ['(in-package "ACL2")', '(include-book "controls" :ttags nil)',
             '(include-book "product" :ttags nil)',
             '(include-book "cdf" :ttags nil)',
             '(include-book "seed-history" :ttags nil)',
             '(defconst *ts-check-table* \'' + words(table) + ')']
    workload = []

    def expect(code, token=0, limit=25000):
        packet = frame(0x5a, code, token.to_bytes(2, "little"))
        workload.append(f"expect {packet.hex()} {limit}")

    def command(code, arg=0):
        workload.append("send " + frame(0xa5, code, arg.to_bytes(2, "little")).hex())

    def settings(seed, temp=2):
        return frame(0xa5, 3, bytes([temp]) + seed.to_bytes(16, "little"))

    def set_seed(seed):
        workload.append("send " + settings(seed).hex())
        expect(0x83, 2)

    states = {}

    def checked_step(tape, state):
        key = tuple(tape)
        if key not in states:
            logits = fresh_logits(rom, tape)
            if int(logits.argmax()) != greedy(rom, tape):
                raise ValueError("fresh evaluation and original greedy oracle differ")
            symbol = f"*ts-trained-{len(states)}*"
            forms.append(f"(defconst {symbol} '{words(logits)})")
            states[key] = symbol, logits
        symbol, logits = states[key]
        selected, successor = sample(logits, table, state)
        forms.append(f"(assert-event (equal (ts-sample {symbol} *ts-check-table* "
                     f"'{words(state)}) '({selected} {words(successor)})))")
        forms.append(f"(assert-event (ts-check-clocked-sample {symbol} *ts-check-table* "
                     f"'{words(state)}))")
        command(1)
        expect(0x81, selected, 15000000)
        return selected, successor

    bos = fresh_logits(rom, [1])
    if hashlib.sha256(bos.astype("<i8").tobytes()).hexdigest() != (
        "b3cc97f2bc5c6c7e8b102945c369c5e1214f68e5c63065cd53501942a9573443"
    ) or sum(masses(bos, table)) != 1358643262:
        raise ValueError("pinned BOS logits or mass total changed")
    draw_check_seed = 0x2ed14da1f13d97f5a3ed5f52dddf541a
    for seed, want in [(0, 1), (0x123456789abcdef, 403), ((1 << 128)-1, 474),
                       (draw_check_seed, 410)]:
        state = initial(seed)
        if sample(bos, table, state)[0] != want:
            raise ValueError("BOS seed vector changed")
        set_seed(seed)
        command(0, 1); expect(0x80)
        # Immutable settings during a nonempty session.
        workload.append("send " + settings(42).hex()); expect(0xc3)
        tape = [1]
        for _ in range(3):
            token, state = checked_step(tape, state)
            tape.append(token)
        command(2); expect(0x82)
        command(0, 1); expect(0x80)
        checked_step([1], initial(seed))
        command(2); expect(0x82)
    # Malformed CRC, unsupported known mode, unknown mode, truncated seed, then a fresh frame.
    packet = bytearray(settings(8)); packet[-1] ^= 1
    workload.append("send " + packet.hex()); expect(0xcf)
    for temp, code in [(1, 0xc3), (4, 0xcf)]:
        workload.append("send " + settings(18, temp).hex()); expect(code)
    workload.append("send " + settings(123)[:9].hex()); expect(0xcf, limit=40000)
    # Interrupted STEP must leave the session ready to rewind and reproduce.
    set_seed((1 << 128)-1)
    command(0, 1); expect(0x80)
    command(1); workload.append("idle 75000"); command(2); expect(0x82)
    command(0, 1); expect(0x80); checked_step([1], initial((1 << 128)-1))
    workload.append("reset")
    command(0, 1); expect(0x80); checked_step([1], initial(0))
    # Tail boundary and an exact cumulative-boundary tie. Compute both values from the real table.
    forms += ["(assert-event (equal (ts-mass 0 (- (* 4095 256)) *ts-check-table*) "
              "(nth 4095 *ts-check-table*)))",
              "(assert-event (equal (ts-mass 0 (- (* 4096 256)) *ts-check-table*) 0))",
              "(assert-event (equal (ts-select '(0 2 0 5) 2) 3))"]
    # On the identical second STEP, stale, correct and double-consumed states
    # give three distinct tokens. The physical workload requires the middle one.
    s0 = initial(draw_check_seed)
    s1 = draw(s0)[1]
    states_to_check = (s0, s1, draw(s1)[1])
    second = states[(1, 410)][1]
    if [sample(second, table, s)[0] for s in states_to_check] != [469, 447, 454]:
        raise ValueError("draw-advance control changed")
    (book_dir / "vectors.lisp").write_text("\n".join(forms) + "\n")
    (directory / "uart.txt").write_text("\n".join(workload) + "\n")
    for dest, name in books + [(book_dir, "vectors")]:
        script = f'(certify-book "{name}" 0 nil :ttags nil)\n:q\n'
        with (dest / (name + ".log")).open("w") as out:
            subprocess.run([acl2], input=script, text=True, cwd=dest, stdout=out,
                           stderr=subprocess.STDOUT, check=True)
        if not (dest / (name + ".cert")).is_file():
            raise RuntimeError(f"certification failed; inspect {dest}/{name}.log")
    marker = ":SAMPLED-TRAINED-VECTORS-RELOADED"
    script = ('(include-book "vectors" :uncertified-okp nil :skip-proofs-okp nil '
              ':defaxioms-okp nil :ttags nil)\n(value-triple ' + marker + ')\n:q\n')
    log = subprocess.run([acl2], input=script, text=True, cwd=book_dir, capture_output=True,
                         check=True).stdout
    (book_dir / "readback.log").write_text(log)
    if "ACL2 Error" in log or ("ACL2 !> " + marker) not in log:
        raise RuntimeError("trained vector readback failed")
    print(f"Passed trained vector certification and readback for {len(states)} distinct tapes.")
    print(f"UART workload: {directory / 'uart.txt'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--acl2", required=True)
    args = parser.parse_args()
    check(args.checkpoint, args.directory, args.acl2)
