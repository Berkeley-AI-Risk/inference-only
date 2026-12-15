"""Replay the four-die W4 assessment from public records. No simulator or model required."""

from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PINS = '4c02ba35fc2e0dd6bc6c9e6ac0152023333d71ef9ba76f43fed6b837ca9f7a2e'
DIES, LAYERS, WIDTH = 4, 36, 128
HEADS, KV_HEADS, HIDDEN, FFN, VOCAB = 32, 8, 4096, 12288, 151936
GRANT = 2_000_000
START, END = '<!-- W4:BEGIN -->', '<!-- W4:END -->'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def check_inputs(root):
    # Validate the pin list before interpreting its paths or loading checker code.
    data = (root / 'assessment/INPUTS.sha256').read_bytes()
    require(sha256(data).hexdigest() == PINS, 'assessment input list')
    for entry in data.decode().splitlines():
        digest, name = entry.split('  ')
        require(sha256((root / name).read_bytes()).hexdigest() == digest, f'changed input: {name}')


def verify_target(old, short, long):
    require(old['design'] == 'r' and old['tokens'][0]['clocks'] == 886524, 'wrong predecessor')
    require(short['design'] == long['design'] == 'overlap', 'wrong protected design')
    require(short['rtl_manifest_sha256'] == long['rtl_manifest_sha256'] != old['rtl_manifest_sha256'],
            'RTL selection')
    require(short['binary_sha256'] == long['binary_sha256'], 'different STEP builds')
    require(short['checkpoint'] is False and long['checkpoint'] is True, 'history source')
    require([t['position'] for t in short['tokens']] == [0, 1]
            and [t['position'] for t in long['tokens']] == [4095], 'positions')
    require(sum(t['clocks'] for t in short['tokens']) + 2 < GRANT
            and long['tokens'][0]['clocks'] + 1 < GRANT, 'STEP clocks exceed fixture grant')


def replay():
    check_inputs(ROOT)
    base = ROOT / 'protected'
    evidence = base / 'evidence'
    old = read(ROOT / 'card/evidence/r-long.json')
    short, long = (read(evidence / name) for name in ('short.json', 'long.json'))
    verify_target(old, short, long)

    # Reuse the release's offline checks, including all 67 RTL manifest members,
    # control verdicts, simulated clock partitions and predecessor oracle comparisons.
    path = sys.path[:]
    try:
        checks = runpy.run_path(str(base / 'check_release.py'))
    finally:
        sys.path[:] = path
    checks['pins']()
    checks['verify_controls'](read(evidence / 'controls.json'))
    checks['verify'](short, 'short')
    checks['verify'](long, 'long')
    checks['rejections'](evidence, long['binary_sha256'])
    pins = read(base / 'inputs/pins.json')
    require(pins['image/install.json'] == long['install_sha256'], 'installation')
    require(pins['long.bin'] != pins['short.bin'], 'distinct fixture grants')
    require(f'frame(f,{GRANT});' in (base / 'inputs/grants.cpp').read_text(), 'grant duration')
    length = long['tokens'][0]['position'] + 1
    # One initial APPEND followed by computation at each position. This is a
    # schedule minimum, even with no extra stalls or admission overhead.
    floor = 1 + sum(checks['minimum'](p) for p in range(length))
    require(floor > GRANT, 'revisit full-context service assumption')
    return old, short, long, floor


def accounting(long):
    length = long['tokens'][0]['position'] + 1
    clocks = long['tokens'][0]['clocks']
    # Each rank has 128 projection lanes with 64 int8 x int16 products.
    lanes = DIES * 128
    issue = LAYERS * (12 * 64 + 8 * 64 + 48 * 64 + 8 * 192) + 297 * 64
    require(all(p['clocks'][0] == issue for p in long['profile']), 'matrix issue schedule')
    matrix = HIDDEN * (LAYERS * (2 * HIDDEN + 2 * KV_HEADS * WIDTH + 3 * FFN) + VOCAB)
    require(issue * lanes * 64 - matrix == DIES * 32 * HIDDEN, 'vocabulary padding')

    # Two positions per query head for each of QK and AV. This count excludes
    # scaling, softmax and the vector pipeline. Charge one multiply and one add.
    attention = 2 * LAYERS * HEADS * WIDTH * length
    attention_sites = 2 * HEADS * 2 * WIDTH
    require(attention <= clocks * attention_sites, 'attention slots')
    counters = [dict(zip(long['counter_fields'], row, strict=True)) for row in long['counters']]
    writes = sum(row['kv_write'] for row in counters)
    reads = sum(row['kv_read'] for row in counters)
    records = LAYERS * KV_HEADS * 2
    require(writes == records * 320 and reads == length * writes, 'K/V traffic')
    return {
        'K/V bytes read / written, including framing': f'{reads:,} / {writes:,}',
        'K/V payload bytes written': f'{records * WIDTH * 2:,}',
        'C · scheduled QK and AV operations': f'{2 * attention:,}',
        'G · scheduled projection and vocabulary operations, excluding padding': f'{2 * matrix:,}',
        'C and G together, distinct logical operations': f'{2 * (attention + matrix):,}',
        'D · QK and AV slots at one MAC per site per clock, in operations': f'{2 * clocks * attention_sites:,}',
        'QK and AV scheduled products / available product slots': f'{attention / (clocks * attention_sites):.3%}',
        'Combined slot allowance for attention and projection only, in operations':
            f'{2 * clocks * (attention_sites + lanes * 64):,}',
    }


def table(old, short, long, floor):
    rows = {
        'Predecessor r · seeded STEP clocks (comparison only)': f"{old['tokens'][0]['clocks']:,}",
        'Protected · first / dependent STEP clocks': ' / '.join(f"{t['clocks']:,}" for t in short['tokens']),
        'Protected · seeded STEP clocks': f"{long['tokens'][0]['clocks']:,}",
        'Fixture grant clocks / fresh 4,096-position schedule minimum': f'{GRANT:,} / {floor:,}',
        **accounting(long),
    }
    return '\n'.join([START, '', '| Recorded or conditional quantity | Value |', '| --- | ---: |',
                      *(f'| {k} | {v} |' for k, v in rows.items()), '', END])


def verify_document(doc, expected):
    require(doc.count(START) == doc.count(END) == 1 and expected in doc, 'assessment table changed')
    measures = re.findall(r'^\| M(\d+) ', doc, re.MULTILINE)
    require(measures == [str(i) for i in range(1, 23)], 'expected M1 through M22, once each')


if __name__ == '__main__':
    try:
        expected = table(*replay())
        print(expected)
        verify_document((HERE / 'README.md').read_text(encoding='utf-8'), expected)
        print('PASS protected W4 records, accounting and 22 measure IDs')
    except (OSError, ValueError, KeyError) as error:
        sys.exit(str(error))
