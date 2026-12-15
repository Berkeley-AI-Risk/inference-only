#!/usr/bin/env python3
"""Check the measured-image tables against the common benchmark and one prior capture."""

import argparse
from dataclasses import dataclass
from difflib import unified_diff
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
DEMO = 'demos/simplestories-v2-5m'
PRIOR = 'simplestories-original-greedy'
CAPTURE = 'benchmarks/fpga-speed/captures/protected-common-speed-20261026-r1/FINISHED.json'
START = '<!-- MEASURED-IMAGES:START -->'
END = '<!-- MEASURED-IMAGES:END -->'


@dataclass(frozen=True)
class Guide:
    name: str
    scope: str
    # Only Tang SimpleStories images appear in the reproduction guide.
    inputs: str = ''
    recipe: str = ''
    # Only greedy F-AWIC images have a record in the greedy qualification guide.
    greedy: str = ''


def project(variant=''):
    base = f'variants/{variant}/' if variant else ''
    return f'[Project]({base}hardware/project/product.gprj), [Tcl]({base}hardware/run.tcl)'


# Editorial descriptions keyed by benchmark ID. Derive the rates, clocks, image
# hashes, package status and (where available) K/V descriptions from the records.
GUIDES = {
    'simplestories-baseline': Guide(
        'F-AWIC baseline', 'Baseline component proofs, DDR signoff open',
        '[90 inputs](host-app/hardware-inputs.json)', project(), 'inference/BUILD.json'),
    'simplestories-kv-protected': Guide(
        'F-AWIC protected K/V, reset-guarded greedy', 'Reset simulation and board tests, DDR violations',
        '[93 inputs, two changes](prebuilt/kv-protected-reset-guarded/RELEASE.json)',
        '[Stage guarded sources](../../evidence/simplestories-tang-reset-guard/README.md#image-and-timing)',
        'kv-protected-reset-guarded/RELEASE.json'),
    PRIOR: Guide(
        'F-AWIC protected K/V, original greedy (historical)', 'Cache component proofs, DDR violations',
        '[93 inputs](host-app/hardware-inputs-kv-protected.json)', project('kv-protected'),
        'kv-protected/BUILD.json'),
    'simplestories-encrypted': Guide(
        'F-AWIC encrypted memory', 'Attention bridge only, DDR signoff open',
        '[100 inputs](host-app/hardware-inputs-encrypted-memory.json)', project('encrypted-memory'),
        'encrypted-memory/BUILD.json'),
    'simplestories-seeded-sampling': Guide(
        'F-AWIC seeded, temperature 1', 'Sampler component proofs, DDR signoff open',
        '[91 inputs](host-app/hardware-inputs-seeded-sampling.json)', project('seeded-sampling')),
    'simplestories-protected-seeded-sampling': Guide(
        'F-AWIC protected K/V and seeded, temperature 1', 'Board tests, DDR violations',
        '[94 input hashes](../../evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json)',
        '[Prebuilt image](prebuilt/protected-seeded-sampling/README.md), no packaged build recipe'),
    'simplestories-signed-update': Guide(
        'S-AWIC signed updates', 'Boot component proofs, DDR signoff open',
        '[105 inputs](variants/signed-update/tang/SOURCE-IDENTITY.json)', project('signed-update/tang')),
    'simplestories-home-authorization': Guide(
        'S-AWIC periodic reauthorization', 'Permission component proofs, timing violations',
        '[112 inputs](variants/home-authorization/SOURCE-IDENTITY.json)', project('home-authorization')),
    'simplestories-combined-sawic-f2': Guide(
        'S-AWIC periodic reauthorization, greedy (UTC)', 'Board tests, routed clocks'),
    'simplestories-guarded-seeded-sawic-f2': Guide(
        'S-AWIC periodic reauthorization, guarded seeded, temperature 1', 'Board tests, routed clocks'),
    'tlm26-moe': Guide('F-AWIC original schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-overlap-r2': Guide('F-AWIC overlapped schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-overlap-r2-50mhz': Guide('F-AWIC overlapped schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-five-layer-external-kv': Guide(
        'F-AWIC protected K/V, zero hold', 'Board tests, DDR signoff open'),
    'qwen3-1.7b': Guide('F-AWIC', 'Reported component proofs, routed clocks'),
    'qwen3-1.7b-protected': Guide('F-AWIC protected K/V', 'Board tests, routed clocks'),
    'qwen3-8b': Guide('F-AWIC', 'Board tests, routed clocks'),
}


def read(path):
    return json.loads((ROOT / path).read_text(encoding='utf-8'))


def index(rows):
    records = {row['id']: row for row in rows}
    if len(records) != len(rows):
        raise ValueError('Duplicate benchmark ID')
    return records


def records():
    selected = index(read('benchmarks/fpga-speed/selection.json')['rows'])
    results = read('benchmarks/fpga-speed/results.json')
    primary = index(results['rows'])
    if primary.keys() != selected.keys():
        raise ValueError('Benchmark selection and results have different IDs')
    for key, row in primary.items():
        source = selected[key]
        if (row['identity'] != source['identity'] or row['package_status'] != source['status']
                or row.get('attention_cache') != source.get('attention_cache')):
            raise ValueError(f'{key} differs between selection and results')

    rows = index(results['rows'] + results['supplemental_rows'])
    if rows.keys() != GUIDES.keys() - {PRIOR}:
        raise ValueError(f'Unmatched guide and benchmark IDs: {rows.keys() ^ (GUIDES.keys() - {PRIOR})}')

    # The benchmark ID now selects the guarded replacement. Never use its rate
    # or identity for the earlier CLI/browser campaign.
    old = read(f'{DEMO}/{CAPTURE}')
    if not old['passed'] or old['counted_cached_outputs'] != 254:
        raise ValueError('Incomplete original greedy capture')
    rows[PRIOR] = dict(identity=old['identity'], rate=old, complete=True,
                       attention_cache='Authenticated in external DDR',
                       package_status=f'[Earlier bitstream and capture]({DEMO}/{CAPTURE})')

    for key, row in rows.items():
        if not row['complete']:
            raise ValueError(f'Incomplete measurement for {key}')
        guide = GUIDES[key]
        if guide.greedy:
            receipt = read(f'{DEMO}/prebuilt/{guide.greedy}')
            digest = receipt['image_sha256'] if 'image_sha256' in receipt else receipt['image']['sha256']
            if digest != row['identity']['fpga_image_sha256']:
                raise ValueError(f'{key} differs from {guide.greedy}')
    return rows


def table(header, rows):
    def line(cells):
        return '| ' + ' | '.join(cells) + ' |'
    return '\n'.join([START, line(header), line(['---'] * len(header)), *map(line, rows), END])


def tables(rows):
    architecture, builds, greedy = [], [], []
    for key, guide in GUIDES.items():
        row = rows[key]
        identity = row['identity']
        if 'clock_hz' in identity:
            mhz = identity['clock_hz'] / 1e6
        elif 'core_clock_mhz' in identity:
            mhz = identity['core_clock_mhz']
        else:
            mhz = identity['clocks_mhz']['core']
        rate = f"{row['rate']['cached_tokens_per_second']:.2f}"
        if key.startswith('simplestories-'):
            model = 'SimpleStories'
        elif key.startswith('tlm26-'):
            model = 'TLM26'
        else:
            model = 'Qwen3-1.7B' if key.startswith('qwen3-1.7b') else 'Qwen3-8B'
        platform = 'Tang' if guide.inputs or model == 'TLM26' else 'F2'
        status = row['package_status'].replace('](', '](../').replace('; ', ' · ')
        cache = row.get('attention_cache')
        if cache is None:
            cache = ('Authenticated and encrypted in external DDR' if key == 'simplestories-encrypted'
                     else 'Unverified external DDR')
        if platform == 'Tang':
            digest = identity['fpga_image_sha256']
            status = f'`{digest[:12]}` · {status}'
        architecture.append((f'{model} · {platform}', guide.name, cache, f'{mhz:g}', rate, status, guide.scope))
        if guide.inputs:
            builds.append((guide.name, guide.inputs, guide.recipe, f'`{digest[:12]}`', rate, guide.scope))
        if guide.greedy:
            greedy.append((guide.name, f'[{digest[:16]}…](prebuilt/{guide.greedy})', rate, guide.scope))

    return {
        'docs/ARCHITECTURE.md': table(
            ['Model · board', 'Configuration', 'K/V', 'MHz', 'Cached tokens/s', 'Image or evidence',
             'Proof and timing scope'], architecture),
        f'{DEMO}/REPRODUCE.md': table(
            ['Tang configuration', 'Input inventory', 'Native entry or release', 'Image SHA-256 prefix',
             'Cached tokens/s', 'Proof and timing scope'], builds),
        f'{DEMO}/GREEDY-QUALIFICATION.md': table(
            ['Tang configuration', 'Supplied image SHA-256', 'Cached tokens/s', 'Proof and timing scope'], greedy),
    }


def check(path, document, expected):
    if document.count(START) != 1 or document.count(END) != 1 or document.index(END) < document.index(START):
        raise ValueError(f'{path}: missing, repeated or misplaced measured-image markers')
    actual = document[document.index(START):document.index(END) + len(END)]
    if actual != expected:
        diff = unified_diff(actual.splitlines(), expected.splitlines(), path, 'benchmark inventory', lineterm='')
        raise ValueError('\n'.join(diff))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--show', action='store_true', help='print expected Markdown instead of checking it')
    args = parser.parse_args()
    expected = tables(records())
    for path, block in expected.items():
        if args.show:
            print(path, block, sep='\n')
        else:
            check(path, (ROOT / path).read_text(encoding='utf-8'), block)
    if not args.show:
        print(f'Checked {len(GUIDES)} measured images across {len(expected)} guides.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, KeyError, ValueError) as error:
        sys.exit(str(error))
