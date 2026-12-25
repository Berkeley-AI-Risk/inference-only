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
START = '<!-- MEASURED-IMAGES:START -->'
END = '<!-- MEASURED-IMAGES:END -->'


@dataclass(frozen=True)
class Guide:
    name: str
    scope: str
    # Only Tang SimpleStories images appear in the reproduction guide.
    inputs: str = ''
    recipe: str = ''
    # Supplied Tang identity for boards with a packaged receipt.
    receipt: str = ''


def project(variant=''):
    base = f'variants/{variant}/' if variant else ''
    return f'[Project]({base}hardware/project/product.gprj), [Tcl]({base}hardware/run.tcl)'


# Editorial descriptions keyed by benchmark ID. Derive the rates, clocks, image
# hashes, package status and (where available) K/V descriptions from the records.
GUIDES = {
    'simplestories-kv-protected': Guide(
        'F-AWIC protected K/V, reset-guarded greedy', 'Reset simulation and board tests, DDR violations',
        '[93 inputs, two changes](prebuilt/kv-protected-reset-guarded/RELEASE.json)',
        '[Stage guarded sources](../../evidence/simplestories-tang-reset-guard/README.md#image-and-timing)',
        'kv-protected-reset-guarded/RELEASE.json'),
    'simplestories-encrypted': Guide(
        'F-AWIC encrypted memory', 'Attention bridge only, DDR signoff open',
        '[100 inputs](host-app/hardware-inputs-encrypted-memory.json)', project('encrypted-memory'),
        'encrypted-memory/BUILD.json'),
    'simplestories-protected-seeded-sampling': Guide(
        'F-AWIC protected K/V and seeded, temperature 1', 'Board tests, DDR violations',
        '[94 input hashes](../../evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json)',
        '[Prebuilt image](prebuilt/protected-seeded-sampling/README.md), no packaged build recipe',
        'protected-seeded-sampling/RELEASE.json'),
    'simplestories-combined-sawic-f2': Guide(
        'S-AWIC periodic reauthorization, greedy (UTC)', 'Board tests, private image'),
    'simplestories-guarded-seeded-sawic-f2': Guide(
        'S-AWIC periodic reauthorization, guarded seeded, temperature 1', 'Board tests, private image'),
    'tlm26-moe': Guide('F-AWIC original schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-overlap-r2': Guide('F-AWIC overlapped schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-overlap-r2-50mhz': Guide('F-AWIC overlapped schedule', 'Board tests, DDR signoff open'),
    'tlm26-moe-five-layer-external-kv': Guide(
        'F-AWIC protected K/V, zero hold', 'Board tests, DDR signoff open'),
    'qwen3-1.7b-protected': Guide('F-AWIC protected K/V', 'Board tests, private image'),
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
    if rows.keys() != GUIDES.keys():
        raise ValueError(f'Unmatched guide and benchmark IDs: {rows.keys() ^ GUIDES.keys()}')

    for key, row in rows.items():
        if not row['complete']:
            raise ValueError(f'Incomplete measurement for {key}')
        guide = GUIDES[key]
        if guide.receipt:
            receipt = read(f'{DEMO}/prebuilt/{guide.receipt}')
            digest = receipt['image_sha256'] if 'image_sha256' in receipt else receipt['image']['sha256']
            if digest != row['identity']['fpga_image_sha256']:
                raise ValueError(f'{key} differs from {guide.receipt}')
    return rows


def table(header, rows):
    def line(cells):
        return '| ' + ' | '.join(cells) + ' |'
    return '\n'.join([START, line(header), line(['---'] * len(header)), *map(line, rows), END])


def tables(rows):
    architecture, builds = [], []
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
        elif key.startswith('qwen3-1.7b'):
            model = 'Qwen3-1.7B'
        else:
            raise ValueError(f'Unknown benchmark family: {key}')
        platform = 'Tang' if guide.inputs or model == 'TLM26' else 'F2'
        status = row['package_status'].replace('](', '](../').replace('; ', ' · ')
        cache = row.get('attention_cache')
        if cache is None:
            if key != 'simplestories-encrypted':
                raise ValueError('Missing K/V description: ' + key)
            cache = 'Authenticated and encrypted in external DDR'
        if platform == 'Tang':
            digest = identity['fpga_image_sha256']
            status = f'`{digest[:12]}` · {status}'
        architecture.append((f'{model} · {platform}', guide.name, cache, f'{mhz:g}', rate, status, guide.scope))
        if guide.inputs:
            builds.append((guide.name, guide.inputs, guide.recipe, f'`{digest[:12]}`', rate, guide.scope))

    return {
        'docs/ARCHITECTURE.md': table(
            ['Model · board', 'Configuration', 'K/V', 'MHz', 'Cached tokens/s', 'Image or evidence',
             'Proof and timing scope'], architecture),
        f'{DEMO}/REPRODUCE.md': table(
            ['Tang configuration', 'Input inventory', 'Native entry or release', 'Image SHA-256 prefix',
             'Cached tokens/s', 'Proof and timing scope'], builds),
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
