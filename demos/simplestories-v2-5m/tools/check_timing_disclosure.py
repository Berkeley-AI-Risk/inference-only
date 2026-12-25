"""Reconstruct the timing-disclosure summary from immutable recorded evidence.

Runs no implementation tool, solver or hardware. Endpoint classes are separate
checks; the vendor global 'setup' union also includes recovery endpoints.
"""
import argparse,gzip,hashlib,json
from pathlib import Path
SS=Path(__file__).resolve().parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_text())
def pin(p):
 b=p.read_bytes();return dict(path=p.relative_to(SS).as_posix(),bytes=len(b),sha256=sha(b))

# These two releases record the report hashes and combined counts. They do
# not distribute the reports. Section 3.1 gives (endpoints, paths, worst ns)
# for each failing check. The optional report arguments verify these rows.
GUARDED = 'kv-protected-reset-guarded'
PROTECTED_SEEDED = 'protected-seeded-sampling'
RECORDED = {
    GUARDED: {
        'setup': (36, 36, -6.379), 'hold': (10, 10, -1.146),
        'recovery': (109, 218, -9.266), 'removal': (0, 0, None),
    },
    PROTECTED_SEEDED: {
        'setup': (36, 36, -5.518), 'hold': (8, 8, -1.137),
        'recovery': (109, 218, -8.960), 'removal': (0, 0, None),
    },
}


def recount(report, expected_digest, table_size):
    raw = report.read_bytes()
    if sha(raw) != expected_digest:
        raise ValueError('Timing report hash differs from the release record')
    tables, totals = {}, {}
    for line in raw.decode('ascii', errors='replace').splitlines():
        line = line.rstrip()
        if line.startswith('3.2 '):
            break
        if line.startswith('<Numbers of ') and ' Violated Endpoints>:' in line:
            totals[line.split()[2].lower()] = int(line.split(':')[1])
        if line.startswith('3.1.') and line.endswith(' Paths Table'):
            kind = line.split()[1].lower()
            tables[kind] = []
        elif tables:
            row = line.split()
            if row and row[0].isdigit():
                tables[kind].append((int(row[0]), float(row[1]), row[2], row[3]))
    if set(tables) != {'setup', 'hold', 'recovery', 'removal'}:
        raise ValueError('Missing path table')
    vendor = ('u_raw_controller/u_ddr3/', 'u_core/u_raw_controller/u_ddr3/')
    destinations, counts, outside = {}, {}, {}
    for kind, paths in tables.items():
        if [n for n, *_ in paths] != list(range(1, table_size + 1)):
            raise ValueError('Incomplete path table')
        bad = [p for p in paths if p[1] < 0]
        other = sum(any(not node.startswith(vendor) for node in p[2:]) for p in bad)
        if other:
            outside[kind] = other
        destinations[kind] = {p[3] for p in bad}
        counts[kind] = (len(destinations[kind]), len(bad),
                        min((p[1] for p in bad), default=None))
    for first, second in [('setup', 'recovery'), ('hold', 'removal')]:
        if len(destinations[first] | destinations[second]) != totals[first]:
            raise ValueError('Endpoint union differs from report summary')
    return counts, totals, outside


def record(image, digest, counts, totals, outside, **sources):
    checks = {kind: dict(negative_endpoints=n, negative_paths=paths,
                         worst_negative_slack_ns=slack)
              for kind, (n, paths, slack) in counts.items()}
    return dict(image_sha256=image, timing_report_sha256=digest, checks=checks,
                global_violated_endpoints=totals, reported_nonvendor_screen_clear=not outside,
                reported_nonvendor_negative_paths=sum(outside.values()),
                complete_timing_signoff=False, timing_qualified=False, **sources)


def protected(name, report):
    folder = SS / 'prebuilt' / name
    path = folder / 'RELEASE.json'
    release = read(path)
    image = pin(folder / release['image_relative_path'])
    if any(image[k] != release['image'][k] for k in ('sha256', 'bytes')):
        raise ValueError('Changed protected image')
    counts = RECORDED[name]
    sources = dict(release_record=pin(path))
    if name == GUARDED:
        if sources['release_record']['sha256'] != '148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8':
            raise ValueError('Changed guarded release record')
        groups = release['open_vendor_ddr_endpoints']
        totals = dict(setup=groups['setup_or_recovery'], hold=groups['hold_or_removal'])
        digest = release['timing_report_sha256']
    else:
        source = SS.parents[1] / 'evidence/simplestories-tang-protected-seeded-board/IMAGE-SOURCE.json'
        receipt = read(source)
        if (sha(source.read_bytes()) != release['native_source_record_sha256']
                or receipt['image_and_model_identities']['candidate'] != release['image']):
            raise ValueError('Protected seeded source does not match the released image')
        timing = receipt['timing']
        groups = timing['vendor_ddr_violated_endpoints']
        totals = dict(setup=groups['setup_recovery'], hold=groups['hold_removal'])
        digest = timing['raw_timing_report']['sha256']
        if any(counts[k][2] != v for k, v in timing['reported_worst_slack_ns'].items()):
            raise ValueError('Protected seeded worst slack differs from source')
        sources['source_record_sha256'] = release['native_source_record_sha256']
    # The two recorded images have no overlapping setup/recovery endpoints
    # and no negative removal endpoints. This is not assumed for other rows.
    if (counts['setup'][0] + counts['recovery'][0] != totals['setup']
            or counts['hold'][0] != totals['hold']):
        raise ValueError('Recorded counts differ from combined totals')
    if report is not None and recount(report, digest, 1024) != (counts, totals, {}):
        raise ValueError('Protected timing breakdown differs from native report')
    return record(image['sha256'], digest, counts, totals, {}, **sources)


def encrypted():
    folder = SS / 'prebuilt/encrypted-memory'
    receipt = read(folder / 'BUILD.json')
    image = pin(folder / receipt['image_relative_path'])
    path = SS / 'evidence/encrypted-memory/timing-inspection.json.gz'
    obj = pin(path)
    raw = gzip.decompress(path.read_bytes())
    audit = json.loads(raw)
    if (obj['sha256'] != 'aa8ad6da6a33ab579c7ea2e9a65390524fae0526367be4469cb6455b4d4b0e38'
            or sha(raw) != receipt['native_timing_inspection_sha256']
            or image['sha256'] != receipt['image_sha256'] or audit['image_sha256'] != image['sha256']
            or receipt['timing_qualified'] is not False):
        raise ValueError('Encrypted image or timing association changed')
    census = audit['complete_endpoint_census']
    if not census['endpoint_census_complete']:
        raise ValueError('Incomplete encrypted timing census')
    checks = {kind: dict(negative_endpoints=row['negative_endpoints'], negative_paths=row['negative_paths'],
                         worst_slack_ns=row['worst_slack_ns'], clock_families=row['families'])
              for kind, row in census['tables'].items()}
    return dict(image_sha256=image['sha256'], timing_inspection_object=obj,
                timing_inspection_sha256=sha(raw), checks=checks,
                global_violated_endpoints=census['global_violated_endpoints'],
                reported_nonvendor_negative_paths=len(census['nonvendor_negative_paths']),
                reported_nonvendor_screen_clear=census['nonvendor_screen_clear'],
                timing_qualified=False, complete_timing_signoff=audit['complete_timing_signoff'])


def build(guarded_report=None, protected_seeded_report=None):
 result = {GUARDED: protected(GUARDED, guarded_report), 'encrypted-memory': encrypted(),
           PROTECTED_SEEDED: protected(PROTECTED_SEEDED, protected_seeded_report)}
 return dict(schema='SimpleStories-recorded-timing-disclosure-v1',scope='Recorded selected-image endpoint census; no new native build, timing closure, hardware execution or physical attestation.',variants=result,global_setup_note='The global setup union includes setup/recovery endpoints. Do not add the per-check endpoint counts as disjoint physical endpoints.')


TABLE_HEADER = '| Image | Setup: count (worst ns) | Hold: count (worst ns) | Recovery: count (worst ns) |'


def render_table(disclosure):
    variants = disclosure['variants']
    def short(name):
        return variants[name]['image_sha256'][:8]
    labels = [
        ('kv-protected-reset-guarded',
         f"K/V-protected, reset-guarded (`{short('kv-protected-reset-guarded')}`)"),
        ('encrypted-memory', 'K/V protection + encrypted memory'),
        (PROTECTED_SEEDED, 'K/V-protected seeded sampling'),
    ]
    rows = [TABLE_HEADER, '| --- | ---: | ---: | ---: |']
    for name, label in labels:
        record = variants[name]
        checks = record['checks']
        if (not record['reported_nonvendor_screen_clear']
                or checks['removal']['negative_endpoints'] != 0):
            raise ValueError('Review the scope of the DDR timing disclosure')
        cells = [label]
        for kind in ('setup', 'hold', 'recovery'):
            check = checks[kind]
            slack = check.get('worst_negative_slack_ns', check.get('worst_slack_ns'))
            if slack is None or slack >= 0 or check['negative_endpoints'] <= 0:
                raise ValueError('Expected a recorded negative slack')
            cells.append(f"{check['negative_endpoints']} (−{-slack:.3f})")
        rows.append('| ' + ' | '.join(cells) + ' |')
    return '\n'.join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--guarded-report', type=Path,
                        help='Recount the original guarded report if available')
    parser.add_argument('--protected-seeded-report', type=Path,
                        help='Recount the protected seeded report if available')
    args = parser.parse_args()
    out = SS / 'benchmarks/timing-disclosure.json'
    page = SS / 'VALIDATION.md'
    result = build(args.guarded_report, args.protected_seeded_report)
    text = page.read_text()
    if text.count(TABLE_HEADER) != 1:
        raise ValueError('Missing or ambiguous timing table')
    start = text.index(TABLE_HEADER)
    end = text.index('\n\n', start)
    if not all(line.startswith('|') for line in text[start:end].splitlines()):
        raise ValueError('Unexpected prose inside the timing table')
    disclosure = read(out)
    if disclosure != result:
        raise ValueError('Timing disclosure differs from its recorded sources')
    table = render_table(disclosure)
    if text[start:end] != table:
        raise ValueError('VALIDATION.md timing table differs from disclosure')
    print(json.dumps(dict(passed=True, images=len(disclosure['variants']),
                          guarded_report_recounted=args.guarded_report is not None,
                          protected_seeded_report_recounted=args.protected_seeded_report is not None,
                          new_timing_run=False, new_hardware_execution=False)))


if __name__ == '__main__':
    main()
