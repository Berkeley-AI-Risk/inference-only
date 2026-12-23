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
def stored(capsule,logical):
 row=capsule['bindings'][logical];p=SS/row['portable']['path'];raw=p.read_bytes()
 if len(raw)!=row['portable']['bytes'] or sha(raw)!=row['portable']['sha256']:raise ValueError('Changed compressed evidence')
 value=gzip.decompress(raw)
 if len(value)!=row['original']['bytes'] or sha(value)!=row['original']['sha256']:raise ValueError('Changed original evidence')
 return json.loads(value),pin(p)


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


def protected(name, original, report):
    folder = SS / 'prebuilt' / name
    path = folder / 'RELEASE.json'
    release = read(path)
    image = pin(folder / release['image_relative_path'])
    if any(image[k] != release['image'][k] for k in ('sha256', 'bytes')):
        raise ValueError('Changed protected image')
    counts = RECORDED[name]
    sources = dict(release_record=pin(path))
    if name == GUARDED:
        if (sources['release_record']['sha256'] != '148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8'
                or release['original_image_sha256'] != original['image_sha256']):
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


def signed(periodic):
    if periodic:
        folder = SS / 'variants/home-authorization'
        product, review, key = 'home_product', 'TIMING-REVIEW.json', 'bitstream_sha256'
    else:
        folder = SS / 'variants/signed-update/tang'
        product, review, key = 'swic_product', 'REVIEW.json', 'sha256'
    evidence = folder / 'evidence/repair-native-2026-11-05'
    receipt = read(evidence / review)
    image = pin(folder / 'prebuilt' / (product + '.fs'))
    if image['sha256'] != receipt[key]:
        raise ValueError('Signed-update image differs from timing review')
    digest = receipt['timing_report_sha256']
    counts, totals, outside = recount(evidence / (product + '.tr'), digest, 256)
    if outside != ({'hold': 22} if periodic else {}):
        raise ValueError('Review the hold warning for the periodic image')
    return record(image['sha256'], digest, counts, totals, outside,
                  timing_review=pin(evidence / review))


def build(guarded_report=None, protected_seeded_report=None):
 result={}
 for variant,folder in [('baseline','inference'),('kv-protected','kv-protected'),('encrypted-memory','encrypted-memory')]:
  path=SS/'evidence/current-greedy'/f'{variant}-CAPSULE.json';capsule=read(path);receipt,_=stored(capsule,capsule['roles']['build']);build=read(SS/'prebuilt'/folder/'BUILD.json')
  if receipt['image_sha256']!=build['image_sha256'] or receipt['timing_qualified'] is not False:raise ValueError('Selected native build association changed')
  wanted=receipt['native_timing_inspection_sha256'];matches=[k for k,v in capsule['bindings'].items() if v['original']['sha256']==wanted]
  if len(matches)!=1:raise ValueError('Ambiguous timing inspection')
  audit,obj=stored(capsule,matches[0]);c=audit['complete_endpoint_census']
  if not c['endpoint_census_complete'] or audit['image_sha256']!=build['image_sha256']:raise ValueError('Incomplete or wrong-image timing census')
  checks={k:dict(negative_endpoints=v['negative_endpoints'],negative_paths=v['negative_paths'],worst_slack_ns=v['worst_slack_ns'],clock_families=v['families']) for k,v in c['tables'].items()}
  result[variant]=dict(image_sha256=build['image_sha256'],evidence_capsule=pin(path),timing_inspection_object=obj,timing_inspection_sha256=wanted,checks=checks,global_violated_endpoints=c['global_violated_endpoints'],reported_nonvendor_negative_paths=len(c['nonvendor_negative_paths']),reported_nonvendor_screen_clear=c['nonvendor_screen_clear'],timing_qualified=False,complete_timing_signoff=audit['complete_timing_signoff'],captured_action_flags={k:capsule[k] for k in ['phase','release_qualified','semantic_closure_replay_pending','final_release_index']})
 p=SS/'evidence/seeded-sampling/current-native-summary-v8-baseline-selected-native.json';s=read(p);b=read(SS/'prebuilt/seeded-sampling/BUILD.json')
 if s['image_sha256']!=b['image_sha256'] or s['source_audit']['sha256']!=b['native_timing_inspection_sha256'] or not s['endpoint_census_complete'] or b['timing_qualified'] is not False:raise ValueError('Seeded native binding changed')
 checks={}
 for k,v in s['negative_endpoint_tables'].items():
  paths=v['negative_paths'];checks[k]=dict(negative_endpoints=v['negative_endpoint_count'],negative_paths=v['negative_path_count'],worst_negative_slack_ns=min([p['slack_ns'] for p in paths],default=None),all_listed_negative_paths_vendor_ddr=all(p['vendor_ddr'] for p in paths))
 result['seeded-sampling']=dict(image_sha256=b['image_sha256'],native_summary=pin(p),source_timing_report=s['source_timing_report'],checks=checks,global_violated_endpoints=s['global_violated_endpoints'],reported_nonvendor_screen_clear=s['nonvendor_screen_clear'],timing_qualified=False,complete_timing_signoff=s['complete_timing_signoff'])
 result[GUARDED] = protected(GUARDED, result['kv-protected'], guarded_report)
 result[PROTECTED_SEEDED] = protected(PROTECTED_SEEDED, None, protected_seeded_report)
 result['signed-update'] = signed(periodic=False)
 result['home-authorization'] = signed(periodic=True)
 return dict(schema='SimpleStories-recorded-timing-disclosure-v1',scope='Recorded selected-image endpoint census; no new native build, timing closure, hardware execution or physical attestation.',variants=result,global_setup_note='The global setup union includes setup/recovery endpoints. Do not add the per-check endpoint counts as disjoint physical endpoints.')


TABLE_HEADER = '| Image | Setup: count (worst ns) | Hold: count (worst ns) | Recovery: count (worst ns) |'


def render_table(disclosure):
    variants = disclosure['variants']
    def short(name):
        return variants[name]['image_sha256'][:8]
    labels = [
        ('baseline', 'Authenticated weights'),
        ('kv-protected', f"K/V-protected, original (`{short('kv-protected')}`)"),
        ('kv-protected-reset-guarded',
         f"K/V-protected, reset-guarded (`{short('kv-protected-reset-guarded')}`)"),
        ('encrypted-memory', 'K/V protection + encrypted memory'),
        ('seeded-sampling', 'Seeded sampling'),
        (PROTECTED_SEEDED, 'K/V-protected seeded sampling'),
        ('signed-update', 'S-AWIC'),
        ('home-authorization', 'S-AWIC with periodic reauthorization'),
    ]
    rows = [TABLE_HEADER, '| --- | ---: | ---: | ---: |']
    for name, label in labels:
        record = variants[name]
        checks = record['checks']
        if (record['reported_nonvendor_screen_clear'] != (name != 'home-authorization')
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
    parser.add_argument('--write', action='store_true',
                        help='Regenerate the JSON and only the timing table in VALIDATION.md')
    parser.add_argument('--guarded-report', type=Path,
                        help='Recount the original guarded report if available')
    parser.add_argument('--protected-seeded-report', type=Path,
                        help='Recount the protected seeded report if available')
    args = parser.parse_args()
    out = SS / 'evidence/timing-disclosure.json'
    page = SS / 'VALIDATION.md'
    result = build(args.guarded_report, args.protected_seeded_report)
    text = page.read_text()
    if text.count(TABLE_HEADER) != 1:
        raise ValueError('Missing or ambiguous timing table')
    start = text.index(TABLE_HEADER)
    end = text.index('\n\n', start)
    if not all(line.startswith('|') for line in text[start:end].splitlines()):
        raise ValueError('Unexpected prose inside the timing table')
    if args.write:
        tmp = out.with_suffix('.tmp')
        tmp.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
        tmp.replace(out)
    disclosure = read(out)
    if disclosure != result:
        raise ValueError('Timing disclosure differs from its recorded sources')
    table = render_table(disclosure)
    if args.write:
        page.write_text(text[:start] + table + text[end:])
    elif text[start:end] != table:
        raise ValueError('VALIDATION.md timing table differs from disclosure')
    print(json.dumps(dict(passed=True, images=len(disclosure['variants']),
                          guarded_report_recounted=args.guarded_report is not None,
                          protected_seeded_report_recounted=args.protected_seeded_report is not None,
                          new_timing_run=False, new_hardware_execution=False)))


if __name__ == '__main__':
    main()
