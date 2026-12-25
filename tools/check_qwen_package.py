"""Offline Qwen source/report/reference checks; no hardware or cloud access."""
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def check(package=ROOT):
    demo = package/'demos/qwen3-1.7b'
    builder = module('qwen_package_build', demo/'tools/prepare_hardware.py')
    inputs, implementation = builder.verify(demo)
    board = module('qwen_record', package/'tools/check_qwen_measurements.py').check(package)
    need(not board['public_image'] and board['source_manifest_sha256'] ==
         implementation['source_bundle_manifest_sha256'], 'Wrong protected hardware selection')
    reference = json.loads((demo/'evidence/reference/CHECKS.json').read_text())
    need(reference['passed'] is True and reference['tensors_compared'] == 507
         and reference['all_tensor_values_equal'] is True, 'Missing complete loader comparison')
    need(sha(demo / 'evidence/reference/CHECKS.json') ==
         'f12a1b02a4bc3716820005fb703c02ead869d3b2ee8e5a181766c970782b37f4',
         'Changed source record')
    for name, expected in reference['source_sha256'].items():
        if name == 'reference/run_reference.py':
            need(expected == '3a92d02d917d30934152da284460fa14f58861e004250928021fc7c971b4bcaa',
                 'Wrong recorded CPU campaign driver')
        else:
            need(sha(builder.checked_path(demo, name)) == expected, 'Changed numerical source: '+name)
    need(board['model_image_sha256'] == reference['model_image_sha256'], 'Wrong numerical model')
    full = json.loads((demo/'evidence/reference/portable-reference-all-mps.json').read_bytes())
    cases = {tuple(case['prompt_tokens']): case['tokens'] for case in full['cases']}
    need(len(cases) == 7, 'Missing distinct numerical prompt')
    token_counts = {}
    for name, identity in reference['token_runs'].items():
        path = builder.checked_path(demo/'evidence/reference', name)
        need(sha(path) == identity['sha256'] and path.stat().st_size == identity['bytes'],
             'Changed reference result')
        record = json.loads(path.read_text())
        need(record['passed'] is True and record['hardware_access'] is False
             and record['software_reference_only'] is True
             and record['measurements_sha256'] == reference['recorded_measurements_sha256'],
             'Reference result scope or input mismatch')
        # The two independent software records agree on their shared prefixes.
        seen, count = set(), 0
        for row in record['cases']:
            key = tuple(row['prompt_tokens'])
            need(key in cases and row['tokens'] == cases[key][:len(row['tokens'])],
                 'Numerical reference result disagrees')
            seen.add(key)
            count += len(row['tokens'])
        need(count == record['compared_tokens'], 'Wrong reference token count')
        if record['campaign'] == 'all':
            need(seen == set(cases) and count == sum(map(len, cases.values())),
                 'Incomplete distinct-prompt regeneration')
        token_counts[record['backend']] = count
    need(token_counts == {'cpu': 15, 'mps': 435}, 'Missing CPU or full reference result')
    return dict(passed=True, frozen_inputs=len(inputs), board_token_comparisons=board['compared_tokens'],
                reference_tensors=507, recorded_reference_tokens=token_counts,
                public_image=board['public_image'], independent_install_verified=False,
                hardware_access=False, network_access=False,
                scope='Checks packaged evidence; does not rerun inference, implementation tools or formal proofs.')


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
