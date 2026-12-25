#!/usr/bin/env python3
"""Offline release-file check. Never opens a device, network or vendor tool.

Checksums detect changed files relative to this package, not a maliciously
replaced repository, a publisher signature or the current FPGA configuration.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat

MODEL_MANIFEST = 'demos/simplestories-v2-5m/MANIFEST.json'
ROOT_CONTRACT = 'tools/release-contract.json'
ROOT_CONTRACT_SHA = '669e3e2531691248c28470f52bbe1e35c96f7c1156a20c2a66fd4aa3c05e25ab'

ASSETS = {'prebuilt/protected-seeded-sampling/project/impl/pnr/shared_product.fs': (
              42303596, '490a58526e6a9593a07e5744779ab6f55d25a8fd4c192df86b34be55c9aee23f'),
 'prebuilt/encrypted-memory/project/impl/pnr/shared_product.fs': (42303596,
                                                                  'cfc8a3d8832b4a2959606f0e9f01c511357ec68380f521b5f28a4fc737edf1d2'),
 'assets/board1-encrypted-model2048.bin': (7265984,
                                           '88da38f3eb64bacc21aa472666b0cc8ea1e516cb04c80e0678f768425e6390eb'),
 'prebuilt/kv-protected-reset-guarded/project/impl/pnr/shared_product.fs': (
              42303596, '0e9a17722a3e9ab1336e27bbe25b576bddbc4a2ca3c507286665a8aa9a76468f'),
 'prebuilt/flash-reader/readonly_flash_reader.fs': (34668952,
                                                    '5c0736fff07d5550dc2b563df009bc9f8922a100b38cbb93db5cf2a7eb7824c9'),
 'assets/board1-real-semantic-image2048.bin': (7265984,
                                               'cad8d015db37a3603e340edfc0009f36d6b12de2bc789d60687011fc700cc3b0'),
 'host-app/assets/tokenizer.json': (86463,
                                    '01b6553da99789d461cec48eed624684a803f259a5177616a67f7391700acf51')}
RECEIPTS = {
    'kv-protected-reset-guarded': '148eb1a9d3c488cdf9c683ccbccd4c9a6665cd00f64c5710653f2dce9698ddd8',
    'protected-seeded-sampling': '88c664709c8ac7c6c3b435c0368c773bee3838ed121df816be5659cb2eb85f51',
}
VARIANTS = {
 'encrypted-memory': ('prebuilt/encrypted-memory',
                      'variants/encrypted-memory/hardware',
                      'hardware-inputs-encrypted-memory.json',
                      100,
                      '3361bbe05cd8ea087553a674ef0b3bcf2071d5131ef0b2f84bff150a1a4ba86b'),
 'kv-protected-reset-guarded': ('prebuilt/kv-protected-reset-guarded',
                  'variants/kv-protected/hardware',
                  'hardware-inputs-kv-protected.json',
                  93,
                  'e70e0053282779af8fd87a2fce6631919afbe7ee35f66b49876520c5c090f7b9')}


def file_identity(path):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_size > 64 * 1024 * 1024:
        raise ValueError('Expected a bounded regular release file')
    digest = hashlib.sha256()
    with path.open('rb') as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b''):
            digest.update(chunk)
    after = path.lstat()
    if (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns, after.st_ctime_ns) != (
            info.st_dev, info.st_ino, info.st_mode, info.st_size, info.st_mtime_ns, info.st_ctime_ns):
        raise ValueError('File changed during verification')
    return {'bytes': info.st_size, 'sha256': digest.hexdigest()}


def checked_path(package, name):
    relative = PurePosixPath(name)
    if not name or relative.is_absolute() or '..' in relative.parts or str(relative) != name or '\\' in name:
        raise ValueError('Unsafe manifest path')
    path = package / relative
    if any(p.is_symlink() for p in (path, *path.parents) if p != package and p.is_relative_to(package)):
        raise ValueError('Linked release path')
    return path


def inventory(package, strict=False):
    package = Path(package).resolve(strict=True)
    manifest_path = checked_path(package, 'MANIFEST.json')
    file_identity(manifest_path)
    manifest = json.loads(manifest_path.read_text())
    for name, expected in manifest['files'].items():
        if file_identity(checked_path(package, name)) != expected:
            raise ValueError('Changed release file: ' + name)
    if strict:
        found = {p.relative_to(package).as_posix() for p in package.rglob('*')
                 if '.git' not in p.relative_to(package).parts and (p.is_symlink() or not p.is_dir())}
        if found != set(manifest['files']) | {'MANIFEST.json'}:
            raise ValueError('Unlisted or missing files in clean release directory')
    return manifest


def verify_repository_contract(package, manifest):
    contract_path = checked_path(package, ROOT_CONTRACT)
    if file_identity(contract_path)['sha256'] != ROOT_CONTRACT_SHA:
        raise ValueError('Reviewed whole-repository byte contract changed')
    contract = json.loads(contract_path.read_text())
    if contract.get('schema') != 'reviewed-whole-repository-byte-contract-v1':
        raise ValueError('Unexpected whole-repository byte contract')
    self_name = 'tools/verify_release.py'
    self_path = checked_path(package, self_name)
    if not self_path.samefile(Path(__file__).resolve()):
        raise ValueError('Shared release checker is outside the selected repository')
    wanted = dict(contract['files'])
    if any(name in wanted for name in (ROOT_CONTRACT, self_name, 'MANIFEST.json')):
        raise ValueError('Whole-repository byte-contract cycle')
    wanted[ROOT_CONTRACT] = file_identity(contract_path)
    wanted[self_name] = file_identity(self_path)
    if manifest['files'] != wanted:
        raise ValueError('Repository manifest differs from reviewed member contract')


def verify(package, strict=False):
    package = Path(package).resolve(strict=True)
    manifest = inventory(package, strict)
    top_manifest = manifest
    top_package = package
    if (package / MODEL_MANIFEST).is_file():
        if manifest.get('model_packages') != {'simplestories-v2-5m': MODEL_MANIFEST}:
            raise ValueError('Unexpected model-package namespace')
        verify_repository_contract(package, manifest)
        model_path = checked_path(package, MODEL_MANIFEST)
        if manifest['files'].get(MODEL_MANIFEST) != file_identity(model_path):
            raise ValueError('Model-package manifest changed')
        package = model_path.parent
        manifest = inventory(package, strict)
        if manifest.get('model_scope') != 'simplestories-v2-5m':
            raise ValueError('Unexpected SimpleStories model scope')
        prefix = package.relative_to(top_package).as_posix() + '/'
        if any(top_manifest['files'].get(prefix+name) != row for name,row in manifest['files'].items()):
            raise ValueError('Model and repository manifests disagree')
    for name, (size, digest) in ASSETS.items():
        if manifest['files'].get(name) != {'bytes': size, 'sha256': digest}:
            raise ValueError('Missing or unexpected selected asset: ' + name)
    counts = {}
    vendor = json.loads((package / 'VENDOR-DEPENDENCIES.json').read_text())['not_included']
    for variant, expected_hash in RECEIPTS.items():
        prebuilt = 'prebuilt/' + variant
        raw = checked_path(package, prebuilt + '/RELEASE.json').read_bytes()
        receipt = json.loads(raw)
        path = 'project/impl/pnr/shared_product.fs'
        model = 'assets/board1-real-semantic-image2048.bin'
        if (hashlib.sha256(raw).hexdigest() != expected_hash
                or receipt.get('schema') != 'fixed-fpga-board-tested-prebuilt-v1'
                or receipt.get('variant') != variant or receipt.get('image_relative_path') != path
                or receipt['image'] != manifest['files'][prebuilt + '/' + path]
                or receipt.get('model_relative_path', receipt['model'].get('path')) != model
                or {k: receipt['model'][k] for k in ('bytes', 'sha256')} != manifest['files'][model]):
            raise ValueError('Incorrect board-tested image association: ' + variant)
    for variant, (prebuilt, hardware, inventory_name, count, inventory_sha) in VARIANTS.items():
        if variant == 'kv-protected-reset-guarded':
            release = json.loads((package / prebuilt / 'RELEASE.json').read_bytes())
            path = 'host-app/' + inventory_name
            if release['original_inputs'] != {'path': path, 'sha256': manifest['files'][path]['sha256']}:
                raise ValueError('Reset-guarded inventory differs from receipt')
        else:
            receipt = json.loads((package / prebuilt / 'BUILD.json').read_text())
            if not all(receipt.get(k) is True for k in ('flow_completed', 'source_inputs_verified', 'source_inputs_unchanged')):
                raise ValueError('Unsuccessful prebuilt build receipt: ' + variant)
            expected = ASSETS[prebuilt + '/project/impl/pnr/shared_product.fs']
            if (receipt['schema'] != 'fixed-fpga-local-build-v1' or receipt['image_sha256'] != expected[1]
                    or receipt.get('variant') != variant or receipt['hardware_inputs_sha256'] != inventory_sha
                    or receipt.get('timing_qualified') is not False
                    or receipt['image_relative_path'] != 'project/impl/pnr/shared_product.fs'):
                raise ValueError('Incorrect prebuilt image association: ' + variant)
        inputs = json.loads((package / 'host-app' / inventory_name).read_text())
        canonical = (json.dumps(inputs, sort_keys=True, separators=(',', ':')) + '\n').encode()
        if hashlib.sha256(canonical).hexdigest() != inventory_sha or len(inputs) != count:
            raise ValueError('Hardware source identity mismatch: ' + variant)
        external = {}
        for name, digest in inputs.items():
            if name.startswith('project/official/'):
                external[name.removeprefix('project/')] = digest
            elif manifest['files'][hardware + '/' + name]['sha256'] != digest:
                raise ValueError('Selected hardware source changed: ' + variant)
        if external != vendor:
            raise ValueError('Unexpected vendor inputs: ' + variant)
        counts[variant] = len(inputs)
    return {'passed': True, 'files': len(top_manifest['files']) + 1, 'selected_assets': len(ASSETS),
        'hardware_inputs': counts, 'manifest_sha256': file_identity(top_package / 'MANIFEST.json')['sha256'],
        'hardware_access': False, 'network_access': False, 'timing_qualified': False,
        'scope': 'Local release-file integrity and selected build/source association, not physical attestation or whole-chip certification.'}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--package', type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument('--strict', action='store_true', help='Reject unlisted files in a clean export (except .git)')
    args = ap.parse_args()
    print(json.dumps(verify(args.package, args.strict), indent=2, sort_keys=True))


if __name__ == '__main__': main()
