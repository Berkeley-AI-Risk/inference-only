"""Static four-shard weight layout for the unchanged fixed Qwen3-8B numerics.

The projection engines own output tiles t % 4. Group each engine's tiles
contiguously in the external image, so independent sequential private readers
do not prefetch the other engines' weights or collide on most cache slots.
Only complete 32-row code tiles move. Scales, embeddings, norms, rotary values,
padding, shapes and all numerical values remain unchanged. A new image identity,
immutable page roots and matching fixed address decoder are required.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import difflib
import json
import mmap
from pathlib import Path
import shutil
import sys
import time

from prepare_parallel_projection import HERE, PARENT, PARENT_SHA, digest, replace
from layout_sha import sha

TOOLS = HERE/'tools'
sys.path.insert(0, str(TOOLS))
from generate_model_address import domains, shift_sum
from model_geometry import Geometry, model_layout

ORIGINAL = HERE/'inputs/model-export'
IMAGE_SHA = 'a1e8a91912dfa79fb602601e256a4a07da64c57dda146529c08886532d42f833'
SHARDS = 4


def geometry():
    return Geometry.from_config(json.loads((HERE/'sources/pinned/config.json').read_text()))


def decoder(original, g):
    """Only the code-tile address expression changes; scales retain row order."""
    aw = model_layout(g)['address_bits']
    source = replace(original, ' reg [33:0] tile_offset;',
        " wire [33:0] shard_wide={32'b0,request_index[1:0]};\n"
        ' reg [33:0] tile_offset;')
    matrices = {m['kind']:m for m in model_layout(g)['matrices'] if m['layer'] == 0}
    for kind, matrix in matrices.items():
        if matrix['tiles'] % SHARDS:
            raise ValueError('Non-integral fixed shard')
        lines = [line for line in source.splitlines()
                 if line.startswith(f"  3'd{kind}:begin codes_base=")]
        if len(lines) != 1:
            raise ValueError('Missing/duplicate fixed decoder operation')
        old = shift_sum('index_wide', matrix['tile_bytes'], aw)
        # Constant shifts/adds, not a runtime multiplication or shape interface.
        physical = f"((index_wide >> 2) + ({shift_sum('shard_wide', matrix['tiles']//SHARDS, aw)}))"
        new = shift_sum(physical, matrix['tile_bytes'], aw)
        changed = replace(lines[0], 'tile_offset='+old+';', 'tile_offset='+new+';')
        source = replace(source, lines[0], changed)
    return source


def mapped_tile(tile, tiles):
    if not 0 <= tile < tiles or tiles % SHARDS:
        raise ValueError('Invalid fixed tile')
    return (tile % SHARDS)*(tiles//SHARDS)+tile//SHARDS


def export(output, workers=8):
    start = time.monotonic()
    g = geometry()
    layout = model_layout(g)
    parent = json.loads((PARENT/'GENERATED.json').read_text())
    original = json.loads((ORIGINAL/'FINISHED.json').read_text())
    verified = json.loads((ORIGINAL/'CONTENT-VERIFIED.json').read_text())
    image = ORIGINAL/'model.bin'
    if (digest(PARENT/'GENERATED.json') != PARENT_SHA
        or digest(PARENT/'design/qwen_model_address.sv') != parent['files']['design/qwen_model_address.sv']['sha256']
        or not original['passed'] or not verified['passed']
        or original['image_sha256'] != IMAGE_SHA or verified['image_sha256'] != IMAGE_SHA
        or sha(image) != IMAGE_SHA or image.stat().st_size != layout['image_bytes']
        or json.loads((ORIGINAL/'layout.json').read_text()) != layout):
        raise ValueError('Changed original model/layout/decoder')
    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    shutil.copy2(Path(__file__), output/Path(__file__).name)
    before = (PARENT/'design/qwen_model_address.sv').read_text()
    after = decoder(before, g)
    (output/'qwen_model_address.sv').write_text(after)
    (output/'ADDRESS.diff').write_text(''.join(difflib.unified_diff(
        before.splitlines(True), after.splitlines(True),
        fromfile='frozen/qwen_model_address.sv', tofile='four-shard/qwen_model_address.sv')))
    (output/'domains.txt').write_text(''.join(
        f'{i} {base} {count} {size} {stride}\n'
        for i, (base, count, size, stride) in enumerate(domains(g))))
    layout.update(schema='qwen3-private-four-shard-layout-v1',
                  codes_order='[shard(t%4), tile_in_shard(t//4), column_group8, row_within32, byte_within8]',
                  fixed_projection_shards=SHARDS)
    for matrix in layout['matrices']:
        matrix['tiles_per_shard'] = matrix['tiles']//SHARDS
    (output/'layout.json').write_text(json.dumps(layout, indent=2, sort_keys=True)+'\n')
    record = dict(schema='private-qwen8b-four-shard-export-v1', passed=False, scope=__doc__,
                  source_image_sha256=IMAGE_SHA, parent_manifest_sha256=PARENT_SHA,
                  source_verification_sha256=digest(ORIGINAL/'CONTENT-VERIFIED.json'),
                  image_bytes=original['image_bytes'], model_id=original['model_id'],
                  source_revision=original['source_revision'],
                  numerical_contract=original['numerical_contract'], geometry=original['geometry'],
                  generator_sha256=digest(output/Path(__file__).name), workers=workers,
                  integrated_into_machine=False, fpga_qualified=False)
    def save(name):
        (output/name).write_text(json.dumps(record, indent=2, sort_keys=True)+'\n')
    save('STARTED.json')
    print('Repacking exact model tiles: '+str(output), flush=True)
    try:
        before_stat = image.stat()
        with image.open('rb') as srcfile, (output/'model.bin').open('x+b') as dstfile:
            dstfile.truncate(layout['image_bytes'])
            with mmap.mmap(srcfile.fileno(), 0, access=mmap.ACCESS_READ) as src, mmap.mmap(
                    dstfile.fileno(), 0, access=mmap.ACCESS_WRITE) as dst:
                # Forward construction iterates by shard then original tile.
                def copy_matrix(matrix):
                    n, size, base = matrix['tiles'], matrix['tile_bytes'], matrix['codes_offset']
                    position = base
                    for stream in range(SHARDS):
                        for tile in range(stream, n, SHARDS):
                            source = base+tile*size
                            dst[position:position+size] = src[source:source+size]
                            position += size
                    if position != base+matrix['codes_bytes']:
                        raise ValueError('Incomplete matrix copy')
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    list(pool.map(copy_matrix, layout['matrices']))
                codes_end = layout['regions'][0]['bytes']
                for base in range(codes_end, len(src), 8*1024**2):
                    end = min(base+8*1024**2, len(src))
                    dst[base:end] = src[base:end]
                dst.flush()
        # Independent inverse comparison re-opens the result read-only. Visit
        # every original tile, not the forward loop's consecutive destinations.
        with image.open('rb') as srcfile, (output/'model.bin').open('rb') as dstfile:
            with mmap.mmap(srcfile.fileno(), 0, access=mmap.ACCESS_READ) as src, mmap.mmap(
                    dstfile.fileno(), 0, access=mmap.ACCESS_READ) as dst:
                def check_matrix(matrix):
                    n, size, base = matrix['tiles'], matrix['tile_bytes'], matrix['codes_offset']
                    seen = set()
                    for tile in range(n):
                        physical = mapped_tile(tile, n)
                        seen.add(physical)
                        if src[base+tile*size:base+(tile+1)*size] != dst[base+physical*size:base+(physical+1)*size]:
                            raise ValueError('Changed numerical weights: '+matrix['name'])
                    if seen != set(range(n)):
                        raise ValueError('Non-bijective tile mapping')
                    return matrix['codes_bytes']
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    checked_codes = sum(pool.map(check_matrix, layout['matrices']))
                checked_tail = 0
                for base in range(codes_end, len(src), 8*1024**2):
                    end = min(base+8*1024**2, len(src))
                    if src[base:end] != dst[base:end]:
                        raise ValueError('Changed scales/embedding/norms/rotary/padding')
                    checked_tail += end-base
        after_stat = image.stat()
        if any(getattr(before_stat, key) != getattr(after_stat, key)
               for key in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns')) or sha(image) != IMAGE_SHA:
            raise ValueError('Source changed during layout export')
        if checked_codes+checked_tail != layout['image_bytes']:
            raise ValueError('Incomplete byte verification')
        record.update(passed=True, image_sha256=sha(output/'model.bin'),
                      all_quantized_codes_checked=checked_codes, unchanged_tail_bytes_checked=checked_tail,
                      matrix_count=len(layout['matrices']), layout_sha256=digest(output/'layout.json'),
                      decoder_sha256=digest(output/'qwen_model_address.sv'),
                      domains_sha256=digest(output/'domains.txt'), elapsed_seconds=time.monotonic()-start,
                      completed_utc=datetime.now(timezone.utc).isoformat())
        save('FINISHED.json')
        proof = dict(passed=True, image_sha256=record['image_sha256'],
                     scope='Full byte-for-byte inverse permutation against verified frozen image; no changed numerical values',
                     original_content_verification_sha256=record['source_verification_sha256'],
                     original_image_sha256=IMAGE_SHA, all_quantized_codes_checked=checked_codes,
                     unchanged_tail_bytes_checked=checked_tail, matrix_count=len(layout['matrices']),
                     checker_sha256=record['generator_sha256'], export_receipt_sha256=digest(output/'FINISHED.json'))
        (output/'CONTENT-VERIFIED.json').write_text(json.dumps(proof, indent=2, sort_keys=True)+'\n')
        print(json.dumps(dict(passed=True, output=str(output), image_sha256=record['image_sha256'],
                              bytes_checked=checked_codes+checked_tail)), flush=True)
    except BaseException as error:
        record['error'] = repr(error)
        save('FAILED.json')
        raise


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--workers', type=int, choices=range(1, 33), default=8)
    args = parser.parse_args()
    export(args.output, args.workers)
