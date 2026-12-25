"""Recheck the two protected board trials against the raw logs and CPU replies."""
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CAPTURE = 'demos/qwen3-1.7b/evidence/protected-common-speed-2026-11-25/'
READOUT = '082a5bd3377212627fc9004df40c7b0fee6ef6261a4651553a50a52bd12953c7'


def check(package=ROOT):
    rows = json.loads((package / 'benchmarks/fpga-speed/selection.json').read_bytes())['rows']
    row, = [r for r in rows if r['id'] == 'qwen3-1.7b-protected']
    if (row['source'] != CAPTURE + 'capture.json'
            or row['evidence_review'] != CAPTURE + 'source-review.json'):
        raise ValueError('Unexpected protected capture paths')
    data = (package / row['source']).read_bytes()
    if hashlib.sha256(data).hexdigest() != READOUT:
        raise ValueError('Protected capture differs')
    capture = json.loads(data)
    review = json.loads((package / row['evidence_review']).read_bytes())
    spec = importlib.util.spec_from_file_location('raw_qwen', package / 'tools/qwen_common_speed_evidence.py')
    raw = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(raw)
    result = raw.verify(package, row, capture, review)
    result.update(public_image=capture['identity']['public_image'],
                  source_manifest_sha256=capture['identity']['source_manifest_sha256'],
                  checkpoint_sha256=capture['identity']['checkpoint_sha256'],
                  model_image_sha256=capture['identity']['model_image_sha256'])
    return result


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))
