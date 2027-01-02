"""Compare every recorded reply of the board with the software reference. Standard library only; no board or model."""
from collections import Counter
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(name):
    return [json.loads(line) for line in (HERE / name).read_text(encoding='utf-8').splitlines()]


def check(cases, replies):
    expected = {c['name']: c for c in cases}
    if len(expected) != len(cases):
        raise ValueError('duplicate case')
    first = [r['case'] for r in replies if r['kind'] == 'first']
    if sorted(first) != sorted(expected):
        raise ValueError('not every case ran exactly once')
    kinds = {'first': len(cases), 'cut short': 3, 'after cut': 3, 'again': 5, 'after refusal': 1}
    if Counter(r['kind'] for r in replies) != kinds:
        raise ValueError('a run is missing or extra')
    for r in replies:
        case = expected[r['case']]
        want = case['expected'][:len(r['tokens'])] if r['kind'] == 'cut short' else case['expected']
        if not r['tokens'] or r['tokens'] != want or r['prompt_tokens'] != len(case['prompt_tokens']):
            raise ValueError(f"{r['case']} ({r['kind']}) differs from the reference")
    return dict(runs=len(replies), different_prompts=len({tuple(c['prompt_tokens']) for c in cases}),
                output_tokens=sum(len(r['tokens']) for r in replies), all_equal_reference=True)


if __name__ == '__main__':
    cases, replies = read('cases.jsonl'), read('replies.jsonl')
    print(json.dumps(check(cases, replies)))
    changed = json.loads(json.dumps(replies))
    changed[-1]['tokens'][-1] ^= 1
    for wrong in (changed, replies[:-1], replies + replies[-1:]):  # controls: a changed, missing or extra run
        try:
            check(cases, wrong)
        except ValueError:
            continue
        raise SystemExit('the check missed a changed, missing or extra run')
