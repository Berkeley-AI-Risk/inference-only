"""Choose the two long RTL simulations. Only an explicit, verified skip saves a run."""
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

QWEN = 'demos/qwen3-1.7b/variants/protected-kv-simulation/prefetch'
COMBINED = 'demos/simplestories-v2-5m/variants/combined-security-simulation'
WORKFLOW = '.github/workflows/long-simulations.yml'
SELECTOR = 'tools/hardware_ci/select_simulations.py'
TOOLCHAIN = 'tools/hardware_ci/toolchain.json'
LABELS = {'qwen': 'Qwen paired prefetch', 'combined': 'Combined SimpleStories'}
# check_sources() in prefetch/run.py also rejects new, unlisted compiler files.
SCANNED = {'demos/qwen3-1.7b/hardware/design', str(PurePosixPath(QWEN).parent / 'rtl')}
SUFFIXES = {'.sv', '.v', '.vi', '.vh', '.cpp', '.h', '.hpp'}


def changed_files(root, event, base, head):
    """Compare the two actual trees, including all parents' effects on a merge."""
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root, timeout=60, stderr=subprocess.PIPE)

    if not all(isinstance(sha, str) and re.fullmatch('[0-9a-f]{40}', sha) and sha != '0' * 40 for sha in (base, head)):
        raise ValueError('missing comparison SHA')
    if git('rev-parse', 'HEAD').strip().decode() != head:
        raise ValueError('checkout differs from event')
    if event == 'pull_request':
        # The simulation tests GitHub's proposed merge, not the branch tip.
        if (git('rev-parse', 'HEAD^1').strip().decode() != base
                or not git('rev-parse', '--verify', 'HEAD^2').strip()):
            raise ValueError('unexpected pull request base')
    diff = git('diff', '--no-ext-diff', '--no-textconv', '--no-renames', '--name-only',
               '--ignore-submodules=none', '-z', base, head, '--')
    return {path.decode() for path in diff.split(b'\0') if path}


def inputs(root, job):
    """Read the same package-relative and repository-relative names as the runners."""
    paths = set()

    def add(table, prefix=''):
        if not isinstance(table, dict) or not table:
            raise ValueError('empty input table')
        for name, record in table.items():
            if (not isinstance(record, dict) or type(record.get('bytes')) is not int
                    or record['bytes'] < 0 or not re.fullmatch('[0-9a-f]{64}', record.get('sha256', ''))):
                raise ValueError('malformed input record')
            path = PurePosixPath(name)
            if path.is_absolute() or '..' in path.parts or str(path) != name or not path.parts:
                raise ValueError('unexpected input path')
            paths.add(prefix + name)

    if job == 'qwen':
        data = json.loads((root / QWEN / 'INPUTS.json').read_bytes())
        if data['schema'] != 'qwen17-prefetch-portable-inputs-v1':
            raise ValueError('unknown prefetch schema')
        add(data['public_files'])
        add(data['package_files'], QWEN + '/')
        compiler = data['compiler_public_files']
        if not isinstance(compiler, list) or not compiler or not set(compiler) <= set(data['public_files']):
            raise ValueError('unlisted compiler input')
        paths.add(TOOLCHAIN)
    else:
        data = json.loads((root / COMBINED / 'SOURCE-INPUTS.json').read_bytes())
        if data['schema'] != 'combined-security-simulation-inputs-v1':
            raise ValueError('unknown replay schema')
        add(data['files'])
    if any(not (root / path).is_file() or (root / path).is_symlink() for path in paths):
        raise ValueError('missing or indirect input')
    return paths


def affected(root, job, changed):
    folder = QWEN if job == 'qwen' else COMBINED
    if any(path == folder or path.startswith(folder + '/') for path in changed):
        return True
    if job == 'qwen' and any(str(p.parent) in SCANNED and p.suffix in SUFFIXES
                             for p in map(PurePosixPath, changed)):
        return True
    return bool(inputs(root, job) & changed)


def choose(root, event, base, head):
    if event in ('schedule', 'workflow_dispatch'):
        return dict.fromkeys(LABELS, 'weekly or manual run')
    if event not in ('push', 'pull_request'):
        return dict.fromkeys(LABELS, 'unknown event')
    try:
        changed = changed_files(root, event, base, head)
    except (OSError, ValueError, subprocess.SubprocessError):
        return dict.fromkeys(LABELS, 'comparison unavailable')
    if {WORKFLOW, SELECTOR} & changed:
        return dict.fromkeys(LABELS, 'workflow or selector changed')
    decisions = {}
    for job in LABELS:
        try:
            decisions[job] = 'input changed' if affected(root, job, changed) else None
        except (OSError, KeyError, TypeError, ValueError):
            decisions[job] = 'cannot verify inputs'
    return decisions


def report(decisions, base, head, output, summary):
    print('### Long RTL simulations', file=summary)
    for key, name in LABELS.items():
        reason = decisions[key]
        if reason is None:
            message = f'not run: no input changed since `{base}` (compared with `{head}`)'
        else:
            message = 'selected to run — ' + reason
        print(f'- **{name}** — {message}', file=summary)
        print(key + '=' + ('skip' if reason is None else 'run'), file=output)


if __name__ == '__main__':
    base = os.environ.get('BASE_SHA', '')
    head = os.environ.get('GITHUB_SHA', '')
    choices = choose(Path.cwd(), os.environ.get('GITHUB_EVENT_NAME'), base, head)
    with open(os.environ['GITHUB_OUTPUT'], 'a') as output, open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
        report(choices, base, head, output, summary)
