"""Exercise the selector against small Git trees. No simulation or network access."""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('selector', Path(__file__).with_name('select_simulations.py'))
selector = importlib.util.module_from_spec(spec)
spec.loader.exec_module(selector)
Q_LIST = selector.QWEN + '/INPUTS.json'
S_LIST = selector.COMBINED + '/SOURCE-INPUTS.json'
PIN = {'bytes': 1, 'sha256': hashlib.sha256(b'x').hexdigest()}


class Choices(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git('init', '-q')
        self.git('config', 'user.name', 'Fixture')
        self.git('config', 'user.email', 'fixture@example.invalid')
        self.git('config', 'commit.gpgsign', 'false')
        self.write(Q_LIST, json.dumps(dict(schema='qwen17-prefetch-portable-inputs-v1',
                                           public_files={'outside/q.sv': PIN, 'q data': PIN},
                                           compiler_public_files=['outside/q.sv'],
                                           package_files={'run.py': PIN})))
        self.write(S_LIST, json.dumps(dict(schema='combined-security-simulation-inputs-v1',
                                           files={'other/s.sv': PIN})))
        for name in ('outside/q.sv', 'q data', 'other/s.sv', selector.QWEN + '/run.py',
                     selector.TOOLCHAIN, selector.WORKFLOW, selector.SELECTOR):
            self.write(name)
        self.base = self.commit()

    def git(self, *args):
        # Run in a separate repository even under a caller's temporary index.
        env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
        return subprocess.check_output(['git', *args], cwd=self.root, env=env).decode().strip()

    def write(self, name, body='x'):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body)
        self.git('add', '--', name)

    def commit(self):
        self.git('commit', '-qm', 'Fixture change')
        return self.git('rev-parse', 'HEAD')

    def selected(self, head, event='push', base=None):
        decisions = selector.choose(self.root, event, self.base if base is None else base, head)
        return {job for job, reason in decisions.items() if reason is not None}

    def test_text_only_and_summary(self):
        self.write('docs/text.md')
        head = self.commit()
        choices = selector.choose(self.root, 'push', self.base, head)
        output, summary = io.StringIO(), io.StringIO()
        selector.report(choices, self.base, head, output, summary)
        self.assertEqual(output.getvalue().splitlines(), ['qwen=skip', 'combined=skip'])
        text = summary.getvalue()
        self.assertEqual(text.count('not run: no input changed since'), 2)
        self.assertIn(self.base, text)
        self.assertIn(head, text)
        self.assertNotIn('pass', text.lower())

    def test_per_job_inputs_and_tools(self):
        previous = self.base
        for name, expected in [('outside/q.sv', 'qwen'), ('q data', 'qwen'), ('other/s.sv', 'combined'),
                               (selector.QWEN + '/new file', 'qwen'), (selector.TOOLCHAIN, 'qwen'),
                               (selector.COMBINED + '/toolchain/Dockerfile', 'combined'),
                               ('demos/qwen3-1.7b/hardware/design/new.sv', 'qwen'),
                               (str(Path(selector.QWEN).parent / 'rtl/new.vh'), 'qwen')]:
            self.write(name, 'modified')
            head = self.commit()
            with self.subTest(name=name):
                self.assertEqual(self.selected(head, base=previous), {expected})
            previous = head

    def test_workflow_and_selector(self):
        previous = self.base
        for path in (selector.WORKFLOW, selector.SELECTOR):
            self.write(path, 'new')
            head = self.commit()
            self.assertEqual(self.selected(head, base=previous), {'qwen', 'combined'})
            previous = head

    def test_input_list_alone(self):
        previous = self.base
        for name, job in [(Q_LIST, 'qwen'), (S_LIST, 'combined')]:
            self.write(name, (self.root / name).read_text() + '\n')
            head = self.commit()
            self.assertEqual(self.selected(head, base=previous), {job})
            previous = head

    def test_changed_input_list_and_new_dependency(self):
        data = json.loads((self.root / S_LIST).read_text())
        data['files']['docs/new-input.md'] = PIN
        self.write('docs/new-input.md')
        self.write(S_LIST, json.dumps(data))
        head = self.commit()
        self.assertEqual(self.selected(head), {'combined'})
        self.write('docs/new-input.md', 'new contents')
        self.assertEqual(self.selected(self.commit(), base=head), {'combined'})

    def test_deleted_input(self):
        self.git('rm', '-q', '--', 'outside/q.sv')
        self.assertEqual(self.selected(self.commit()), {'qwen'})

    def test_renamed_input(self):
        self.git('mv', 'other/s.sv', 'unrelated')
        self.assertEqual(self.selected(self.commit()), {'combined'})

    def test_multiple_commits_and_proposed_merge(self):
        self.git('switch', '-qc', 'topic')
        self.write('other/s.sv', 'new')
        self.commit()
        self.write('docs/last.md')
        tip = self.commit()
        self.assertEqual(self.selected(tip), {'combined'})
        self.git('switch', '-qc', 'target', self.base)
        self.write('outside/q.sv', 'already on base')
        target = self.commit()
        self.git('merge', '--no-ff', '-qm', 'Proposed merge', 'topic')
        merge = self.git('rev-parse', 'HEAD')
        self.assertEqual(self.selected(merge, 'pull_request', target), {'combined'})
        self.assertEqual(self.selected(merge, 'push', target), {'combined'})
        self.assertEqual(self.selected(merge, 'pull_request', self.base), {'qwen', 'combined'})

    def test_missing_history_and_forced_runs(self):
        self.write('docs/readme.md')
        head = self.commit()
        for base in ('', '0' * 40, '1' * 40, 'HEAD^'):
            self.assertEqual(self.selected(head, base=base), {'qwen', 'combined'})
        self.assertEqual(self.selected(self.base), {'qwen', 'combined'})
        for event in ('schedule', 'workflow_dispatch', 'unexpected'):
            self.assertEqual(self.selected(head, event), {'qwen', 'combined'})

    def test_unreadable_manifest_does_not_skip_its_job(self):
        self.write(Q_LIST, '{')
        bad = self.commit()
        self.write('docs/text.md')
        self.assertEqual(self.selected(self.commit(), base=bad), {'qwen'})

    def test_cli_selects_only_the_changed_input(self):
        self.write('outside/q.sv', 'updated')
        head = self.commit()
        env = dict(os.environ, GITHUB_EVENT_NAME='push', BASE_SHA=self.base, GITHUB_SHA=head,
                   GITHUB_OUTPUT=str(self.root / 'output'), GITHUB_STEP_SUMMARY=str(self.root / 'summary'))
        subprocess.run([sys.executable, '-I', '-S', '-B', str(Path(selector.__file__).resolve())],
                       cwd=self.root, env=env, check=True)
        self.assertEqual((self.root / 'output').read_text(), 'qwen=run\ncombined=skip\n')
        summary = (self.root / 'summary').read_text()
        self.assertEqual(summary.count('not run: no input changed since'), 1)
        self.assertIn('selected to run', summary)

    def test_job_conditions(self):
        root = Path(__file__).resolve().parents[2]
        workflow = (root / selector.WORKFLOW).read_text()
        for job in selector.LABELS:
            self.assertIn(f"needs.choose.result != 'success' || needs.choose.outputs.{job} != 'skip'", workflow)
        self.assertIn('github.event.pull_request.base.sha || github.event.before', workflow)
        self.assertIn('timeout-minutes: 300', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        self.assertIn('schedule:', workflow)


if __name__ == '__main__':
    unittest.main()
