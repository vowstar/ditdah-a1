# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Check verification scheduling and terminal receipts."""

from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import patch

from dag_runner import SIGNOFF, SV48, VECTOR, Task, parse_jobs, schedule, suite, worker_limit


# Ordered command arguments expanded by Make and the shell in the serial recipes.
PREREQUISITES = (5, 'd4bd863af4cd5559cdc2b240eb9862e718e19e2be775fa4dea0b654da4d746c2')
LEAVES = (449, 'cc7da01313224aa06869b2795e986dbc08e5e06fb57af282bfad060b47f7f262')
VECTOR_CASES = (9, 'b3ac21c9bfbf8392071095900983ed292fabf4719e261665ccaba869e88d8ba6')


def commands(directory, makefile, *targets):
    directory.mkdir()
    (directory / 'Makefile').write_text(makefile)
    for name in ('python3', 'configure-ditdah-a1', 'build-ditdah-a1', 'verilator',
                 'result/vector-diff/lane-stream/VVectorStreamTest'):
        tool = directory / name
        tool.parent.mkdir(parents=True, exist_ok=True)
        tool.write_text('#!/bin/sh\nprintf "%s\\0" "${0##*/}" "$@" "" >> "$RECORD"\n')
        tool.chmod(0o755)
    record = directory / 'commands'
    env = dict(PATH=str(directory) + os.pathsep + os.environ['PATH'], RECORD=str(record), LC_ALL='C')
    subprocess.run(['make', '-s', '--no-print-directory', *targets], cwd=directory, env=env, check=True)
    return [row.split(b'\0') for row in record.read_bytes().split(b'\0\0') if row]


def fingerprint(rows):
    return len(rows), hashlib.sha256(b'\0\0'.join(b'\0'.join(row) for row in rows)).hexdigest()


class SchedulerTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))

    def test_completion_and_priority(self):
        release = Event()
        def slow():
            self.assertTrue(release.wait(5))
        def child():
            self.assertTrue((self.root / 'receipts/short.json').is_file())
            release.set()
        graph = dict(last=Task(lambda: self.assertTrue(release.is_set())), slow=Task(slow, (), 10),
                     child=Task(child, ('short',), 8), short=Task(lambda: None, (), 9))
        schedule(graph, 2, self.root / 'receipts')

    def test_serial(self):
        order = []
        graph = {n: Task(lambda n=n: order.append(n), (), weight) for n, weight in [('a', 1), ('b', 9)]}
        schedule(graph, 1, self.root / 'receipts')
        self.assertEqual(order, ['a', 'b'])
        with patch.dict(os.environ, DITDAH_PARALLEL_SLOTS='1'):
            self.assertEqual(worker_limit(4, 2), 1)

    def test_fail_closed(self):
        for mode in ('failure', 'unknown', 'cycle', 'missing'):
            path = self.root / mode
            def child():
                if mode == 'failure':
                    raise RuntimeError('Failed check')
                if mode == 'missing':
                    (path / 'parent.json').unlink()
            parent = {'cycle': 'child', 'unknown': 'absent'}.get(mode, 'parent')
            graph = dict(parent=Task(lambda: None), child=Task(child, (parent,)))
            if mode == 'failure':
                graph['dependent'] = Task(lambda: self.fail('Ran after failed prerequisite'), ('child',))
            with self.subTest(mode=mode), self.assertRaises((RuntimeError, ValueError, FileNotFoundError)):
                schedule(graph, 2, path)

    def test_expanded_recipes(self):
        makefile = Path('Makefile').read_text()
        public = sorted({n for line in re.findall(r'^\.PHONY: (.*)$', makefile, re.M) for n in line.split()
                         if not n.startswith('vector-all-') and n != 'sv48-profile'})
        self.assertEqual((len(public), hashlib.sha256('\n'.join(public).encode()).hexdigest()),
                         (77, '95e9716ec193c940224e514ea81b7a71b8f0d3ed1479309ae3c50771f39ed570'))
        self.assertIn('verify-vector-all: verify-vector-diff\n', makefile)
        prereqs = makefile.split('verify-signoff: ', 1)[1].splitlines()[0].split()
        rows = commands(self.root / 'prereqs', makefile, *prereqs)
        rows = [r for r in rows if r != [b'python3', b'test/test_dag_runner.py']]
        leaves = []
        for name in SIGNOFF:
            args = ['verify-' + name]
            if name == 'translation-context':
                args.append('SOFTWARE_CONFIG=result/shared-cache-signoff/software/w3-h16/input.json')
            leaves.extend(commands(self.root / name, makefile, *args))
        leaves = [r for r in leaves if r != [b'python3', b'test/test_dag_runner.py']]
        vector = commands(self.root / 'vector', makefile, *('vector-all-' + n for n in VECTOR))
        self.assertEqual(fingerprint(rows), PREREQUISITES)
        self.assertEqual(fingerprint(leaves), LEAVES)
        self.assertEqual(fingerprint(vector), VECTOR_CASES)

    def test_sv48_expansion(self):
        import sv48
        profiles = {k: v for k, v in SV48.items() if k != 'directed'}
        self.assertEqual(set(profiles), {f'va{w}-{kind}' for w in (39, 48) for kind in ('host', 'guest')})
        for name in profiles:
            with patch.object(sys, 'argv', ['sv48', '--formal', '--profile', name, '--output', str(self.root)]), \
                    patch.object(sv48, 'elaborate', return_value=self.root / 'rtl') as build, \
                    patch.object(subprocess, 'run') as run:
                sv48.main()
            path, params = build.call_args.args
            self.assertEqual(path.name, name)
            guest = name.endswith('guest')
            self.assertEqual(params.get('virtualAddressBits'), 39 if '39' in name else None)
            self.assertEqual((params['enableHypervisorMode'], params['enableA']), (guest, False))
            modules = ['HypervisorCsr', 'HypervisorTranslation'] if guest else ['Csr', 'SupervisorCsr', 'Translation']
            self.assertEqual(run.call_args.args[0][6:], ['--modules', *modules, '--jobs', '1'])
        rows = commands(self.root / 'combined', Path('Makefile').read_text(),
                        'verify-sv48', 'verify-vector-rva23', 'verify-sv48-directed', 'verify-sv48-formal')
        self.assertEqual([row[1:3] for row in rows], [[b'test/dag_runner.py', b'sv48']])

    def test_formal_proof_graph(self):
        import formal
        cfg = dict(json.loads(Path('software/platform.json').read_text()), enableHypervisorMode=True,
                   enableA=True, issueWidth=3, loadQueueEntries=2)
        source, rtl, output = (self.root / n for n in ('input.json', 'rtl', 'formal'))
        source.write_text(json.dumps(cfg))
        subprocess.run(['build-ditdah-a1', '--no-trace', '--config', source, '--output', rtl], check=True)
        class Planned(Exception):
            pass
        with patch.object(formal, 'schedule', side_effect=Planned) as dispatch, self.assertRaises(Planned):
            formal.verify(rtl, output, ['HypervisorBackend', 'Axi', 'Pmp', 'HypervisorTranslation', 'WfiFrontend'],
                          smt_solver='z3')
        graph = dispatch.call_args.args[0]
        required = {'memory': ['control'], 'wfi': ['control'], 'encoding': ['control'],
                    'queue-core': ['control', 'memory', 'wfi'], 'queue': ['control', 'memory', 'wfi', 'queue-core'],
                    'guest-input': ['control', 'encoding'], 'guest': ['control', 'encoding', 'guest-input'],
                    'prove': ['control', 'queue', 'encoding', 'guest']}
        rows = []
        for name, task in sorted(graph.items()):
            unit, mode = name.split('-', 1)
            expected = set()
            if unit == 'hypervisorbackend':
                expected.update('hypervisorbackend-prove-' + p for p in required.get(mode.removeprefix('prove-'), []))
            if unit == 'axi' and mode.startswith('prove-payload'):
                expected.add('axi-prove-control')
                if mode.startswith('prove-payload-output-'):
                    expected.add('axi-prove-payload-state')
            if name == 'pmp-prove':
                expected.update(('pmpdecode-prove', 'pmpinterval-prove'))
            if name == 'hypervisortranslation-prove-atomicTlb':
                expected.add('hypervisortranslation-prove-control')
            self.assertEqual(set(task.parents), expected, name)
            sby = (output / name / 'check.sby').read_text()
            fields = [re.search(pattern, sby, re.M)[1] for pattern in (r'^mode (\w+)', r'^depth (\d+)', r'-top (\w+)')]
            rows.append(' '.join([name, *fields]))
        self.assertEqual((len(rows), hashlib.sha256('\n'.join(rows).encode()).hexdigest()),
                         (127, '64e00db06016d40f20d9f6632931d8b35eec14ad6489b91dd61f83ca8712adfe'))

    def test_vector_input_ownership(self):
        diff = self.root / 'diff'
        rtl = diff / 'rtl'
        fresh = {'rtl_128_64', 'rtl_512_512'}
        for name in fresh | {'old'}:
            (rtl / name).mkdir(parents=True)
        outputs = self.root / 'outputs'
        inputs = []
        def child(argv, cwd, env, stdout, **kwargs):
            name = argv[-1].removeprefix('vector-all-')
            if name in ('int', 'fp', 'perm', 'lsu', 'system', 'matrix'):
                private = Path(env['VECTOR_RTL'])
                self.assertTrue(private.is_relative_to(cwd))
                self.assertEqual({p.name for p in private.iterdir()}, fresh)
                (private / 'generated').write_text(name)
                inputs.append(private)
            if name == 'formal':
                self.assertTrue((cwd.parent / 'receipts/system.json').is_file())
            (outputs / name).mkdir()
            (outputs / name / 'summary.json').write_text('{}')
            print(f'ALL_VECTOR_{name.upper()}_TESTS_PASS', file=stdout)
        with patch('dag_runner.subprocess.run', child), redirect_stdout(StringIO()):
            suite('vector', outputs, 'make', 2, diff, self.root)
        self.assertEqual(len(set(inputs)), 6)
        self.assertEqual({p.name for p in rtl.iterdir()}, fresh | {'old'})
        self.assertEqual(len(list(outputs.glob('run-*/receipts/*.json'))), 9)
        previous, = outputs.glob('run-*/summary.json')
        with patch('dag_runner.subprocess.run'), redirect_stdout(StringIO()), self.assertRaises(ValueError):
            suite('vector', outputs, 'make', 1, diff, self.root)
        self.assertEqual(list(outputs.glob('run-*/summary.json')), [previous])
        failed, = (p for p in outputs.glob('run-*/receipts/int.json') if p.parent.parent != previous.parent)
        self.assertEqual(json.loads(failed.read_text())['status'], 'FAIL')

    def test_isolated_signoff(self):
        cache = self.root / 'cache'
        workspaces = {}
        def child(argv, cwd, env, **kwargs):
            self.assertTrue({'MAKEFILES', 'MAKEFLAGS', 'GNUMAKEFLAGS', 'MFLAGS'}.isdisjoint(env))
            self.assertEqual(Path(env['DITDAH_CACHE_DIR']), cache)
            result = cwd / 'result'
            (result / 'summary.json').write_text('{}')
            workspaces[argv[-1]] = result.resolve()
            if argv[-1] == 'verify-shared-cache':
                software = result / 'shared-cache-signoff/software'
                profile = software / 'w3-h16'
                profile.mkdir(parents=True)
                (profile / 'input.json').write_bytes(b'{}')
                summary = profile / 'summary.json'
                summary.write_text(json.dumps(dict(software=dict(configurationHash=hashlib.sha256(b'{}').hexdigest()))))
                (software / 'summary.json').write_text(json.dumps(dict(configurations=[
                    dict(issueWidth=3, hartCount=16, summary=str(summary), summaryHash=hashlib.sha256(summary.read_bytes()).hexdigest())])))
            if argv[-1] == 'verify-translation-context':
                self.assertEqual(Path(env['SOFTWARE_CONFIG']).read_bytes(), b'{}')
                self.assertTrue((cwd.parent / 'receipts/shared-cache.json').is_file())
        with patch.dict(os.environ, DITDAH_CACHE_DIR=str(cache), SHARED_OUTPUT='result/shared-cache-signoff',
                        MAKEFLAGS='-n', MAKEFILES='absent'), patch('dag_runner.subprocess.run', child), redirect_stdout(StringIO()):
            suite('signoff', self.root, 'make', 2, self.root, self.root)
        self.assertEqual(set(workspaces), {'verify-' + n for n in SIGNOFF})
        self.assertEqual(len(set(workspaces.values())), len(SIGNOFF))
        plan = json.loads(next(self.root.glob('run-*/plan.json')).read_text())
        self.assertEqual({n: t['parents'] for n, t in plan.items() if t['parents']},
                         {'translation-context': ['shared-cache']})
        self.assertEqual(len(list(self.root.glob('run-*/receipts/*.json'))), len(SIGNOFF))
        timing = json.loads(next(self.root.glob('run-*/timing.json')).read_text())
        self.assertEqual(timing['taskCount'], len(SIGNOFF))
        self.assertTrue(timing['slowest'])
        summary = json.loads(next(self.root.glob('run-*/summary.json')).read_text())
        self.assertEqual(summary['timing']['taskCount'], len(SIGNOFF))

    def test_dynamic_slots_and_telemetry(self):
        self.assertEqual(parse_jobs('auto'), 0)
        self.assertEqual(parse_jobs('4'), 4)
        with self.assertRaises(ValueError):
            parse_jobs(-1)
        allocated = {}
        barrier = Event()

        def worker(name, slots):
            allocated[name] = slots
            if name == 'heavy1':
                barrier.wait(0.05)
            return dict(phases=dict(slots=slots))

        graph = {
            'heavy1': Task(lambda s: worker('heavy1', s), (), 280, pass_slots=True),
            'heavy2': Task(lambda s: worker('heavy2', s), (), 200, pass_slots=True),
            'light1': Task(lambda s: worker('light1', s), (), 120, pass_slots=True),
            'light2': Task(lambda s: worker('light2', s), (), 100, pass_slots=True),
        }
        receipts = self.root / 'slots' / 'receipts'
        schedule(graph, 4, receipts, budget=6)
        self.assertEqual(allocated, {'heavy1': 2, 'heavy2': 2, 'light1': 1, 'light2': 1})
        self.assertEqual(sum(allocated.values()), 6)
        timing = json.loads((receipts.parent / 'timing.json').read_text())
        self.assertEqual(timing['jobs'], 4)
        self.assertEqual(timing['budget'], 6)
        self.assertEqual(timing['taskCount'], 4)
        self.assertEqual(timing['slowest'][0]['task'], 'heavy1')
        self.assertEqual(timing['tasks']['heavy1']['phases']['slots'], 2)

        # Negative control: mutated receipt is rejected even after completion.
        def tamper():
            (self.root / 'tamper' / 'receipts' / 'a.json').write_text('{"corrupt": true}\n')
        with self.assertRaises(ValueError):
            schedule(dict(a=Task(lambda: None), b=Task(tamper, ('a',))), 1, self.root / 'tamper' / 'receipts')


if __name__ == '__main__':
    unittest.main()
