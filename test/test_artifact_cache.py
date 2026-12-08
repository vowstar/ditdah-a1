# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Exercise artifact reuse, input closure and damaged entries through real tool invocations."""

from concurrent.futures import ProcessPoolExecutor
from itertools import repeat
import json
from multiprocessing import Manager
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import sleep
import unittest
from unittest.mock import patch

from simulator_cache import artifact, cache_key, compile_sim, digest


def concurrent_build(root, ready=None):
    if ready:
        ready.wait(timeout=10)

    def build(payload):
        if ready:
            sleep(0.05)
        with (Path(root) / 'builds').open('a') as stream:
            stream.write('build\n')
        (payload / 'result').write_bytes(b'complete')

    def install(payload, receipt):
        if (payload / 'result').read_bytes() != b'complete':
            raise ValueError('Incomplete build')

    return artifact('concurrent', cache_key('concurrent', input=1), build,
                    lambda payload: ['result'], install)['cache']


class ArtifactTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.cache = self.root / 'cache'
        self.enterContext(patch.dict(os.environ, DITDAH_CACHE_DIR=str(self.cache),
                                    DITDAH_CACHE_DISABLE='0', DITDAH_CACHE_READ_DISABLE='0',
                                    DITDAH_CACHE_WRITE_DISABLE='0'))

    def test_writers_and_controls(self):
        with Manager() as manager, ProcessPoolExecutor(4) as pool:
            states = list(pool.map(concurrent_build, [self.root] * 4, repeat(manager.Barrier(4))))
        self.assertCountEqual(states, ['miss', 'hit', 'hit', 'hit'])
        self.assertEqual((self.root / 'builds').read_text(), 'build\n')
        with patch.dict(os.environ, DITDAH_CACHE_READ_DISABLE='1'):
            self.assertEqual(concurrent_build(self.root), 'miss')
        with patch.dict(os.environ, DITDAH_CACHE_WRITE_DISABLE='1'):
            self.assertEqual(concurrent_build(self.root), 'hit')
        shutil.rmtree(self.cache)
        for mode, expected in [('DITDAH_CACHE_WRITE_DISABLE', 'miss'), ('DITDAH_CACHE_DISABLE', 'disabled')]:
            with patch.dict(os.environ, {mode: '1'}):
                self.assertEqual(concurrent_build(self.root), expected)
                self.assertFalse(self.cache.exists())

    def test_rtl(self):
        def build(name, expected):
            rtl = self.root / name
            subprocess.run(['build-ditdah-a1', '--top', 'DitDahA1Gpr', '--trace', '--output', rtl],
                           check=True, stdout=subprocess.DEVNULL)
            timing = json.loads((rtl / 'build-timing.json').read_text())
            self.assertEqual(timing['cache'], expected)
            files = (rtl / 'filelist.f').read_text().splitlines() + ['filelist.f', 'ditdah_a1_config.json']
            return self.cache / 'rtl' / timing['key'], [(f, digest(rtl / f)) for f in files]

        entry, cold = build('cold', 'miss')
        receipt = (entry / 'receipt.json').read_bytes()
        self.assertEqual(build('warm', 'hit'), (entry, cold))
        warm_timing = json.loads((self.root / 'warm/build-timing.json').read_text())
        self.assertEqual(warm_timing['configCache'], 'hit')
        self.assertEqual(warm_timing['configure'], 0.0)
        self.assertGreater(warm_timing['total'], 0.0)
        (entry / 'payload/filelist.f').write_text('')
        self.assertEqual(build('repaired', 'invalid'), (entry, cold))
        self.assertEqual((entry / 'receipt.json').read_bytes(), receipt)
        self.assertEqual(len(list(entry.parent.glob('*.invalid-*'))), 1)
        # Negative control: modified config invalidates both config and RTL caches.
        cfg = self.root / 'cfg.json'
        cfg.write_text(json.dumps(dict(axiDataBits=128)) + '\n')
        subprocess.run(['build-ditdah-a1', '--top', 'DitDahA1Gpr', '--trace', '--config', cfg,
                        '--output', self.root / 'cfg1'], check=True, stdout=subprocess.DEVNULL)
        t1 = json.loads((self.root / 'cfg1/build-timing.json').read_text())
        self.assertEqual((t1['configCache'], t1['cache']), ('miss', 'miss'))
        cfg.write_text(json.dumps(dict(axiDataBits=64, pmpEntries=16)) + '\n')
        subprocess.run(['build-ditdah-a1', '--top', 'DitDahA1Gpr', '--trace', '--config', cfg,
                        '--output', self.root / 'cfg2'], check=True, stdout=subprocess.DEVNULL)
        t2 = json.loads((self.root / 'cfg2/build-timing.json').read_text())
        self.assertEqual((t2['configCache'], t2['cache']), ('miss', 'miss'))
        self.assertNotEqual(t1['key'], t2['key'])
        # Negative control: cache disable leaves cache directory absent.
        unused = self.root / 'unused-rtl-cache'
        with patch.dict(os.environ, DITDAH_CACHE_DISABLE='1', DITDAH_CACHE_DIR=str(unused)):
            subprocess.run(['build-ditdah-a1', '--top', 'DitDahA1Gpr', '--trace',
                            '--output', self.root / 'nocache'], check=True, stdout=subprocess.DEVNULL)
            self.assertFalse(unused.exists())

    def test_simulator(self):
        rtl, bench = self.root / 'rtl', self.root / 'bench'
        rtl.mkdir()
        bench.mkdir()
        (rtl / 'ditdah_a1_config.json').write_text('{}')
        (rtl / 'leaf.sv').write_text('module leaf; endmodule\n')
        (rtl / 'top.sv').write_text('module top(output int value);\n`include "observer.svh"\nendmodule\n')
        (bench / 'observer.svh').write_text('`include "value.svh"\nassign value = `VALUE + `OFFSET;\n')
        value = bench / 'value.svh'
        value.write_text('`define VALUE 2\n')
        (bench / 'main.cpp').write_text('#include "Vtop.h"\n#include "bias.h"\n#include <cstdio>\n'
                                        'int main(){ Vtop dut; dut.eval(); std::printf("%d\\n", dut.value + bias); }\n')
        (bench / 'bias.h').write_text('constexpr int bias = 1;\n')

        def build(label, expected, answer, offset=0, reverse=False):
            out = self.root / label
            out.mkdir()
            files = ['leaf.sv', 'top.sv']
            if reverse:
                files.reverse()
            (rtl / 'filelist.f').write_text('\n'.join(files) + '\n')
            cmd = ['verilator', '--cc', '--exe', '--build', '--assert', '--timing', '-j', '2',
                   '--top-module', 'top', '--Mdir', out / 'obj', '-I' + str(bench), f'-DOFFSET={offset}',
                   *(rtl / f for f in files), bench / 'main.cpp']
            binary = compile_sim(cmd, rtl, bench, out)
            timing = json.loads((out / 'compile-timing.json').read_text())
            self.assertEqual(timing['cache'], expected)
            self.assertEqual(subprocess.check_output([binary], text=True).strip(), str(answer))
            return timing['key'], (out / 'compile-inputs.json').read_bytes()

        cold = build('cold', 'miss', 3)
        rtl = Path(shutil.copytree(rtl, self.root / 'other-rtl'))
        bench = Path(shutil.copytree(bench, self.root / 'other-bench'))
        value = bench / 'value.svh'
        self.assertEqual(build('warm', 'hit', 3), cold)
        source = rtl / 'leaf.sv'
        source.write_text(source.read_text() + ' ')
        edited = build('source', 'miss', 3)
        self.assertNotEqual(edited[0], cold[0])
        self.assertNotEqual(build('flags', 'miss', 4, offset=1)[0], edited[0])
        self.assertNotEqual(build('order', 'miss', 3, reverse=True)[0], edited[0])
        value.write_text('`define VALUE 4\n')
        inc = build('include', 'miss', 5)
        self.assertNotEqual(inc[0], edited[0])
        (bench / 'bias.h').write_text('constexpr int bias = 2;\n')
        key, _ = build('cpp', 'miss', 6)
        cached = self.cache / 'verilator' / key / 'payload/Vtop'
        cached.write_bytes(b'damaged')
        self.assertEqual(build('repaired', 'invalid', 6)[0], key)
        self.assertEqual(len(list(cached.parents[2].glob('*.invalid-*'))), 1)
        self.assertEqual(build('again', 'hit', 6)[0], key)
        unused = self.root / 'unused'
        with patch.dict(os.environ, DITDAH_CACHE_DISABLE='1', DITDAH_CACHE_DIR=str(unused)):
            build('bypass', 'disabled', 6)
            self.assertFalse(unused.exists())
        (bench / 'main.cpp').write_text('#include <cstdio>\n#include <cstring>\n'
                                        'int main(){ std::printf("%d\\n", std::strstr(__FILE__, "other-bench") != nullptr); }\n')
        build('location', 'disabled', 1)
        entries = set(cached.parents[2].iterdir())
        (bench / 'main.cpp').write_text('invalid C++')
        with self.assertRaises(subprocess.CalledProcessError):
            build('broken', 'miss', 6)
        self.assertFalse((self.root / 'broken/compile-inputs.json').exists())
        self.assertFalse(any(p.is_dir() for p in set(cached.parents[2].iterdir()) - entries))

    def test_simulator_makeflags_jobs_and_dep_cache(self):
        rtl, bench = self.root / 'rtl2', self.root / 'bench2'
        rtl.mkdir()
        bench.mkdir()
        (rtl / 'ditdah_a1_config.json').write_text('{}')
        (rtl / 'top.sv').write_text('module top(output int value);\n`include "val.svh"\nassign value = `VAL;\nendmodule\n')
        (rtl / 'filelist.f').write_text('top.sv\n')
        (bench / 'val.svh').write_text('`define VAL 7\n')
        (bench / 'main.cpp').write_text('#include "Vtop.h"\n#include <cstdio>\n'
                                        'int main(){ Vtop dut; dut.eval(); std::printf("%d\\n", dut.value); }\n')

        def run_build(label, jobs=2, extra_env=None):
            out = self.root / label
            out.mkdir()
            cmd = ['verilator', '--cc', '--exe', '--build', '--assert', '--timing', '-j', str(jobs),
                   '--top-module', 'top', '--Mdir', out / 'obj', '-I' + str(rtl), '-I' + str(bench),
                   rtl / 'top.sv', bench / 'main.cpp']
            with patch.dict(os.environ, extra_env or {}):
                binary = compile_sim(cmd, rtl, bench, out)
            timing = json.loads((out / 'compile-timing.json').read_text())
            ans = subprocess.check_output([binary], text=True).strip()
            return timing, ans

        t_cold, ans = run_build('j2_cold', jobs=2)
        self.assertEqual((t_cold['cache'], t_cold['depCache'], ans), ('miss', 'miss', '7'))
        for field in ('probe', 'compile', 'install', 'buildJobs', 'seconds'):
            self.assertIn(field, t_cold)
        # Different -j still hits both depCache and simulator artifact cache.
        t_j6, ans = run_build('j6_warm', jobs=6, extra_env={'DITDAH_VERILATOR_JOBS': '4'})
        self.assertEqual((t_j6['cache'], t_j6['depCache'], t_j6['key'], t_j6['buildJobs'], ans),
                         ('hit', 'hit', t_cold['key'], 4, '7'))
        # Caller -j 8 under DAG budget=6, slots=2 scales to budget cap (6), not starved to 2.
        t_dag, ans = run_build('dag_budget', jobs=8, extra_env={'DITDAH_PARALLEL_SLOTS': '2', 'DITDAH_DAG_BUDGET': '6'})
        self.assertEqual((t_dag['cache'], t_dag['depCache'], t_dag['key'], t_dag['buildJobs'], ans),
                         ('hit', 'hit', t_cold['key'], 6, '7'))
        # Noisy outer GNU Make flags & repo overrides do not disable or bust cache.
        noisy = 's -j4 --jobserver-auth=fifo:/tmp/GMfifo99999 -- FORMAL_JOBS=2 SOFTWARE_JOBS=2 SV48_OUTPUT=/tmp/x'
        t_mf, ans = run_build('mf_warm', jobs=2, extra_env={'MAKEFLAGS': noisy})
        self.assertEqual((t_mf['cache'], t_mf['depCache'], t_mf['key'], ans), ('hit', 'hit', t_cold['key'], '7'))
        # Negative controls: compiler/makefile overrides in MAKEFLAGS still stay opaque (cache disabled).
        t_cxx, _ = run_build('mf_cxx', jobs=2, extra_env={'MAKEFLAGS': 'CXX=g++'})
        self.assertEqual(t_cxx['cache'], 'disabled')
        t_custom, _ = run_build('mf_custom', jobs=2, extra_env={'MAKEFLAGS': 'CUSTOM_MAKE_VAR=1'})
        self.assertEqual(t_custom['cache'], 'disabled')
        with self.assertRaises(subprocess.CalledProcessError):
            run_build('mf_file', jobs=2, extra_env={'MAKEFLAGS': '-f nonexistent.mk'})
        # Negative control: corrupted dep-cache entry safely falls back and still hits binary cache.
        for dep_file in (self.cache / 'verilator-deps').glob('*.json'):
            dep_file.write_text('{corrupt')
        t_corrupt, ans = run_build('dep_corrupt', jobs=2)
        self.assertEqual((t_corrupt['cache'], t_corrupt['depCache'], ans), ('hit', 'miss', '7'))
        # Negative control: shadowing header added to earlier -I dir invalidates depCache and binary cache.
        (rtl / 'val.svh').write_text('`define VAL 42\n')
        t_shadow, ans = run_build('shadow', jobs=2)
        self.assertEqual((t_shadow['cache'], t_shadow['depCache'], ans), ('miss', 'miss', '42'))
        self.assertNotEqual(t_shadow['key'], t_cold['key'])


if __name__ == '__main__':
    unittest.main()
