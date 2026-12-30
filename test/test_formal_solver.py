# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Check formal solver routing, source pruning, scheduling, and phase timing."""

import os
import unittest
from unittest.mock import patch

from dag_runner import Task
from formal import (
    critical_path_estimates,
    formal_timeout,
    formal_workers,
    partition_engine,
    reachable_sources,
    sby_phase_timing,
)


class SolverTest(unittest.TestCase):
    def test_measured(self):
        for name, mode, engine, expected in (
            ('HypervisorBackend', 'prove-memory', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('HypervisorBackend', 'cover-2', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('CounterCsr', 'mutation-virtual-timer', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('HypervisorCsr', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('HypervisorCsr', 'mutation', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('HypervisorTranslation', 'prove-state', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('HypervisorTranslation', 'prove-control', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('HypervisorTranslation', 'prove-dataTlb', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('HypervisorTranslation', 'mutation-guest-privilege', 'smtbmc --nopresat z3', 'smtbmc --nopresat bitwuzla'),
            ('Translation', 'prove-atomicTlb', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('Translation', 'mutation-atomic-maintenance', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCache', 'prove', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('DataCache', 'mutation-refill-retry', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheAssociativity', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheAssociativity', 'prove-response', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('DataCacheAssociativity', 'prove-victims', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheAssociativity', 'prove-last', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheAssociativity', 'cover-3', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheAssociativity', 'mutation-way-victim', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheWriteback', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('DataCacheWriteback', 'cover-3', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('Coherence', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('CounterCsr', 'cover-4', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('ReadQueue', 'prove-control', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('ReadQueue', 'prove-storage-bits-0', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('ReadQueue', 'prove-payload-bits-0-ports-0', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('ReadQueue', 'prove-read-data', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('ReadQueue', 'mutation-data', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('MemoryFabric', 'mutation-response-tag', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('PipelineBackend', 'prove', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('PipelineBackend', 'prove-forward',
             'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('PipelineBackend', 'cover-recovery',
             'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('PipelineBackend', 'mutation-recovery-owner',
             'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('PipelineBackend', 'cover-atomic-retirement', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('FloatingBackend', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('FloatingBackend', 'cover-0',
             'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('FloatingBackend', 'mutation', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('InterruptBackend', 'cover', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('InterruptBackend', 'cover-fragments', 'smtbmc --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('SharedCache', 'prove', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('SharedCache', 'cover', 'smtbmc z3', 'smtbmc bitwuzla'),
            ('SynchronizationBackend', 'prove', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('SynchronizationBackend', 'cover', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
            ('WfiBackend', 'prove', 'smtbmc --syn --unroll z3', 'smtbmc --unroll bitwuzla'),
        ):
            with self.subTest(name=name, mode=mode):
                self.assertEqual(partition_engine(name, mode, engine, True), expected)
                self.assertEqual(partition_engine(name, mode, engine, False), engine)

    def test_writeback_storage_refill(self):
        for available, size, solver in ((True, 8, 'z3'), (True, 64, 'bitwuzla'),
                                        (False, 64, 'z3')):
            self.assertEqual(partition_engine(
                'DataCacheWriteback', 'cover-storage', 'smtbmc z3',
                available, refill_bytes=size), 'smtbmc ' + solver)

    def test_preserved(self):
        for name, mode, engine in (
            ('HypervisorBackend', 'prove-queue-core', 'abc pdr'),
            ('HypervisorTranslation', 'prove-shape', 'abc pdr'),
            ('HypervisorTranslation', 'cover', 'smtbmc z3'),
            ('Backend', 'prove', 'abc pdr'),
            ('PipelineBackend', 'prove-control', 'abc pdr'),
            ('DataCacheAssociativity', 'prove', 'abc pdr'),
            ('DataCacheWriteback', 'cover-storage', 'smtbmc z3'),
            ('DataCacheWriteback', 'prove-storage', 'smtbmc --syn --unroll z3'),
            ('HypervisorCsr', 'cover-0', 'smtbmc z3'),
            ('DataCache', 'cover', 'smtbmc z3'),
            ('DataCache', 'mutation-store-error', 'smtbmc z3'),
            ('Translation', 'cover', 'smtbmc z3'),
            ('ReadQueue', 'cover-global', 'smtbmc z3'),
            ('ReadQueue', 'cover-harts-0', 'smtbmc z3'),
        ):
            with self.subTest(name=name, mode=mode):
                self.assertEqual(partition_engine(name, mode, engine, True), engine)

    def test_reachable_sources(self):
        files = {
            'top.sv': 'module Top; Mid u0(); endmodule\n',
            'mid.sv': 'module Mid; Leaf u1(); endmodule\n',
            'leaf.sv': 'module Leaf; endmodule\n',
            'unused.sv': 'module Unused; endmodule\n',
        }
        self.assertEqual(list(reachable_sources(files, 'Top')), ['top.sv', 'mid.sv', 'leaf.sv'])
        self.assertEqual(list(reachable_sources(files, 'Missing')), list(files))

    def test_formal_timeout(self):
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(formal_timeout(60), 60)
            os.environ['DITDAH_FORMAL_MIN_TIMEOUT'] = '600'
            self.assertEqual(formal_timeout(60), 600)
            self.assertEqual(formal_timeout(1200), 1200)
            for invalid in ('-1', 'invalid'):
                os.environ['DITDAH_FORMAL_MIN_TIMEOUT'] = invalid
                with self.assertRaises(ValueError):
                    formal_timeout(60)

    def test_formal_workers(self):
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop('DITDAH_PARALLEL_SLOTS', None)
            self.assertEqual(formal_workers(1), 1)
            self.assertGreaterEqual(formal_workers(None), 1)
        with patch.dict(os.environ, DITDAH_PARALLEL_SLOTS='4'):
            self.assertGreaterEqual(formal_workers(1), 1)
            self.assertLessEqual(formal_workers(1), 4)
            self.assertLessEqual(formal_workers(None), 4)
        with patch.dict(os.environ, DITDAH_PARALLEL_SLOTS='1'):
            self.assertEqual(formal_workers(4), 1)
            self.assertEqual(formal_workers(None), 1)

    def test_sby_phase_timing(self):
        log = '\n'.join([
            'SBY 23:59:58 [proof] base: starting process "yosys"',
            'SBY 23:59:59 [proof] base: finished (returncode=0)',
            'SBY 23:59:59 [proof] prep: starting process "yosys"',
            'SBY  0:00:01 [proof] prep: finished (returncode=0)',
            'SBY  0:00:01 [proof] smt2_syn: starting process "yosys"',
            'SBY  0:00:06 [proof] smt2_syn: finished (returncode=0)',
            'SBY  0:00:06 [proof] engine_0.basecase: starting process "smtbmc"',
            'SBY  0:00:06 [proof] engine_0.induction: starting process "smtbmc"',
            'SBY  0:00:10 [proof] engine_0.basecase: finished (returncode=0)',
            'SBY  0:00:16 [proof] engine_0.induction: finished (returncode=0)',
        ])
        self.assertEqual(sby_phase_timing(log), dict(base=1, prep=2, model=5, solve=10))

    def test_critical_path_estimates(self):
        graph = {
            'root': Task(lambda: None, (), 10),
            'mid': Task(lambda: None, ('root',), 50),
            'leaf': Task(lambda: None, ('mid',), 40),
            'side': Task(lambda: None, (), 70),
        }
        weighted = critical_path_estimates(graph)
        self.assertEqual(weighted['root'].estimate, 100)
        self.assertEqual(weighted['mid'].estimate, 90)
        self.assertEqual(weighted['leaf'].estimate, 40)
        self.assertEqual(weighted['side'].estimate, 70)
        self.assertGreater(weighted['root'].estimate, weighted['side'].estimate)


if __name__ == '__main__':
    unittest.main()
