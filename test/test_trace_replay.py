# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT

import errno
import json
import os
from pathlib import Path
import signal
import tempfile
from time import sleep
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify
from trace_replay import Replay, fork_available


def software_fixture():
    config = dict(verify.configuration(64), hartCount=1, requireFetchIdentity=False,
                  enableInterrupts=False, dCacheWriteback=True, l2CacheBytes=131072)
    instructions = (0x00100093, 0x10103023)
    memory = {4 * pc + i: value for pc, word in enumerate(instructions)
              for i, value in enumerate(word.to_bytes(4, 'little'))}
    program = SimpleNamespace(memory=memory, stop=4, faults={}, software=dict(kind='runtime',
        expectedConsole=[''], console=0x5000, results=0x100, expectedInterruptCauses=[]))
    model = verify.Model(config, dict(memory), {})
    lines = ['SHARED_AR 0 0 0 2 1 0 5 e 0', 'EXTERNAL_AR 0 0 0 2 1 0 5 e 0',
             'EXTERNAL_R 0 0 1 100093', 'SHARED_R 0 0 1 100093', 'EXTERNAL_READS 1 4 0 0']
    for index, word in enumerate(instructions):
        pc = 4 * index
        lines += [f'REQUEST fetch {pc} 4 0 {index} 0', f'BUS fetch {pc} 4 0',
                  f'READ {pc} 0 {word:x}', f'FETCH {pc} 0 {word:x}', f'RESPONSE 0 {word:x} 0 {index}']
        if index:
            lines += ['REQUEST write 100 8 1 0 0', 'BUS write 100 8 1', 'RESPONSE 1 0 0 0']
        lines.append('HART 0 TRACE ' + ' '.join(f'{x:x}' for x in model.step()))
    lines += ['METRICS 0 4 0 2 1', 'METRIC_WIDTH 0 0 2 2', 'METRIC_WIDTH 0 1 2 2', 'CYCLES 3',
              'EXCLUSIVE 0', 'COVER 0 0 0 0 0 0', 'PASS', 'PHYSICAL_RESULT 0 1', 'RESULT 0 1']
    return config, program, lines


class TraceTest(unittest.TestCase):
    def compare(self, log, console, config, program):
        def observed(replay, *args):
            clean, errors = run(replay, *args)
            outcomes.extend((edit[0], edit[1], errors[edit[0]]) for edit in replay.edits)
            return clean, errors

        run = Replay.run
        results = []
        for legacy, serial in [('1', '1'), ('0', '0'), ('0', '1'), ('1', '0')]:
            outcomes = []
            with patch.dict(os.environ, DITDAH_LEGACY_TRACE_SCAN=legacy, DITDAH_SERIAL_REPLAY=serial):
                with patch.object(Replay, 'run', observed):
                    report = verify.check_software_output(log, config, program, console, performance=True)
                    guards = verify.check_writeback_guards(log, config, program, 'software')
                    results.append((report, guards, outcomes))
        for result in results[1:]:
            self.assertEqual(results[0], result)
        return results[0]

    def test_direct_machine_access(self):
        config = dict(verify.configuration(64), hartCount=2, dCacheBytes=8192,
                      virtualAddressBits=39, enableSupervisorMode=True,
                      enableUserMode=True, enableHypervisorMode=True,
                      loadQueueEntries=2)
        model = verify.Model(config, {}, {})
        model.csrs[0x180] = 8 << 60
        direct = verify.direct_machine_access
        load = 0x00003003
        self.assertTrue(direct(config, model, load, 3))
        self.assertFalse(direct(config, model, load, 1))
        self.assertFalse(direct(config, model, 0x6c004073, 3))  # HLV.D
        self.assertFalse(direct(dict(config, dCacheBytes=0), model, load, 3))
        self.assertFalse(direct(dict(config, loadQueueEntries=1), model, load, 3))
        model.csrs[0x300] |= (1 << 17) | (1 << 11)  # MPRV, MPP=S
        self.assertFalse(direct(config, model, load, 3))
        model.csrs[0x300] |= 1 << 39  # MPV
        self.assertFalse(direct(config, model, load, 3))
        self.assertFalse(direct(config, model, load, 1))

    def test_software(self):
        config, program, lines = software_fixture()
        with tempfile.TemporaryDirectory() as temp:
            log, console = Path(temp) / 'trace', Path(temp) / 'console'
            console.write_text('')
            log.write_text('\n'.join(lines))
            report, labels, outcomes = self.compare(log, console, config, program)
            self.assertEqual(report['performance']['retiredInstructions'], 2)
            self.assertEqual(report['sharedCache']['externalReads'], 1)
            self.assertEqual(labels, ['coherentResult', 'physicalResult'])
            self.assertEqual(outcomes, [
                ('coherentResult', len(lines) - 1, 'Test memory did not contain per-hart success'),
                ('physicalResult', len(lines) - 2, 'Physical result snapshot differs from bus memory')])
            shared = [('sharedAddress', 0, 1, 4, 'Unowned or changed physical read'),
                      ('sharedBeat', 2, 4, 1, 'Shared-cache miss changed response bytes or framing')]
            for legacy in ('0', '1'):
                with patch.dict(os.environ, DITDAH_LEGACY_TRACE_SCAN=legacy):
                    self.assertEqual(verify.check_event_guards(log, config, program, 'software', shared),
                                     [edit[0] for edit in shared])
            for records, output in [(lines[:-1], ''), (lines + ['HART ? junk'], ''),
                                    (['HART 0 UNKNOWN', *lines, 'METRICS'], ''), (lines + ['HART 0 UNKNOWN'], ''),
                                    (lines + ['SHARED_R'], ''), (lines, 'bad')]:
                log.write_text('\n'.join(records))
                console.write_text(output)
                errors = []
                for legacy in ('1', '0'):
                    with patch.dict(os.environ, DITDAH_LEGACY_TRACE_SCAN=legacy):
                        with self.assertRaises((AssertionError, ValueError, IndexError)) as caught:
                            verify.check_software_output(log, config, program, console, performance=True)
                        errors.append((type(caught.exception), str(caught.exception)))
                self.assertEqual(*errors)

    def test_epoch_and_nested_read(self):
        # The write in this epoch affects even the preceding observation.
        records = ['RESERVATION_STEP 0', 'CACHE_STORE 100 a 1 8', 'RESERVATION_STEP 1']
        def check(stream):
            epochs = list(verify.reservation_lines(stream, True))
            self.assertEqual(epochs[0][1], [(256, 255)])
            self.assertEqual(list(stream), records)
            return len(epochs)
        edits = [('start', 0), ('store', 1), ('end', 2)]
        for serial in ('1', '0'):
            with patch.dict(os.environ, DITDAH_SERIAL_REPLAY=serial):
                result = Replay(records, edits, lambda line, edit: []).run(check)
            if serial == '1':
                expected = result
            self.assertEqual(result, expected)
            self.assertEqual(set(result[1]), {edit[0] for edit in edits})

    def test_file_cursors(self):
        with tempfile.TemporaryDirectory() as temp:
            log = Path(temp) / 'trace'
            log.write_bytes(b''.join(f'{i}\r\n'.encode() for i in range(17000)))
            edits = [(str(i), i) for i in (0, 8191, 8192, 16384)]
            def check(stream):
                changed = [i for i, line in enumerate(stream) if line != str(i)]
                if changed:
                    self.assertEqual(len(changed), 1)
                    self.assertEqual(list(stream)[changed[0]], 'changed')
                    raise AssertionError(str(changed[0]))
            _, errors = Replay(log, edits, lambda *_: ['changed'], limit=2).run(check)
            self.assertEqual(errors, {label: label for label, _ in edits})

    @unittest.skipUnless(fork_available(), 'requires single-threaded Linux')
    def test_workers(self):
        def replay(action):
            def check(stream):
                for line in stream:
                    if line == 'edit':
                        action()
            return Replay(['clean'], [('guard', 0)], lambda *_: ['edit'], timeout=1).run(check)
        with self.assertRaisesRegex(AssertionError, 'Event oracle accepted guard'):
            replay(lambda: None)
        for action in [lambda: os.kill(os.getpid(), signal.SIGKILL), lambda: os._exit(0), lambda: sleep(5)]:
            with self.assertRaises((RuntimeError, TimeoutError)):
                replay(action)
        with patch.dict(os.environ, DITDAH_SERIAL_REPLAY='1'), patch('os.fork') as fork:
            self.assertEqual(replay(lambda: self.fail('rejected'))[1], {'guard': 'rejected'})
            fork.assert_not_called()
        with patch('os.fork', side_effect=OSError(errno.EAGAIN, 'process limit')):
            self.assertEqual(replay(lambda: self.fail('rejected'))[1], {'guard': 'rejected'})

    def test_verify_clean_false_and_combined_guards(self):
        records = [f'line {i}' for i in range(200)]
        edits = [('early', 5), ('mid', 20)]
        def check(stream):
            for line in stream:
                if line == 'edit':
                    raise AssertionError('rejected')
            return 'ok'
        for serial in ('1', '0'):
            with patch.dict(os.environ, DITDAH_SERIAL_REPLAY=serial):
                clean, errors = Replay(records, edits, lambda *_: ['edit'], verify_clean=False).run(check)
            self.assertIsNone(clean)
            self.assertEqual(errors, {'early': 'rejected', 'mid': 'rejected'})
        config, program, lines = software_fixture()
        with tempfile.TemporaryDirectory() as temp:
            log = Path(temp) / 'trace'
            log.write_text('\n'.join(lines))
            expected = verify.check_writeback_guards(log, config, program, 'software')
            for legacy, serial in [('1', '1'), ('0', '0')]:
                with patch.dict(os.environ, DITDAH_LEGACY_TRACE_SCAN=legacy, DITDAH_SERIAL_REPLAY=serial):
                    combined = verify.check_software_guards(log, config, program, writeback=True)
                self.assertEqual(combined[1], expected)

    def test_frozen(self):
        explicit = os.getenv('DITDAH_REPLAY_FIXTURES')
        cases = explicit.split(os.pathsep) if explicit else (
            'result/shared-cache-signoff/software/w3-h2', 'result/software/writeback-sv39/harts1-cache8192')
        checked = 0
        for name in cases:
            case = Path(name)
            root = case / 'verification'
            if not explicit and not (root / 'summary.json').exists():
                continue
            elf = next(p for p in (case / 'software/software.elf', case / 'software.elf') if p.exists())
            try:
                _, program, _ = verify.load_software(elf, case / 'input.json')
            except AssertionError as error:
                if explicit or str(error) != 'Stale software sources':
                    raise
                continue
            config = json.loads((root / 'rtl/ditdah_a1_config.json').read_text())['parameters']
            summary = json.loads((root / 'summary.json').read_text())
            if summary['poisonBss']:
                program.memory.update((a, 0xa5) for a in range(*program.software['bss']))
            report, labels, _ = self.compare(root / 'software-1.log', root / 'console-1.log', config, program)
            receipt = next(c for c in summary['cases'] if c['seed'] == 1)
            self.assertEqual(json.loads(json.dumps(report)), {key: receipt[key] for key in report})
            self.assertEqual(labels, summary['writebackOracleGuards'])
            checked += 1
        if not checked:
            self.skipTest('No frozen traces with matching software sources')


if __name__ == '__main__':
    unittest.main()
