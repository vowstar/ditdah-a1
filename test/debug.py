# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Exercise precise core debugging through the native memory harness."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import struct
import subprocess
import time

from formal import instance_ports
from contracts import verify as verify_contracts
from programs import Program, addi, alu, amo, beq, csr, ld, muldiv, sd
from verify import compile_tb, compare, configuration, parallel_workers, run, slowest_cases


def program(name):
    p = Program(0)
    steps, trigger = 0, 0
    if name in ('step_wrs_nto', 'step_wrs_sto'):
        steps = 7
    if name in ('step', 'step_compressed', 'step_fault', 'step_wfi', 'step_user', 'step_supervisor', 'step_interrupt'):
        steps = 7 if name == 'step_compressed' else 6 if name == 'step' else 3 if name in ('step_user', 'step_supervisor') else 4
    p.emit(addi(4, 0, 9), addi(5, 0, 3), addi(6, 0, 5))
    if name == 'step_multiply':
        steps = 3
        p.offset = 0
        p.emit(muldiv(4, 0, 5, 4), addi(5, 0, 3), addi(6, 0, 5))
    elif name == 'step_compressed':
        p.half(0x0205, 0x0285)
    elif name == 'step_fault':
        p.offset = 12
        p.emit(0xffffffff)
    elif name == 'step_wfi':
        p.offset = 12
        p.emit(0x10500073)
    elif name in ('wrs_nto', 'wrs_sto', 'step_wrs_nto', 'step_wrs_sto'):
        p.address(10, 0x200)
        p.emit(amo(2, 7, 10), 0x00d00073 if name.endswith('nto') else 0x01d00073)
        p.memory[0x200] = 9
        trigger = 0 if steps else 8
    elif name in ('store', 'atomic', 'load'):
        p.address(10, 0x200)
        p.emit(sd(4, 10))
        if name == 'atomic':
            p.emit(amo(0, 7, 10, 5))
        elif name == 'load':
            p.emit(ld(7, 10), ld(8, 10, 8))
        trigger = {'store': 1, 'atomic': 4, 'load': 5}[name]
    elif name == 'divide':
        p.emit(muldiv(7, 4, 5, 4))
        trigger = 2
    elif name == 'floating':
        p.address(10, 0x200)
        p.emit(0x00002237, csr(0, 0x300, 4, True),
               (ld(1, 10) & ~0x7f) | 7, (ld(2, 10, 8) & ~0x7f) | 7,
               (0x0d << 25) | (2 << 20) | (1 << 15) | (3 << 7) | 0x53,
               (0x71 << 25) | (3 << 15) | (7 << 7) | 0x53)
        p.memory.update(enumerate(struct.pack('<dd', 3.0, 1.5), 0x200))
        trigger = 7
    elif name == 'wfi':
        p.emit(0x10500073)
        trigger = 3
    elif name in ('breakpoint', 'priority'):
        p.emit(0x00100073)
    elif name in ('illegal_dret', 'illegal_dpc'):
        p.emit(0x7b200073 if name == 'illegal_dret' else csr(7, 0x7b1, 0, True))
    elif name != 'exception' and name not in ('step', 'step_compressed', 'step_fault', 'step_wfi', 'step_user', 'step_supervisor', 'step_interrupt'):
        raise ValueError(name)
    p.emit(addi(9, 0, 11))
    p.address(10, 0x220)
    p.emit(sd(9, 10), sd(7, 10, 8), sd(20, 10, 16), sd(23, 10, 24))
    p.finish()
    if name == 'step_interrupt':
        p.offset = 0x800
        p.emit(csr(20, 0x342, 0, True), csr(21, 0x341, 0, True), addi(23, 23, 1))
        p.address(22, 0x5008)
        p.emit(sd(0, 22), 0x30200073)
    p.offset = 0x1000
    p.emit(csr(28, 0x7b2, 28))
    p.address(28, 0x3000)
    p.emit(sd(29, 28), sd(30, 28, 8), sd(31, 28, 16), ld(29, 28, 24),
           addi(29, 29, 1), sd(29, 28, 24), addi(29, 29, -1),
           alu(29, 29, 5, 1, immediate=True),
           alu(29, 28, 29, 0), csr(30, 0x7b0, 0, True), csr(31, 0x7b1, 0, True),
           sd(31, 29, 0x100), sd(30, 29, 0x108), csr(31, 0x342, 0, True),
           sd(31, 29, 0x110), csr(31, 0x341, 0, True), sd(31, 29, 0x118))
    if name == 'exception':
        p.emit(ld(29, 28, 48), beq(29, 0, 16) ^ 0x1000)
        # The first visit faults; the exception handler marks the next visit.
        p.address(29, 0x6000)
        p.emit(ld(31, 29))
    if name in ('breakpoint', 'priority'):
        p.emit(alu(31, 30, 6, 5, immediate=True), alu(31, 31, 7, 7, immediate=True),
               addi(31, 31, -1), beq(31, 0, 16) ^ 0x1000,
               csr(31, 0x7b1, 0, True), addi(31, 31, 4), csr(0, 0x7b1, 31))
    p.emit(csr(31, 0x7b0, 0, True), alu(31, 31, -5, 7, immediate=True),
           ld(29, 28, 24), alu(29, 29, steps + 1, 3, immediate=True),
           alu(29, 29, 2, 1, immediate=True), alu(31, 31, 29, 6))
    if name in ('breakpoint', 'priority'):
        p.emit(0x00008eb7, alu(31, 31, 29, 6))
    if name in ('step_user', 'step_supervisor'):
        p.emit(ld(29, 28, 24), addi(29, 29, -1), beq(29, 0, 8) ^ 0x1000,
               alu(31, 31, -4, 7, immediate=True))
        if name == 'step_supervisor':
            p.emit(alu(31, 31, 1, 6, immediate=True))
        p.address(29, 0x800)
        p.emit(csr(0, 0x305, 29))
    if name == 'step_interrupt':
        p.emit(addi(29, 0, 0x80), csr(0, 0x304, 29, True), addi(29, 0, 8), csr(0, 0x300, 29, True))
    if name == 'step_multiply':
        p.emit(ld(29, 28, 24), addi(29, 29, -1), beq(29, 0, 8) ^ 0x1000, addi(5, 0, -1))
    p.emit(csr(0, 0x7b0, 31), ld(29, 28), ld(30, 28, 8), ld(31, 28, 16),
           csr(28, 0x7b2, 28), 0x7b200073)
    p.offset = 0x1800
    p.address(28, 0x3000)
    p.emit(addi(29, 0, 1), sd(29, 28, 48), 0x00100073)
    return p, steps, trigger


def check(name, log, steps, trigger):
    text = log.read_text()
    assert 'PASS\n' in text
    values = {int(a, 16): int(v, 16) for a, v in re.findall(r'^DEBUG_VALUE (\w+) (\w+)$', text, re.M)}
    events = [(int(c), int(n), int(pc, 16), int(req)) for c, n, pc, req in
              re.findall(r'^DEBUG_ENTER (\d+) (\d+) (\w+) ([01])$', text, re.M)]
    breakpoint = name in ('breakpoint', 'priority')
    assert text.count('DEBUG_BREAK_WITH_HALT') == int(name == 'priority'), name
    assert len(events) == 1 + steps + int(breakpoint), (name, events)
    assert values[0x3018] == len(events) + int(name == 'exception'), (name, values[0x3018], events)
    for index, (_, retired, expected_pc, halted_by_req) in enumerate(events):
        pc, dcsr, cause, epc = (values[0x3100 + index * 32 + offset] for offset in (0, 8, 16, 24))
        expected_cause = 3 if not index else 1 if breakpoint else 4
        assert halted_by_req == (expected_cause == 3), (name, index, halted_by_req)
        assert (dcsr >> 6) & 7 == expected_cause, (name, index, hex(dcsr))
        assert dcsr >> 28 == 4 and not dcsr & (1 << 11), (name, hex(dcsr))
        assert pc == expected_pc, (name, index, hex(pc), hex(expected_pc))
        if index and steps:
            assert retired - events[index - 1][1] == 1, (name, events)
        if breakpoint:
            assert cause == epc == 0, (name, cause, epc)
    traces = [[int(v, 16) for v in line.split()[1:]] for line in text.splitlines() if line.startswith('TRACE ')]
    assert all(not 0x1000 <= record[1] < 0x2000 for record in traces), name
    assert values[0x220] == 11, (name, values[0x220])
    if name in ('illegal_dret', 'illegal_dpc', 'step_user', 'step_supervisor'):
        assert values[0x230] == 2 and values[0x238] == 1, (name, values[0x230], values[0x238])
    if name == 'step_fault':
        assert events[-1][2] == 0x800 and values[0x230] == 2, events
    if name in ('step_user', 'step_supervisor'):
        assert values[0x3128] & 3 == int(name == 'step_supervisor') and events[-1][2] == 0x800
    if name == 'step_interrupt':
        assert all(values[0x3110 + i*32] == values[0x3118 + i*32] == 0 for i in range(len(events)))
        assert values[0x230] == (1 << 63) | 7 and values[0x238] == 1
        assert sum(bool(r[7] and r[8] >> 63) for r in traces) == 1 and 'IRQ_START 4' in text
    if name == 'divide':
        assert values[0x228] == 3
    if name == 'floating':
        assert values[0x228] == int.from_bytes(struct.pack('<d', 2.0), 'little')
    if name == 'atomic':
        assert values[0x200] == 12 and values[0x228] == 9
    if name == 'load':
        assert values[0x228] == 9
    if 'wrs_' in name:
        assert values[0x228] == 9 and sum(record[2] in (0x00d00073, 0x01d00073) for record in traces) == 1
    if name == 'exception':
        assert values[0x3030] == 1
        assert values[0x3130] == values[0x3138] == 0
    assert text.count('DEBUG_EXIT ') == len(events), name
    return dict(name=name, entries=len(events), retirements=len(traces), trigger=trigger)


def _run_negative_control(output, config, kind, case, compile_jobs):
    started = time.monotonic()
    work = output / 'mutations' / kind
    shutil.copytree(output / 'rtl', work / 'rtl', dirs_exist_ok=True)
    shutil.copytree(output / 'memory', work / 'memory', dirs_exist_ok=True)
    path = work / 'rtl/DitDahA1Backend.sv'
    body = path.read_text()
    pins = instance_ports(body, 'DitDahA1Csr')[0][1]
    if kind == 'early':
        body, count = re.subn(r'\.debug_enter\s*\([^()]*\)',
                              '.debug_enter(debug_haltReq & ~debug_mode)', body)
        assert count == 1
    else:
        assignment = next(m for m in re.finditer(r'stepIssued <=\s*[^;]+;', body)
                          if pins['debug_step'] in m[0])
        retire = instance_ports(body, 'DitDahA1Commit')[0][1]
        body = body[:assignment.start()] + f"stepIssued <= ({retire['output_valid']}) & ({pins['debug_step']}) | ~({pins['debug_mode']}) & stepIssued;" + body[assignment.end():]
    path.write_text(body)
    compile_started = time.monotonic()
    binary = compile_tb(work / 'rtl', work, config['axiDataBits'], config['physicalAddressBits'],
                        'memory_tb', Path('test/memory_tb.sv').resolve(), [(work / 'memory/DitDahA1Memory.sv').resolve()],
                        jobs=compile_jobs)
    compile_seconds = time.monotonic() - compile_started
    p, _, trigger = program(case)
    image = work / 'image.hex'
    image.write_text('@0\n' + '\n'.join(f'{p.memory.get(i, 0):02x}' for i in range(0x4000)) + '\n')
    log = work / 'run.log'
    sim_started = time.monotonic()
    seed = 6 if kind == 'step' else 17
    with log.open('w') as stream:
        result = subprocess.run([binary, f'+IMAGE={image.resolve()}', '+BASE=0', f'+STOP={p.stop:x}',
                                 f'+SEED={seed}', f'+DEBUG_TRIGGER={trigger}'], stdout=stream, stderr=subprocess.STDOUT,
                                timeout=60, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    sim_seconds = time.monotonic() - sim_started
    text = log.read_text()
    if kind == 'early':
        assert result.returncode != 0 and 'Debug entry before accepted data drain' in text
    else:
        events = [int(n) for n in re.findall(r'^DEBUG_ENTER \d+ (\d+)', text, re.M)]
        assert result.returncode == 0 and 'PASS\n' in text and len(events) >= 2
        assert any(b - a > 1 for a, b in zip(events, events[1:])), events
    total = time.monotonic() - started
    return dict(mutation=kind, case=case, seed=seed, expectedFailure=True, seconds=round(total, 4),
                timing=dict(compile=round(compile_seconds, 4), sim=round(sim_seconds, 4), total=round(total, 4)))


def negative_controls(output, config, jobs=None):
    tasks = [('early', 'store'), ('step', 'step_multiply')]
    workers = min(len(tasks), parallel_workers(jobs))
    compile_jobs = max(1, parallel_workers(jobs) // workers)
    if workers == 1:
        return [_run_negative_control(output, config, kind, case, compile_jobs) for kind, case in tasks]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_run_negative_control, output, config, kind, case, compile_jobs) for kind, case in tasks]
        return [future.result() for future in futures]


def _run_debug_schedule(binary, output, name, image, stop, steps, trigger, seed):
    started = time.monotonic()
    log = output / f'{name}-{seed}.log'
    command = [binary, f'+IMAGE={image.resolve()}', '+BASE=0', f'+STOP={stop:x}',
               f'+SEED={seed}', f'+DEBUG_TRIGGER={trigger}', f'+DEBUG_PRIORITY={int(name == "priority")}']
    if name == 'step_interrupt':
        command += ['+IRQ_MASK=2', '+IRQ_MODE=4', f'+IRQ_WAIT_LIMIT={(steps+1)*1000}']
    run(command, log)
    sim_seconds = time.monotonic() - started
    check_started = time.monotonic()
    result = check(name, log, steps, trigger)
    check_seconds = time.monotonic() - check_started
    total = time.monotonic() - started
    return dict(seed=seed, **result, seconds=round(total, 4),
                timing=dict(sim=round(sim_seconds, 4), check=round(check_seconds, 4), total=round(total, 4)))


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--config', type=Path)
    group.add_argument('--profile', choices=('single', 'wide', 'floating', 'supervisor'))
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--use-generated', action='store_true')
    parser.add_argument('--case', action='append', dest='selected')
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('--quiet-only', action='store_true')
    parser.add_argument('--zawrs', action='store_true')
    parser.add_argument('--jobs', type=int)
    args = parser.parse_args()
    workers = parallel_workers(args.jobs)
    inputs = [Path(__file__), Path('test/debug_driver.svh'), Path('test/memory_tb.sv'), Path('test/memory_port.svh'), Path('test/verify.py'),
              Path('test/programs.py'), Path('test/formal.py'), Path('test/contracts.py'), Path('test/core_tb.sv'), Path('test/model.py')]
    test_hashes = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
    output = args.output
    output.mkdir(parents=True, exist_ok=True)
    if args.config is None:
        wide = args.profile != 'single'
        config = dict(configuration(64),
                      enableJtag=True, enableInterrupts=wide, enableUserMode=wide, enableC=wide,
                      issueWidth=3 if wide else 1, loadQueueEntries=2 if wide else 1,
                      enableSupervisorMode=args.profile == 'supervisor',
                      floatingPointBits=64 if args.profile == 'floating' else 0)
        if args.zawrs:
            config['enableZawrs'] = True
        args.config = output / 'input.json'
        args.config.write_text(json.dumps(config, indent=2) + '\n')
    rtl = output / 'rtl'
    rtl_started = time.monotonic()
    if not args.use_generated:
        commands = [
            (['build-ditdah-a1', '--top', 'DitDahA1Core', '--trace', '--config', args.config,
              '--output', rtl], output / 'build.log'),
            (['build-ditdah-a1', '--top', 'DitDahA1MemoryFabric', '--config', args.config,
              '--output', output / 'memory'], output / 'memory-build.log'),
        ]
        if workers > 1:
            with ThreadPoolExecutor(max_workers=2) as pool:
                for future in [pool.submit(run, cmd, log) for cmd, log in commands]:
                    future.result()
        else:
            for cmd, log in commands:
                run(cmd, log)
    rtl_seconds = time.monotonic() - rtl_started
    manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
    config = manifest['parameters']
    assert not args.zawrs or config.get('enableZawrs'), 'Reservation waits are disabled in the selected configuration'
    expected = json.loads(args.config.read_text())
    for key, value in expected.items():
        if key == 'memoryRegions':
            assert len(config[key]) == len(value) and all(all(actual[k] == v for k, v in region.items())
                    for actual, region in zip(config[key], value)), 'Stale memory map'
        else:
            assert config[key] == value, ('Stale configuration', key)
    assert manifest['top'] == 'DitDahA1Core' and config['enableJtag'] and int(config['resetVector']) == 0
    assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in manifest['sourceHashes'].items()), 'Stale RTL'
    contracts_seconds = 0.0
    compile_started = time.monotonic()
    if config.get('enableZawrs') and workers > 1:
        def _run_contracts():
            t0 = time.monotonic()
            verify_contracts(rtl, output / 'contracts', ['DitDahA1Backend'])
            return time.monotonic() - t0
        with ThreadPoolExecutor(max_workers=2) as pool:
            contract_future = pool.submit(_run_contracts)
            binary = compile_tb(rtl, output, config['axiDataBits'], config['physicalAddressBits'], 'memory_tb',
                                Path('test/memory_tb.sv').resolve(), [(output / 'memory/DitDahA1Memory.sv').resolve()],
                                jobs=max(1, workers - 1))
            compile_seconds = time.monotonic() - compile_started
            contracts_seconds = contract_future.result()
    else:
        if config.get('enableZawrs'):
            t0 = time.monotonic()
            verify_contracts(rtl, output / 'contracts', ['DitDahA1Backend'])
            contracts_seconds = time.monotonic() - t0
        compile_started = time.monotonic()
        binary = compile_tb(rtl, output, config['axiDataBits'], config['physicalAddressBits'], 'memory_tb',
                            Path('test/memory_tb.sv').resolve(), [(output / 'memory/DitDahA1Memory.sv').resolve()],
                            jobs=args.jobs)
        compile_seconds = time.monotonic() - compile_started
    names = ['step', 'step_multiply', 'step_fault', 'step_wfi', 'breakpoint', 'priority', 'store', 'atomic', 'load', 'divide', 'exception', 'illegal_dret', 'illegal_dpc']
    if config['enableC']:
        names.append('step_compressed')
    if config['enableUserMode']:
        names.append('step_user')
    if config['enableInterrupts']:
        names.extend(('wfi', 'step_interrupt'))
    if config['enableSupervisorMode']:
        names.append('step_supervisor')
    if config['floatingPointBits'] == 64:
        names.append('floating')
    if config.get('enableZawrs'):
        names.extend(('wrs_nto', 'wrs_sto', 'step_wrs_nto', 'step_wrs_sto'))
    debug_started = time.monotonic()
    schedules = []
    for name in [] if args.quiet_only else args.selected or names:
        p, steps, trigger = program(name)
        image = output / (name + '.hex')
        image.write_text('@0\n' + '\n'.join(f'{p.memory.get(i, 0):02x}' for i in range(0x4000)) + '\n')
        seeds = (1, 17, 2026, 6) if name == 'step_multiply' else (1, 17, 2026)
        for seed in seeds:
            schedules.append((name, image, p.stop, steps, trigger, seed))
    if workers > 1 and len(schedules) > 1:
        with ThreadPoolExecutor(max_workers=min(workers, len(schedules))) as pool:
            futures = [pool.submit(_run_debug_schedule, binary, output, *item) for item in schedules]
            reports = [future.result() for future in futures]
    else:
        reports = [_run_debug_schedule(binary, output, *item) for item in schedules]
    debug_seconds = time.monotonic() - debug_started
    mutations_started = time.monotonic()
    negative = negative_controls(output, config, jobs=args.jobs) if args.mutations else []
    mutations_seconds = time.monotonic() - mutations_started
    ordinary_started = time.monotonic()
    quiet = None
    if args.quiet_only or not args.selected:
        directory = output / 'ordinary'
        directory.mkdir(exist_ok=True)
        selected = ['arithmetic', 'integer_reserved', 'integer_breakpoint', 'muldiv_4', 'atomic_0_3']
        if config['enableC']:
            selected.append('compressed_integer')
        if config['floatingPointBits']:
            selected.append('floating_64')
        quiet = compare(binary, directory, config, 'memory', selected, jobs=args.jobs)
        assert {case['test'] for case in quiet['cases']} == set(selected), 'Missing ordinary case'
    ordinary_seconds = time.monotonic() - ordinary_started
    assert test_hashes == {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}, 'Checker inputs changed'
    all_cases = reports + (quiet['cases'] if quiet else [])
    timing = dict(rtl_gen=round(rtl_seconds, 4), contracts=round(contracts_seconds, 4),
                  compile=round(compile_seconds, 4), debug_runs=round(debug_seconds, 4),
                  sim=round(sum(r['timing']['sim'] for r in reports), 4),
                  check=round(sum(r['timing']['check'] for r in reports), 4),
                  mutations=round(mutations_seconds, 4), ordinary=round(ordinary_seconds, 4),
                  total=round(time.monotonic() - started, 4))
    (output / ('quiet-summary.json' if args.quiet_only else 'summary.json')).write_text(json.dumps(dict(sourceHashes=manifest['sourceHashes'],
        testSourceHashes=test_hashes,
        configurations=config, runs=reports, negativeControls=negative, ordinary=quiet,
        seconds=timing['total'], timing=timing, slowestCases=slowest_cases(all_cases)), indent=2) + '\n')
    print(f"Core checks passed: {len(reports)} debug and {len(quiet['cases']) if quiet else 0} ordinary schedules")


if __name__ == '__main__':
    main()
