# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Run ready verification obligations in isolated work directories."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import ExitStack
from dataclasses import dataclass
from functools import partial
import fcntl
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic
from typing import Callable

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from artifact_cache import digest, write_json


@dataclass
class Task:
    run: Callable
    parents: tuple = ()
    estimate: float = 1
    pass_slots: bool = False


def worker_limit(jobs, gib, cpus=1):
    slots = int(os.environ.get('DITDAH_PARALLEL_SLOTS', jobs))
    if min(slots, jobs) < 1:
        raise ValueError('Worker counts must be positive')
    if not Path('/proc/meminfo').exists():
        return 1
    memory = int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines()
                      if line.startswith('MemAvailable:'))) * 1024
    cores = len(os.sched_getaffinity(0))
    group = Path('/sys/fs/cgroup')
    membership = Path('/proc/self/cgroup').read_text().splitlines()
    for entry in membership:
        if entry.startswith('0::'):
            leaf = group / entry[3:].lstrip('/')
            for directory in (leaf, *leaf.parents):
                if not directory.is_relative_to(group):
                    break
                limit = directory / 'memory.max'
                if limit.is_file() and (value := limit.read_text().strip()) != 'max':
                    memory = min(memory, int(value) - int((directory / 'memory.current').read_text()))
                quota = directory / 'cpu.max'
                if quota.is_file():
                    amount, period = quota.read_text().split()
                    if amount != 'max':
                        cores = min(cores, int(amount) // int(period))
    return max(1, min(jobs, slots, cores // cpus, memory // (gib << 30)))


def _link_or_copy(src, dst):
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def _collect_phases(roots, slots=None):
    rtl_seconds = 0.0
    rtl_hits = 0
    rtl_misses = 0
    compile_seconds = 0.0
    compile_hits = 0
    compile_misses = 0
    seen = set()
    for base in roots:
        if not base or not base.is_dir():
            continue
        for path in base.rglob('build-timing.json'):
            resolved = path.resolve()
            if resolved in seen:
                continue
            seen.add(resolved)
            try:
                data = json.loads(path.read_text())
            except (OSError, ValueError):
                continue
            rtl_seconds += float(data.get('total', data.get('seconds', 0.0)))
            if data.get('cache') == 'hit':
                rtl_hits += 1
            else:
                rtl_misses += 1
        for path in base.rglob('compile-timing.json'):
            resolved = path.resolve()
            if resolved in seen:
                continue
            seen.add(resolved)
            try:
                data = json.loads(path.read_text())
            except (OSError, ValueError):
                continue
            compile_seconds += float(data.get('seconds', 0.0))
            if data.get('cache') == 'hit':
                compile_hits += 1
            else:
                compile_misses += 1
    phases = dict(
        rtlSeconds=round(rtl_seconds, 3),
        rtlHits=rtl_hits,
        rtlMisses=rtl_misses,
        compileSeconds=round(compile_seconds, 3),
        compileHits=compile_hits,
        compileMisses=compile_misses,
    )
    if slots is not None:
        phases['slots'] = slots
    return phases


def _allocate_slots(available, to_launch_count, active_slots_cap, pending_after):
    if to_launch_count <= 0:
        return []
    slots_needed = to_launch_count if pending_after == 0 else min(active_slots_cap, to_launch_count + pending_after)
    slots_needed = max(to_launch_count, slots_needed)
    base = max(1, available // slots_needed)
    rem = max(0, available - base * slots_needed)
    return [base + (1 if idx < rem else 0) for idx in range(to_launch_count)]


def schedule(tasks, jobs, receipts, validate=None, budget=None):
    receipts.mkdir(parents=True, exist_ok=False)
    epoch = monotonic()
    done, pending, running, running_slots = {}, dict(tasks), {}, {}
    slot_budget = jobs if budget is None else max(jobs, budget)
    write_json(receipts.parent / 'plan.json', {n: dict(parents=list(t.parents), estimate=t.estimate)
                                               for n, t in tasks.items()})
    if not tasks or any(p not in tasks for task in tasks.values() for p in task.parents):
        raise ValueError('Empty graph or missing prerequisite')

    def execute(name, task, alloc):
        start = monotonic()
        path = receipts / (name + '.json')
        try:
            result = task.run(alloc) if task.pass_slots else task.run()
        except Exception as error:
            write_json(path, dict(task=name, status='FAIL', error=str(error), started=start-epoch, seconds=monotonic()-start))
            raise
        record = dict(task=name, parents=list(task.parents), status='PASS', result=result, started=start-epoch,
                      seconds=monotonic()-start)
        write_json(path, record)
        return record

    def verified(name):
        if json.loads((receipts / (name + '.json')).read_text()) != done[name]:
            raise ValueError(f'Changed receipt for {name}')
        result = done[name]['result']
        if validate:
            validate(result)
        return result

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = [n for n, t in pending.items() if all(p in done for p in t.parents)]
            if jobs > 1:
                ready.sort(key=lambda n: pending[n].estimate, reverse=True)
            batch = ready[:jobs - len(running)]
            if batch:
                available = max(1, slot_budget - sum(running_slots.values()))
                allocs = ([1] * len(batch) if jobs == 1 or budget is None
                          else _allocate_slots(available, len(batch), jobs - len(running), len(pending) - len(batch)))
                for name, alloc in zip(batch, allocs):
                    task = pending.pop(name)
                    for parent in task.parents:
                        verified(parent)
                    future = pool.submit(execute, name, task, alloc)
                    running[future] = name
                    running_slots[future] = alloc if task.pass_slots else 1
            if not running:
                raise ValueError(f'Cyclic prerequisites: {list(pending)}')
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(future)
                running_slots.pop(future, None)
                done[name] = future.result()
    results = [verified(name) for name in tasks]
    wall = monotonic() - epoch
    cpu = sum(r['seconds'] for r in done.values())
    task_timing = {}
    ranked = []
    for name, record in done.items():
        entry = dict(task=name, started=round(record['started'], 3), seconds=round(record['seconds'], 3),
                     estimate=tasks[name].estimate)
        res = record.get('result')
        if isinstance(res, dict) and 'phases' in res:
            entry['phases'] = res['phases']
        task_timing[name] = entry
        ranked.append(entry)
    ranked.sort(key=lambda item: item['seconds'], reverse=True)
    write_json(receipts.parent / 'timing.json', dict(
        jobs=jobs,
        budget=slot_budget,
        wallSeconds=round(wall, 3),
        cpuSeconds=round(cpu, 3),
        taskCount=len(done),
        slowest=ranked[:10],
        tasks=task_timing,
    ))
    return results


SIGNOFF = {
    'debug-core': 1400, 'jtag': 180, 'debug-module': 600, 'debug-system': 3200,
    'platform-system': 2400, 'writeback': 4200, 'formal': 25000,
    'misaligned': 964, 'memory-contracts': 585, 'scalar-isa': 708, 'compressed-isa': 1891,
    'bitmanip-isa': 560, 'floating-isa': 1112, 'counters': 251, 'widths': 3178,
    'data-line': 5534, 'read-capacity': 10800, 'memory-concurrency': 719, 'prediction': 2854,
    'cache-configuration': 4856, 'shared-cache': 914, 'translation-context': 2254,
    'supervisor-memory': 1799, 'hypervisor': 21243,
}
VECTOR = dict(int=473, fp=57, perm=222, lsu=185, system=272, formal=474, smp=1325, matrix=421, rva23=508)
SV48 = {'directed': 83, 'va48-host': 149, 'va48-guest': 279, 'va39-host': 133, 'va39-guest': 197}


def workspace(path):
    path.mkdir()
    for name in ('Makefile', 'flake.nix', 'flake.lock', 'nix', 'ditdah_a1', 'rtl', 'software', 'scripts', 'test'):
        (path / name).symlink_to(Path(name).resolve())
    (path / 'result').mkdir()


def parse_jobs(value):
    if isinstance(value, int):
        if value < 0:
            raise ValueError('Worker counts must be non-negative')
        return value
    text = str(value).strip().lower()
    if text in ('', 'auto'):
        return 0
    count = int(text)
    if count < 0:
        raise ValueError('Worker counts must be non-negative')
    return count


def suite(kind, output, make, jobs, diff, rva23):
    output.mkdir(exist_ok=True, parents=True)
    root = Path(tempfile.mkdtemp(dir=output, prefix='run-')).resolve()
    sizes = {'signoff': SIGNOFF, 'vector': VECTOR, 'sv48': {**SV48, 'rva23': 367},
             'sv48-formal': {k: v for k, v in SV48.items() if k != 'directed'}}[kind]
    requested = parse_jobs(jobs)
    explicit_formal = int(os.environ['FORMAL_JOBS']) if os.environ.get('FORMAL_JOBS') else None
    explicit_software = int(os.environ['SOFTWARE_JOBS']) if os.environ.get('SOFTWARE_JOBS') else None
    total_budget = worker_limit(os.cpu_count() or 1, 2)
    if requested == 0:
        auto_cap = max(1, (total_budget * 3) // 4) if total_budget >= 4 else total_budget
        requested = min(len(sizes), auto_cap)
    per_worker_cpus = max(1, explicit_formal or 1, explicit_software or 1)
    if requested == 1:
        jobs = 1
        budget = 1
    else:
        jobs = worker_limit(min(requested, len(sizes)), max(3, per_worker_cpus * 2), per_worker_cpus)
        budget = max(jobs, total_budget)
    assigned = set(re.findall(r'^([A-Z][A-Z_0-9]*)\s*[:+?]?=', Path('Makefile').read_text(), re.M))
    parents = {'formal': ('system',)} if kind == 'vector' else {'translation-context': ('shared-cache',)}
    base = dict(os.environ, PYTHONDONTWRITEBYTECODE='1',
                DITDAH_DAG_BUDGET=str(budget),
                DITDAH_CACHE_DIR=str(Path(os.getenv('DITDAH_CACHE_DIR', 'result/.cache')).resolve()))
    overrides = base.pop('DITDAH_MAKE_VARS', '').split()
    for key in ('MAKEFLAGS', 'MFLAGS', 'GNUMAKEFLAGS', 'MAKEOVERRIDES', 'MAKEFILES', 'MAKELEVEL', 'VERIFY_JOBS', 'DITDAH_DAG_JOBS'):
        base.pop(key, None)
    config = Path(base.get('SOFTWARE_CONFIG', 'software/platform.json')).resolve()
    if kind == 'signoff':
        for key, value in list(base.items()):
            if key.endswith('_OUTPUT') and (Path(value).parts[:1] != ('result',) or '..' in Path(value).parts):
                base[key] = str(Path('result') / key.lower())
    shared = Path(base.get('SHARED_OUTPUT', 'result/shared-cache-signoff'))
    source = root / 'shared-cache' / shared / 'software/w3-h16/input.json'

    def run(name, slots=1):
        work = root / name
        workspace(work)
        formal_slots = min(slots, explicit_formal) if explicit_formal is not None else slots
        software_slots = min(16, slots, explicit_software) if explicit_software is not None else min(16, slots)
        env = dict(base, SOFTWARE_CONFIG=str(config),
                   DITDAH_PARALLEL_SLOTS=str(slots),
                   FORMAL_JOBS=str(formal_slots),
                   SOFTWARE_JOBS=str(software_slots))
        if kind == 'signoff':
            if name == 'translation-context':
                receipt = json.loads((root / 'receipts/shared-cache.json').read_text())
                local = work / 'input.json'
                shutil.copyfile(source, local)
                if digest(local) != receipt['result']['configHash']:
                    raise ValueError('Shared software configuration changed')
                env['SOFTWARE_CONFIG'] = str(local)
            target = 'verify-' + name
        elif kind == 'vector':
            target = 'vector-all-' + name
            env['VECTOR_ALL_OUTPUT'] = str(output)
            rtl = diff / 'rtl'
            if name in ('int', 'fp', 'perm', 'lsu', 'system', 'matrix'):
                for profile in ('rtl_128_64', 'rtl_512_512'):
                    shutil.copytree(rtl / profile, work / 'rtl-input' / profile, copy_function=_link_or_copy)
                rtl = work / 'rtl-input'
            env['VECTOR_RTL'] = str(rtl)
        else:
            target = ('verify-vector-rva23' if name == 'rva23' else
                      'verify-sv48-directed' if name == 'directed' else 'sv48-profile')
            env.update(SV48_OUTPUT=str(output), VECTOR_RVA23_OUTPUT=str(rva23), SV48_PROFILE=name)
        if kind == 'vector':
            evidence = output / name / 'summary.json'
        elif kind == 'signoff':
            evidence = None
        elif name == 'rva23':
            evidence = rva23 / 'summary.json'
        elif name == 'directed':
            evidence = output / 'context/summary.json'
        else:
            evidence = output / name / 'formal/summary.json'
        before = evidence.stat() if evidence and evidence.exists() else None
        print(f'{kind}: {name} (slots={slots}) -> {work}', flush=True)
        with (work / 'run.log').open('w') as log:
            command = [make, target, *(f'{v}={env[v]}' for v in overrides if v in assigned and v in env)]
            subprocess.run(command, cwd=work, env=env,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
        result = dict(target=target)
        if kind == 'signoff' and name == 'shared-cache':
            matrix = json.loads((source.parents[1] / 'summary.json').read_text())
            profile, = (p for p in matrix['configurations'] if (p['issueWidth'], p['hartCount']) == (3, 16))
            verified = (work / profile['summary']).read_bytes()
            config_hash = digest(source)
            if (hashlib.sha256(verified).hexdigest() != profile['summaryHash'] or
                    json.loads(verified)['software']['configurationHash'] != config_hash):
                raise ValueError('Software configuration differs from verification receipt')
            result['configHash'] = config_hash
        if kind == 'signoff':
            files = list((work / 'result').rglob('summary.json'))
            if not files:
                raise ValueError(f'Missing child summaries for {name}')
        elif name in ('fp', 'lsu', 'directed'):
            files = [work / 'run.log']
            marker = 'PASS' if name == 'directed' else f'ALL_VECTOR_{name.upper()}_TESTS_PASS'
            with files[0].open() as lines:
                if not any(line.strip() == marker for line in lines):
                    raise ValueError(f'Missing terminal verdict for {name}')
        else:
            files = []
        if evidence and name not in ('fp', 'lsu'):
            if before and evidence.stat().st_ctime_ns == before.st_ctime_ns:
                raise ValueError(f'Missing current summary for {name}')
            files.append(evidence)
        phase_roots = [work / 'result']
        if kind == 'vector':
            phase_roots.append(output / name)
        elif kind != 'signoff':
            phase_roots.append(rva23 if name == 'rva23' else (output / 'context' if name == 'directed' else output / name))
            if name == 'directed':
                phase_roots.append(output / 'directed')
        result['phases'] = _collect_phases(phase_roots, slots=slots)
        result['files'] = {str(path): digest(path) for path in files}
        return result

    def validate(result):
        for path, expected in result['files'].items():
            if digest(Path(path)) != expected:
                raise ValueError(f'Changed child evidence: {path}')

    graph = {n: Task(partial(run, n), parents.get(n, ()), estimate, pass_slots=True) for n, estimate in sizes.items()}
    results = schedule(graph, jobs, root / 'receipts', validate, budget=budget)
    timing = json.loads((root / 'timing.json').read_text())
    top_str = ', '.join(f"{item['task']}={item['seconds']:.1f}s" for item in timing['slowest'][:5])
    print(f'{kind}: wall={timing["wallSeconds"]:.1f}s cpu={timing["cpuSeconds"]:.1f}s jobs={jobs} budget={budget} slowest=[{top_str}]', flush=True)
    write_json(root / 'summary.json', dict(status='PASS', tasks=list(graph), results=results, jobs=jobs, budget=budget, timing=timing))


if __name__ == '__main__':
    kind, output, make, jobs, diff, rva23 = sys.argv[1:]
    output = Path(output).resolve()
    rva23 = Path(rva23).resolve()
    roots = {output}
    if kind == 'sv48':
        branches = [output / name for name in (*SV48, 'context')]
        if any(rva23.is_relative_to(path) or path.is_relative_to(rva23) for path in branches):
            raise ValueError('Sv48 and RVA23 require distinct output trees')
        roots.add(rva23)
    with ExitStack() as locks:
        for path in sorted(roots):
            path.mkdir(parents=True, exist_ok=True)
            lock = locks.enter_context((path / '.dag.lock').open('a'))
            fcntl.flock(lock, fcntl.LOCK_EX)
        suite(kind, output, make, jobs, Path(diff).resolve(), rva23)
