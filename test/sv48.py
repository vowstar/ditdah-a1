# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Elaborate both address widths and check the translation and CSR interfaces."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import time

from contracts import bench, hypervisor_translation_contract
from verify import parallel_workers


def elaborate(directory, parameters):
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / 'input.json'
    source.write_text(json.dumps(parameters, indent=2) + '\n')
    rtl = directory / 'rtl'
    subprocess.run(['build-ditdah-a1', '--no-trace', '--config', source, '--output', rtl], check=True)
    return rtl


def _run_formal_profile(output, platform, width, guest, formal_jobs):
    started = time.monotonic()
    name = f'va{width}-{"guest" if guest else "host"}'
    directory = output / name
    params = dict(platform, enableHypervisorMode=guest, enableA=False)
    if width == 48:
        del params['virtualAddressBits']
    else:
        params['virtualAddressBits'] = width
    rtl_started = time.monotonic()
    rtl = elaborate(directory, params)
    rtl_seconds = time.monotonic() - rtl_started
    modules = ['HypervisorCsr', 'HypervisorTranslation'] if guest else ['Csr', 'SupervisorCsr', 'Translation']
    formal_started = time.monotonic()
    subprocess.run([sys.executable, 'test/formal.py', '--rtl', rtl, '--output', directory / 'formal',
                    '--modules', *modules, '--jobs', str(formal_jobs)], check=True)
    formal_seconds = time.monotonic() - formal_started
    total = time.monotonic() - started
    record = dict(profile=name, modules=modules, seconds=round(total, 4),
                  timing=dict(rtl_gen=round(rtl_seconds, 4), formal=round(formal_seconds, 4), total=round(total, 4)))
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'summary.json').write_text(json.dumps(record, indent=2) + '\n')
    return record


def main():
    started = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--profile', choices=[f'va{w}-{owner}' for w in (48, 39) for owner in ('host', 'guest')])
    parser.add_argument('--formal', action='store_true')
    args = parser.parse_args()
    platform = json.loads(Path('software/platform.json').read_text())
    if args.formal:
        profiles = [(w, g) for w in (48, 39) for g in (False, True)
                    if not args.profile or args.profile == f'va{w}-{"guest" if g else "host"}']
        workers = min(len(profiles), parallel_workers(args.jobs)) if len(profiles) > 1 else 1
        per_jobs = max(1, args.jobs // workers)
        if workers > 1:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = [pool.submit(_run_formal_profile, args.output, platform, w, g, per_jobs) for w, g in profiles]
                records = [future.result() for future in futures]
        else:
            records = [_run_formal_profile(args.output, platform, w, g, args.jobs) for w, g in profiles]
        if not args.profile:
            total = time.monotonic() - started
            (args.output / 'summary.json').write_text(json.dumps(dict(
                profiles=records, seconds=round(total, 4),
                timing=dict(rtl_gen=round(sum(r['timing']['rtl_gen'] for r in records), 4),
                            formal=round(sum(r['timing']['formal'] for r in records), 4),
                            total=round(total, 4))), indent=2) + '\n')
    else:
        params = dict(platform, enableHypervisorMode=True, enableSvnapot=True, enableSvpbmt=True,
                      iTlbEntries=2, dTlbEntries=2, tlbEntries=2, asidBits=4)
        rtl_started = time.monotonic()
        rtl = elaborate(args.output, params)
        rtl_seconds = time.monotonic() - rtl_started
        module = rtl / 'DitDahA1Translation.sv'
        test = args.output / 'translation_tb.sv'
        test.write_text(bench(module, hypervisor_translation_contract(params), cycle_limit=200000))
        binary = args.output / 'translation'
        compile_started = time.monotonic()
        subprocess.run(['iverilog', '-g2012', '-s', 'contract_tb', '-o', binary, module,
                        rtl / 'DitDahA1Pmp.sv', test], check=True)
        compile_seconds = time.monotonic() - compile_started
        sim_started = time.monotonic()
        subprocess.run(['vvp', binary], check=True, timeout=180)
        sim_seconds = time.monotonic() - sim_started
        total = time.monotonic() - started
        (args.output / 'summary.json').write_text(json.dumps(dict(
            mode='directed', seconds=round(total, 4),
            timing=dict(rtl_gen=round(rtl_seconds, 4), compile=round(compile_seconds, 4),
                        sim=round(sim_seconds, 4), total=round(total, 4))), indent=2) + '\n')


if __name__ == '__main__':
    main()
