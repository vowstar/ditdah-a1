# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Elaborate both address widths and check the translation and CSR interfaces."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from contracts import bench, hypervisor_translation_contract


def elaborate(directory, parameters):
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / 'input.json'
    source.write_text(json.dumps(parameters, indent=2) + '\n')
    rtl = directory / 'rtl'
    subprocess.run(['build-ditdah-a1', '--no-trace', '--config', source, '--output', rtl], check=True)
    return rtl


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--formal', action='store_true')
    args = parser.parse_args()
    platform = json.loads(Path('software/platform.json').read_text())
    if args.formal:
        for width in (48, 39):
            for guest in (False, True):
                directory = args.output / f'va{width}-{"guest" if guest else "host"}'
                params = dict(platform, enableHypervisorMode=guest, enableA=False)
                if width == 48:
                    del params['virtualAddressBits']
                else:
                    params['virtualAddressBits'] = width
                rtl = elaborate(directory, params)
                modules = ['HypervisorCsr', 'HypervisorTranslation'] if guest else ['Csr', 'SupervisorCsr', 'Translation']
                subprocess.run([sys.executable, 'test/formal.py', '--rtl', rtl, '--output', directory / 'formal',
                                '--modules', *modules, '--jobs', str(args.jobs)], check=True)
    else:
        params = dict(platform, enableHypervisorMode=True, enableSvnapot=True, enableSvpbmt=True,
                      iTlbEntries=2, dTlbEntries=2, tlbEntries=2, asidBits=4)
        rtl = elaborate(args.output, params)
        module = rtl / 'DitDahA1Translation.sv'
        test = args.output / 'translation_tb.sv'
        test.write_text(bench(module, hypervisor_translation_contract(params), cycle_limit=200000))
        binary = args.output / 'translation'
        subprocess.run(['iverilog', '-g2012', '-s', 'contract_tb', '-o', binary, module,
                        rtl / 'DitDahA1Pmp.sv', test], check=True)
        subprocess.run(['vvp', binary], check=True, timeout=180)


if __name__ == '__main__':
    main()
