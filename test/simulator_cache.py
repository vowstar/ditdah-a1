# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Build and reuse simulators for ordered Verilator inputs."""

import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from artifact_cache import artifact, cache_key, copy_file, digest, measure, tool, write_json


_VERILATOR_ROOT_MEMO = {}
_REPO_MAKE_VARS = None
_COMPILER_MAKE_VARS = frozenset({
    'AR', 'AS', 'CC', 'CXX', 'LD', 'CFLAGS', 'CPPFLAGS', 'CXXFLAGS', 'LDFLAGS',
    'OPT_FAST', 'OPT_SLOW', 'OPT_GLOBAL', 'MAKE', 'MAKEFILES', 'OBJCACHE', 'VM_PARALLEL_BUILDS',
})


def _repo_make_vars():
    global _REPO_MAKE_VARS
    if _REPO_MAKE_VARS is None:
        makefile = Path(__file__).resolve().parents[1] / 'Makefile'
        names = set(re.findall(r'^([A-Z][A-Z_0-9]*)\s*[:+?]?=', makefile.read_text(), re.M)) if makefile.is_file() else set()
        _REPO_MAKE_VARS = frozenset(names - _COMPILER_MAKE_VARS)
    return _REPO_MAKE_VARS


def _sanitize_makeflags(raw):
    if not raw:
        return ''
    repo_vars = _repo_make_vars()
    tokens = shlex.split(raw)
    kept = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if i == 0 and re.fullmatch(r'[swk]+', tok):
            i += 1
            continue
        if tok in ('--', '-s', '-w', '-k', '--silent', '--quiet', '--no-print-directory',
                   '--print-directory', '--keep-going', '--output-sync', '-O'):
            i += 1
            continue
        if tok in ('-j', '--jobs'):
            i += 2 if i + 1 < len(tokens) and tokens[i + 1].isdigit() else 1
            continue
        if (re.fullmatch(r'-j\d*', tok)
                or tok.startswith(('--jobs=', '--jobserver-auth=', '--jobserver-fds=', '--output-sync=', '-O'))):
            i += 1
            continue
        if '=' in tok:
            name = tok.split('=', 1)[0]
            if (name in repo_vars or name.endswith('_OUTPUT') or name.startswith('DITDAH_')
                    or name in ('VERIFY_JOBS', 'FORMAL_JOBS', 'SOFTWARE_JOBS')):
                i += 1
                continue
        kept.append(tok)
        i += 1
    return shlex.join(kept)


def _split_build_jobs(args):
    cleaned = []
    caller_jobs = None
    i = 0
    while i < len(args):
        tok = args[i]
        if tok in ('-j', '--build-jobs') and i + 1 < len(args) and args[i + 1].isdigit():
            caller_jobs = int(args[i + 1])
            i += 2
            continue
        if tok.startswith('--build-jobs=') and tok.split('=', 1)[1].isdigit():
            caller_jobs = int(tok.split('=', 1)[1])
            i += 1
            continue
        if re.fullmatch(r'-j\d+', tok):
            caller_jobs = int(tok[2:])
            i += 1
            continue
        cleaned.append(tok)
        i += 1
    return cleaned, caller_jobs


def _choose_build_jobs(caller_jobs):
    explicit = os.getenv('DITDAH_VERILATOR_JOBS')
    if explicit:
        return max(1, int(explicit))
    budget_env = os.getenv('DITDAH_DAG_BUDGET')
    slots_env = os.getenv('DITDAH_PARALLEL_SLOTS')
    if budget_env:
        budget = max(1, int(budget_env))
        slots = max(1, int(slots_env)) if slots_env else budget
        cap = min(8, budget)
        return (caller_jobs or 1) if budget == 1 else min(cap, max(slots, caller_jobs or 2))
    if slots_env:
        slots = max(1, int(slots_env))
        return (caller_jobs or 1) if slots == 1 else min(8, max(slots, caller_jobs or 2))
    avail = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else (os.cpu_count() or 2)
    return min(8, max(caller_jobs or 2, max(1, avail // 2)))


def _with_build_jobs(args, jobs):
    if '--build' not in args and '--binary' not in args:
        return list(args)
    return [args[0], '-j', str(jobs), *args[1:]]


def rtl_probe_file(rtl, name='ref_DitDahA1Backend.sv'):
    rtl = Path(rtl)
    dv = rtl / 'dv' / name
    return dv if dv.is_file() else rtl / name


def rtl_dv_sources(rtl):
    rtl = Path(rtl)
    dv_dir = rtl / 'dv'
    dv_list = dv_dir / 'filelist.f'
    if not dv_list.is_file():
        return [], []
    files = [(dv_dir / name).resolve() for name in dv_list.read_text().splitlines() if name.strip()]
    return files, [f'-I{dv_dir.resolve()}']


def compile_sim(command, rtl, bench, output, extra_inputs=()):
    """Use compiler-discovered include dependencies and stable source paths in the actual build."""
    command = list(map(str, command))
    top = command[command.index('--top-module') + 1]
    binary = 'V' + top
    timing = dict(probe=0., compile=0., install=0.)
    start = monotonic()
    cc = os.getenv('CXX', 'g++')
    store = Path(os.getenv('NIX_STORE', '/nix/store'))
    with measure(timing, 'probe'):
        tools = {n: tool(n, '--version') for n in ('verilator', cc, 'g++', 'gcc', 'ld', 'ar', os.getenv('MAKE', 'make'))}
        verilator_path = tools['verilator'][0]
        includes = _VERILATOR_ROOT_MEMO.get(verilator_path)
        if includes is None:
            includes = subprocess.check_output(['verilator', '--getenv', 'VERILATOR_ROOT'], text=True).strip()
            _VERILATOR_ROOT_MEMO[verilator_path] = includes
    roots = [rtl.resolve(), bench.resolve(), Path('test').resolve()]
    for arg in command:
        path = Path(arg)
        if path.suffix in ('.sv', '.v', '.cpp', '.cc') and not any(path.absolute().is_relative_to(root) for root in roots):
            roots.append(path.absolute().parent)
    inputs = [rtl / 'filelist.f', rtl / 'ditdah_a1_config.json', *extra_inputs]
    inputs.extend(rtl / name for name in (rtl / 'filelist.f').read_text().splitlines())
    dv_dir = rtl.resolve() / 'dv'
    if any(Path(arg).suffix in ('.sv', '.v') and Path(arg).resolve().is_relative_to(dv_dir) for arg in command):
        dv_list = dv_dir / 'filelist.f'
        if dv_list.is_file():
            inputs.append(dv_list)
            inputs.extend(dv_dir / name for name in dv_list.read_text().splitlines() if name.strip())
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)

        def local(path):
            path = Path(os.path.abspath(path))
            for i, root in enumerate(roots):
                if path.is_relative_to(root):
                    return str(Path(f'src{i}') / path.relative_to(root))
            return str(path)

        args = command.copy()
        for i, arg in enumerate(command[1:], 1):
            if command[i - 1] == '--Mdir':
                args[i] = 'obj'
            elif arg.startswith('-I'):
                args[i] = '-I' + local(arg[2:])
            elif Path(arg).suffix in ('.sv', '.v', '.cpp', '.cc'):
                args[i] = local(arg)
        key_args, caller_jobs = _split_build_jobs(args)
        build_jobs = _choose_build_jobs(caller_jobs)
        timing['buildJobs'] = build_jobs
        for i, root in enumerate(roots):
            (work / f'src{i}').symlink_to(root, target_is_directory=True)
        cpp = [a for a in key_args if a.endswith(('.cpp', '.cc'))]
        probe = [a for a in key_args if a not in ('--binary', '--cc', '--build', '--exe', *cpp)]
        probe[probe.index('--Mdir') + 1] = 'deps'
        env = {k: v for k, v in os.environ.items() if k.startswith(('NIX_', 'VERILATOR_', 'OPT_', 'VM_'))
               or k in ('PATH', 'MAKEFLAGS', 'CFLAGS', 'CPPFLAGS', 'CXXFLAGS', 'LDFLAGS', 'CPATH',
                        'CPLUS_INCLUDE_PATH', 'LIBRARY_PATH', 'GCC_EXEC_PREFIX', 'SOURCE_DATE_EPOCH', 'LD_LIBRARY_PATH',
                        'AR', 'AS', 'LD', 'CC', 'CXX', 'MAKE', 'OBJCACHE', 'LD_PRELOAD', 'MAKEFILES')}
        if 'MAKEFLAGS' in env:
            cleaned_mf = _sanitize_makeflags(env['MAKEFLAGS'])
            if cleaned_mf:
                env['MAKEFLAGS'] = cleaned_mf
            else:
                env.pop('MAKEFLAGS')
        env.pop('NIX_BUILD_TOP', None)
        env['LC_ALL'] = 'C'
        env['TMPDIR'] = str(work)
        env_key = cache_key('environment', values={k: v for k, v in env.items() if k != 'TMPDIR'})
        recipe_digest = digest(Path(__file__))

        def dependencies(dep):
            return shlex.split(dep.read_text().replace('\\\n', ' ').split(':', 1)[1])

        def include_dir_snapshot():
            dirs = []
            seen = set()
            for arg in key_args:
                if arg.startswith('-I'):
                    candidate = arg[2:]
                elif arg.endswith(('.sv', '.v', '.cpp', '.cc')):
                    candidate = str(Path(arg).parent)
                else:
                    continue
                if candidate in seen:
                    continue
                seen.add(candidate)
                path = work / candidate
                try:
                    resolved = path.resolve()
                except OSError:
                    continue
                if resolved.is_relative_to(store) or not resolved.is_dir():
                    continue
                entries = sorted(
                    str(p.relative_to(resolved))
                    for p in resolved.rglob('*')
                    if 'obj' not in p.relative_to(resolved).parts and (p.is_file() or p.is_symlink())
                )
                dirs.append((candidate, entries))
            return dirs

        def hash_files(ordered_names):
            return [(name, digest(work / name)) for name in ordered_names]

        def discover_dependencies():
            subprocess.run([*probe, '-E', '--MMD'], cwd=work, stdout=subprocess.DEVNULL, env=env, check=True)
            depfiles = [work / 'deps' / (binary + '__ver.d')]
            for i, path in enumerate(cpp):
                dep = work / f'cpp{i}.d'
                flags = [flag for j, arg in enumerate(key_args) if arg == '-CFLAGS' for flag in shlex.split(key_args[j + 1])]
                subprocess.run([cc, '-M', '-MG', '-MT', 'harness', '-MF', dep, '-I' + includes + '/include',
                                '-I' + includes + '/include/vltstd', *flags, path], cwd=work, env=env, check=True)
                depfiles.append(dep)
            paths = set()
            for dep in depfiles:
                paths.update(dependencies(dep))
            paths.discard(binary + '.h')  # Produced from the keyed RTL by Verilator.
            return [local(p) for p in inputs] + sorted(paths)

        cache_disabled = os.getenv('DITDAH_CACHE_DISABLE') == '1'
        cache_read = not cache_disabled and os.getenv('DITDAH_CACHE_READ_DISABLE') != '1'
        cache_write = not cache_disabled and os.getenv('DITDAH_CACHE_WRITE_DISABLE') != '1'
        dep_dir = Path(os.getenv('DITDAH_CACHE_DIR', 'result/.cache')).resolve() / 'verilator-deps'

        with measure(timing, 'probe'):
            dir_snapshot = include_dir_snapshot()
            direct_names = list(dict.fromkeys([local(p) for p in inputs] + [a for a in key_args if a.endswith(('.sv', '.v', '.cpp', '.cc'))]))
            direct_hashes = hash_files(direct_names)
            dep_key = cache_key('verilator-deps', command=key_args, tools=tools, environment=env_key,
                                dirs=dir_snapshot, direct=direct_hashes, recipe=recipe_digest)
            dep_entry = dep_dir / (dep_key + '.json')
            ordered = None
            files_before = None
            dep_state = 'disabled' if cache_disabled else 'miss'
            if cache_read and dep_entry.is_file() and not dep_entry.is_symlink():
                try:
                    record = json.loads(dep_entry.read_text())
                    if record.get('key') == dep_key and isinstance(record.get('files'), list) and record['files']:
                        candidate_names = [item[0] for item in record['files']]
                        expected_pairs = [(item[0], item[1]) for item in record['files']]
                        actual_pairs = hash_files(candidate_names)
                        if actual_pairs == expected_pairs:
                            ordered = candidate_names
                            files_before = actual_pairs
                            dep_state = 'hit'
                except (OSError, ValueError, TypeError, IndexError):
                    pass
            if ordered is None:
                ordered = discover_dependencies()
                files_before = hash_files(ordered)
            timing['depCache'] = dep_state
            identity_before = dict(command=key_args, files=files_before, tools=tools,
                                   environment=env_key, recipe=recipe_digest)
            key = cache_key('verilator', **identity_before)
            # Additional makefiles, compiler wrappers and link inputs can read arbitrary mutable files.
            opaque = any(env.get(k) for k in ('MAKEFILES', 'OBJCACHE', 'LD_PRELOAD', 'LD_LIBRARY_PATH', 'LDFLAGS',
                                               'LIBRARY_PATH', 'GCC_EXEC_PREFIX'))
            opaque |= any(not Path(info[0]).is_relative_to(store) for info in tools.values())
            opaque |= not Path(includes).is_relative_to(store)
            native_flags = ' '.join(env.get(k, '') for k in ('MAKEFLAGS', 'OPT_FAST', 'OPT_SLOW', 'OPT_GLOBAL',
                                                             'CFLAGS', 'CPPFLAGS', 'CXXFLAGS'))
            opaque |= any(word in native_flags for word in ('native', '-include', '-fplugin', '-specs', '@', '-Wl,'))
            mf_tokens = shlex.split(env.get('MAKEFLAGS', ''))
            opaque |= any(arg in ('-f', '--file', '--makefile') or arg.startswith(('--file=', '--makefile=')) for arg in mf_tokens)
            opaque |= any('=' in arg and not arg.startswith(('OPT_FAST=-O', 'OPT_SLOW=-O', 'OPT_GLOBAL=-O'))
                          for arg in mf_tokens)
            sources = {}
            for name, expected in files_before:
                path = Path(name)
                if path.is_absolute() and path.is_relative_to(store):
                    continue
                if path.is_absolute() or '..' in path.parts:
                    opaque = True
                elif re.search(rb'__(?:BASE_)?FILE', (work / path).read_bytes()):
                    opaque = True
                sources[path] = expected

        def build(payload):
            sandbox = work / 'build'
            sandbox.mkdir()
            obj = sandbox / 'obj'
            if opaque:
                raw_cleaned, _ = _split_build_jobs(command)
                build_args = _with_build_jobs(raw_cleaned, build_jobs)
                build_args[build_args.index('--Mdir') + 1] = str(obj)
            else:
                build_args = _with_build_jobs(key_args, build_jobs)
                for path, expected in sources.items():
                    target = sandbox / path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(work / path, target)
                    if digest(target) != expected:
                        raise RuntimeError(f'Simulator input changed: {path}')
            compile_timeout = int(os.getenv('DITDAH_COMPILE_TIMEOUT', '1200'))
            with measure(timing, 'compile'), (output / 'compile.log').open('w') as log:
                subprocess.run(build_args, cwd=None if opaque else sandbox, stdout=log, stderr=subprocess.STDOUT,
                               env=env, check=True, timeout=compile_timeout)
            if not opaque:
                for dep in obj.glob('*.d'):
                    base = sandbox if dep.name.endswith('__ver.d') else obj
                    for name in dependencies(dep):
                        path = (base / name).resolve()
                        if not (path.is_relative_to(obj) or path.is_relative_to(store) or
                                path.is_relative_to(sandbox) and path.relative_to(sandbox) in sources):
                            raise ValueError(f'Undeclared simulator dependency {name}')
            shutil.copy2(obj / binary, payload / binary)

        def names(payload):
            if not os.access(payload / binary, os.X_OK):
                raise ValueError('Simulator is not executable')
            return [binary]

        def install(payload, receipt):
            with measure(timing, 'install'):
                if include_dir_snapshot() != dir_snapshot or hash_files(ordered) != files_before:
                    raise RuntimeError('Simulator inputs changed during build')
                copy_file(payload / binary, output / 'obj' / binary)
                inputs_doc = dict(command=key_args, inputs=dict(files_before), environment=env_key,
                                  tools={n: info[-1].splitlines()[0] for n, info in tools.items()})
                write_json(output / 'compile-inputs.json', dict(inputs=inputs_doc, key=key, binaryHash=receipt['files'][0][1]))
                if dep_state != 'hit' and cache_write and not opaque:
                    try:
                        dep_dir.mkdir(parents=True, exist_ok=True)
                        write_json(dep_entry, dict(key=dep_key, files=[[n, h] for n, h in files_before]))
                    except OSError:
                        pass

        if opaque:
            build(work)
            install(work, dict(files=[[binary, digest(work / binary)]]))
            timing.update(cache='disabled', key=key)
        else:
            timing.update(artifact('verilator', key, build, names, install))
    timing['seconds'] = monotonic() - start
    write_json(output / 'compile-timing.json', timing)
    return (output / 'obj' / binary).resolve()


def build_timing(rtl, output):
    paths = {'rtl': rtl / 'build-timing.json', 'simulator': output / 'compile-timing.json'}
    return {name: json.loads(p.read_text()) for name, p in paths.items() if p.is_file()}
