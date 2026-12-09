# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Content-addressed build artifacts with verified, private publication."""

from contextlib import contextmanager, ExitStack
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic
from uuid import uuid4


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def cache_key(domain, **fields):
    h = hashlib.sha256()
    for name, value in [('domain', domain), *sorted(fields.items())]:
        for part in (name.encode(), json.dumps(value, sort_keys=True, separators=(',', ':')).encode()):
            h.update(len(part).to_bytes(8, 'big'))
            h.update(part)
    return h.hexdigest()


_TOOL_MEMO = {}


def tool(name, *args):
    path = Path(shutil.which(name) or name).resolve(strict=True)
    stat = path.stat()
    stamp = (str(path), stat.st_size, stat.st_mtime_ns, stat.st_ino, args)
    cached = _TOOL_MEMO.get(stamp)
    if cached is not None:
        return list(cached)
    store = Path(os.getenv('NIX_STORE', '/nix/store'))
    disabled = os.getenv('DITDAH_CACHE_DISABLE') == '1'
    read = not disabled and os.getenv('DITDAH_CACHE_READ_DISABLE') != '1'
    write = not disabled and os.getenv('DITDAH_CACHE_WRITE_DISABLE') != '1'
    entry = None
    if path.is_relative_to(store) and (read or write):
        key = cache_key('tool', path=str(path), size=stat.st_size, mtime=stat.st_mtime_ns, ino=stat.st_ino, args=list(args))
        entry = Path(os.getenv('DITDAH_CACHE_DIR', 'result/.cache')).resolve() / 'tools' / (key + '.json')
        if read and entry.is_file() and not entry.is_symlink():
            try:
                record = json.loads(entry.read_text())
                if (record.get('stamp') == [str(path), stat.st_size, stat.st_mtime_ns, stat.st_ino, list(args)]
                        and isinstance(record.get('info'), list) and len(record['info']) == 3
                        and all(isinstance(v, str) for v in record['info'])):
                    _TOOL_MEMO[stamp] = tuple(record['info'])
                    return list(record['info'])
            except (OSError, ValueError, TypeError):
                pass
    version = subprocess.check_output([str(path), *args], stderr=subprocess.STDOUT, text=True).strip() if args else ''
    info = [str(path), digest(path), version]
    _TOOL_MEMO[stamp] = tuple(info)
    if entry is not None and write:
        try:
            entry.parent.mkdir(parents=True, exist_ok=True)
            write_json(entry, dict(stamp=[str(path), stat.st_size, stat.st_mtime_ns, stat.st_ino, list(args)], info=info))
        except OSError:
            pass
    return info


@contextmanager
def measure(timing, action):
    start = monotonic()
    try:
        yield
    finally:
        timing[action] = timing.get(action, 0) + monotonic() - start


def copy_file(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as stream:
        tmp = Path(stream.name)
    try:
        shutil.copy2(source, tmp)
        tmp.replace(target)
    finally:
        tmp.unlink(missing_ok=True)


def write_json(target, value):
    with tempfile.NamedTemporaryFile(mode='w', dir=target.parent, delete=False) as stream:
        json.dump(value, stream)
        stream.write('\n')
    Path(stream.name).replace(target)


def artifact(domain, key, build, names, install):
    """Build into an empty directory. Validate the complete inventory under the key lock."""
    start = monotonic()
    disabled = os.getenv('DITDAH_CACHE_DISABLE') == '1'
    read = not disabled and os.getenv('DITDAH_CACHE_READ_DISABLE') != '1'
    write = not disabled and os.getenv('DITDAH_CACHE_WRITE_DISABLE') != '1'
    root = Path(os.getenv('DITDAH_CACHE_DIR', 'result/.cache')).resolve() / domain
    entry = root / key

    def inventory(payload):
        ordered = names(payload)
        actual = sorted(
            p.relative_to(payload).as_posix()
            for p in payload.rglob('*')
            if p.is_file() or p.is_symlink()
        )
        if (not ordered
                or any(not n or Path(n).is_absolute() or '..' in Path(n).parts for n in ordered)
                or sorted(ordered) != actual):
            raise ValueError('Incomplete artifact inventory')
        files = []
        for n in ordered:
            path = payload / n
            if path.is_symlink() or not path.is_file() or not path.stat().st_size:
                raise ValueError(f'Invalid artifact {n}')
            files.append([n, digest(path)])
        return dict(key=key, files=files)

    with ExitStack() as stack:
        if write:
            root.mkdir(parents=True, exist_ok=True)
            lock = stack.enter_context((root / (key + '.lock')).open('a'))
            fcntl.flock(lock, fcntl.LOCK_EX)
        elif read and (root / (key + '.lock')).is_file():
            lock = stack.enter_context((root / (key + '.lock')).open('r'))
            fcntl.flock(lock, fcntl.LOCK_SH)
        state = 'miss' if read or write else 'disabled'
        if (read or write) and os.path.lexists(entry):
            try:
                if any(p.is_symlink() for p in (entry, entry / 'payload', entry / 'receipt.json')):
                    raise ValueError('Indirect artifact')
                receipt = inventory(entry / 'payload')
                if json.loads((entry / 'receipt.json').read_text()) != receipt:
                    raise ValueError('Artifact receipt mismatch')
            except (OSError, ValueError, KeyError, TypeError):
                state = 'invalid'
                if write:
                    entry.rename(root / (key + '.invalid-' + uuid4().hex))
            else:
                if read:
                    install(entry / 'payload', receipt)
                    return dict(cache='hit', key=key, seconds=monotonic() - start)
        tmp = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=root if write else None)))
        payload = tmp / 'entry' / 'payload'
        payload.mkdir(parents=True)
        build(payload)
        receipt = inventory(payload)
        (payload.parent / 'receipt.json').write_text(json.dumps(receipt) + '\n')
        install(payload, receipt)
        if write and not entry.exists():
            payload.parent.rename(entry)
        return dict(cache=state, key=key, seconds=monotonic() - start)
