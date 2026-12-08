# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Route trace consumers and replay edits against an immutable record stream."""

from collections import defaultdict
import errno
from itertools import islice
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import threading
from time import monotonic, sleep


class Consumer:
    """Defer auxiliary errors until their original place in the validation order."""

    def __init__(self, records):
        self.records = records
        self.error = None
        self.send(None)

    def send(self, record):
        if self.error is None:
            try:
                self.records.send(record)
            except Exception as error:
                self.error = error

    def result(self):
        if self.error is not None:
            raise self.error
        try:
            self.records.send(None)
        except StopIteration as done:
            return done.value
        raise RuntimeError('Trace consumer did not finish')


def journal(source):
    if not isinstance(source, Path):
        yield from source
        return
    # Only the block and its next text-file cookie are live across a fork.
    offset = 0
    while True:
        with source.open() as stream:
            stream.seek(offset)
            block = list(islice(iter(stream.readline, ''), 65536))
            offset = stream.tell()
        if not block:
            return
        for line in block:
            if '\r' in line:
                yield from line.splitlines()
            elif line.endswith('\n'):
                yield line[:-1]
            else:
                yield line


def fork_available():
    if os.getenv('DITDAH_SERIAL_REPLAY') == '1' or sys.platform != 'linux' or not hasattr(os, 'fork') or threading.active_count() != 1:
        return False
    try:
        return len(os.listdir('/proc/self/task')) == 1
    except OSError:
        return False


class _StopParent(BaseException):
    pass


class Replay:
    def __init__(self, source, edits, replace, limit=4, timeout=3600, verify_clean=True):
        self.source, self.edits, self.replace = source, edits, replace
        self.limit, self.timeout = limit, timeout
        self.verify_clean = verify_clean
        self.children, self.errors, self.serial = {}, {}, []
        self.active = None
        self.start = False

    def _finish_child(self, pid, status):
        edit, _ = self.children.pop(pid)
        if status:
            raise RuntimeError(f'Mutation worker {edit[0]} exited with {os.waitstatus_to_exitcode(status)}')
        receipt = self.directory / str(pid)
        if not receipt.exists():
            raise RuntimeError(f'Missing mutation rejection: {edit[0]}')
        self.errors[edit[0]] = json.loads(receipt.read_text())
        receipt.unlink()

    def _reap_ready(self):
        reaped = False
        now = monotonic()
        for pid, (edit, deadline) in list(self.children.items()):
            done, status = os.waitpid(pid, os.WNOHANG)
            if done:
                self._finish_child(pid, status)
                reaped = True
            elif now >= deadline:
                raise TimeoutError(f'Mutation worker timed out: {edit[0]}')
        return reaped

    def reap(self, pid=None):
        if pid is not None:
            edit, deadline = self.children[pid]
            while True:
                done, status = os.waitpid(pid, os.WNOHANG)
                if done:
                    break
                if monotonic() >= deadline:
                    raise TimeoutError(f'Mutation worker timed out: {edit[0]}')
                sleep(0.005)
            self._finish_child(pid, status)
            return
        while self.children and not self._reap_ready():
            sleep(0.005)

    def branch(self, edit):
        if self.children:
            self._reap_ready()
        while len(self.children) >= self.limit:
            self.reap()
        try:
            pid = os.fork()
        except OSError as error:
            if error.errno not in (errno.EAGAIN, errno.ENOMEM, errno.ENOSYS, errno.EPERM):
                raise
            self.serial.append(edit)
            return
        if pid:
            self.children[pid] = edit, monotonic() + self.timeout
        else:
            self.active = edit
            signal.signal(signal.SIGALRM, signal.SIG_DFL)
            signal.alarm(self.timeout)

    def __iter__(self):
        records = journal(self.source)
        sites = defaultdict(list)
        if self.active is not None:
            sites[self.active[1]].append(self.active)
        elif self.start:
            self.start = False
            for edit in self.edits:
                sites[edit[1]].append(edit)
        ordered = sorted(sites)
        last_index = ordered[-1] if ordered else -1
        cursor = 0
        for index in ordered:
            yield from islice(records, index - cursor)
            line = next(records, None)
            if line is None:
                raise IndexError(f'Missing mutation record {index}')
            for edit in sites[index]:
                if self.active is None:
                    self.branch(edit)
                if self.active is not None:
                    yield from self.replace(line, self.active)
                    yield from records
                    return
            if not self.verify_clean and self.active is None and index == last_index:
                raise _StopParent
            yield line
            cursor = index + 1
        if not self.verify_clean and self.active is None and not ordered:
            raise _StopParent
        yield from records

    def forked(self, check, directory):
        self.directory = Path(directory)
        self.start = True
        clean = None
        try:
            try:
                clean = check(self)
            except _StopParent:
                if self.active is not None:
                    os._exit(2)
            except AssertionError as error:
                if self.active is None:
                    raise
                rejection = str(error)
            except BaseException:
                if self.active is not None:
                    os._exit(2)
                raise
            else:
                rejection = None
            if self.active is not None:
                try:
                    (self.directory / str(os.getpid())).write_text(json.dumps(rejection))
                except BaseException:
                    os._exit(2)
                os._exit(0)
            while self.children:
                self.reap()
        finally:
            for pid in self.children:
                os.kill(pid, signal.SIGKILL)
                os.waitpid(pid, 0)
        return clean

    def run(self, check, family='Event'):
        directory = None
        if fork_available() and isinstance(self.source, (Path, list, tuple)):
            try:
                directory = tempfile.TemporaryDirectory()
            except OSError as error:
                if error.errno not in (errno.EMFILE, errno.ENFILE, errno.ENOSPC):
                    raise
        if directory is None:
            self.serial.extend(self.edits)
            clean = check(self) if self.verify_clean else None
        else:
            with directory as temp:
                clean = self.forked(check, temp)
        for self.active in self.serial:
            try:
                check(self)
            except AssertionError as error:
                self.errors[self.active[0]] = str(error)
            else:
                raise AssertionError(f'{family} oracle accepted {self.active[0]}')
        for label, index, *_ in self.edits:
            if label not in self.errors:
                raise RuntimeError(f'Missing mutation rejection: {label} at {index}')
            if self.errors[label] is None:
                raise AssertionError(f'{family} oracle accepted {label}')
        return clean, self.errors
