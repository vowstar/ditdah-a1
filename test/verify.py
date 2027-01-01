# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Compare generated RTL against instruction and bus-level expectations."""

import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import hashlib
import importlib.util
from itertools import chain
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
from time import monotonic
from types import SimpleNamespace

from trace_replay import Consumer, Replay, journal
from simulator_cache import build_timing, compile_sim, copy_file, rtl_dv_sources, rtl_probe_file

from contracts import verify as verify_contracts, verify_storage, backend_control_signals, axi_cache_attributes, atomic_translation_entries
from floating import FLOATING_FEATURES, FLOATING_ENCODINGS, floating_decode
from model import SCALAR_ENCODINGS, is_mop, BITMANIP_ENCODINGS, ATOMIC_OPERATIONS, HYPERVISOR_MEMORY, ExclusiveMonitor, Fault, LocalInterrupts, Model, MASK, atomic_value, cache_block_allowed, compressed_instruction, integer_value, pmp_allowed, pointer_address, page_walk, two_stage_walk, fragment_ranges, signed
from programs import cases, multicore_cases, platform_program, load_fault_program, store_buffering_program


def parallel_workers(requested=None, cap=6):
    env = os.environ.get('DITDAH_PARALLEL_SLOTS')
    if env is not None:
        limit = max(1, int(env))
        return max(1, min(requested, limit)) if requested is not None else limit
    if requested is not None:
        return max(1, requested)
    return max(1, min(cap, os.cpu_count() or 1))


def verilator_jobs(requested=None):
    return str(max(1, min(4, parallel_workers(requested, cap=4))))


def slowest_cases(records, limit=10):
    ranked = sorted(records, key=lambda item: item.get('seconds', 0.0), reverse=True)
    return [dict(test=item.get('test', item.get('name', 'software')), seed=item.get('seed'),
                 seconds=round(item.get('seconds', 0.0), 4),
                 timing={k: round(v, 4) for k, v in item.get('timing', {}).items()})
            for item in ranked[:limit]]


def run(command, log, cwd=None, timeout=600):
    with log.open('w') as stream:
        result = subprocess.run(list(map(str, command)), cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
    if result.returncode:
        with log.open('rb') as stream:
            stream.seek(max(0, log.stat().st_size - 10000))
            tail = stream.read().decode(errors='replace')
        raise RuntimeError(f'{command[0]} failed; see {log}\n' + tail)


def fragmented_accesses(config):
    return any(config.get(name) for name in ('enableMisaligned', 'enableZicboz', 'enableZicbom', 'enableHypervisorMode'))


def configuration(width):
    base = 0 if width == 64 else 1 << 40
    regions = []
    for offset, size, read, write, execute, device in (
            (0, 0x4000, True, True, True, False),
            (0x4000, 0x1000, True, False, True, False),
            (0x5000, 0x1000, True, True, False, True),
            (0x6000, 0x1000, False, False, False, False),
            (0x7000, 0x1000, True, True, False, False),
            (0x8000, 0x1000, False, False, True, False)):
        regions.append(dict(base=str(base + offset), size=str(size), readable=read,
                            writable=write, executable=execute, device=device, atomic=offset == 0,
                            dataCacheable=False))
    return dict(resetVector=str(base), axiDataBits=width, physicalAddressBits=32 if width == 64 else 56,
                virtualAddressBits=0, iCacheBytes=0, dCacheBytes=0, l2CacheBytes=0, pmpEntries=0,
                memoryRegions=regions)


def local_interrupt_base(config):
    value = config.get('localInterruptBase')
    return int(value) if value is not None else None


def compile_tb(rtl, directory, width, pa, top='core_tb', source=None, extra_files=(), software=None, jobs=None):
    with tempfile.TemporaryDirectory() as temp:
        return build_tb(rtl, Path(temp), directory, width, pa, top, source, extra_files, software, jobs)


def build_tb(rtl, directory, output, width, pa, top, source, extra_files, software, jobs=None):
    source = source or Path('test/core_tb.sv').resolve()
    original_source = source
    files = [(rtl / name).resolve() for name in (rtl / 'filelist.f').read_text().splitlines()]
    dv_files, dv_inc = rtl_dv_sources(rtl)
    files.extend(dv_files)
    parameters = json.loads((rtl / 'ditdah_a1_config.json').read_text())['parameters']
    interrupts, harts = parameters['enableInterrupts'], parameters['hartCount']
    issue_width = parameters['issueWidth']
    probes = dict(re.findall(r'`define ref_DitDahA1Backend_(\w+) (\S+)',
                             rtl_probe_file(rtl).read_text()))
    fields = dict(pc=64, instruction=32, nextPc=64, rd=5, rdWrite=1,
                  value=64, trap=1, cause=64, tval=64)
    retirement = [f'''  localparam integer ISSUE_WIDTH = {issue_width};
  typedef struct packed {{
    logic traceValid;
    logic [63:0] traceOrder;
''' + '\n'.join(f'    logic [{bits - 1}:0] trace{name[0].upper() + name[1:]};' for name, bits in fields.items()) + f'''
    logic [{((6 + parameters.get('loadQueueEntries', 1)) * issue_width).bit_length() - 1}:0] pipelineOccupancy;
    logic pipelineStall;
  }} trace_t;
  trace_t traces[{harts}][ISSUE_WIDTH];
  wire [7:0] retire_tag[{harts}][ISSUE_WIDTH];
  wire [{issue_width.bit_length() - 1}:0] retire_count[{harts}], issue_count[{harts}];
  function automatic logic retired_pc(input integer hart, input logic [63:0] pc);
    retired_pc = 0;
    for (integer lane = 0; lane < ISSUE_WIDTH; lane++)
      retired_pc |= traces[hart][lane].traceValid && traces[hart][lane].tracePc == pc;
  endfunction''']
    retirement.append(f'''
  bit pipeline_events;
  initial pipeline_events = $test$plusargs("PIPELINE_EVENTS");
  bit work_metrics;
  logic [63:0] work_begin_pc, work_end_pc;
  initial work_metrics = $value$plusargs("WORK_BEGIN=%h", work_begin_pc) && $value$plusargs("WORK_END=%h", work_end_pc);
  longint unsigned metric_cycles = 0;
  longint unsigned metric_stalls[{harts}], metric_occupancy[{harts}], metric_peak[{harts}];
  longint unsigned metric_issue[{harts}][ISSUE_WIDTH + 1], metric_retire[{harts}][ISSUE_WIDTH + 1];
  initial for (integer h = 0; h < {harts}; h++) begin
    metric_stalls[h] = 0; metric_occupancy[h] = 0; metric_peak[h] = 0;
    for (integer n = 0; n <= ISSUE_WIDTH; n++) begin
      metric_issue[h][n] = 0; metric_retire[h][n] = 0;
    end
  end
  task automatic observe_metrics;
    integer retired;
    {'observe_counter_cycle();' if parameters.get('enableCounters') and (top == 'memory_tb' or local_interrupt_base(parameters) is None) else ''}
    metric_cycles++;
    {'observe_shared();' if top == 'core_tb' and parameters.get('l2CacheBytes') else ''}
    {'observe_read_metrics();' if top == 'core_tb' and (parameters.get('fabricReadSlots') or harts > 1) else ''}
    for (integer h = 0; h < {harts}; h++) begin
      if (work_metrics && retired_pc(h, work_begin_pc)) $display("WORK_CYCLE %0d 0 %0d", h, metric_cycles);
      if (work_metrics && retired_pc(h, work_end_pc)) $display("WORK_CYCLE %0d 1 %0d", h, metric_cycles);
      metric_issue[h][issue_count[h]]++;
      retired = 0;
      for (integer lane = 0; lane < ISSUE_WIDTH; lane++)
        if (traces[h][lane].traceValid && !traces[h][lane].traceTrap) retired++;
      metric_retire[h][retired]++;
      metric_stalls[h] += traces[h][0].pipelineStall;
      metric_occupancy[h] += traces[h][0].pipelineOccupancy;
      if (traces[h][0].pipelineOccupancy > metric_peak[h]) metric_peak[h] = traces[h][0].pipelineOccupancy;
    end
  endtask
  final for (integer h = 0; h < {harts}; h++) begin
    $display("METRICS %0d %0d %0d %0d %0d", h, metric_cycles, metric_stalls[h], metric_occupancy[h], metric_peak[h]);
    for (integer n = 0; n <= ISSUE_WIDTH; n++)
      $display("METRIC_WIDTH %0d %0d %0d %0d", h, n, metric_issue[h][n], metric_retire[h][n]);
  end''')
    bindings, ports, platform = [], [], []
    local_base = local_interrupt_base(parameters) if top == 'core_tb' else None
    writeback = bool(parameters.get('dCacheWriteback'))
    observers = [f'  wire [{harts - 1}:0] architectural_fetch_busy;\n  wire [63:0] architectural_fetch_pc[{harts}];']
    read_slots = parameters.get('fabricReadSlots') or 2
    read_suffixes = tuple('' if n == 0 else f'_{n-1}' for n in range(read_slots))
    if top == 'core_tb' and (parameters.get('fabricReadSlots') or harts > 1):
        occupancy = ' + '.join(f"integer'(dut.fabric.readers.state{suffix} != 0)" for suffix in read_suffixes)
        buffered = '(' + ' || '.join(f'dut.fabric.readers.state{suffix} == 5' for suffix in read_suffixes) + ')' if parameters['axiDataBits'] > 64 and (parameters.get('enableBurstRefill') or parameters.get('dCacheRefillBytes') == 64) else "1'b0"
        observers.append(f'''  longint unsigned read_occupancy[0:{read_slots}];
  longint unsigned read_drain_wait = 0, read_buffer_wait = 0;
  initial for (integer n = 0; n <= {read_slots}; n++) read_occupancy[n] = 0;
  task automatic observe_read_metrics;
    read_occupancy[{occupancy}]++;
    if (!dut.fabric.active && !dut.fabric.allowRead && !dut.fabric.readers.empty) read_drain_wait++;
    if ({buffered} && rvalid && !rready) read_buffer_wait++;
  endtask
  final begin
    for (integer n = 0; n <= {read_slots}; n++) $display("READ_OCCUPANCY %0d %0d", n, read_occupancy[n]);
    $display("READ_STALL %0d %0d", read_drain_wait, read_buffer_wait);
  end''')
    if top == 'core_tb' and parameters.get('l2CacheBytes'):
        instances = re.findall(r'\bDitDahA1SharedCache\s+(\w+)\s*\(', (rtl / 'DitDahA1.sv').read_text())
        assert len(instances) == 1, 'Missing shared cache instance'
        cache = f'dut.{instances[0]}'
        ar_fields = ('addr', 'id', 'len', 'size', 'burst', 'lock', 'prot', 'cache', 'qos')
        shared_ar = ', '.join(f'{cache}.upstream_ar_bits_{field}' for field in ar_fields)
        physical_ar = ', '.join(('araddr', 'arid', 'arlen', 'arsize', 'arburst', 'arlock', 'arprot', 'arcache', 'arqos'))
        observers.append(f'''  bit cache_pending = 0, cache_external = 0, cache_notified = 0;
  integer cache_source;
  logic [63:0] cache_address;
  logic [2:0] cache_size;
  bit cache_line, cache_fetch, cache_locked;
  task automatic observe_shared;
    if ({cache}.upstream_ar_valid && {cache}.upstream_ar_ready) begin
      if (cache_pending) $fatal(1, "Overlapping shared-cache read contexts");
      cache_pending <= 1; cache_external <= 0; cache_notified <= 0;
      cache_source = read_owner({cache}.upstream_ar_bits_id);
      cache_address <= 64'({cache}.upstream_ar_bits_addr);
      cache_size <= {cache}.upstream_ar_bits_size;
      cache_line <= accepted_request[cache_source].size == 6;
      cache_fetch <= {cache}.upstream_ar_bits_prot[2]; cache_locked <= {cache}.upstream_ar_bits_lock;
      $display("SHARED_AR %h %h %h %h %h %h %h %h %h", {shared_ar});
    end
    if (arvalid && arready) begin
      cache_external <= 1;
      $display("EXTERNAL_AR %h %h %h %h %h %h %h %h %h", {physical_ar});
    end
    if (rvalid && rready) $display("EXTERNAL_R %h %h %h %h", read_id, rresp, rlast, rdata);
    if (cache_pending && !cache_external && {cache}.upstream_r_valid) begin
      if (cache_locked) $fatal(1, "Exclusive access completed without external service");
      if (!cache_notified) begin
        if (HARTS > 1) $write("HART %0d ", (cache_source % (2*HARTS)) / 2);
        emit_source(cache_source);
        $display("BUS %s %016h %0d %016h", cache_fetch ? "fetch" : "read", cache_address,
          cache_line ? 64 : 1 << cache_size, 64'b0);
        cache_notified <= 1;
      end
      if ({cache}.upstream_r_ready) emit_read(cache_source, cache_address, cache_size, cache_line, cache_fetch,
        {cache}.upstream_r_bits_data, {cache}.upstream_r_bits_resp, {cache}.upstream_r_bits_last);
    end
    if ({cache}.upstream_r_valid && {cache}.upstream_r_ready) begin
      $display("SHARED_R %h %h %h %h", {cache}.upstream_r_bits_id, {cache}.upstream_r_bits_resp,
        {cache}.upstream_r_bits_last, {cache}.upstream_r_bits_data);
      cache_address <= cache_address + (1 << cache_size);
      if ({cache}.upstream_r_bits_last) cache_pending <= 0;
    end
  endtask''')
    for hart in range(harts if top == 'core_tb' else 1):
        fetch = f'dut.core_{hart}.frontend.fetch' if top == 'core_tb' else 'dut.frontend.fetch'
        order = fetch.replace('.frontend.fetch', '.backend.dV.traceOrder')
        prefix = f'$write("HART {hart} "); ' if harts > 1 else ''
        backend = fetch.replace('.frontend.fetch', '.backend')
        backend_src = (rtl / 'DitDahA1Backend.sv').read_text()
        has_dec_ring = bool(re.search(r'\bdecodedRing_0_instruction_pc\b', backend_src))
        def dec_field(field):
            if not has_dec_ring:
                return f'{backend}.decodedPackets_0_instruction_{field}'
            if issue_width <= 1:
                return f'{backend}.decodedRing_0_instruction_{field}'
            bits = (issue_width - 1).bit_length()
            expr = f'{backend}.decodedRing_{issue_width - 1}_instruction_{field}'
            for i in range(issue_width - 2, -1, -1):
                expr = f'({backend}.decHead == {bits}\'h{i:x} ? {backend}.decodedRing_{i}_instruction_{field} : {expr})'
            return expr
        issued = backend + '.issuedPackets_0_decoded_instruction'
        _, recovery = backend_control_signals(backend_src)
        has_late = bool(re.search(r'\blateRedirect\b', backend_src))
        has_late_lane = bool(re.search(r'\bresLateLane\b', backend_src))
        has_lane1 = bool(re.search(r'\blane1Mispred\b', backend_src))
        has_lane0 = bool(re.search(r'\blane0Mispred\b', backend_src))
        def late_field(field):
            if not has_late_lane:
                return f'{backend}.resultPackets_1_instruction_{field}'
            if issue_width >= 3:
                return f'({backend}.resLateLane == 2\'h0 ? {backend}.resultPackets_0_instruction_{field} : ({backend}.resLateLane == 2\'h2 ? {backend}.resultPackets_2_instruction_{field} : {backend}.resultPackets_1_instruction_{field}))'
            return f'({backend}.resLateLane == 2\'h0 ? {backend}.resultPackets_0_instruction_{field} : {backend}.resultPackets_1_instruction_{field})'
        def rec_field(field):
            expr = f'{issued}_{field}'
            if issue_width >= 3 and has_lane1 and has_lane0:
                expr = f'({backend}.lane0Mispred ? {backend}.issuedPackets_0_decoded_instruction_{field} : ({backend}.lane1Mispred ? {backend}.issuedPackets_1_decoded_instruction_{field} : {backend}.issuedPackets_2_decoded_instruction_{field}))'
            elif issue_width >= 2 and has_lane1 and has_lane0:
                expr = f'({backend}.lane0Mispred ? {backend}.issuedPackets_0_decoded_instruction_{field} : {backend}.issuedPackets_1_decoded_instruction_{field})'
            if has_late:
                expr = f'({backend}.lateRedirect ? {late_field(field)} : {expr})'
            return expr
        rec_cond = f'({backend}.lateRedirect || {backend}.{recovery})' if has_late else f'{backend}.{recovery}'
        rec_pc, rec_tag = rec_field('pc'), rec_field('tag')
        observers.append(f'''  always @(posedge clock) if (!reset && pipeline_events && issue_count[{hart}] != 0)
    $display("ISSUE_GROUP {hart} %0d %016h %08h %0d", metric_cycles, {dec_field('pc')}, {dec_field('instruction')}, issue_count[{hart}]);''')
        if re.search(rf'\b{re.escape(recovery)}\b', backend_src):
            observers.append(f'''  always @(posedge clock) if (!reset && {"1'b1" if parameters.get('branchPredictorEntries') else 'pipeline_events'} && {rec_cond})
    $display("RECOVERY {hart} %0d %016h %02h %016h", metric_cycles, {rec_pc}, {rec_tag}, {backend}.redirectPc);''')
            observers.append(f'''  always @(posedge clock) if (!reset && pipeline_events && {backend}.redirect && !{rec_cond})
    $display("RETIRE_REDIRECT {hart} %016h %01h", traces[{hart}][0].tracePc, traces[{hart}][0].traceTrap);''')
        if parameters.get('dCacheBytes') and parameters.get('dCacheWays', 1) == 1 and parameters.get('loadQueueEntries', 1) == 2 and not parameters.get('enableHypervisorMode') and not parameters.get('enableC') and re.search(r'\bwire\s+hit\s*=', backend_src):
            def el_field(field):
                if issue_width >= 3:
                    return f'({backend}.issEarlyLane == 2\'h2 ? {backend}.issuedPackets_2_decoded_instruction_{field} : ({backend}.issEarlyLane == 2\'h1 ? {backend}.issuedPackets_1_decoded_instruction_{field} : {backend}.issuedPackets_0_decoded_instruction_{field}))'
                if issue_width >= 2:
                    return f'({backend}.issEarlyLane == 2\'h1 ? {backend}.issuedPackets_1_decoded_instruction_{field} : {backend}.issuedPackets_0_decoded_instruction_{field})'
                return f'{backend}.issuedPackets_0_decoded_instruction_{field}'
            observers.append(f'''  always @(posedge clock) if (!reset && {backend}.executed && {backend}.hit)
    begin {prefix}$display("EARLY_LOAD %016h %02h %016h", {el_field('pc')}, {el_field('tag')}, {backend}.earlyLoad_respData); end''')
        for name, probe in (('retire_count', 'count'), ('issue_count', 'issueCount')):
            retirement.append(f'  assign {name}[{hart}] = {backend}.{probes[probe]};')
        if (1 << issue_width.bit_length()) - 1 > issue_width:
            retirement.append(f'  always @(posedge clock) if (!reset && (retire_count[{hart}] > ISSUE_WIDTH || issue_count[{hart}] > ISSUE_WIDTH)) $fatal(1, "Pipeline count");')
        for lane in range(issue_width):
            target = f'traces[{hart}][{lane}]'
            tag_select = f'[{lane * 8} +: 8]' if issue_width > 1 else ''
            retirement += [f'  assign retire_tag[{hart}][{lane}] = {backend}.{probes["fetchTag"]}{tag_select};',
                           f'  assign {target}.traceValid = retire_count[{hart}] > {lane};',
                           f'  assign {target}.traceOrder = {backend}.{probes["order"]} + 64\'d{lane};']
            for name, bits in fields.items():
                select = f'[{lane * bits} +: {bits}]' if issue_width > 1 else ''
                retirement.append(f'  assign {target}.trace{name[0].upper() + name[1:]} = {backend}.{probes[name]}{select};')
            for name in ('pipelineOccupancy', 'pipelineStall'):
                retirement.append(f'  assign {target}.{name} = {backend}.{probes[name]};')
        fetch_words = (4 if issue_width >= 2 else 1) if parameters['iCacheBytes'] and not parameters.get('enableC') else 1
        wide_c = bool(parameters['iCacheBytes'] and parameters.get('enableC') and issue_width >= 2)
        suffix_format = ' %01h' + ' %08h' * (fetch_words - 1) if fetch_words > 1 else (' %01h' if wide_c else '')
        suffix_values = ', ' + ', '.join([f'{fetch}.output_bits_count',
            *(f'{fetch}.output_bits_following_{lane - 1}' for lane in range(1, fetch_words))]) if fetch_words > 1 else (f', {fetch}.output_bits_count' if wide_c else '')
        if parameters.get('enableC'):
            suffix_format += ' LEN %01h'
            suffix_values += ', ' + fetch + '.output_bits_length'
        frontend_mod = fetch.removesuffix('.fetch')
        wide_c_unpack = f'''    if ({frontend_mod}.returned) begin
      {prefix}$display("ARCH_UNPACK %016h %01h %02h %01h %032h %01h", {frontend_mod}.pipePacket_pc,
        {frontend_mod}.pipePacket_fault, {frontend_mod}.pipePacket_tag, {frontend_mod}.pipePacket_count, {frontend_mod}.pipeParcel, {frontend_mod}.carryValid);
    end
''' if wide_c else ''
        early = rec_cond
        prediction = ''
        if parameters.get('branchPredictorEntries'):
            frontend = fetch.removesuffix('.fetch')
            word = f'{issued}_instruction'
            control = f"({word}[6:0] == 7'h6f || ({word}[6:0] == 7'h67 && {word}[14:12] == 0) || ({word}[6:0] == 7'h63 && ({word}[14:12] == 0 || {word}[14:12] == 1 || {word}[14])))"
            if parameters.get('enableC'):
                operation = issued.removesuffix('_instruction') + '_operation'
                control = '(' + ' || '.join(operation + ' == 5\'d' + str(op) for op in (5, 6, 7, 25)) + ')'
            has_iss_late = bool(re.search(r'\bissLateValid\b', backend_src))
            has_iss_late_lane = bool(re.search(r'\bissLateLane\b', backend_src))
            not_late0 = f" && !({backend}.issLateValid && {backend}.issLateLane == 2'h0)" if has_iss_late and has_iss_late_lane else ''
            not_late1 = (f" && !({backend}.issLateValid && {backend}.issLateLane == 2'h1)" if has_iss_late and has_iss_late_lane
                         else f' && !{backend}.issLateValid' if has_iss_late else '')
            not_late2 = f" && !({backend}.issLateValid && {backend}.issLateLane == 2'h2)" if has_iss_late and has_iss_late_lane else ''
            prediction = f'''    if ({backend}.execute.output_valid && {backend}.execute.output_ready &&
        !{backend}.execute.output_bits_instruction_fault && {control}{not_late0}) begin
      {prefix}$display("BRANCH_RESOLVE %016h %02h %08h %01h %016h %016h", {issued}_pc, {issued}_tag,
        {issued}_instruction, {issued}_predictedTaken, {issued}_predictedPc, {backend}.execute.output_bits_nextPc); end
'''
            if issue_width >= 2 and has_lane1:
                i1 = f'{backend}.issuedPackets_1_decoded_instruction'
                r1 = f'{backend}.resolved1' if re.search(r'\bresolved1\b', backend_src) else f'!{backend}.execute.output_bits_instruction_fault && {backend}.isCtrl1{not_late1}'
                prediction += f'''    if ({backend}.executed && !{backend}.lane0Mispred && {r1}) begin
      {prefix}$display("BRANCH_RESOLVE %016h %02h %08h %01h %016h %016h", {i1}_pc, {i1}_tag,
        {i1}_instruction, {i1}_predictedTaken, {i1}_predictedPc, {backend}.execution_1_nextPc); end
'''
            if issue_width >= 3 and re.search(r'\bisCtrl1_0\b', backend_src):
                i2 = f'{backend}.issuedPackets_2_decoded_instruction'
                prediction += f'''    if ({backend}.executed && !{backend}.lane0Mispred && !{backend}.lane1Mispred && !{backend}.execute.output_bits_instruction_fault && {backend}.isCtrl1_0{not_late2}) begin
      {prefix}$display("BRANCH_RESOLVE %016h %02h %08h %01h %016h %016h", {i2}_pc, {i2}_tag,
        {i2}_instruction, {i2}_predictedTaken, {i2}_predictedPc, {backend}.execution_2_nextPc); end
'''
            if has_late:
                prediction += f'''    if ({backend}.resultAdvance && {backend}.resLateValid && {backend}.lateBrActive) begin
      {prefix}$display("BRANCH_RESOLVE %016h %02h %08h %01h %016h %016h", {late_field('pc')}, {late_field('tag')},
        {late_field('instruction')}, {late_field('predictedTaken')}, ({late_field('predictedTaken')} ? ({late_field('pc')} + {backend}.resLateImm) : 64'h0), {backend}.nextPc); end
'''
            feedback = f'''    if ({frontend}.prediction_clear) begin {prefix}$display("PREDICT_CLEAR"); end
    else if ({frontend}.prediction_valid) begin
      {prefix}$display("PREDICT_UPDATE %016h %016h %01h %01h", {frontend}.prediction_pc,
        {frontend}.prediction_nextPc, {frontend}.prediction_conditional, {frontend}.prediction_taken); end
'''
        else:
            feedback = ''
        io_wait = f'''    if ({fetch}.translation_response_valid && {fetch}.translation_response_bits_pbmt == 2 && !{fetch}.translation_response_ready) begin
      {prefix}$display("IO_FETCH_WAIT %016h %02h %01h", {fetch}.packet_pc, {fetch}.packet_tag, {backend}.idle); end
''' if parameters.get('enableSvpbmt') else ''
        observers.append(f'''  assign architectural_fetch_busy[{hart}] = !{fetch}.request_ready;
  assign architectural_fetch_pc[{hart}] = {fetch}.packet_pc;
  always @(posedge clock) if (!reset) begin
{prediction}
{wide_c_unpack}    if ({fetch}.output_valid && {fetch}.output_ready) begin
      {prefix}$display("ARCH_FETCH %016h %01h %08h %02h{suffix_format}", {fetch}.output_bits_pc,
        {fetch}.output_bits_fault, {fetch}.output_bits_instruction, {fetch}.output_bits_tag{suffix_values});
    end
    if ({fetch}.request_valid && {fetch}.request_ready) begin
      {prefix}$display("ARCH_REQUEST %016h %02h", {fetch}.request_bits_pc, {fetch}.request_bits_tag);
    end
    if ({frontend_mod}.redirect) begin {prefix}$display("ARCH_CANCEL %016h %01h %016h %02h %016h", {order},
      {early}, {rec_pc}, {rec_tag}, {backend}.redirectPc); end
    {f'else if ({fetch}.cancel || {fetch}.cancelYounger) begin {prefix}$display("ARCH_CANCEL_YOUNGER"); end' if (fetch_words > 1 or wide_c) else ''}
{feedback}
{io_wait}
  end''')
        translated = parameters.get('virtualAddressBits') in (39, 48)
        dual = parameters.get('loadQueueEntries', 1) == 2
        if parameters.get('enableZawrs'):
            observers.append(f'''  always @(posedge clock) if (!reset && {backend}.commitCount != 0 &&
    !{backend}.commit.output_valid && ({backend}.commitPackets_0_instruction_instruction == 'h00d00073 ||
    {backend}.commitPackets_0_instruction_instruction == 'h01d00073))
    $display("RESERVATION_WAIT {hart} %016h %08h %0d", {backend}.commitPackets_0_instruction_pc,
      {backend}.commitPackets_0_instruction_instruction, cycles);''')
        lsu_events = dual or fragmented_accesses(parameters) or atomic_translation_entries(parameters)
        lsu_req_stmt = lsu_resp_stmt = lsu_cancel_stmt = ''
        if lsu_events:
            lsu = backend + '.lsu'
            input_slot = f'lsu_tail_{hart}' if dual else f'{lsu}.input_bits_instruction_tag'
            output_slot = f'lsu_head_{hart}' if dual else f'{lsu}.output_bits_instruction_tag'
            parent_format = ' %016h %01h' if fragmented_accesses(parameters) or atomic_translation_entries(parameters) else ''
            parent_fields = f', {lsu}.input_bits_address, {lsu}.input_bits_instruction_fault' if parent_format else ''
            lsu_cancel_stmt = f'    if ({lsu}.cancel && !lsu_cancelled_{hart}) begin {prefix}$display("LSU_CANCEL %02h %01h %02h", {{({lsu}.contexts_0==2), ({lsu}.contexts==2)}}, {lsu}.memory_response_valid && {lsu}.memory_response_ready, {lsu}.memory_response_bits_tag); end\n    lsu_cancelled_{hart} <= {lsu}.cancel;\n' if dual else ''
            observers.append(f'  bit lsu_head_{hart} = 0, lsu_tail_{hart} = 0, lsu_cancelled_{hart} = 0;')
            lsu_req_stmt = f'''    if ({lsu}.input_valid && {lsu}.input_ready) begin
      {prefix}$display("LSU_REQUEST %02h %016h %02h %08h{parent_format}", {input_slot}, {lsu}.input_bits_instruction_pc,
        {lsu}.input_bits_instruction_tag, {lsu}.input_bits_instruction_instruction{parent_fields});
      lsu_tail_{hart} <= !lsu_tail_{hart};
    end
'''
            lsu_resp_stmt = f'''    if ({lsu}.output_valid && {lsu}.output_ready) begin
      {prefix}$display("LSU_RESPONSE %02h %016h %02h %01h %016h %016h", {output_slot}, {lsu}.output_bits_instruction_pc,
        {lsu}.output_bits_instruction_tag, {lsu}.output_bits_instruction_fault, {lsu}.output_bits_instruction_cause, {lsu}.output_bits_instruction_tval);
      lsu_head_{hart} <= !lsu_head_{hart};
    end
'''
        if top == 'core_tb' and parameters.get('enableA', True):
            lsu = backend + '.lsu'
            slot = f'lsu_tail_{hart}' if dual else f'{lsu}.input_bits_instruction_tag'
            observers.append(f'''  always @(posedge clock) if (!reset && {lsu}.input_valid && {lsu}.input_ready && {lsu}.input_bits_atomic) begin
    {prefix}$display("ATOMIC_ACCEPT %016h %08h %016h %0d %01h %02h %02h", {lsu}.input_bits_instruction_pc, {lsu}.input_bits_instruction_instruction,
      {lsu}.input_bits_address, 1 << {lsu}.input_bits_memorySize, {lsu}.input_bits_instruction_fault, {lsu}.input_bits_instruction_tag, {slot});
  end''')
        if translated:
            unit = f'dut.core_{hart}' if top == 'core_tb' else 'dut'
            translation = unit + '.translation'
            hypervisor = parameters.get('enableHypervisorMode')
            if hypervisor:
                observers.append(f'''  always @(posedge clock) if (!reset && {backend}.csr.trap) begin
    {prefix}$display("TRAP_CONTEXT %016h %016h %016h %01h %016h %01h", {backend}.csr.trapPc,
      {backend}.csr.trapCause, {backend}.csr.trapValue, {backend}.csr.trapGva,
      {backend}.csr.trapGuestValue, {backend}.csr.trapImplicitRead);
  end''')
            for port in range(2):
                context_format = ' %01h %016h %016h %01h %01h %01h %01h' if hypervisor else ''
                context_values = (f', {translation}.ports_{port}_request_bits_virtualMode, {translation}.state_vsatp, {translation}.state_hgatp, {translation}.state_vsSum, {translation}.state_vsMxr, ' +
                    (f'{translation}.state_vsPbmte' if parameters.get('enableSvpbmt') else "1'b0") + f', {translation}.ports_{port}_request_bits_executeRead') if hypervisor else ''
                fault_values = f', {translation}.ports_{port}_response_bits_guestValue, {translation}.ports_{port}_response_bits_implicitRead' if hypervisor else ''
                observers.append(f'''  always @(posedge clock) if (!reset) begin
    if ({translation}.ports_{port}_request_valid && {translation}.ports_{port}_request_ready) begin
      {prefix}$display("TRANSLATE_REQUEST {port} %016h %01h %01h %01h %016h %01h %01h %01h{ ' %01h' if parameters.get('enableZicbom') else ''}{' %01h' if parameters.get('enableSvpbmt') else ''}{context_format}", {translation}.ports_{port}_request_bits_address,
        {translation}.ports_{port}_request_bits_privilege, {translation}.ports_{port}_request_bits_fetch, {translation}.ports_{port}_request_bits_write,
        {translation}.state_satp, {translation}.state_sum, {translation}.state_mxr, {translation}.ports_{port}_request_bits_atomic{f', {translation}.ports_{port}_request_bits_management' if parameters.get('enableZicbom') else ''}{f', {translation}.state_pbmte' if parameters.get('enableSvpbmt') else ''}{context_values});
    end
    if ({translation}.ports_{port}_response_valid && {translation}.ports_{port}_response_ready) begin
      {prefix}$display("TRANSLATE_RESPONSE {port} %016h %01h %016h{' %01h' if parameters.get('enableSvpbmt') else ''}{' %016h %01h' if hypervisor else ''}", {translation}.ports_{port}_response_bits_address,
        {translation}.ports_{port}_response_bits_fault, {translation}.ports_{port}_response_bits_cause{f', {translation}.ports_{port}_response_bits_pbmt' if parameters.get('enableSvpbmt') else ''}{fault_values});
    end
  end''')
            observers.append(f'''  always @(posedge clock) if (!reset) begin
    if ({translation}.memory_request_valid && {translation}.memory_request_ready) begin
      {prefix}$display("WALK_REQUEST %016h %02h %01h", {translation}.memory_request_bits_address, {"8'd2" if dual else translation + '.memory_request_bits_tag'}, {translation}.owner);
    end
    if ({translation}.memory_response_valid && {translation}.memory_response_ready) begin
      {prefix}$display("WALK_RESPONSE %016h %01h %02h", {translation}.memory_response_bits_data,
        {translation}.memory_response_bits_fault, {"8'd2" if dual else translation + '.memory_response_bits_tag'});
    end
  end''')
        if top == 'core_tb' and parameters['dCacheBytes'] or translated or dual or fragmented_accesses(parameters):
            core = backend + '.lsu.memory' if translated or dual or fragmented_accesses(parameters) else f'dut.core_{hart}.data'
            cache = f'dut.data_cache_{hart}'
            sample = cache + '.dV'
            invalidate = (f'{cache}.probe_response_valid && {cache}.probe_response_ready && {cache}.probe_response_bits_last && {cache}.probeMatch && {cache}.probeRequest_invalidate' if writeback else
                          f'{cache}.probe_request_valid && {cache}.probe_request_ready && {cache}.probe_request_bits_invalidate')
            invalid_address = cache + ('.probeRequest_address' if writeback else '.probe_request_bits_address')
            lsu_reset = f'if (reset) begin lsu_head_{hart} <= 0; lsu_tail_{hart} <= 0; lsu_cancelled_{hart} <= 0; end else' if lsu_events else 'if (!reset)'
            observers.append(f'''  always @(posedge clock) {lsu_reset} begin
{lsu_req_stmt}    if ({core}_request_valid && {core}_request_ready) begin
      {prefix}$display("ARCH_DATA_REQUEST %s %016h %0d %016h %02h %01h %01h{' %01h' if parameters.get('enableSvpbmt') else ''}",
        {core}_request_bits_cacheOperation == 3 ? "management" : {core}_request_bits_atomic ? "atomic" : ({core}_request_bits_write ? "write" : "read"),
        {core}_request_bits_address, 1 << {core}_request_bits_size,
        {core}_request_bits_write ? {core}_request_bits_data & access_mask({core}_request_bits_size) : 64'b0,
        {core}_request_bits_tag, {core}_request_bits_privileged, {core}_request_bits_refillSize{f', {core}_request_bits_pbmt' if parameters.get('enableSvpbmt') else ''});
    end
''' + (f'''    if ({invalidate}) $display("INVALIDATE {hart} %016h %0d", {invalid_address}, cycles);
''' if top == 'core_tb' and parameters.get('dCacheRefillBytes', 8) == 64 else '') + (f'''    if ({sample}.sampleValid) begin
      {prefix}$display("CACHE_SAMPLE %016h %016h %02h %0d", {sample}.sampleAddress,
        {sample}.sampleData & access_mask({sample}.sampleSize), {sample}.sampleTag, 1 << {sample}.sampleSize);
    end
''' if top == 'core_tb' and parameters['dCacheBytes'] else '') + (f'''    if ({f"{cache}.localStoreHit || " if re.search(r'\blocalStoreHit\b', (rtl / 'DitDahA1DataCache.sv').read_text()) else ""}({cache}.storeUpdating && {cache}.acquiring)) begin
      {prefix}$display("CACHE_STORE %016h %016h %02h %0d", {cache}.request_address,
        {cache}.request_data & access_mask({cache}.request_size), {cache}.request_tag, 1 << {cache}.request_size);
    end
''' if top == 'core_tb' and writeback else '') + f'''
    if ({core}_response_valid && {core}_response_ready) begin
      {prefix}$display("ARCH_DATA_RESPONSE %016h %01h %02h", {core}_response_bits_data,
        {core}_response_bits_fault, {core}_response_bits_tag);
    end
{lsu_resp_stmt}{lsu_cancel_stmt}  end''')
        if top == 'core_tb' and parameters.get('dCacheRefillBytes', 8) == 64:
            port = f'dut.fabric.data_{hart}_request'
            queued = parameters.get('fabricReadSlots') or harts > 1
            blocked = '!dut.fabric.allowRead' if queued else "1'b1"
            full = '(' + ' && '.join(f'dut.fabric.readers.state{suffix} != 0' for suffix in read_suffixes) + ')' if queued else "1'b0"
            owner = '(' + ' || '.join(f'(dut.fabric.readers.state{suffix} != 0 && dut.fabric.readers.owner{suffix} == {2*hart+1})' for suffix in read_suffixes) + ')' if queued else "1'b0"
            if queued and parameters.get('loadQueueEntries', 1) == 2:
                terms = [f'(dut.fabric.readers.state{suffix} != 0 && dut.fabric.readers.owner{suffix} == {2*hart+1})' for suffix in read_suffixes]
                owner = '(' + ' + '.join(f"integer'({term})" for term in terms) + ' >= 2 || ' + ' || '.join(
                    f'({term} && dut.fabric.readers.request_tag{suffix} == {port}_bits_tag)' for term, suffix in zip(terms, read_suffixes)) + ')'
            observers.append(f'''  longint unsigned data_line_wait_{hart} = 0;
  longint unsigned line_serial_wait_{hart} = 0, line_owner_wait_{hart} = 0, line_full_wait_{hart} = 0, line_arbiter_wait_{hart} = 0;
  always @(posedge clock) if (!reset && {port}_valid && !{port}_ready && {port}_bits_size == 6) begin
    data_line_wait_{hart}++;
    if ({blocked}) line_serial_wait_{hart}++;
    else if ({owner}) line_owner_wait_{hart}++;
    else if ({full}) line_full_wait_{hart}++;
    else line_arbiter_wait_{hart}++;
  end
  final begin
    $display("REFILL_WAIT {hart} %0d", data_line_wait_{hart});
    $display("REFILL_STALL {hart} %0d %0d %0d %0d", line_serial_wait_{hart}, line_owner_wait_{hart}, line_full_wait_{hart}, line_arbiter_wait_{hart});
  end''')
    if top == 'core_tb' and writeback:
        unit = 'dut.fabric.coherence'
        identity = '$write("HART %0d ", dut.fabric._arbiter_hartId);' if harts > 1 else ''
        identity += 'emit_source(bus_owner);'
        observers.append(f'''  always @(posedge clock) if (reset) writeback_pending <= 0; else begin
    if ({unit}.state == 2 && {unit}.downstream_request_valid && {unit}.downstream_request_ready) begin
      if (writeback_pending) $fatal(1, "Overlapping physical writeback");
      writeback_pending <= 1;
      writeback_request.address <= {unit}.downstream_request_bits_address;
      writeback_request.data <= {unit}.downstream_request_bits_data;
      writeback_request.mask <= {unit}.downstream_request_bits_mask;
      {identity}
      $display("WRITEBACK_REQUEST %016h %016h %02h %02h %01h %01h", {unit}.downstream_request_bits_address,
        {unit}.downstream_request_bits_data, {unit}.downstream_request_bits_mask,
        {unit}.downstream_request_bits_tag, {unit}.downstream_request_bits_privileged,
        {"(" + " ".join(f"{unit}.selected[{h}] ? 4'h{h:x} :" for h in range(harts)) + " 4'h0)" if harts > 1 else "4'h0"});
    end
    if ({unit}.state == 3 && {unit}.downstream_response_valid && {unit}.downstream_response_ready) begin
      if (!writeback_pending) $fatal(1, "Unowned physical writeback reply");
      {identity}
      $display("WRITEBACK_RESPONSE %01h %02h %01h", {unit}.downstream_response_bits_fault,
        {unit}.downstream_response_bits_tag, {unit}.downstream_response_bits_last);
      if ({unit}.downstream_response_bits_last) writeback_pending <= 0;
    end
  end''')
    if top == 'core_tb' and parameters.get('enableA', True):
        observers.append('  always @(negedge clock) if (!reset) $display("RESERVATION_STEP %0d", cycles);')
    external_time = parameters.get('enableCounters') and (top == 'memory_tb' or local_base is None)
    if external_time:
        divider = software['timeTickCycles'] if software else 1
        external = '{' + ', '.join(f'irq_by_hart[{h}]' for h in reversed(range(harts))) + '}' if top == 'core_tb' and interrupts else 'irq_levels' if interrupts else "1'b0"
        effective = '{' + ', '.join(f'effective_irq[{h}]' for h in reversed(range(harts))) + '}' if top == 'core_tb' and interrupts else external
        sleeping = '{' + ', '.join(f'dut.core_{h}.status_sleep' for h in reversed(range(harts))) + '}' if top == 'core_tb' else 'status_sleep'
        observers.append(f'''  logic [63:0] counter_time = 0;
  wire counter_tick = cycles % {divider} == 0;
  task automatic observe_counter_cycle;
    $display("CYCLE %0d %01h %h %h %h", cycles, counter_tick, {external}, {effective}, {sleeping});
  endtask
  always @(posedge clock) if (reset) counter_time <= 0;
    else if (counter_tick) counter_time <= counter_time + 1;''')
        if top == 'memory_tb':
            source = directory / 'memory_tb.sv'
            source.write_text(original_source.read_text().replace('DitDahA1Core dut(', 'DitDahA1Core dut(.timeValue(counter_time),', 1))
    (directory / 'fetch_observers.svh').write_text('\n'.join(observers) + '\n')
    (directory / 'retire_bindings.svh').write_text('\n'.join(retirement) + '\n')
    if top == 'core_tb':
        if external_time:
            ports.append('.timeValue_value(counter_time),')
        bindings.append(axi_cache_attributes(parameters))
        devices = ' || '.join(f"(request.address >= 64'd{int(region['base'])} && request.address < 64'd{int(region['base']) + int(region['size'])})"
                             for region in parameters['memoryRegions'] if region['device']) or "1'b0"
        coherent_regions = ' || '.join('(' + (f"request.address >= 64'd{int(r['base'])} && " if int(r['base']) else '') +
                              f"request.address < 64'd{int(r['base']) + int(r['size'])})"
                               for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device']) if writeback else "1'b0"
        coherent = f"(({coherent_regions}) && request.fetch)" if writeback and harts == 1 and coherent_regions != "1'b0" else coherent_regions
        local = (f"(request.address >= 64'd{int(local_base)} && request.address < 64'd{int(local_base) + 65536})"
                 if local_base is not None and parameters.get('enableSvpbmt') else "1'b0")
        bindings.append(f'''function automatic bit exclusive_request(input core_request_t request);
    return request.cacheOperation != 0 || ({coherent or "1'b0"}) || {local} || request.write || request.atomic || (request.size > 3 && !(request.size == 6 &&
      (request.fetch ? {int(parameters.get('enableBurstRefill', False))} : {int(parameters.get('dCacheRefillBytes') == 64)}))) || request.pbmt == 2 || (request.pbmt == 0 && ({devices}));
  endfunction''')
        names = re.findall(r'\bDitDahA1Core\s+(\w+)\s*\(', (rtl / 'DitDahA1.sv').read_text())
        assert names == [f'core_{h}' for h in range(harts)], names
        for hart, name in enumerate(names):
            core = f'dut.{name}'
            bindings.append(f'assign muldiv_busy[{hart}] = ' + (f'{core}.backend.mulDiv.busy;' if parameters.get('enableM', True) else "1'b0;"))
            for kind, port in enumerate(('instruction', 'data')):
                index = 2 * hart + kind
                physical = f'dut.fabric.{port}_{hart}'
                for channel in ('request', 'response'):
                    for field in ('valid', 'ready'):
                        bindings.append(f'assign {channel}_{field}[{index}] = {physical}_{channel}_{field};')
                    for field in (('cacheOperation', 'address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'atomic', 'atomicOperation', 'scEligible', 'privileged', 'refillSize') if channel == 'request' else ('data', 'fault', 'tag', 'last')):
                        bindings.append(f'assign {channel}s[{index}].{field} = {physical}_{channel}_bits_{field};')
                bindings.append(f'assign requests[{index}].pbmt = ' + (f'{physical}_request_bits_pbmt;' if parameters.get('enableSvpbmt') else "2'b0;"))
            if interrupts:
                bindings += [f'assign effective_irq[{hart}][{index}] = {core}.interrupts_{name};'
                             for index, name in enumerate(('software', 'timer', 'external'))]
        if interrupts:
            ports.append('.meip_lines({' + ', '.join(f'irq_by_hart[{h}][2]' for h in reversed(range(harts))) + '}),')
            if local_base is None:
                ports.append('.msip_lines({' + ', '.join(f'irq_by_hart[{h}][0]' for h in reversed(range(harts))) + '}),')
                ports.append('.mtip_lines({' + ', '.join(f'irq_by_hart[{h}][1]' for h in reversed(range(harts))) + '}),')
        if local_base is not None:
            ports.append('.timeTick_tick(local_tick),')
            instances = re.findall(r'\bDitDahA1LocalInterrupts\s+(\w+)\s*\(', (rtl / 'DitDahA1MemoryFabric.sv').read_text())
            assert len(instances) == 1, 'Missing local interrupt instance'
            device = f'dut.fabric.{instances[0]}'
            external = '{' + ', '.join(f'irq_by_hart[{h}]' for h in reversed(range(harts))) + '}'
            effective = '{' + ', '.join(f'effective_irq[{h}]' for h in reversed(range(harts))) + '}'
            sleeping = '{' + ', '.join(f'dut.core_{h}.status_sleep' for h in reversed(range(harts))) + '}'
            prefix = '$write("HART %0d ", bus_owner / 2);' if harts > 1 else ''
            platform.append(f'''  task observe_platform;
    $display("CYCLE %0d %01h %h %h %h", cycles, local_tick, {external}, {effective}, {sleeping});
    if ({device}.memory_request_valid && {device}.memory_request_ready) begin
      {prefix}
      $display("LOCAL_REQUEST %s %016h %0d %016h %02h",
        {device}.memory_request_bits_atomic ? "atomic" : ({device}.memory_request_bits_fetch ? "fetch" : ({device}.memory_request_bits_write ? "write" : "read")),
        {device}.memory_request_bits_address, 1 << {device}.memory_request_bits_size,
        {device}.memory_request_bits_write ? {device}.memory_request_bits_data & access_mask({device}.memory_request_bits_size) : 64'b0,
        {device}.memory_request_bits_tag);
    end
    if ({device}.memory_response_valid && {device}.memory_response_ready) begin
      {prefix}
      $display("LOCAL_RESPONSE %016h %01h %02h", {device}.memory_response_bits_data,
        {device}.memory_response_bits_fault, {device}.memory_response_bits_tag);
    end
  endtask''')
    result_sources = []
    ways = parameters.get('dCacheWays', 1)
    index_bits = ((parameters['dCacheBytes'] or 8192) // (64 * ways) - 1).bit_length()
    way_sectors, way_lines = 1 << (index_bits + 3), 1 << index_bits
    if top == 'core_tb' and software and writeback:
        for hart in range(harts):
            cache = f'dut.data_cache_{hart}'
            for way in range(ways):
                suffix = '_0' if way else ''
                for stem in ('data', 'dataTags', 'dataDirty'):
                    assert re.search(r'\b' + stem + '_ext' + suffix + r'\s*\(', (rtl / 'DitDahA1DataCache.sv').read_text()), 'Missing result storage connection'
                result_sources.append(f'''
    if ({cache}.dirtyLines[{way * way_lines} + index] && 64'({cache}.dataTags_ext{suffix}.Memory[index]) == (address >> {index_bits+6})) begin
      if (dirty_owner) $fatal(1, "Duplicate dirty result line owner");
      dirty_owner = 1;
      if ({cache}.valid[{way * way_sectors} + sector])
        for (integer byte_index = 0; byte_index < 8; byte_index++)
          if ({cache}.dataDirty_ext{suffix}.Memory[sector][byte_index])
            coherent_result[byte_index*8 +: 8] = {cache}.data_ext{suffix}.Memory[sector][byte_index*8 +: 8];
    end''')
    bindings.append(f'''  localparam bit WRITEBACK_RESULTS = {int(bool(result_sources))};
  function automatic logic [63:0] coherent_result(input logic [63:0] address, physical_data);
    logic [{index_bits+2}:0] sector;
    logic [{index_bits-1}:0] index;
    bit dirty_owner;
    sector = address[{index_bits+5}:3]; index = address[{index_bits+5}:6]; dirty_owner = 0;
    coherent_result = physical_data;
{''.join(result_sources)}
  endfunction''')
    (directory / 'core_bindings.svh').write_text('\n'.join(bindings) + '\n')
    (directory / 'core_ports.svh').write_text('\n'.join(ports) + '\n')
    (directory / 'platform_observers.svh').write_text('\n'.join(platform) + '\n')
    driver_source = Path('test/core_tb.sv').resolve() if interrupts and top == 'memory_tb' else None
    if driver_source is not None:
        driver = directory / 'interrupt_driver.sv'
        body = re.search(r'\bmodule interrupt_driver\b.*?endmodule', driver_source.read_text(), re.S)
        assert body, 'Missing shared interrupt driver'
        driver.write_text('\n'.join(driver_source.read_text().splitlines()[:2]) + '\n' + body.group() + '\n')
        extra_files = [*extra_files, driver]
    command = ['verilator', '--binary', '--timing', '--assert', '-j', verilator_jobs(jobs), '--top-module', top,
         '-Wno-TIMESCALEMOD', '-Wno-WIDTHTRUNC', '-Wno-WIDTHEXPAND',
         f'-DAXI_BITS={width}', f'-DPA_BITS={pa}', f'-DHARTS={harts}',
         f'-DFABRIC_READ_SLOTS={parameters.get("fabricReadSlots") or (2 if harts > 1 else 0)}',
         f'-DLOAD_QUEUE_ENTRIES={parameters.get("loadQueueEntries", 1)}', f'-DCOMPRESSED={int(parameters.get("enableC", False))}',
         '-I' + str(directory.resolve()), '-I' + str(Path('test').resolve()), *(['-DENABLE_M'] if parameters.get('enableM', True) else []), *(['-DENABLE_A'] if parameters.get('enableA', True) else []), *(['-DENABLE_INTERRUPTS'] if interrupts else []), '-I' + str(rtl.resolve()), *dv_inc,
         *(['-DICACHE'] if parameters['iCacheBytes'] else []),
         *(['-DLOCAL_INTERRUPTS'] if local_base is not None else []),
         *(['-DSOFTWARE'] if software else []),
         *(['-DENABLE_DEBUG', '-I' + str(Path('test').resolve())] if parameters.get('enableJtag') else []),
         *(['-DENABLE_FLOATING'] if parameters.get('floatingPointBits') else []),
         *(['-DPBMT'] if parameters.get('enableSvpbmt') else []),
         *([f'-DMEMORY_BYTES={software["memoryBytes"]}', f'-DTIME_TICK_CYCLES={software["timeTickCycles"]}'] if software else []),
         '--Mdir', str((directory / 'obj').resolve()), *files, *extra_files, source]
    observers = sorted(directory.iterdir())
    inputs = [*observers, original_source, *([driver_source] if driver_source else [])]
    binary = compile_sim(command, rtl, directory, output, inputs)
    for path in observers:
        copy_file(path, output / path.name)
    return binary


def log_lines(source):
    if isinstance(source, Path):
        with source.open() as stream:
            for line in stream:
                yield line[:-1] if line.endswith('\n') else line
    else:
        yield from source


def event_fields(line):
    fields = line.split()
    for prefix in ('HART', 'SOURCE', 'TAG'):
        if fields[:1] == [prefix]:
            fields = fields[2:]
    return fields


def reservation_lines(source, enabled):
    def epoch(records):
        writes = []
        for record in records:
            fields = event_fields(record)
            if fields[:1] == ['WRITE_ACK'] and int(fields[4], 16) == int(fields[5], 16):
                writes.append((int(fields[2], 16), int(fields[3], 16)))
            elif fields[:1] == ['CACHE_STORE']:
                address, size = int(fields[1], 16), int(fields[4])
                writes.append((address & ~7, ((1 << size) - 1) << (address % 8)))
        yield from ((record, writes) for record in records)

    records = []
    for line in log_lines(source):
        if not enabled:
            yield line, ()
            continue
        if line.startswith('RESERVATION_STEP '):
            yield from epoch(records)
            records = []
        records.append(line)
    yield from epoch(records)


def hart_record(line):
    fields = line.split()
    return (int(fields[1]), fields[2:]) if fields[:1] == ['HART'] else (0, fields)


def consume(records, source):
    next(records)
    for record in source:
        records.send(record)
    try:
        records.send(None)
    except StopIteration as done:
        return done.value
    raise RuntimeError('Trace consumer did not finish')


def performance_metrics(lines, config):
    return consume(metric_records(config), map(hart_record, log_lines(lines)))


def metric_records(config):
    harts, width = config.get('hartCount', 1), config.get('issueWidth', 1)
    samples, histograms, retired, traps = {}, {}, Counter(), Counter()
    elapsed, refill_wait, refill_stall = None, {}, {}
    read_occupancy, read_stalls = {}, None
    while (record := (yield)) is not None:
        hart, fields = record
        if not fields:
            continue
        kind = fields[0]
        if kind == 'TRACE':
            (traps if int(fields[8], 16) else retired)[hart] += 1
        elif kind == 'CYCLES':
            assert elapsed is None, 'Duplicate hardware cycle count'
            elapsed = int(fields[1])
        elif kind == 'METRICS':
            hart, *values = map(int, fields[1:])
            assert hart not in samples and len(values) == 4, 'Duplicate or malformed pipeline metrics'
            samples[hart] = values
        elif kind == 'METRIC_WIDTH':
            hart, lanes, issued, completed = map(int, fields[1:])
            assert (hart, lanes) not in histograms, 'Duplicate pipeline histogram'
            histograms[hart, lanes] = issued, completed
        elif kind == 'REFILL_WAIT':
            hart, cycles = map(int, fields[1:])
            assert hart not in refill_wait and cycles >= 0, 'Invalid refill wait sample'
            refill_wait[hart] = cycles
        elif kind == 'REFILL_STALL':
            hart, *counts = map(int, fields[1:])
            assert hart not in refill_stall and len(counts) == 4 and min(counts) >= 0, 'Invalid refill stall classification'
            refill_stall[hart] = counts
        elif kind == 'READ_OCCUPANCY':
            occupied, count = map(int, fields[1:])
            assert occupied not in read_occupancy and count >= 0, 'Invalid read occupancy sample'
            read_occupancy[occupied] = count
        elif kind == 'READ_STALL':
            assert read_stalls is None and len(fields) == 3, 'Invalid read stall sample'
            read_stalls = list(map(int, fields[1:]))
    assert set(samples) == set(range(harts)), 'Missing per-hart pipeline metrics'
    assert set(refill_wait) == (set(range(harts)) if config.get('dCacheBytes') and config.get('dCacheRefillBytes', 8) == 64 else set()), 'Missing or unexpected data line wait samples'
    assert set(refill_stall) == set(refill_wait) and all(sum(v) == refill_wait[h] for h, v in refill_stall.items()), 'Refill wait classification does not partition total wait'
    assert set(histograms) == {(hart, lanes) for hart in range(harts) for lanes in range(width + 1)}, 'Missing pipeline histogram'
    cycles = samples[0][0]
    assert elapsed is not None and cycles == elapsed + 1 and cycles > 0, 'Hardware cycles were not sampled exactly once'
    if config.get('fabricReadSlots') or harts > 1:
        assert set(read_occupancy) == set(range((config.get('fabricReadSlots') or 2) + 1)) and sum(read_occupancy.values()) == cycles, 'Read occupancy cycle mismatch'
        assert read_stalls is not None and all(0 <= n <= cycles for n in read_stalls), 'Invalid read stall cycles'
    else:
        assert not read_occupancy and read_stalls is None, 'Serial bridge has no shared read queue'
    reports = []
    for hart, (sampled, stalls, occupancy, peak) in sorted(samples.items()):
        issued, completed = (list(values) for values in zip(*(histograms[hart, lanes] for lanes in range(width + 1))))
        assert sampled == cycles and sum(issued) == sum(completed) == cycles, 'Pipeline histogram cycle mismatch'
        assert sum(lanes * count for lanes, count in enumerate(completed)) == retired[hart], 'Retirement metrics include traps or omit instructions'
        assert 0 <= stalls <= cycles and 0 <= occupancy <= cycles * peak and 0 <= peak <= (6 + config.get('loadQueueEntries', 1)) * width, 'Invalid occupancy or stall metrics'
        assert all(value >= 0 for value in (*issued, *completed)), 'Negative pipeline histogram'
        reports.append(dict(hart=hart, retiredInstructions=retired[hart], trapEvents=traps[hart],
                            dataLineWaitCycles=refill_wait.get(hart, 0),
                            dataLineWait=dict(zip(('serialization', 'owner', 'capacity', 'arbitration'), refill_stall.get(hart, (0, 0, 0, 0)))),
                            issueCycles=issued, retireCycles=completed, dependencyStallCycles=stalls,
                            occupancySum=occupancy, maxOccupancy=peak))
    return dict(sampledCycles=cycles, retiredInstructions=sum(retired.values()),
                instructionsPerCycle=sum(retired.values()) / cycles, harts=reports,
                readOccupancy=read_occupancy, readStallCycles=read_stalls)


def control_offset(instruction):
    if instruction & 127 == 0x6f:
        value = ((instruction >> 31) << 20) | (((instruction >> 12) & 255) << 12) | (((instruction >> 20) & 1) << 11) | (((instruction >> 21) & 1023) << 1)
        return value - (1 << 21) if value & (1 << 20) else value
    if instruction & 127 == 0x63 and (instruction >> 12) & 7 in (0, 1, 4, 5, 6, 7):
        value = ((instruction >> 31) << 12) | (((instruction >> 7) & 1) << 11) | (((instruction >> 25) & 63) << 5) | (((instruction >> 8) & 15) << 1)
        return value - (1 << 13) if value & (1 << 12) else value
    return None


def prediction_target(config, table, pc, instruction):
    if not config.get('enableBranchPrediction'):
        return None
    if config.get('enableC') and instruction & 3 != 3:
        instruction = compressed_instruction(instruction, config.get("floatingPointBits") == 64, config)
    entries = config.get('branchPredictorEntries', 0)
    shift = 1 if config.get('enableC') else 2
    row = table.get((pc >> shift) % entries) if entries else None
    hit = row is not None and row[0] == pc >> shift
    offset = control_offset(instruction)
    if offset is not None:
        taken = instruction & 127 == 0x6f or (row[3] >= 2 if hit and row[1] else offset < 0)
        return (pc + offset) & MASK if taken else None
    if instruction & 0x707f == 0x67 and hit and not row[1]:
        return row[2]
    return None


def retirement_group(fields, width):
    order = int(fields[1], 16)
    lane, count = map(int, fields[3:]) if len(fields) == 5 else (0, 1)
    assert 0 <= lane < count <= width, 'Invalid retirement group'
    return order - lane, order - lane + count, lane


def defer_interrupt(record, group, previous, owned, maximum=1, in_flight=False):
    assert group and group[0] <= record[0] < group[1], 'Missing pending-memory retirement group'
    instruction = record[2]
    is_non_div_alu = instruction & 127 in (0x13, 0x17, 0x1b, 0x33, 0x37, 0x3b) and not (instruction & 127 in (0x33, 0x3b) and instruction >> 25 == 1 and (instruction >> 12) & 4)
    is_ctrl = instruction & 127 in (0x63, 0x67, 0x6f)
    is_ordinary_mem = instruction & 127 in (3, 7, 35, 39)
    if previous is None:
        assert group[2] == 0 and (owned or ((group[1] - group[0] > 1 or in_flight) and (is_non_div_alu or is_ctrl))), 'Interrupt deferred without its memory owner'
        return group[1], int(owned), is_ordinary_mem if owned else (True if in_flight and group[1] - group[0] == 1 else None)
    end, owners, ordinary = previous
    if group[1] != end:
        assert group[2] == 0 and group[0] == end and owners < maximum and (ordinary is True) and (owned and instruction & 127 in (3, 7) or (group[1] - group[0] > 1 and (is_non_div_alu or is_ctrl))), 'Interrupt deferred beyond accepted read groups'
        return group[1], owners + int(owned), True if owned else None
    assert record[0] < end, 'Interrupt deferred beyond its memory group'
    if owned:
        assert ordinary is None, 'Multiple memory owners in one retirement group'
        return end, owners + 1, is_ordinary_mem
    assert is_non_div_alu or is_ctrl, 'Non-ALU follower deferred an interrupt'
    return previous


FETCH_CHECKER_EVENTS = frozenset((
    'PREDICT_CLEAR', 'PREDICT_UPDATE', 'BRANCH_RESOLVE', 'RECOVERY', 'LSU_REQUEST',
    'ARCH_REQUEST', 'TRANSLATE_REQUEST', 'TRANSLATE_RESPONSE', 'ARCH_CANCEL_YOUNGER',
    'ARCH_CANCEL', 'ARCH_FETCH', 'ARCH_UNPACK', 'BUS', 'FETCH', 'FETCH_RETIRE', 'TRACE'))


def unpack_wide_c(address, fault, tag, count, parcel, carry):
    valid_halfs = 2 * count - ((address >> 1) & 1)
    end_pc = (address + 2 * valid_halfs) & MASK
    if fault:
        if carry is not None:
            return [(carry[0], 0, 4, carry[2], True)], None, end_pc
        return [(address, 0, 2, tag, True)], None, end_pc
    halfs = [(parcel >> (16 * k)) & 0xffff for k in range(valid_halfs)]
    items = []
    k = 0
    if carry is not None:
        items.append((carry[0], (halfs[0] << 16) | carry[1], 4, carry[2], False))
        k = 1
    new_carry = None
    while k < valid_halfs:
        itag = (tag + len(items)) & 255
        ipc = (address + 2 * k) & MASK
        if halfs[k] & 3 != 3:
            items.append((ipc, halfs[k], 2, itag, False))
            k += 1
        elif k + 1 < valid_halfs:
            items.append((ipc, (halfs[k + 1] << 16) | halfs[k], 4, itag, False))
            k += 2
        else:
            new_carry = (ipc, halfs[k], itag)
            break
    return items, new_carry, end_pc


def fetch_checker(config, faults, local_faults, architectural=None, buffered=()):
    if architectural is None:
        entries = []
        while entry := (yield):
            entries.append(entry)
            if entry[1] and entry[1][0] == 'ARCH_REQUEST':
                break
        if entry is None:
            entries.append(None)
        architectural = entry is not None
        buffered = entries
    pa_limit = 1 << config['physicalAddressBits']
    exec_regions = tuple((int(r['base']), int(r['base']) + int(r['size']), bool(r['device']))
                         for r in config['memoryRegions'] if r['executable'])
    def allowed(address, size=4):
        end = address + size
        return address % size == 0 and end <= pa_limit and any(
            base <= address and end <= r_end and (size != 64 or not dev) for base, r_end, dev in exec_regions)

    compressed = config.get('enableC', False)
    icache = config['iCacheBytes']
    issue_width = config.get('issueWidth', 1)
    wide_c = bool(icache and compressed and issue_width >= 2)
    banks_const = (4 if issue_width >= 2 else 1) if icache and not compressed else 1
    two_owners = banks_const > 1 or wide_c
    wide_c_carry = None
    paged_va = config.get('virtualAddressBits') in (39, 48)
    burst_refill = config.get('enableBurstRefill')
    branch_pred = config.get('enableBranchPrediction')
    require_fetch_id = config.get('requireFetchIdentity', True)
    track_lsu_parent = fragmented_accesses(config) or atomic_translation_entries(config)
    fp64 = config.get('floatingPointBits') == 64
    fetch_beat_bytes = config.get('fetchBeatBytes', config['axiDataBits'] // 8)
    fetch_fault_addr = faults.get('fetch', -1)
    bus_sizes = (2, 4, 64) if compressed and burst_refill else (2, 4) if compressed else (4, 64) if burst_refill else (4,)
    align = 2 if compressed else 4
    shift = 1 if compressed else 2
    length = lambda word: 2 if compressed and word & 3 != 3 else 4
    expand = lambda word: compressed_instruction(word, fp64, config) if compressed and word & 3 != 3 else word
    lengths = {}
    pending, requests, demand, physical_demand, parcel_va = None, {}, None, None, None
    physical_demands = deque(maxlen=2)
    arch_accepted, arch_completed, arch_wraps = 0, 0, 0
    previous_tag = None
    fetched, failed = Counter(), Counter()
    lsu_parents = {}
    physical_fetched, physical_failed, bus_failed = Counter(), Counter(), Counter()
    cancel_order, retired_order = None, -1
    epochs, retirement_tags, retirement_lanes = deque(), {}, None
    dynamic = config.get('branchPredictorEntries', 0)
    prediction_table, prediction_packets = {}, {}
    resolved_predictions, expected_recoveries, observed_recoveries = Counter(), Counter(), Counter()
    prediction_updates = prediction_clears = prediction_resolutions = 0

    def live_parent(identity, fault):
        pc, word, tag = identity
        if not epochs:
            return bool(fetched.get(identity, 0) or (fault and word == 0 and failed.get((pc, tag), 0)))
        return any(counters[0].get(identity, 0) or fault and word == 0 and counters[1].get((pc, tag), 0)
                   for counters in [*(epoch[1] for epoch in epochs), (fetched, failed, bus_failed)])

    def discard_outputs():
        lsu_parents.clear()
        fetched.clear()
        failed.clear()
        bus_failed.clear()
        prediction_packets.clear()
        epochs.clear()

    def consume(column, identity, tag):
        scopes = [*(epoch[1] for epoch in epochs), (fetched, failed, bus_failed)] if epochs else [(fetched, failed, bus_failed)]
        for counters in scopes:
            counter = counters[column]
            if tag is not None:
                key = (*identity, tag)
                if counter.get(key):
                    counter[key] -= 1
                    if not counter[key]:
                        del counter[key]
                    return tag
            candidates = [key for key, count in counter.items() if count and key[:-1] == identity]
            if candidates:
                assert tag == candidates[0][-1] if tag is not None else len(candidates) == 1, 'Retirement reordered instruction fetch occurrences'
                counter[candidates[0]] -= 1
                if not counter[candidates[0]]:
                    del counter[candidates[0]]
                return candidates[0][-1]
        raise AssertionError('Retirement lacks an uncancelled instruction fetch occurrence')

    reachable = {int(config['resetVector'])}
    accepted, completed = 0, 0
    buffered_iter, missing = iter(buffered), object()
    while True:
        entry = next(buffered_iter, missing)
        if entry is missing:
            entry = yield
        if entry is None:
            break
        line, fields = entry
        if not fields:
            continue
        kind = fields[0]
        if kind == 'TRACE':
            trace = (int(fields[1], 16), int(fields[2], 16), int(fields[3], 16), int(fields[4], 16),
                     int(fields[5], 16), int(fields[6], 16), int(fields[7], 16), int(fields[8], 16),
                     int(fields[9], 16), int(fields[10], 16))
            pc, instruction, trap, cause = trace[1], trace[2], trace[7], trace[8]
            reachable.add(trace[3])
            assert not require_fetch_id or trace[0] in retirement_tags, 'Missing accepted fetch identity at retirement'
            tag, group = retirement_tags.pop(trace[0], (None, None))
            assert not trap or group is None or group[1] - group[0] == 1 and group[2] == 0, 'Fault retirement included younger lanes'
            if trap and cause >> 63:
                pass
            elif trap and cause in (1, 12, 20):
                if architectural or (trace[0] not in local_faults and allowed(pc, align)):
                    tag = consume(1, (pc,), tag)
                if cause == 1 and architectural and not icache and trace[0] not in local_faults and allowed(pc, align):
                    consume(2, (pc,), tag)
            else:
                tag = consume(0, (pc, instruction), tag)
            if dynamic and not trap and expand(instruction) & 127 in (0x63, 0x67, 0x6f):
                assert resolved_predictions[pc, tag, instruction, trace[3]], 'Retired control lacks its matching resolution'
                resolved_predictions[pc, tag, instruction, trace[3]] -= 1
            if epochs and epochs[0][0] == (pc, tag):
                epochs.popleft()
            if lsu_parents:
                lsu_parents = {identity: fault for identity, fault in lsu_parents.items() if live_parent(identity, fault)}
            retired_order = trace[0]
            if cancel_order == retired_order:
                discard_outputs()
                cancel_order = None
        elif kind == 'ARCH_REQUEST':
            address, tag = int(fields[1], 16), int(fields[2], 16)
            if two_owners:
                assert len(requests) < 2 and tag not in requests and address in reachable, 'Unexpected architectural fetch identity or control flow'
            else:
                assert not requests and pending is None and address in reachable, 'Unexpected architectural fetch identity or control flow'
            requests[tag] = address
            demand = address
            parcel_va = address
            physical_demand = address
            arch_wraps += int(previous_tag is not None and tag < previous_tag)
            previous_tag = tag
            arch_accepted += 1
            if not compressed:
                reachable.add(address + 4)
                if banks_const > 1:
                    reachable.add(address + 4 * (banks_const - (address // 4) % banks_const))
            elif wide_c:
                reachable.add((((address >> 4) + 1) << 4) & MASK)
        elif kind == 'ARCH_FETCH':
            if compressed:
                assert fields[-2] == 'LEN' and int(fields[-1], 16) in (2, 4), 'Missing actual instruction length'
                actual_length, fields = int(fields[-1], 16), fields[:-2]
            address, fault, instruction, tag = int(fields[1], 16), int(fields[2], 16), int(fields[3], 16), int(fields[4], 16)
            if compressed and not fault:
                assert actual_length == length(instruction) and (actual_length == 4 or instruction < 65536), 'Instruction length or raw encoding mismatch'
            lengths[address] = length(instruction)
            count = int(fields[5], 16) if len(fields) > 5 else 1
            words = [instruction, *(int(value, 16) for value in fields[6:])] if len(fields) > 6 else [instruction]
            max_words = 4 if wide_c else banks_const
            assert (wide_c or len(words) == banks_const) and 1 <= count <= max_words - (address // 4) % max_words, 'Invalid architectural fetch suffix'
            assert not fault or count == 1, 'Fetch fault returned younger instructions'
            assert requests.pop(tag, None) == address, 'Unrequested, repeated or cancelled architectural fetch'
            if not icache:
                if not fault:
                    granule = 4 if compressed and address % 4 == 0 else align
                    for offset in range(0, length(instruction), granule):
                        key = (address + offset, (instruction >> (8 * offset)) & ((1 << (8 * granule)) - 1))
                        assert physical_fetched[key], 'Architectural fetch without matching physical response'
                        physical_fetched[key] -= 1
                elif physical_failed[address]:
                    physical_failed[address] -= 1
                    bus_failed[address, tag] += 1
                if compressed and fault: physical_fetched.clear()
            arch_completed += 1
            if wide_c:
                continue
            if fault:
                failed[address, tag] += 1
            else:
                if branch_pred:
                    for lane in range(count):
                        target = prediction_target(config, prediction_table, address + 4 * lane, words[lane])
                        if target is not None:
                            count = lane + 1
                            reachable.add(target)
                            break
                for lane in range(count):
                    fetched[address + 4 * lane, words[lane], (tag + lane) & 255] += 1
                    if dynamic:
                        pc = address + 4 * lane
                        target = prediction_target(config, prediction_table, pc, words[lane])
                        prediction_packets.setdefault((pc, (tag + lane) & 255), deque()).append((words[lane], (pc + length(words[lane])) & MASK if target is None else target))
            if count == 1:
                reachable.add(address + (length(instruction) if compressed else 4))
            else:
                reachable.update(address + (length(instruction) if compressed else 4 * lane) for lane in range(1, count + 1))
        elif kind == 'ARCH_UNPACK' and wide_c:
            address, fault, tag, count, parcel, rtl_carry = (int(value, 16) for value in fields[1:7])
            assert (wide_c_carry is not None) == bool(rtl_carry), 'Wide-C straddler carry disagrees with RTL'
            items, new_carry, end_pc = unpack_wide_c(address, fault, tag, count, parcel, wide_c_carry)
            if fault:
                failed[items[0][0], items[0][3]] += 1
                wide_c_carry = None
            else:
                if branch_pred:
                    for idx, (ipc, word, ilen, itag, _) in enumerate(items):
                        target = prediction_target(config, prediction_table, ipc, word)
                        if target is not None:
                            items = items[:idx + 1]
                            new_carry = None
                            reachable.add(target)
                            break
                for ipc, word, ilen, itag, _ in items:
                    lengths[ipc] = ilen
                    fetched[ipc, word, itag] += 1
                    if dynamic:
                        target = prediction_target(config, prediction_table, ipc, word)
                        prediction_packets.setdefault((ipc, itag), deque()).append((word, (ipc + ilen) & MASK if target is None else target))
                    reachable.add((ipc + ilen) & MASK)
                wide_c_carry = new_carry
            reachable.add(end_pc)
        elif kind == 'FETCH_RETIRE':
            order, tag = int(fields[1], 16), int(fields[2], 16)
            assert len(fields) == 5 or not require_fetch_id or issue_width == 1, 'Missing retirement group identity'
            begin, end, lane = retirement_group(fields, issue_width)
            assert retirement_lanes == (begin, end, lane) if lane else retirement_lanes is None, 'Noncontiguous retirement group'
            retirement_lanes = (begin, end, lane + 1) if begin + lane + 1 < end else None
            assert order not in retirement_tags, 'Repeated fetch retirement identity'
            retirement_tags[order] = tag, (begin, end, lane)
        elif kind == 'FETCH':
            address, response, instruction = int(fields[1], 16), int(fields[2], 16), int(fields[3], 16)
            assert pending is not None and pending[0] == address, f'Unrequested fetch response: {line}'
            beat_bytes = fetch_beat_bytes if pending[4] == 64 else min(4, pending[4])
            beat_base = address & -beat_bytes
            expected_fault = beat_base <= fetch_fault_addr < beat_base + beat_bytes
            assert response == (2 if expected_fault else 0), f'Fetch response: {line}'
            if not architectural:
                (failed if response else fetched)[(address, None) if response else (address, instruction, None)] += 1
            elif not pending[1]:
                virtual = pending[2] if paged_va else address
                if compressed and response:
                    physical_failed[demand] += 1
                else:
                    if compressed and not icache and length(instruction) == 2: instruction &= 65535
                    (physical_failed if response else physical_fetched)[virtual if response else (virtual, instruction & 65535 if pending[4] == 2 else instruction)] += 1
            pending[3] -= 1
            pending[0] += 4
            if not pending[3]:
                pending = None
                completed += 1
        elif kind == 'BUS' and len(fields) > 1 and fields[1] == 'fetch':
            address, size, data = int(fields[2], 16), int(fields[3]), int(fields[4], 16)
            assert pending is None, 'Overlapping instruction transactions'
            assert size in bus_sizes and data == 0 and allowed(address, size), f'Forbidden fetch: {line}'
            parcels = (physical_demand, physical_demand + 2) if compressed and not paged_va and not wide_c else (physical_demand, *(physical_demands if icache and (not compressed or wide_c) else ()), *(requests.values() if icache and (not compressed or wide_c) and not paged_va else ()))
            expected = demand is not None and any(address & ~63 == parcel & ~63 if icache else address == parcel for parcel in parcels)
            assert (expected if architectural else address in reachable), f'Fetch outside current instruction demand: {line}'
            if architectural and compressed and not icache:
                assert size == (4 if demand % 4 == 0 else 2), 'Instruction snapshot width differs from parent alignment'
                if demand % 4 == 0:
                    assert not any(physical_fetched.values()) and not any(physical_failed.values()), 'Repeated instruction word snapshot'
            reachable.add(address + 4)
            virtual = parcel_va if paged_va else address
            pending = [address, architectural and not requests, virtual if compressed else demand, max(1, size // 4), size]
            accepted += 1
        elif kind == 'TRANSLATE_REQUEST' and len(fields) > 1 and fields[1] == '0':
            parcel_va = int(fields[2], 16)
        elif kind == 'TRANSLATE_RESPONSE' and len(fields) > 1 and fields[1] == '0':
            physical_demand = int(fields[2], 16)
            physical_demands.append(physical_demand)
        elif kind == 'ARCH_CANCEL':
            wide_c_carry = None
            requests.clear()
            physical_fetched.clear()
            physical_failed.clear()
            if pending is not None:
                pending[1] = True
            if len(fields) > 2 and int(fields[2], 16):
                pc, tag, target = int(fields[3], 16), int(fields[4], 16), int(fields[5], 16)
                candidates = [key for key, count in fetched.items() if count and key[0] == pc and key[-1] == tag]
                assert len(candidates) == 1, 'Early recovery lacks its accepted instruction occurrence'
                raw = candidates[0][1]
                instruction = expand(raw)
                offset = control_offset(instruction)
                valid = target == (pc + offset) & MASK if offset is not None else instruction & 0x707f == 0x67
                valid |= offset is not None and instruction & 127 == 0x63 and target == pc + length(raw)
                assert valid and target % align == 0, 'Early recovery target differs from the standard instruction'
                epochs.append(((pc, tag), (fetched.copy(), failed.copy(), bus_failed.copy()), {k: deque(v) for k, v in prediction_packets.items()}))
                fetched.clear(); failed.clear(); bus_failed.clear(); prediction_packets.clear()
                reachable.add(target)
            else:
                cancel_order = int(fields[1], 16) if len(fields) >= 2 else -1
                if cancel_order <= retired_order:
                    discard_outputs()
                    cancel_order = None
        elif kind == 'ARCH_CANCEL_YOUNGER':
            requests.clear()
            physical_fetched.clear()
            physical_failed.clear()
            if pending is not None:
                pending[1] = True
        elif kind == 'LSU_REQUEST' and track_lsu_parent:
            pc, tag, word, fault = int(fields[2], 16), int(fields[3], 16), int(fields[4], 16), int(fields[6], 16)
            identity = pc, word, tag
            assert identity not in lsu_parents and live_parent(identity, fault), 'LSU parent lacks a unique live fetch occurrence'
            lsu_parents[identity] = fault
        elif kind == 'PREDICT_CLEAR':
            assert dynamic, 'Prediction clear without a dynamic predictor'
            prediction_table.clear()
            prediction_clears += 1
        elif kind == 'PREDICT_UPDATE':
            assert dynamic and len(fields) == 5, 'Unexpected prediction feedback'
            pc, target, conditional, taken = int(fields[1], 16), int(fields[2], 16), int(fields[3], 16), int(fields[4], 16)
            assert pc % align == target % align == 0 and conditional in (0, 1) and taken == (target != (pc + lengths.get(pc, 4)) & MASK), 'Invalid prediction feedback'
            index = (pc >> shift) % dynamic
            row = prediction_table.get(index)
            count = max(0, min(3, row[3] + (1 if taken else -1))) if row and row[:2] == (pc >> shift, conditional) else 1 + taken
            prediction_table[index] = (pc >> shift, conditional, target, count)
            prediction_updates += 1
        elif kind == 'BRANCH_RESOLVE':
            assert dynamic and len(fields) == 7, 'Unexpected branch resolution'
            pc, tag, instruction, taken, target, actual = (int(value, 16) for value in fields[1:])
            word, predicted = None, None
            for table in [*(epoch[2] for epoch in epochs), prediction_packets]:
                queue = table.get((pc, tag))
                if queue:
                    word, predicted = queue.popleft()
                    if not queue:
                        del table[pc, tag]
                    break
            assert word == instruction and predicted == (target if taken else (pc + length(instruction)) & MASK), 'Resolved branch lost its predicted PC or instruction owner'
            resolved_predictions[pc, tag, instruction, actual] += 1
            if actual != predicted:
                expected_recoveries[pc, tag, actual] += 1
            prediction_resolutions += 1
        elif kind == 'RECOVERY' and dynamic:
            _, _, pc, tag, target = (int(value, 16 if i >= 2 else 10) for i, value in enumerate(fields[1:]))
            observed_recoveries[pc, tag, target] += 1
    assert not retirement_tags and retirement_lanes is None, 'Fetch retirement identity lacks its architectural trace'
    assert not dynamic or observed_recoveries == expected_recoveries, 'Recovery differs from the accepted predicted PCs'
    return dict(accepted=accepted, completed=completed, architecturalAccepted=arch_accepted,
                architecturalCompleted=arch_completed, architecturalTagWraps=arch_wraps,
                discarded=sum(fetched.values()) + sum(failed.values()) + sum(sum(counter.values()) for _, counters, _ in epochs for counter in counters[:2]),
                **(dict(prediction=dict(updates=prediction_updates, clears=prediction_clears, resolutions=prediction_resolutions,
                                       recoveries=sum(observed_recoveries.values()))) if dynamic else {}))


def check_fetches(lines, config, faults, local_faults=()):
    checker = fetch_checker(config, faults, local_faults)
    next(checker)
    for line in lines:
        checker.send((line, line.split()))
    try:
        checker.send(None)
    except StopIteration as result:
        return result.value


def check_fetch_oracle():
    config, word = dict(configuration(64), requireFetchIdentity=False), 0x0400006f
    request = 'ARCH_REQUEST 0 0'
    physical = ['BUS fetch 0 4 0', f'FETCH 0 0 {word:x}']
    output = f'ARCH_FETCH 0 0 {word:x} 0'
    trace = f'TRACE 0 0 {word:x} 40 0 0 0 0 0 0'
    valid = [request, *physical, output, trace]
    check_fetches(valid, config, {})
    local = [request, 'ARCH_FETCH 0 1 0 0', 'TRACE 0 0 0 0 0 0 0 1 1 0']
    check_fetches(local, config, {}, local_faults=(0,))
    fault = [request, 'BUS fetch 0 4 0', 'FETCH 0 2 0', 'ARCH_FETCH 0 1 0 0']
    fault_trace = 'TRACE 0 0 0 0 0 0 0 1 1 0'
    for ending in (['ARCH_CANCEL 0', fault_trace], [fault_trace, 'ARCH_CANCEL 0']):
        check_fetches([*fault, *ending], config, {'fetch': 0})
    rejected = {
        'missingPhysicalResponse': [request, output, trace],
        'unrelatedLine': [*valid, 'ARCH_REQUEST 40 1', *physical],
        'cancelledOutput': [request, *physical, 'ARCH_CANCEL', output],
        'missingFaultResponse': local,
        'cancelledFaultCredit': [*fault, 'ARCH_CANCEL 0', 'TRACE 0 0 0 0 0 0 0 1 800000000000000b 0',
                                 'ARCH_REQUEST 0 1', 'ARCH_FETCH 0 1 0 1', 'TRACE 1 0 0 0 0 0 0 1 1 0'],
    }
    def fetched(pc, tag, instruction):
        return [f'ARCH_REQUEST {pc:x} {tag:x}', f'BUS fetch {pc:x} 4 0', f'FETCH {pc:x} 0 {instruction:x}',
                f'ARCH_FETCH {pc:x} 0 {instruction:x} {tag:x}']
    repeated = [*fetched(0, 0, 0x13), *fetched(4, 1, 0x6f), *fetched(8, 2, 0x13),
                'ARCH_CANCEL 0 1 4 1 4', *fetched(4, 3, 0x6f), 'ARCH_CANCEL 0 1 4 3 4',
                *fetched(4, 4, 0x6f), 'FETCH_RETIRE 0 0', 'TRACE 0 0 13 4 0 0 0 0 0 0',
                'FETCH_RETIRE 1 1', 'TRACE 1 4 6f 4 0 0 0 0 0 0',
                'FETCH_RETIRE 2 3', 'TRACE 2 4 6f 4 0 0 0 0 0 0']
    check_fetches(repeated, dict(config, requireFetchIdentity=True), {})
    predicted = [request, *physical, output, *fetched(0x40, 1, 0x13), 'FETCH_RETIRE 0 0', trace,
                 'FETCH_RETIRE 1 1', 'TRACE 1 40 13 44 0 0 0 0 0 0']
    check_fetches(predicted, dict(config, enableBranchPrediction=True), {})
    wrapped = [*fetched(0, 0, 0x6f), *fetched(0, 1, 0x6f)]
    for order in range(260):
        wrapped += [f'FETCH_RETIRE {order:x} {order & 255:x}', f'TRACE {order:x} 0 6f 0 0 0 0 0 0 0',
                    *fetched(0, (order + 2) & 255, 0x6f)]
    check_fetches(wrapped, dict(config, enableBranchPrediction=True, requireFetchIdentity=True), {})
    rejected['unpredictedTarget'] = predicted
    rejected['missingRetirementIdentity'] = [line for line in repeated if line != 'FETCH_RETIRE 1 1']
    rejected['faultFollowers'] = [*fault, 'FETCH_RETIRE 0 0 0 2', fault_trace]
    for label, before, after in (
            ('earlyTarget', 'ARCH_CANCEL 0 1 4 1 4', 'ARCH_CANCEL 0 1 4 1 c'),
            ('earlyIdentity', 'ARCH_CANCEL 0 1 4 1 4', 'ARCH_CANCEL 0 1 4 3 4'),
            ('reorderedOccurrence', 'FETCH_RETIRE 1 1', 'FETCH_RETIRE 1 3'),
            ('killedOccurrence', 'FETCH_RETIRE 2 3', 'FETCH_RETIRE 2 2')):
        rejected[label] = [after if line == before else line for line in repeated]
    for name, lines in rejected.items():
        profiles = ((dict(config, issueWidth=2, requireFetchIdentity=True),) if name == 'faultFollowers' else
                    (dict(config, requireFetchIdentity=True),) if name == 'missingRetirementIdentity' else
                    (config, dict(config, iCacheBytes=8192)) if name in ('unrelatedLine', 'cancelledOutput') else (config,))
        for profile in profiles:
            try:
                check_fetches(lines, profile, {'fetch': 0} if name in ('cancelledFaultCredit', 'faultFollowers') else {})
            except AssertionError as error:
                assert name != 'faultFollowers' or str(error) == 'Fault retirement included younger lanes'
                continue
            raise AssertionError(f'Fetch oracle accepted {name}')
    recovery = SimpleNamespace(stop=16, pipeline_recovery={0: [8], 8: [16]},
                               recovery_counts={0: (1, 1), 8: (1, 0)})
    records = ['RECOVERY 0 1 0 0 8', 'FETCH_RETIRE 0 0 0 1', 'TRACE 0 0 463 8 0 0 0 0 0 0',
               'FETCH_RETIRE 1 1 0 1', 'TRACE 1 8 80006f 10 0 0 0 0 0 0']
    predicted_config = dict(config, iCacheBytes=8192, enableBranchPrediction=True)
    check_pipeline_events(records, predicted_config, recovery)
    try:
        check_pipeline_events(['RECOVERY 0 1 8 1 10', *records], predicted_config, recovery)
    except AssertionError as error:
        assert str(error) == 'Recovery counts differ from the configured prediction policy'
    else:
        raise AssertionError('Pipeline oracle accepted disabled prediction')
    c = dict(config, enableC=True, resetVector=2)
    parcels = ['ARCH_REQUEST 2 0', 'BUS fetch 2 2 0', 'FETCH 2 0 93',
               'BUS fetch 4 2 0', 'FETCH 4 0 10', 'ARCH_FETCH 2 0 100093 0 LEN 4',
               'TRACE 0 2 100093 6 1 1 1 0 0 0']
    check_fetches(parcels, c, {})
    half = ['ARCH_REQUEST 0 0', 'BUS fetch 0 4 0', 'FETCH 0 0 44850001',
            'ARCH_FETCH 0 0 1 0 LEN 2', 'TRACE 0 0 1 2 0 0 0 0 0 0']
    check_fetches(half, dict(c, resetVector=0), {})
    second_fault = [*parcels[:4], 'FETCH 4 2 0', 'ARCH_FETCH 2 1 0 0 LEN 4',
                    'TRACE 0 2 0 0 0 0 0 1 1 4']
    check_fetches(second_fault, c, {'fetch': 4})
    changes = {'missingSecondParcel': parcels[:3] + parcels[5:],
               'wrongParcel': [line.replace('FETCH 4 0 10', 'FETCH 4 0 11') for line in parcels],
               'wrongLength': [line.replace('LEN 4', 'LEN 2') for line in parcels],
               'unrelatedParcel': [*parcels[:3], 'BUS fetch 8 2 0'],
               'wideCompressedEncoding': [line.replace('ARCH_FETCH 0 0 1 0', 'ARCH_FETCH 0 0 10001 0') for line in half],
               'missingSecondFault': [*second_fault[:3], *second_fault[5:]]}
    word = ['ARCH_REQUEST 0 0', 'BUS fetch 0 4 0', 'FETCH 0 0 100093',
            'ARCH_FETCH 0 0 100093 0 LEN 4', 'TRACE 0 0 100093 4 1 1 1 0 0 0']
    check_fetches(word, dict(c, resetVector=0), {})
    changes.update(snapshotHalf=['ARCH_REQUEST 0 0', 'BUS fetch 0 2 0'],
                   repeatedSnapshot=[*word[:3], 'BUS fetch 0 4 0', 'FETCH 0 0 200113', 'ARCH_FETCH 0 0 200093 0 LEN 4'],
                   staleUpper=[*half, 'ARCH_REQUEST 2 1', 'BUS fetch 2 2 0', 'FETCH 2 0 4505', 'ARCH_FETCH 2 0 4485 1 LEN 2'])
    errors = {name: 'Architectural fetch without matching physical response' for name in ('missingSecondParcel', 'wrongParcel', 'staleUpper')}
    errors.update(wrongLength='Instruction length or raw encoding mismatch',
                  unrelatedParcel='Fetch outside current instruction demand',
                  wideCompressedEncoding='Instruction length or raw encoding mismatch',
                  missingSecondFault='Retirement lacks an uncancelled instruction fetch occurrence',
                  snapshotHalf='Instruction snapshot width differs from parent alignment',
                  repeatedSnapshot='Repeated instruction word snapshot')
    for name, lines in changes.items():
        try:
            profile = dict(c, resetVector=0) if name in ('wideCompressedEncoding', 'snapshotHalf', 'repeatedSnapshot', 'staleUpper') else c
            check_fetches(lines, profile, {'fetch': 4} if name == 'missingSecondFault' else {})
        except AssertionError as error:
            assert str(error) == errors[name] or name == 'unrelatedParcel' and str(error).startswith(errors[name]), (name, str(error))
            continue
        raise AssertionError(f'Fetch oracle accepted {name}')
    return [*rejected, 'disabledPrediction', *changes]


def check_burst_guards(lines, config, program, name):
    guards = []
    beat = next(index for index, line in enumerate(lines) if event_fields(line)[:1] == ['LINE_BEAT'])
    response = next(index for index in range(beat + 1, len(lines)) if event_fields(lines[index])[:1] == ['RESPONSE'])
    mutations = [('beatData', beat, 3, 1), ('beatOrder', beat, 1, 8),
                 ('beatLast', beat, 4, 1), ('chunkLast', response, 5, 1), ('chunkTag', response, 4, 1)]
    certificate = next((index for index, line in enumerate(lines[:beat]) if event_fields(line)[:2] == ['ARCH_DATA_REQUEST', 'read'] and line.split()[-1] == '6'), None)
    if certificate is not None:
        mutations.append(('refillSpan', certificate, 7, 5))
    invalidation = next((index for index, line in enumerate(lines) if line.startswith('INVALIDATE ')), None)
    if invalidation is not None:
        mutations += [('invalidationAddress', invalidation, 2, 64),
                      ('invalidationRecipient', invalidation, 1, config['hartCount']),
                      ('duplicateInvalidation', invalidation, None, 2)]
        if not config.get('dCacheWriteback'):
            mutations.append(('missingInvalidation', invalidation, None, 0))
    return check_event_guards(lines, config, program, name, mutations)


def check_event_guards(lines, config, program, name, mutations, family='Event', verify_clean=False):
    def replace(line, edit):
        label, _, field, mask, *_ = edit
        if field is None:
            return [line] * mask
        fields = line.split()
        offset = len(fields) - len(event_fields(line))
        if family == 'Translation':
            offset = 2 if fields[0] == 'HART' else 0
        decimal = label == 'invalidationRecipient'
        value = int(fields[offset + field], 10 if decimal else 16) ^ mask
        fields[offset + field] = str(value) if decimal else f'{value:x}'
        return [' '.join(fields)]

    def check(stream):
        return check_multicore(stream, config, program, name, atomic_metadata=True, software_output=hasattr(program, 'software'))

    _, errors = Replay(lines, mutations, replace, limit=min(6, max(4, parallel_workers(cap=6))), verify_clean=verify_clean).run(check, family)
    for label, _, _, _, *expected in mutations:
        if expected:
            assert errors[label] == expected[0], (label, errors[label])
    return [edit[0] for edit in mutations]


def check_writeback_guards(lines, config, program, name):
    first = {}
    release = release_error = None
    for index, line in enumerate(journal(lines)):
        fields = event_fields(line)
        if len(fields) < 2:
            continue
        event = 'BUS writeback' if fields[:2] == ['BUS', 'writeback'] and len(fields) > 2 else fields[0]
        if event in ('CACHE_STORE', 'WRITEBACK_REQUEST', 'WRITEBACK_RESPONSE', 'RESULT', 'PHYSICAL_RESULT', 'BUS writeback'):
            first.setdefault(event, (index, fields))
        elif event == 'REQUEST' and release is None and release_error is None:
            try:
                if fields[6] == '2':
                    release = index
            except IndexError as error:
                release_error = error
        elif event == 'ACCESS_PRIVILEGE' and release is not None:
            first.setdefault('releasePrivilege', (index, fields))
    mutations = []
    for event, label, field, mask in (
            ('CACHE_STORE', 'cachedStoreData', 2, 1), ('CACHE_STORE', 'cachedStoreTag', 3, 1),
            ('CACHE_STORE', 'missingCachedStore', None, 0),
            ('WRITEBACK_REQUEST', 'writebackData', 2, None),
            ('WRITEBACK_REQUEST', 'writebackPrivilege', 5, 1),
            ('WRITEBACK_RESPONSE', 'writebackTag', 2, 1),
            ('WRITEBACK_RESPONSE', 'missingWritebackReply', None, 0),
            ('RESULT', 'coherentResult', 2, 1), ('PHYSICAL_RESULT', 'physicalResult', 2, 1),
            ('BUS writeback', 'writebackStrobes', 5, 1)):
        if event not in first:
            continue
        index, fields = first[event]
        if mask is None:
            dirty = int(fields[3], 16)
            mask = 1 << (8 * ((dirty & -dirty).bit_length() - 1))
        mutations.append((label, index, field, mask))
    if release_error is not None:
        raise release_error
    if release is not None:
        if 'releasePrivilege' not in first:
            raise StopIteration
        privilege = first['releasePrivilege'][0]
        mutations.append(('releasePrivilege', privilege, 1, 1, 'Accepted access privilege differs from architectural context'))
    return check_event_guards(lines, config, program, name, mutations)


def check_access_privileges(lines, modes, requests, privileges, required):
    expected = iter(privilege != 0 for request, privilege in zip(requests, privileges) if request[0] != 'fetch')
    mode, demand, retired, pending = 3, 3, 0, None
    for line in lines:
        fields = line.split()
        if fields[:1] == ['ARCH_REQUEST']:
            demand = mode
        elif fields[:1] == ['REQUEST']:
            assert pending is None or not required, 'Missing accepted access privilege'
            pending = demand != 0 if fields[1] == 'fetch' else next(expected)
        elif fields[:1] == ['ACCESS_PRIVILEGE']:
            assert pending is not None and int(fields[1], 16) == pending, 'Accepted access privilege differs from architectural context'
            pending = None
        elif fields[:1] == ['TRACE']:
            retired += 1
            mode = modes[retired]
    assert pending is None or not required, 'Missing final accepted access privilege'
    assert not required or next(expected, None) is None, 'Missing architectural data request privilege'


def translation_maintenance(trace):
    instruction = trace[2]
    funct3, address = (instruction >> 12) & 7, instruction >> 20
    write = instruction & 127 == 0x73 and funct3 in (1, 2, 3, 5, 6, 7) and (funct3 & 3 == 1 or (instruction >> 15) & 31)
    return not trace[7] and (instruction & 0xfe007fff in (0x12000073, 0x16000073, 0x22000073, 0x62000073, 0x26000073, 0x66000073) or write and
        (address in (0x180, 0x280, 0x680) or 0x3a0 <= address <= 0x3ae or 0x3b0 <= address <= 0x3ef))



def maintain_translation_history(trace, config, model, history):
    if not translation_maintenance(trace):
        return False
    if config.get('enableHypervisorMode'):
        history.clear()
        return True
    instruction = trace[2]
    cached = any(config.get(key) for key in ('tlbEntries', 'iTlbEntries', 'dTlbEntries'))
    precise = cached and any(config.get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries'))
    if instruction & 0xfe007fff in (0x12000073, 0x16000073) and precise:
        rs1, rs2 = instruction >> 15 & 31, instruction >> 20 & 31
        address, asid = model.registers[rs1], model.registers[rs2] & ((1 << config.get('asidBits', 0)) - 1)
        width = 48 if model.csrs[0x180] >> 60 == 9 else 39
        canonical = address == (signed(address, width) & MASK)
        def discard(entry):
            satp, vpn, bits, reads, port = entry
            global_page = any(data & 32 for _, data, _ in reads)
            return (not rs1 or canonical and address >> bits == vpn) and (not rs2 or
                not global_page and satp >> 44 & ((1 << config.get('asidBits', 0)) - 1) == asid)
        history[:] = [entry for entry in history if not discard(entry)]
    elif instruction >> 20 == 0x180 and config.get('asidBits') and config.get('tlbEntries'):
        pass
    else:
        history.clear()
    return True


def permitted_table_read(config, model, address):
    if address & 7 or address < 0 or address + 8 > (1 << model._pa_bits):
        return False
    if not any(base <= address and address + 8 <= end and r_read and not r_dev
               for base, end, r_read, _, _, r_dev, _, _ in model._regions):
        return False
    configs, addrs = model.pmp_snapshot()
    return pmp_allowed(configs, addrs, address, 8, 'read', model._pa_bits, 1)


def hypervisor_context(fields, config):
    if not config.get('enableHypervisorMode'):
        return ()
    offset = 10 + bool(config.get('enableZicbom')) + bool(config.get('enableSvpbmt'))
    assert len(fields) == offset + 7, 'Missing H translation request context'
    return tuple(int(value, 16) for value in fields[offset:])


def guest_fault_context(fields, config):
    return tuple(int(value, 16) for value in fields[5 + bool(config.get('enableSvpbmt')):]) if config.get('enableHypervisorMode') else ()


def check_guest_translation_result(walk, result, config, model, history):
    guest, vsatp, hgatp, vs_sum, vs_mxr, vs_pbmte, execute_read = walk['hcontext']
    paged = walk['privilege'] != 3 and (vsatp if guest else walk['satp']) >> 60 in (8, 9) or guest and hgatp >> 60 in (8, 9)
    key = (walk['satp'], guest, vsatp, hgatp)
    if walk['reads'] or not paged:
        cached = ()
        candidates = (None,)
    else:
        has_tlb = config.get('tlbEntries')
        addr = walk['address']
        port = walk['port']
        cached = [entry for entry in walk.get('acceptedHistory', history) if entry['key'] == key and
                  addr >> entry['bits'] == entry['vpn'] and (has_tlb or entry['port'] == port)]
        candidates = cached or (None,)
    matches = bool(walk.get('cancelled'))
    for candidate in candidates:
        reads, leaves = iter(walk['reads']), {}
        def leaf(phase, pte, level): leaves[phase] = (pte, level)
        def read_pte(address, memory_type=0):
            if memory_type == 2:
                raise Fault(5, address)
            entry = next(reads, None)
            if entry is None:
                if result is None or walk.get('cancelled'):
                    raise StopIteration
                assert not permitted_table_read(config, model, address), 'Permitted guest PTE omitted physical service'
                raise Fault(5, address)
            assert entry[0] == address, 'Guest PTE address differs from independent walk'
            if entry[2]:
                raise Fault(5, address)
            return entry[1]
        options = dict(svpbmt=config.get('enableSvpbmt', False), svnapot=config.get('enableSvnapot', False))
        expected, fault, cause, memory_type, guest_value, implicit_read = walk['address'], False, 0, 0, 0, False
        kind = 'execute' if execute_read else walk['kind']
        def cached_leaf(phase, address, privilege, status, is_guest, pbmte):
            pte, level = candidate['leaves'][phase]
            mode = (hgatp if is_guest else vsatp if guest else walk['satp']) >> 60
            nodes = iter([1] * (mode - 6 - level) + [pte])
            return page_walk(address, kind, privilege, mode << 60, status, lambda _: next(nodes),
                             guest=is_guest, pbmte=pbmte, **options)
        try:
            if candidate is not None:
                root = vsatp if guest else walk['satp']
                gpa = cached_leaf('vs', walk['address'], walk['privilege'],
                    (vs_sum << 18) | ((bool(walk['status'] & (1 << 19)) or vs_mxr) << 19) if guest else walk['status'],
                    False, bool(walk.get('pbmte')) and (not guest or bool(vs_pbmte))) if root >> 60 else walk['address']
                try:
                    expected = cached_leaf('g', gpa, 0, walk['status'] & (1 << 19), True, bool(walk.get('pbmte'))) if guest and hgatp >> 60 else gpa
                except Fault as error:
                    raise Fault(error.cause, walk['address'], guest_value=gpa >> 2 if error.cause in (20, 21, 23) else 0) from None
                memory_type = (candidate['leaves'].get('vs', (0,))[0] >> 61 & 3) or (candidate['leaves'].get('g', (0,))[0] >> 61 & 3)
            elif guest:
                expected, memory_type = two_stage_walk(walk['address'], kind, walk['privilege'], vsatp, hgatp, walk['status'],
                    (vs_sum << 18) | (vs_mxr << 19), read_pte, pbmte=bool(walk.get('pbmte')), vs_pbmte=bool(vs_pbmte), leaf=leaf, **options)
            else:
                expected = page_walk(walk['address'], kind, walk['privilege'], walk['satp'], walk['status'], read_pte,
                    pbmte=bool(walk.get('pbmte')), leaf=lambda pte, level: leaf('vs', pte, level), **options)
                memory_type = leaves.get('vs', (0,))[0] >> 61 & 3
        except StopIteration:
            continue
        except Fault as error:
            fault, cause, guest_value, implicit_read = True, error.cause, error.guest_value, error.implicit_read
        if candidate is None:
            assert next(reads, None) is None, 'Unexpected guest PTE service after walk termination'
        wanted = (expected, fault, cause) + ((memory_type,) if config.get('enableSvpbmt') else ()) + (guest_value, int(implicit_read))
        matches |= result == wanted
        admitted = config.get('tlbEntries') or config.get('iTlbEntries' if walk['port'] == 0 else 'dTlbEntries') or walk['port'] == 1 and atomic_translation_entries(config) and walk.get('atomic')
        if admitted and candidate is None and paged and not fault and not (walk.get('stale') or walk.get('cancelled')):
            bits = min(16 if pte >> 63 else 12 + 9 * level for phase, (pte, level) in leaves.items() if phase != 'implicit')
            entry = dict(key=key, vpn=walk['address'] >> bits, bits=bits,
                         reads=tuple(walk['reads']), leaves=leaves, port=walk['port'])
            if entry not in history:
                history.append(entry)
    assert result is None or matches, 'Guest translation result lacks matching ownership, permissions or fault metadata'
    return paged and not walk['reads'] and bool(cached)


def check_translation_result(walk, result, config, model, history):
    if config.get('enableHypervisorMode'):
        return check_guest_translation_result(walk, result, config, model, history)
    def read_pte(address, reads):
        entry = next(reads, None)
        if entry is None:
            if walk.get('cancelled') or result is None:
                raise StopIteration
            assert not permitted_table_read(config, model, address), 'Permitted PTE omitted physical service'
            raise Fault(5, address)
        cached_napot = not walk['reads'] and config.get('enableSvnapot') and candidate[-1][1] >> 63
        assert entry[0] == address or cached_napot and entry == candidate[-1] and entry[0] >> 7 == address >> 7, 'PTE address differs from independent walk'
        if entry[2]:
            raise Fault(5, address)
        return entry[1]
    paged = walk['privilege'] != 3 and walk['satp'] >> 60 in (8, 9)
    if walk['reads'] or not paged:
        cached = ()
        candidates = ((walk['satp'], walk['reads']),)
    else:
        asid_mask = (1 << config.get('asidBits', 0)) - 1
        has_tlb = config.get('tlbEntries')
        addr = walk['address']
        port = walk['port']
        walk_satp = walk['satp']
        cached = [(satp, reads) for satp, vpn, bits, reads, entry_port in walk.get('acceptedHistory', history)
                  if satp >> 60 == walk_satp >> 60 and addr >> bits == vpn and (has_tlb or entry_port == port) and
                  ((satp >> 44 & asid_mask == walk_satp >> 44 & asid_mask or any(data & 32 for _, data, _ in reads))
                   if asid_mask else satp == walk_satp)]
        candidates = cached or ((walk_satp, ()),)
    matches = bool(walk.get('cancelled'))
    for origin_satp, candidate in candidates:
        reads = iter(candidate)
        expected, fault, cause = walk['address'], False, 0
        try:
            expected = page_walk(walk['address'], walk['kind'], walk['privilege'], origin_satp, walk['status'], lambda address: read_pte(address, reads),
                                 svpbmt=config.get('enableSvpbmt', False), pbmte=bool(walk.get('pbmte')),
                                 svnapot=config.get('enableSvnapot', False))
        except StopIteration:
            continue
        except Fault as error:
            fault, cause = True, error.cause
        memory_type = (candidate[-1][1] >> 61) & 3 if paged and candidate and not fault else 0
        expected_result = (expected, fault, cause) + ((memory_type,) if config.get('enableSvpbmt') else ())
        matches |= result == expected_result and next(reads, None) is None
        admitted = config.get('tlbEntries') or config.get('iTlbEntries' if walk['port'] == 0 else 'dTlbEntries') or walk['port'] == 1 and atomic_translation_entries(config) and walk.get('atomic', False)
        if admitted and paged and walk['reads'] and not fault and not (walk.get('stale') or walk.get('cancelled')):
            bits = 16 if walk['reads'][-1][1] >> 63 else 12 + 9 * ((walk['satp'] >> 60) - 5 - len(walk['reads']))
            entry = walk['satp'], walk['address'] >> bits, bits, tuple(walk['reads']), walk['port']
            if entry not in history:
                history.append(entry)
    assert result is None or matches, 'Translation result lacks a matching walk or authorized cached leaf'
    return paged and not walk['reads'] and bool(cached)


def check_core_translations(lines, config, program, expected_requests):
    model, walks, request, architectural = Model(config, program.memory, program.faults), [None, None], None, []
    memory_types = [0, 0]
    walker = None
    history = []
    parents = {}
    for line in lines:
        fields = line.split()
        if fields[:1] == ['LSU_REQUEST'] and atomic_translation_entries(config):
            parents[int(fields[1], 16)] = (int(fields[5], 16), int(fields[4], 16))
        elif fields[:1] == ['LSU_RESPONSE'] and atomic_translation_entries(config):
            del parents[int(fields[1], 16)]
        elif fields[:1] == ['TRANSLATE_REQUEST']:
            port, address, privilege, fetch, write, satp, sum_enabled, mxr, atomic = (int(value, 16) for value in fields[1:10])
            management = int(fields[10], 16) if config.get('enableZicbom') else 0
            pbmte = int(fields[10 + bool(config.get('enableZicbom'))], 16) if config.get('enableSvpbmt') else 0
            assert pbmte == bool(config.get('enableSvpbmt') and model.csrs[0x30a] >> 62 & 1), 'Translation PBMTE differs from architectural control'
            assert port in (0, 1) and walks[port] is None, 'Overlapping Core translation port'
            assert port != 0 or not atomic, 'Instruction translation is atomic'
            if port == 1 and atomic_translation_entries(config):
                candidates = [raw for virtual, raw in parents.values() if virtual == address]
                assert candidates and all(bool(atomic) == (raw & 127 == 47) for raw in candidates), 'Translation atomic class differs from live parent'
            walks[port] = dict(port=port, address=address, privilege=privilege, kind='management' if management else 'fetch' if fetch else 'write' if write else 'read',
                        satp=satp, status=(sum_enabled << 18) | (mxr << 19), pbmte=pbmte, atomic=atomic, hcontext=hypervisor_context(fields, config), reads=[], acceptedHistory=tuple(history))
        elif fields[:1] == ['ARCH_CANCEL'] and walks[0]:
            walks[0]['cancelled'] = True
        elif fields[:1] == ['WALK_REQUEST']:
            address, tag, port = (int(value, 16) for value in fields[1:])
            assert port in (0, 1) and walks[port] and request is None and walker in (None, port), 'Unowned Core page-table request'
            assert permitted_table_read(config, model, address), 'Core page walk escaped S-mode physical protection'
            request, walker = (address, tag, port), port
        elif fields[:1] == ['WALK_RESPONSE']:
            data, fault, tag = (int(value, 16) for value in fields[1:])
            assert request and tag == request[1], 'Core page-table response identity'
            expected = sum(model.memory.get(request[0] + byte, 0) << (8 * byte) for byte in range(8))
            assert fault == (request[0] <= program.faults.get('read', -1) < request[0] + 8) and (fault or data == expected), 'Core PTE response differs from independent memory'
            walk = walks[request[2]]
            walk['reads'].append((request[0], data, bool(fault)))
            check_translation_result(walk, None, config, model, history)
            request = None
        elif fields[:1] == ['TRANSLATE_RESPONSE']:
            port, physical, fault, cause = (int(value, 16) for value in fields[1:5])
            assert port in (0, 1) and walks[port] and (request is None or request[2] != port), 'Unowned Core translation response'
            walk = walks[port]
            result = (physical, fault, cause) + ((int(fields[5], 16),) if config.get('enableSvpbmt') else ()) + guest_fault_context(fields, config)
            check_translation_result(walk, result, config, model, history)
            memory_types[port] = int(fields[5], 16) if config.get('enableSvpbmt') else 0
            walks[port] = None
            if walker == port:
                walker = None
        elif fields[:1] == ['ARCH_DATA_REQUEST']:
            if config.get('enableSvpbmt'):
                assert int(fields[8], 16) == memory_types[1], 'LSU lost its independently checked leaf type'
            architectural.append((fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)))
        elif fields[:1] == ['IRQ']:
            model.set_interrupts(int(fields[1], 16))
        elif fields[:1] == ['TRACE']:
            if maintain_translation_history(tuple(int(v, 16) for v in fields[1:]), config, model, history):
                for walk in walks:
                    if walk:
                        walk['stale'] = True
            (model.interrupt if int(fields[9], 16) >> 63 else model.step)()
    assert architectural == [event for event in expected_requests if event[0] != 'fetch'], 'Core LSU physical requests differ from architectural translation'


def check_pipeline_events(lines, config, program):
    groups, forward, recoveries = {}, {}, []
    retirement_tags = {int(fields[1], 16): int(fields[2], 16) for line in lines if (fields := line.split())[:1] == ['FETCH_RETIRE']}
    for index, line in enumerate(lines):
        fields = line.split()
        if fields[:1] == ['ISSUE_GROUP']:
            hart, cycle, pc, instruction, count = (int(value, 16 if column in (2, 3) else 10) for column, value in enumerate(fields[1:]))
            assert hart == 0 and 0 < count <= config['issueWidth']
            assert instruction == sum(program.memory.get(pc + byte, 0) << (8 * byte) for byte in range(2 if config.get('enableC') and program.memory.get(pc, 0) & 3 != 3 else 4)), 'Issue group head differs from instruction memory'
            lane_pc = pc
            for lane in range(count):
                groups.setdefault(lane_pc, []).append(count)
                forward.setdefault(lane_pc, []).append(count - lane)
                lane_pc += 2 if config.get('enableC') and program.memory.get(lane_pc, 0) & 3 != 3 else 4
        elif fields[:1] == ['RECOVERY']:
            hart, cycle, pc, tag, target = (int(value, 16 if column >= 2 else 10) for column, value in enumerate(fields[1:]))
            if hasattr(program, 'pipeline_recovery'):
                targets = program.pipeline_recovery | {program.stop: [program.stop]}
                assert hart == 0 and pc in targets and target in targets[pc], 'Early recovery resolved the wrong branch or target'
                later = [tuple(int(value, 16) for value in record.split()[1:]) for record in lines[index + 1:] if record.startswith('TRACE ')]
                assert any(record[1] == pc and retirement_tags[record[0]] == tag and not record[7] or record[1] == getattr(program, 'recovery_fault_pc', None) and record[7] and record[8] == 5 for record in later), 'Recovery preceded neither its branch occurrence retirement nor its older memory fault'
                if pc != program.stop:
                    recoveries.append(pc)
        elif fields[:1] == ['RETIRE_REDIRECT'] and hasattr(program, 'pipeline_recovery'):
            hart, pc, trap = (int(value, 16) for value in fields[1:])
            assert hart == 0 and (trap or pc not in program.pipeline_recovery), 'Resolved branch redirected again at retirement'
    for pc, maximum in getattr(program, 'pipeline_groups', {}).items():
        assert pc in forward and max(forward[pc]) <= maximum, 'Memory group crossed a dependency'
        if config['iCacheBytes']:
            observed = max(forward[pc] if maximum == 1 else groups[pc])
            target_width = min(maximum, config['issueWidth'])
            if maximum > 1 and getattr(program, 'expected_registers', {}).get(23) == 1:
                assert observed >= min(2, target_width), 'Memory operation did not issue with independent ALU followers'
            else:
                assert observed == target_width, 'Memory operation did not issue with independent ALU followers'
    if hasattr(program, 'pipeline_recovery') and config['iCacheBytes']:
        if not hasattr(program, 'recovery_fault_pc') or config['issueWidth'] > 2:
            assert recoveries, 'No early control recovery was observed'
    if hasattr(program, 'recovery_counts') and not config.get('branchPredictorEntries'):
        expected = Counter({pc: counts[bool(config.get('enableBranchPrediction'))] for pc, counts in program.recovery_counts.items()})
        assert Counter(recoveries) == expected, 'Recovery counts differ from the configured prediction policy'
    window = {}
    if hasattr(program, 'branch_window'):
        work = [tuple(map(int, fields[1:])) for line in lines if (fields := line.split())[:1] == ['WORK_CYCLE']]
        assert [sample[:2] for sample in work] == [(0, 0), (0, 1)] and work[1][2] > work[0][2], 'Invalid branch measurement window'
        window['workCycles'] = work[1][2] - work[0][2]
    return dict(groupWidths={str(pc): max(counts) for pc, counts in groups.items() if pc in getattr(program, 'pipeline_groups', {})},
                earlyRecoveries=len(recoveries), **window)


def _strip_source_prefix(line):
    if not line.startswith('SOURCE '):
        return line
    parts = line.split(None, 4)
    if len(parts) >= 4 and parts[2] == 'TAG':
        return parts[4] if len(parts) > 4 else ''
    return ' '.join(parts[2:])


def _compare_schedule(task):
    binary, directory, config, transport, name, program, seed, image_path, image_hash, ref = task
    base = int(config['resetVector'])
    log = directory / f'{name}-{seed}.log'
    command = [binary, f'+IMAGE={image_path}', f'+BASE={base:x}',
               f'+STOP={program.stop:x}', f'+SEED={seed}']
    command.extend(f'+FAULT_{kind.upper()}={address:x}' for kind, address in program.faults.items())
    command += [f'+{key.upper()}={getattr(program, key, 0)}' for key in ('exclusive_failures', 'interference')]
    if hasattr(program, 'data_cache') and 'work' in program.data_cache:
        command += [f'+WORK_{key.upper()}={program.data_cache["work"][key]:x}' for key in ('begin', 'end')]
    if hasattr(program, 'branch_window'):
        command += [f'+WORK_{key.upper()}={program.branch_window[key]:x}' for key in ('begin', 'end')]
    if getattr(program, 'load_window', False):
        command.append('+REORDER_READS=1')
    if name == 'load_cancel':
        command.append('+FIXED_READ_DELAY=128')
    if hasattr(program, 'pipeline_groups') or hasattr(program, 'pipeline_recovery'):
        command.append('+PIPELINE_EVENTS')
    if hasattr(program, 'interrupts'):
        command.extend(f'+IRQ_{key.upper()}={value:x}' if key == 'target' else f'+IRQ_{key.upper()}={value}'
                       for key, value in program.interrupts.items())
    sim_started = monotonic()
    run(command, log)
    sim_finished = monotonic()
    raw_lines = log.read_text().splitlines()
    lines = [_strip_source_prefix(line) for line in raw_lines]
    assert 'PASS' in lines, f'{name}: simulation did not complete'
    if hasattr(program, 'interrupts') or config.get('enableCounters'):
        model = Model(config, program.memory, program.faults)
        expected, expected_atomics, causes, deferred, expected_modes = [], [], [], None, [3]
        def advance():
            first = len(model.requests)
            record = model.step()
            expected_modes.append(getattr(model, 'privilege', 3))
            if any(event[0] == 'atomic' for event in model.requests[first:]):
                expected_atomics.append((model.atomic_operation, int(model.sc_eligible)))
            return record
        group, accepted_memory, time_value, previous_tick = None, [], 0, False
        request_event = 'ARCH_DATA_REQUEST' if fragmented_accesses(config) or config.get('virtualAddressBits') in (39, 48) or transport == 'axi' and config.get('dCacheBytes') else 'REQUEST'
        for line in lines:
            fields = line.split()
            if not fields:
                continue
            k0 = fields[0]
            if k0 == 'CYCLE' and config.get('enableCounters'):
                cycle, tick = int(fields[1]), int(fields[2], 16)
                assert tick == 1, 'Directed counter timebase must tick every cycle'
                time_value = (time_value + int(previous_tick)) & MASK
                previous_tick = bool(tick)
                model.begin_cycle(cycle, time_value)
            elif k0 == 'IRQ':
                model.set_interrupts(int(fields[1], 16))
            elif k0 == request_event and fields[1] != 'fetch':
                assert config.get('enableCounters') or len(accepted_memory) < config.get('loadQueueEntries', 1), 'Second accepted memory operation before retirement'
                accepted_memory.append((fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)))
            elif k0 == 'FETCH_RETIRE':
                group = retirement_group(fields, config['issueWidth'])
            elif k0 == 'TRACE':
                observed = tuple(int(v, 16) for v in fields[1:])
                pending = model.interrupt_cause()
                first = len(model.requests)
                record = model.interrupt() if observed[8] >> 63 else advance()
                owned_events = [event for event in model.requests[first:] if event[0] != 'fetch']
                owned = bool(owned_events) and owned_events == accepted_memory[:len(owned_events)]
                if owned:
                    del accepted_memory[:len(owned_events)]
                model.observe_retirement(record)
                if observed[8] >> 63:
                    expected_modes.append(getattr(model, 'privilege', 3))
                if pending and not record[8] >> 63 and not record[7]:
                    deferred = defer_interrupt(record, group, deferred, owned, config.get('loadQueueEntries', 1), bool(accepted_memory))
                else:
                    deferred = None
                if record[8] >> 63:
                    causes.append(record[8] & 63)
                expected.append(record)
        assert not accepted_memory, 'Accepted memory operation lacks retirement'
        assert not config.get('enableCounters') or model.counter_cycle >= 0, 'Missing counter cycle observations'
        if hasattr(program, 'interrupts'):
            wanted_causes = [bit for index, bit in ((2, 11), (0, 3), (1, 7)) if program.interrupts['mask'] & (1 << index)]
            assert causes == wanted_causes, f'{name}: interrupt delivery or priority {causes} != {wanted_causes}'
            start = next((i for i, line in enumerate(lines) if line.startswith('IRQ_START ')), None)
            assert start is not None, f'{name}: stimulus never activated'
            if program.interrupts['mode'] == 7:
                assert any(line.startswith('TRACE ') and int(line.split()[2], 16) == program.interrupts['target']
                           and int(line.split()[8], 16) == 0 for line in lines[:start]), f'{name}: target did not retire before interrupt assertion'
        model_registers = model.registers
        model_bus = model.bus
        model_requests = model.requests
        model_request_privileges = model.request_privileges
        model_local_fetch_faults = model.local_fetch_faults
    else:
        expected, expected_atomics, expected_modes, model_registers, model_bus, model_requests, model_request_privileges, model_local_fetch_faults = ref
    actual = [tuple(int(v, 16) for v in line.split()[1:]) for line in lines if line.startswith('TRACE ')]
    bus = [(v[1], int(v[2], 16), int(v[3]), int(v[4], 16))
           for line in lines if line.startswith('BUS ') for v in [line.split()]]
    assert len(actual) == len(expected), f'{name}: trace length {len(actual)} != {len(expected)}'
    if hasattr(program, 'floating_memory'):
        accesses = [record for record in actual if record[2] & 127 in (7, 0x27)]
        assert tuple(sum(record[7] == fault for record in accesses) for fault in (0, 1)) == program.floating_memory, 'Floating translation did not exercise its memory and fault contracts'
    for index, (observed, wanted) in enumerate(zip(actual, expected)):
        assert observed == wanted, f'{name} trace {index}:\nactual {observed}\nexpected {wanted}'
    assert all(any(record[1:3] == (pc, instruction) and bool(record[7]) == fault for record in actual)
               for pc, instruction, fault in getattr(program, 'required_memory', [])), 'Required memory target did not execute'
    assert all(model_registers[register] == value for register, value in getattr(program, 'expected_registers', {}).items()), 'Directed program register result'
    for pc, raw in getattr(program, 'required_traps', []):
        assert any(record[1:3] == (pc, raw) and record[7:] == (1, 2, raw) for record in actual), 'Required precise illegal instruction trap missing'
    if hasattr(program, 'cancelled_value'):
        pc, raw, target = program.cancelled_value
        fetched_wrong = False
        wrong_carry = None
        for line in lines:
            if line.startswith('ARCH_CANCEL '):
                wrong_carry = None
            elif line.startswith('ARCH_FETCH '):
                parts = line.split()
                f_pc, f_fault, f_raw = int(parts[1], 16), int(parts[2], 16), int(parts[3], 16)
                if not f_fault:
                    if f_pc == pc and f_raw == raw:
                        fetched_wrong = True
                    elif len(parts) > 6 and parts[5] != 'LEN' and parts[6] != 'LEN':
                        f_cnt = int(parts[5], 16)
                        for lane, word in enumerate(int(v, 16) for v in parts[6:6 + f_cnt - 1]):
                            if f_pc + 4 * (lane + 1) == pc and word == raw:
                                fetched_wrong = True
            elif line.startswith('ARCH_UNPACK '):
                parts = line.split()
                u_pc, u_fault, u_tag, u_cnt, u_parcel, u_carry = (int(v, 16) for v in parts[1:7])
                items, wrong_carry, _ = unpack_wide_c(u_pc, u_fault, u_tag, u_cnt, u_parcel, wrong_carry if u_carry else None)
                if any(not it_fault and it_pc == pc and it_word == raw for it_pc, it_word, _, _, it_fault in items):
                    fetched_wrong = True
        assert fetched_wrong, 'Wrong-path half value was not fetched'
        assert any(line.startswith('ARCH_CANCEL ') and int(line.split()[-1], 16) == target for line in lines) and not any(record[1] == pc for record in actual), 'Wrong-path half value was not cancelled'
    pipeline_events = check_pipeline_events(lines, config, program) if hasattr(program, 'pipeline_groups') or hasattr(program, 'pipeline_recovery') else None
    data_bus = [event for event in bus if event[0] != 'fetch']
    expected_bus = [event for event in model_bus if event[0] != 'fetch']
    cache_report = None
    translation_report = None
    shared_report = None
    fragment_guards = []
    reservation_guards = []
    has_line_beat = False
    line_protection = False
    if config.get('virtualAddressBits') in (39, 48) and transport == 'memory':
        check_core_translations(lines, config, program, model_requests)
    elif transport == 'axi' and (fragmented_accesses(config) or config.get('virtualAddressBits') in (39, 48) or config.get('dCacheBytes') or any(event[0] == 'atomic' for event in model_requests) or config.get('enableBurstRefill') or name in ('fence_ordering', 'synchronization')):
        checked = check_multicore(raw_lines, config, program, name, atomic_metadata=True)
        if seed == 1 and any('ATOMIC_ACCEPT ' in line for line in raw_lines):
            reservation_guards = check_event_guards(raw_lines, config, program, name, [('atomicParentFault', next(i for i, line in enumerate(raw_lines) if event_fields(line)[:1] == ['ATOMIC_ACCEPT']), 5, 1, 'Invalid accepted atomic instruction')])
        if name in ('exceptions', 'narrow_memory', 'atomic_denied') and atomic_translation_entries(config):
            access_kind = {'exceptions': 'write', 'narrow_memory': 'read', 'atomic_denied': 'atomic'}[name]
            accesses = {}
            for index, line in enumerate(raw_lines):
                fields = event_fields(line)
                if fields[:1] == ['LSU_REQUEST']:
                    accesses[tuple(int(v, 16) for v in fields[1:4])] = {3: 'read', 7: 'read', 35: 'write', 39: 'write', 47: 'atomic'}.get(int(fields[4], 16) & 127)
                elif fields[:1] == ['LSU_RESPONSE'] and int(fields[4], 16) and int(fields[5], 16) in (5, 7) and accesses.get(tuple(int(v, 16) for v in fields[1:4])) == access_kind:
                    break
            else:
                raise AssertionError('Missing locally rejected access class')
            checked['translation']['rejectionGuards'] = check_event_guards(raw_lines, config, program, name, [('missing' + access_kind.capitalize() + 'Response', index, None, 0, 'Retirement preceded its LSU completion')])
        if name == 'sv39_atomic' and atomic_translation_entries(config):
            assert checked['translation'].get('hits'), 'Atomic translation context was not exercised'
            index = next(i for i, line in enumerate(raw_lines) if (fields := event_fields(line))[:2] == ['TRANSLATE_REQUEST', '1'] and int(fields[9], 16) and int(fields[3], 16) != 3)
            parent_index = next(i for i, line in enumerate(raw_lines) if (fields := line.split())[:1] == ['LSU_REQUEST'] and int(fields[4], 16) & 127 == 47)
            checked['translation']['atomicClassGuards'] = check_event_guards(raw_lines, config, program, name, [('translationAtomic', index, 9, 1, 'Translation atomic class differs from live parent'), ('translationParent', parent_index, 4, 16, 'LSU parent lacks a unique live fetch occurrence')])
        if getattr(program, 'fragmented_floating', False):
            mutations, records = [], list(map(event_fields, raw_lines))
            controls = [('floatingPayload', 7, config['floatingPointBits'] - 1), ('floatingStatus', 8, 0), ('floatingFlags', 9, 0)]
            if 14 in program.expected_registers: controls += [('floatingLoadStatus', 14, 0), ('floatingLoadFlags', 15, 0)]
            for label, register, bit in controls:
                index = next(i for i, record in reversed(list(enumerate(records))) if record and record[0] == 'TRACE' and int(record[5], 16) == register)
                wanted = tuple(int(value, 16) for value in records[index][1:])
                wrong = (*wanted[:6], wanted[6] ^ (1 << bit), *wanted[7:])
                mutations.append((label, index, 7, 1 << bit, f'{name} hart 0:\nactual {wrong}\nexpected {wanted}'))
            for event, label, field, error in (('ARCH_DATA_REQUEST', 'splitRefill', 7, 'Split child enlarged refill'), ('CACHE_SAMPLE', 'splitSample', 2, 'Cache sample differs from independent shared memory'), ('CACHE_STORE', 'splitStore', 2, 'Physical data service lacks unique LSU or page-table owner')):
                target = getattr(program, 'data_cache', {}).get('addresses', (base + 0x103f,))[0]
                index = next((i for i, record in enumerate(records) if record and record[0] == event and int(record[2 if event == 'ARCH_DATA_REQUEST' else 1], 16) == target), None)
                if index is not None: mutations.append((label, index, field, 3 if event == 'ARCH_DATA_REQUEST' else 1, error))
            fragment_guards = check_event_guards(raw_lines, config, program, name, mutations)
        has_line_beat = any('LINE_BEAT ' in line for line in lines)
        if config.get('enableBurstRefill') and name == 'pmp_fetch':
            fault_trace = next(tuple(int(value, 16) for value in line.split()[1:]) for line in lines
                               if line.startswith('TRACE ') and int(line.split()[9], 16) == 1)
            index = next(index for index, line in enumerate(lines) if line.startswith('ARCH_REQUEST ') and int(line.split()[1], 16) == fault_trace[1])
            tag = int(lines[index].split()[2], 16)
            forged = [*lines[:index + 1], f'REQUEST fetch {fault_trace[1] & ~63:x} 64 0 {tag:x}', *lines[index + 1:]]
            try:
                check_multicore(forged, config, program, name, atomic_metadata=True)
            except AssertionError as error:
                assert str(error) == 'Line escaped whole-range PMP authorization', 'Protection control failed for a different reason'
                line_protection = True
            else:
                raise AssertionError('Line oracle accepted an unauthorized range')
        cache_report = checked.get('dataCache')
        translation_report = checked.get('translation')
        if name == 'pbmt_io_integer_stream':
            assert translation_report.get('ioBusyWaits', 0), 'IO translation never waited for older backend work'
        if name in ('pbmt_io_fetch_success', 'pbmt_io_fetch_fault'):
            assert translation_report.get('ioLoadWaits', 0), 'IO translation never waited for its older load'
        shared_report = checked.get('sharedCache')
        if name == 'sv39_reuse':
            assert translation_report['pteReads'] == (3 if config.get('tlbEntries') else 99), 'Repeated page walk count'
        if hasattr(program, 'translation_accesses') and (not config.get('asidBits') or config.get('tlbEntries', 0) in (0, 4)):
            expected_reads = 15 if config.get('asidBits') and config.get('tlbEntries') == 4 else 3 * program.translation_accesses
            assert translation_report['pteReads'] == expected_reads, 'ASID retention, zero-register selectors and ignored high bits'
    else:
        assert data_bus == expected_bus, f'{name}: unexpected data accesses\nactual {data_bus}\nexpected {expected_bus}'
    if hasattr(program, 'required_atomics'):
        assert sum(line.split()[:2] == ['REQUEST', 'atomic'] for line in lines) == program.required_atomics, 'Required translated atomic requests were not exercised'
    if hasattr(program, 'required_fetch'):
        pc, instruction = program.required_fetch
        assert any(line.startswith(f'ARCH_FETCH {pc:016x} 0 {instruction:08x} ') for line in lines), 'Required translated compressed instruction was not fetched'
    if transport == 'memory':
        assert [tuple(int(value, 16) for value in line.split()[1:]) for line in lines if line.startswith('ATOMIC ')] == expected_atomics, 'Memory atomic metadata differs from independent instructions'
        requests = [(v[1], int(v[2], 16), int(v[3]), int(v[4], 16)) for line in lines
                    if line.startswith('REQUEST ') for v in [line.split()] if v[1] != 'fetch']
        if config.get('virtualAddressBits') not in (39, 48):
            assert requests == [r for r in model_requests if r[0] != 'fetch'], f'{name}: unexpected Core requests'
    if not config.get('dCacheBytes') and config.get('virtualAddressBits') not in (39, 48) and (config.get('enableUserMode') or any(line.startswith('ACCESS_PRIVILEGE ') for line in lines)):
        check_access_privileges(lines, expected_modes, model_requests, model_request_privileges, config.get('enableUserMode', False))
    fetches = check_fetches(lines, dict(config, fetchBeatBytes=8) if transport == 'memory' else config, program.faults, model_local_fetch_faults)
    if name == 'pipeline_redirect':
        fault = program.faults['fetch']
        assert any(line.startswith(f'FETCH {fault:016x} 2 ') for line in lines), 'Wrong-path fetch fault was not exercised'
    if name == 'pipeline_reuse':
        assert fetches['architecturalTagWraps'] > 0, 'Instruction identity wraparound was not exercised'
    local_coverage = [0] * 6
    local_pipeline_max, local_stalls = 0, 0
    for line in lines:
        if line.startswith('COVER '):
            observed_coverage = list(map(int, line.split()[1:]))
            if transport == 'memory' and config['iCacheBytes']:
                observed_coverage[5] = fetches['architecturalTagWraps']
            local_coverage = [a + b for a, b in zip(local_coverage, observed_coverage)]
        elif line.startswith('PIPELINE '):
            occupancy, stalls = map(int, line.split()[1:])
            local_pipeline_max = max(local_pipeline_max, occupancy)
            local_stalls += stalls
    elapsed = next(int(line.split()[1]) for line in lines if line.startswith('CYCLES '))
    issue_streak, retire_streak = next(tuple(map(int, line.split()[1:])) for line in lines if line.startswith('THROUGHPUT '))
    full_width = name in ('pipeline_integer_stream', 'pipeline_dependency_stream', *(['pipeline_dependency_chain'] if config.get('issueWidth', 1) == 1 else [])) and config.get('virtualAddressBits') not in (39, 48)
    full_width |= name == 'sv39_integer_stream' and bool(config.get('tlbEntries'))
    if full_width and config['iCacheBytes']:
        assert min(issue_streak, retire_streak) >= 64, f'{name}: native cached pipeline did not sustain the configured issue and retirement width'
    metric_config = config if transport == 'axi' else dict(config, fabricReadSlots=0)
    if transport == 'axi' and config.get('l2CacheBytes') and shared_report is None:
        shared_report = check_shared_cache(raw_lines, config)
    check_finished = monotonic()
    sim_s, check_s = sim_finished - sim_started, check_finished - sim_finished
    report = dict(test=name, seed=seed, events=len(actual), cycles=elapsed, performance=performance_metrics(lines, metric_config),
                  loadedMemoryHash=image_hash, retirementHash=hashlib.sha256(json.dumps(actual).encode()).hexdigest(),
                  busTransactions=len(bus), axiReadBeats=sum(line.startswith(('READ ', 'LINE_BEAT ')) for line in lines), fetches=fetches,
                  issueStreak=issue_streak, retireStreak=retire_streak,
                  **(dict(fragmentGuards=fragment_guards) if getattr(program, 'fragmented_floating', False) else {}),
                  reservationGuards=reservation_guards,
                  **(dict(pipeline=pipeline_events) if pipeline_events is not None else {}),
                  **(dict(translation=translation_report) if translation_report is not None else {}),
                  **(dict(sharedCache=shared_report) if shared_report is not None else {}),
                  **(dict(dataCache=cache_report) if cache_report is not None else {}),
                  seconds=sim_s + check_s, timing=dict(sim=sim_s, check=check_s, total=sim_s + check_s))
    return report, local_coverage, local_pipeline_max, local_stalls, has_line_beat, line_protection, str(log), len(expected)


def compare(binary, directory, config, transport='axi', selected=(), jobs=None):
    base = int(config['resetVector'])
    coverage = [0] * 6
    coverage_names = (('awBeforeW', 'wBeforeAw', 'awWithW', 'arStall', 'awStall', 'wStall') if transport == 'axi'
                      else ('overlap', 'instructionStall', 'dataStall', 'responseDelay', 'permissionReject', 'architecturalTagWrap' if config['iCacheBytes'] else 'tagWrap'))
    count = 0
    reports, burst_guards = [], []
    pipeline_max, dependency_stalls = 0, 0
    tasks, case_programs = [], {}
    for name, program in cases(base, config['pmpEntries'] != 0, config['enableInterrupts'], config.get('enableUserMode', False), local_interrupt_base(config), config.get('enableSupervisorMode', False), config.get('virtualAddressBits') in (39, 48), config.get('dCacheWriteback', False), config.get('enableC', False), config.get('floatingPointBits', 0) if config.get('floatingPointBits') or any(name.startswith('floating_') for name in selected) else None, scalar=config):
        if selected and name not in selected:
            continue
        image = directory / (name + '.hex')
        image_bytes = ('\n'.join(f'{program.memory.get(base + i, 0):02x}' for i in range(65536)) + '\n').encode()
        image.write_bytes(image_bytes)
        image_hash = hashlib.sha256(image_bytes).hexdigest()
        ref = None
        if not (hasattr(program, 'interrupts') or config.get('enableCounters')):
            model = Model(config, program.memory, program.faults)
            expected, expected_atomics, expected_modes = [], [], [3]
            for _ in range(2000):
                first = len(model.requests)
                record = model.step()
                expected_modes.append(getattr(model, 'privilege', 3))
                if any(event[0] == 'atomic' for event in model.requests[first:]):
                    expected_atomics.append((model.atomic_operation, int(model.sc_eligible)))
                expected.append(record)
                if not record[7] and record[1] == program.stop:
                    break
            else:
                raise AssertionError(f'{name}: reference program did not finish')
            if hasattr(program, 'translation'):
                assert all(model.registers[index] == value for index, value in program.translation.items()), 'Translation context did not select distinct physical data'
            ref = (expected, expected_atomics, expected_modes, model.registers, model.bus, model.requests, model.request_privileges, model.local_fetch_faults)
        case_programs[name] = program
        for seed in (1, 17, 2026):
            tasks.append((binary, directory, config, transport, name, program, seed, image.resolve(), image_hash, ref))
    assert tasks, 'No selected scalar program'
    workers = min(parallel_workers(jobs), len(tasks))
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            outcomes = list(executor.map(_compare_schedule, tasks))
    else:
        outcomes = [_compare_schedule(task) for task in tasks]
    line_beat_source = None
    line_protection_seen = False
    case_events = {}
    for report, local_coverage, local_max, local_stalls, has_line_beat, line_protection, log_path, expected_len in outcomes:
        reports.append(report)
        coverage = [a + b for a, b in zip(coverage, local_coverage)]
        pipeline_max = max(pipeline_max, local_max)
        dependency_stalls += local_stalls
        count += report['events']
        case_events[report['test']] = expected_len
        if has_line_beat and line_beat_source is None:
            line_beat_source = (report['test'], log_path)
        line_protection_seen |= line_protection
    for name in case_events:
        print(f'  {name}: {case_events[name]} events, three bus schedules', flush=True)
    if line_beat_source is not None:
        beat_name, beat_log = line_beat_source
        burst_guards = check_burst_guards(Path(beat_log).read_text().splitlines(), config, case_programs[beat_name], beat_name)
    if line_protection_seen and 'lineProtection' not in burst_guards:
        burst_guards.append('lineProtection')
    if not selected:
        assert all(coverage), f'{transport} coverage missing: {dict(zip(coverage_names, coverage))}'
        assert pipeline_max >= 2 and dependency_stalls, f'Pipeline coverage missing: {pipeline_max}, {dependency_stalls}'
    return dict(buildTiming=build_timing(directory / 'rtl', directory), events=count, cases=reports, lineOracleGuards=burst_guards,
                pipelineCoverage=dict(maxOccupancy=pipeline_max, dependencyStalls=dependency_stalls),
                slowestCases=slowest_cases(reports),
                **{('busCoverage' if transport == 'axi' else 'portCoverage'): dict(zip(coverage_names, coverage))})


SHARED_RECORDS = frozenset(('SHARED_AR', 'EXTERNAL_AR', 'SHARED_R', 'EXTERNAL_R', 'EXTERNAL_READS'))
SINGLE_HART_EVENTS = frozenset((
    'ATOMIC_ACCEPT', 'LSU_REQUEST', 'LSU_RESPONSE', 'LSU_CANCEL', 'SOURCE', 'REQUEST', 'ACCESS_PRIVILEGE',
    'ATOMIC', 'BUS', 'READ', 'LINE_BEAT', 'WRITE', 'INTERFERE', 'RESPONSE', 'FETCH', 'IRQ', 'TRACE',
    'TRAP_CONTEXT', 'FETCH_RETIRE', 'ARCH_REQUEST', 'ARCH_FETCH', 'ARCH_UNPACK', 'ARCH_CANCEL', 'ARCH_CANCEL_YOUNGER',
    'EARLY_LOAD', 'IO_FETCH_WAIT', 'LOCAL_REQUEST', 'LOCAL_RESPONSE', 'ARCH_DATA_REQUEST', 'ARCH_DATA_RESPONSE',
    'CACHE_SAMPLE', 'CACHE_STORE', 'WRITEBACK_REQUEST', 'WRITEBACK_RESPONSE', 'TRANSLATE_REQUEST',
    'TRANSLATE_RESPONSE', 'WALK_REQUEST', 'WALK_RESPONSE', 'PREDICT_CLEAR', 'PREDICT_UPDATE',
    'BRANCH_RESOLVE', 'RECOVERY'))
VALID_HART_EVENTS = frozenset((
    'ATOMIC_ACCEPT', 'LSU_REQUEST', 'LSU_RESPONSE', 'LSU_CANCEL', 'REQUEST', 'ACCESS_PRIVILEGE', 'ATOMIC',
    'BUS', 'READ', 'LINE_BEAT', 'WRITE', 'INTERFERE', 'RESPONSE', 'FETCH', 'IRQ', 'TRACE', 'TRAP_CONTEXT',
    'IO_FETCH_WAIT', 'LOCAL_REQUEST', 'LOCAL_RESPONSE', 'ARCH_DATA_REQUEST', 'ARCH_DATA_RESPONSE',
    'CACHE_SAMPLE', 'CACHE_STORE', 'WRITEBACK_REQUEST', 'WRITEBACK_RESPONSE', 'TRANSLATE_REQUEST',
    'TRANSLATE_RESPONSE', 'WALK_REQUEST', 'WALK_RESPONSE'))


def check_shared_cache(lines, config):
    return consume(shared_records(config), (line.split() for line in log_lines(lines)))


def shared_records(config):
    active, observed, counts = None, None, Counter()

    def finish(final=False):
        if active is None:
            return
        address, identity, length, size, burst, lock, privilege, cache, qos = active['address']
        assert len(active['logical']) <= length + 1, 'Extra shared-cache response'
        complete = len(active['logical']) == length + 1 and active['logical'][-1][2]
        assert complete or final and privilege & 4, 'Unfinished shared-cache data read'
        if active['external']:
            assert active['physical'] == active['logical'], 'Shared-cache miss changed response bytes or framing'
        elif complete:
            span = (length + 1) << size
            assert not lock and burst == 1 and cache & 2 and cache & 12 and any(not r['device'] and
                (r['executable'] if privilege & 4 else r['readable'] and r.get('dataCacheable')) and
                int(r['base']) <= address and address + span <= int(r['base']) + int(r['size'])
                for r in config['memoryRegions']), 'Shared cache bypassed authorization or exclusive service'
            assert all(item[1] == 0 for item in active['logical']), 'Cache hit fabricated an error or exclusive grant'
            counts['hits'] += 1
            counts['instructionHits' if privilege & 4 else 'dataHits'] += 1

    while (fields := (yield)) is not None:
        if fields[:1] == ['EXTERNAL_READS']:
            assert observed is None, 'Duplicate external memory counters'
            observed = tuple(map(int, fields[1:]))
            continue
        if not fields or fields[0] not in ('SHARED_AR', 'EXTERNAL_AR', 'SHARED_R', 'EXTERNAL_R'):
            continue
        values = tuple(int(value, 16) for value in fields[1:])
        if fields[0] == 'SHARED_AR':
            finish()
            assert len(values) == 9
            active = dict(address=values, external=False, physical=[], logical=[])
            counts['requests'] += 1
            counts['instructionRequests' if values[6] & 4 else 'dataRequests'] += 1
        elif fields[0] == 'EXTERNAL_AR':
            assert active and not active['external'] and values == active['address'], 'Unowned or changed physical read'
            active['external'] = True
            counts['externalReads'] += 1
            counts['externalReadBytes'] += (values[2] + 1) << values[3]
            counts['externalInstructionReads' if values[6] & 4 else 'externalDataReads'] += 1
            counts['externalInstructionReadBytes' if values[6] & 4 else 'externalDataReadBytes'] += (values[2] + 1) << values[3]
        else:
            assert active and len(values) == 4 and values[0] == active['address'][1], 'Response lost its shared-cache owner'
            assert fields[0] != 'EXTERNAL_R' or active['external'], 'External response lacks an accepted physical address'
            queue = active['physical' if fields[0] == 'EXTERNAL_R' else 'logical']
            assert not queue or not queue[-1][2], 'Response followed a terminal beat'
            assert values[2] == int(len(queue) == active['address'][2]), 'Shared-cache beat count or last differs'
            queue.append(values)
    finish(True)
    assert counts['requests'], 'Missing shared-cache observations'
    assert observed == tuple(counts[key] for key in ('externalReads', 'externalReadBytes', 'externalDataReads', 'externalDataReadBytes')), 'Shared-cache traffic differs from physical driver counters'
    return dict(counts)


def check_shared_guards(lines, config):
    source = [line for line in log_lines(lines) if (fields := line.split(maxsplit=1)) and fields[0] in SHARED_RECORDS]
    def changed(prefix, field, value):
        index = next(i for i, line in enumerate(source) if line.startswith(prefix + ' '))
        fields = source[index].split()
        if field is not None:
            fields[field] = value(fields[field])
        return [*source[:index], *([' '.join(fields)] if field is not None else []), *source[index+1:]]
    controls = (
        ('physicalAddress', changed('EXTERNAL_AR', None, None), 'External response lacks an accepted physical address'),
        ('missBytes', changed('EXTERNAL_R', 4, lambda value: format(int(value, 16) ^ 1, 'x')), 'Shared-cache miss changed response bytes or framing'),
        ('responseOwner', changed('SHARED_R', 1, lambda value: format(int(value, 16) ^ 1, 'x')), 'Response lost its shared-cache owner'),
        ('physicalCount', changed('EXTERNAL_READS', 1, lambda value: str(int(value) + 1)), 'Shared-cache traffic differs from physical driver counters'))
    for name, forged, expected in controls:
        try:
            check_shared_cache(forged, config)
        except AssertionError as error:
            assert str(error) == expected, (name, str(error))
        else:
            raise AssertionError('Shared-cache checker accepted ' + name)
    return [name for name, _, _ in controls]


def check_memory_outcome(values, allowed):
    assert tuple(values) in allowed, 'Forbidden memory outcome'
    return list(values)


def direct_machine_access(config, model, word, privilege):
    # The fast VIPT LSU bypasses translation for direct machine accesses.
    # A machine instruction may still target a guest or use MPRV for this access.
    dcache = config.get('dCacheBytes', 0) > 0
    lq = config.get('loadQueueEntries', 1)
    early_load = (dcache and config.get('dCacheWays', 1) == 1 and lq == 2
                  and config.get('storeBufferEntries', 0) == 0 and config.get('dCacheMshrs', 1) == 1
                  and not config.get('enableHypervisorMode', False) and not config.get('enableC', False)
                  and config.get('hartCount', 1) == 1 and not config.get('enableCoherentDmaPort', False)
                  and not config.get('clusterInterconnect', False))
    return (dcache and lq >= 2 and not early_load
            and privilege == 3 and model.data_privilege(word) == 3
            and not model.data_virtual_mode(word))


def check_multicore(lines, config, program, name, atomic_metadata=False, software_output=False):
    harts, base = config['hartCount'], int(config['resetVector'])
    read_slots = config.get('fabricReadSlots') or (2 if harts > 1 else 0)
    covers, results, physical_results, passed = [], [], [], False
    memory, active = dict(program.memory), None
    writeback = bool(config.get('dCacheWriteback'))
    physical_memory = dict(memory) if writeback else memory
    maintenance, cached_writes = None, set()
    owners = {}
    dual = config.get('loadQueueEntries', 1) == 2
    fragmented = fragmented_accesses(config)
    fault_pair = getattr(program, 'load_fault', None)
    memory_outcomes, outcome_loads = getattr(program, 'memory_outcomes', None), {}
    atomic_context = atomic_translation_entries(config)
    tracked_lsu = dual or fragmented or atomic_context
    lsu_slots, lsu_order = [{} for _ in range(harts)], [deque() for _ in range(harts)]
    instruction_bytes, instruction_packets, instruction_pages = [[{} for _ in range(harts)] for _ in range(3)]
    instruction_epoch = [0] * harts
    recent_source = [2 * hart + 1 for hart in range(harts)]
    read_order, read_peak, read_serial, read_reordered, read_observed = {}, 0, 0, 0, None
    data_read_peak, data_read_reordered = [0] * harts, [0] * harts
    line_ids, line_peak, line_observed = set(), 0, None
    failures = getattr(program, 'exclusive_failures', 0)
    writeback_failures = getattr(program, 'writeback_failures', 0)
    writeback_retry = None
    models = [Model(config, {}, program.faults, hart_id=h) for h in range(harts)]
    local_base = local_interrupt_base(config)
    device = LocalInterrupts(local_base, harts) if local_base is not None else None
    software = getattr(program, 'software', None)
    console, console_events, successful_stores = [bytearray() for _ in range(harts)], deque(), Counter()
    for model in models:
        model.memory = memory
    pending, finished = [None] * harts, set()
    pending_prefix = [deque() for _ in range(harts)]
    early_loads, retire_tags = [{} for _ in range(harts)], [{} for _ in range(harts)]
    architectural, cache_counts = [None] * harts, [Counter() for _ in range(harts)]
    work_samples = {}
    work_records = [[] for _ in range(harts)]
    hit_addresses = [Counter() for _ in range(harts)]
    data_cache = bool(config.get('dCacheBytes'))
    translated = config.get('virtualAddressBits') in (39, 48)
    observed_data = data_cache or translated or tracked_lsu
    implicit, walkers = [None] * harts, [None] * harts
    walks = [[None, None] for _ in range(harts)]
    memory_types = [[0, 0] for _ in range(harts)]
    translation_history = [[] for _ in range(harts)]
    translation_counts = Counter()
    fetch_privileges, retired_privileges = [3] * harts, [3] * harts
    retired_virtual_modes = [False] * harts
    observed_traps, expected_traps = ([deque() for _ in range(harts)] for _ in range(2))
    def check_trap_context(hart):
        while observed_traps[hart] and expected_traps[hart]:
            assert observed_traps[hart].popleft() == expected_traps[hart].popleft(), 'Consuming CSR trap metadata differs from its architectural owner'
    fetch_protection = [None] * harts
    fetch_protection_by_tag = [{} for _ in range(harts)]
    wide_c = bool(config['iCacheBytes'] and config.get('enableC') and config.get('issueWidth', 1) >= 2)
    wide_fetch = bool(config['iCacheBytes'] and config.get('issueWidth', 1) >= 2)
    wide_c_carry = [None] * harts
    wide_c_tag_ctx = [{} for _ in range(harts)]
    fetch_checks = [fetch_checker(config, program.faults, model.local_fetch_faults) for model in models]
    for checker in fetch_checks:
        next(checker)
    collisions, tags, sources, events, effects = set(), {}, set(), 0, Counter()
    interrupts, causes, overtaken = Counter(), Counter(), 0
    deferred, retirement_groups = [None] * harts, [None] * harts
    waiting, sleep_cycles, wake = [False] * harts, [0] * harts, [False] * harts
    wait_started, waiting_mask, wake_mask = [0] * harts, 0, 0
    interrupt_dirty, previous_external, previous_time, next_timer, expected_levels = True, None, 0, 0, 0
    external_time, previous_tick = 0, False
    concurrent = Counter()
    monitor, reservation_max, sc_results = ExclusiveMonitor(), 0, Counter()
    window = getattr(program, 'lrsc', {}).get('neighborWindow', False)
    reservation_wb, reservation_peer, reservation_windows = set(), set(), 0
    observed_reservations = None
    elapsed_cycles, transactions, axi_transactions, line_beats, external_memory = None, 0, 0, 0, None

    local_monitor, atomic_parents, reservation_changes = ExclusiveMonitor(), [None] * harts, []
    wait_owners, reservation_waits = {}, [0] * harts
    reservation_cycle = None
    def reservation_step(cycle):
        nonlocal reservation_cycle
        assert cycle in (0, 1) if reservation_cycle is None else cycle == reservation_cycle + 1, 'Reservation cycle gap'
        reservation_cycle = cycle
        old = dict(local_monitor.reservations)
        writes = [event[1:] for event in reservation_changes if event[0] == 'write']
        cleared = {event[1] for event in reservation_changes if event[0] == 'clear'}
        accepted = [event[1:] for event in reservation_changes if event[0] == 'accept']
        for hart, parent in accepted:
            assert atomic_parents[hart] is None, 'Atomic parent overwritten before retirement'
            candidate = old.get(hart)
            overwritten = candidate and any(mask >> byte & 1 and candidate[0] <= address+byte < candidate[0]+candidate[1] for address, mask in writes for byte in range(8))
            if hart in cleared or overwritten:
                candidate = None
            concurrent['reservationLossAtAccept'] += int(old.get(hart) is not None and candidate is None)
            concurrent['scWriteLossAtAccept'] += int(bool(overwritten) and hart not in cleared and parent['word'] >> 27 == 3)
            parent['candidate'] = candidate
            atomic_parents[hart] = parent
        for event in reservation_changes:
            if event[0] == 'begin': local_monitor.reserve(*event[1:])
        for hart in cleared | {hart for hart, _ in accepted}: local_monitor.reservations.pop(hart, None)
        for address, mask in writes:
            for byte in range(8):
                if mask >> byte & 1: local_monitor.write(address+byte, 1)
        if config.get('enableZawrs'):
            for hart, model in enumerate(models): model.local_reservation = local_monitor.reservations.get(hart)
        reservation_changes.clear()
    def architectural_step(hart, instruction=None):
        parent, model = atomic_parents[hart], models[hart]
        matching = parent is not None and parent['pc'] == model.pc
        if matching:
            assert parent['address'] == model.registers[parent['word'] >> 15 & 31] and parent['size'] == 1 << (parent['word'] >> 12 & 7), 'Atomic parent operand differs from independent instruction'
            model.local_reservation = parent['candidate']
        elif config.get('enableZawrs'):
            pair = local_monitor.reservations.get(hart)
            lost = pair and any(mask >> byte & 1 and pair[0] <= address + byte < pair[0] + pair[1]
                                for address, mask in epoch_writes for byte in range(8))
            model.local_reservation = None if lost else pair
        result = model.step(instruction)
        if matching: assert result[2] == parent['word'], 'Atomic parent instruction differs from independent fetch'
        return result

    def sample_instruction(hart, address, size, value, epoch):
        if fragmented and epoch == instruction_epoch[hart]:
            instruction_bytes[hart].update((address + b, value >> (8 * b) & 255) for b in range(size))

    def physical_write(address, size, value, mask=None):
        for byte in range(size):
            if mask is None or mask >> byte & 1:
                physical_memory[address + byte] = value >> (8 * byte) & 255
                monitor.write(address + byte, 1)

    def no_service(*args):
        raise AssertionError('Architectural data access without bus service')

    for model in models:
        model.external_access = no_service

    def ordinary(event, memory_type=0):
        line = event[2] == 64 and (config.get('enableBurstRefill') if event[0] == 'fetch' else config.get('dCacheRefillBytes') == 64)
        return memory_type != 2 and not (writeback and (harts > 1 or event[0] == 'fetch') and cacheable(event[1], 1)) and event[0] in ('read', 'fetch') and (event[2] <= 8 or line) and (memory_type == 1 or not any(
            region['device'] and int(region['base']) <= event[1] < int(region['base']) + int(region['size'])
            for region in config['memoryRegions']))

    def read_started(source):
        nonlocal read_peak, read_serial, line_peak
        assert source not in read_order, 'Repeated AXI read before terminal response'
        read_order[source] = read_serial
        read_serial += 1
        read_peak = max(read_peak, len(read_order))
        owner = owners[source]
        if owner['event'][0] == 'read' and not owner.get('walk'):
            data_read_peak[owner['hart']] = max(data_read_peak[owner['hart']], sum(
                owners[key]['hart'] == owner['hart'] and owners[key]['event'][0] == 'read' and not owners[key].get('walk') for key in read_order))
        if owners[source]['event'][2] == 64:
            line_ids.add(source)
            line_peak = max(line_peak, len(line_ids))

    def read_completed(source):
        nonlocal read_reordered
        assert source in read_order, 'Read data lacks an accepted AXI address'
        owner = owners[source]
        if owner['event'][0] == 'read' and not owner.get('walk'):
            data_read_reordered[owner['hart']] += int(any(
                owners[key]['hart'] == owner['hart'] and owners[key]['event'][0] == 'read' and not owners[key].get('walk') and order < read_order[source]
                for key, order in read_order.items()))
        read_reordered += int(read_order[source] != min(read_order.values()))
        del read_order[source]
        line_ids.discard(source)

    def service(hart, event, atomic_fault=False, local=False, read_value=None, replay=False):
        nonlocal interrupt_dirty
        if tracked_lsu and not fragmented and event[0] == 'read' and not replay:
            _, address, size, _ = event
            if local:
                try:
                    return device.access(address, size, 'read', 0), 0
                except Fault:
                    return 0, 1
            value = sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(size)) if read_value is None else read_value
            return value, int(address <= program.faults.get('read', -1) < address + size)
        assert pending[hart] is None, 'Second memory operation before retirement'
        accesses, response = [], None

        def access(address, size, kind, data):
            nonlocal response, interrupt_dirty
            wanted = kind, address, size, data if kind in ('write', 'atomic') else 0
            assert event == wanted, f'{name}: data service {event} != independent instruction {wanted}'
            accesses.append(wanted)
            if kind == 'management':
                return 0
            operation = models[hart].atomic_operation if kind == 'atomic' else None
            if kind == 'atomic':
                assert (operation, models[hart].sc_eligible) == (active['operation'], active['eligible']), 'Atomic operation or local reservation differs from raw instruction'
                assert not atomic_metadata or active.get('atomicMetadata'), 'Missing atomic request metadata'
                if operation == 3 and not active.get('scSuccess', False) and not atomic_fault:
                    return 1
            if local:
                try:
                    value = device.access(address, size, kind, data)
                except Fault:
                    response = (0, 1)
                    raise
                response = (value, 0)
                if kind == 'write':
                    interrupt_dirty = True
                    effects[hart, address] += 1
                    monitor.write(address, size)
                return value
            if atomic_fault or (address <= program.faults.get(kind, -1) < address + size if kind == 'read' else address == program.faults.get(kind)):
                raise Fault(5 if kind == 'read' or operation == 2 else 7, address)
            if kind == 'write' and not writeback:
                monitor.write(address, size)
            if software and software['console'] <= address < software['console'] + 4 * harts:
                assert kind == 'write' and size == 4 and address == software['console'] + 4 * hart, 'Console access width, direction or hart'
                assert 0 <= data < 128, 'Console requires ASCII bytes'
                console[hart].append(data)
                console_events.append((hart, data))
                return 0
            old = sum(memory.get(address + byte, 0) << (byte * 8) for byte in range(size))
            if kind == 'read':
                if read_value is not None:
                    old = read_value
                response = (old, 0)
            if kind == 'write' or (kind == 'atomic' and operation != 2):
                value = atomic_value(operation, old, data, size) if kind == 'atomic' and operation != 3 else data
                for byte in range(size):
                    memory[address + byte] = (value >> (byte * 8)) & 255
                effects[hart, address] += 1
                if software and address == software['results'] + 8 * hart and size == 8 and data == 1:
                    successful_stores[hart] += 1
            return 0 if kind == 'write' or operation == 3 else old

        if fragmented and event[0] in ('read', 'write', 'management'):
            owner = architectural[hart]
            assert owner and owner['event'] == event, 'Child service lacks its LSU parent'
            if event[0] in ('write', 'management'):
                while owner['pc'] != models[hart].pc and len(pending_prefix[hart]) < config.get('issueWidth', 1) - 1:
                    stepped = architectural_step(hart)
                    assert not stepped[7], 'Unexpected trap before memory operation in same issue group'
                    pending_prefix[hart].append(stepped)
                assert owner['pc'] == models[hart].pc, 'Store effect preceded older retirement'
            assert owner['pma'], 'Physical child service escaped PMA permission'
            owner['serviced'] = True
            try:
                value = access(event[1], event[2], event[0], event[3])
                return response if response is not None else (value, 0)
            except Fault:
                return 0, 1
        models[hart].external_access = access
        for _ in range(config.get('issueWidth', 1)):
            stepped = architectural_step(hart)
            if accesses:
                pending[hart] = stepped
                break
            assert not stepped[7], 'Unexpected trap before memory operation in same issue group'
            pending_prefix[hart].append(stepped)
        models[hart].external_access = no_service
        assert len(accesses) == 1, 'Bus service did not match an architectural access'
        return response

    def protection(hart):
        return models[hart].pmp_snapshot()

    def retire_parts(hart, parent):
        parts = parent.get('parts', [])
        translations = deque(parent['translations'])
        def translate(address, kind, privilege):
            if direct_machine_access(config, models[hart], parent['word'], privilege):
                assert parent['privilege'] == privilege, 'Machine access changed privilege'
                assert not translations, 'Machine access unexpectedly translated'
                models[hart].translation_pbmt = 0
                return address
            if (not translations and config.get('loadQueueEntries', 1) == 2 and not config.get('enableHypervisorMode')
                    and (privilege == 3 or not (models[hart].csrs[0x180] >> 60)) and not parent.get('block') and parent['address'] % parent['width'] == 0):
                models[hart].translation_pbmt = 0
                return address
            assert translations, 'Missing sampled child translation'
            sample = translations.popleft()
            assert sample[:5] == (address, 'write' if kind == 'atomic' else 'read' if kind == 'execute' else kind, privilege,
                                  models[hart].csrs[0x180], models[hart].csrs[0x300] & ((1 << 18) | (1 << 19))), 'Translation sampling context differs'
            physical, fault, cause = sample[5:8]
            models[hart].translation_pbmt = sample[8]
            if config.get('enableHypervisorMode'):
                assert sample[11:] == models[hart].translation_context(), 'Guest translation sampling context differs'
            if fault:
                raise Fault(cause, address, guest_value=sample[9] if config.get('enableHypervisorMode') else 0,
                            implicit_read=bool(sample[10]) if config.get('enableHypervisorMode') else False)
            return physical
        assert protection(hart) == parent['protection'], 'PMP changed across an accepted data parent'
        remaining = deque(part for part in parts if part.get('serviced'))
        def access(address, size, kind, data):
            assert remaining, 'Architectural child omitted from actual service'
            part = remaining.popleft()
            assert part['event'] == (kind, address, size, data if kind == 'write' else 0), 'Child differs from independent instruction'
            value, fault = part['expected']
            if fault:
                raise Fault(7 if kind == 'write' else 5, address)
            return value
        first = len(models[hart].requests)
        models[hart].external_access = access
        models[hart].external_translation = translate if translated else None
        try:
            record = architectural_step(hart, None if parent['inputFault'] else parent['instruction'])
        finally:
            models[hart].external_access = no_service
            models[hart].external_translation = None
        assert not translations, 'Retirement omitted sampled child translations'
        assert not remaining, 'Retirement left unconsumed child services'
        assert [event for event in models[hart].requests[first:] if event[0] != 'fetch'] == [part['event'] for part in parts], 'Parent child coverage differs from independent instruction'
        return record

    def complete_data(hart):
        access = architectural[hart]
        if 'lineValue' in access and 'response' in access:
            access['expected'] = service(hart, access['event'], read_value=access.pop('lineValue'))
            cache_counts[hart]['expandedReads'] += 1
        if 'expected' not in access or 'response' not in access:
            return
        data, fault, tag = access['response']
        expected, expected_fault = access['expected']
        assert tag == access['tag'] and fault == expected_fault and (fault or data == expected), 'Architectural data response differs from independent service'
        if fragmented:
            access.setdefault('parts', []).append({key: access[key] for key in ('event', 'expected', 'serviced') if key in access})
            for key in ('event', 'expected', 'serviced', 'response', 'physical', 'refillSize', 'retry', 'retried', 'invalidated', 'lineValue', 'pma'):
                access.pop(key, None)
        elif tracked_lsu:
            assert not access.get('complete'), 'Duplicate data completion'
            access['complete'] = True
        architectural[hart] = None
        cache_counts[hart]['completed'] += 1

    def complete_walk(hart):
        access = implicit[hart]
        if access is None or 'expected' not in access or 'response' not in access:
            return
        data, fault, tag = access['response']
        expected, expected_fault = access['expected']
        assert tag == access['tag'] and fault == expected_fault and (fault or data == expected), 'PTE response differs from physical service'
        if hasattr(program, 'dirty_pte') and access['event'][1] == program.dirty_pte[0] and cache_counts[hart]['dirtyPteStores']:
            assert translation_counts['dirtyPteBarriers'] == 1 and not fault and data == program.dirty_pte[1], 'Dirty PTE was not consumed after its synchronization'
            translation_counts['dirtyPteReads'] += 1
        walk = walks[hart][access['port']]
        assert walk, 'PTE completion lost its translation owner'
        walk['reads'].append((access['event'][1], data, bool(fault)))
        check_translation_result(walk, None, config, models[hart], translation_history[hart])
        implicit[hart] = None

    regions = models[0]._regions
    pa_bits = config['physicalAddressBits']
    pa_limit = 1 << pa_bits
    enable_counters = bool(config.get('enableCounters'))
    enable_sstc = bool(config.get('enableSstc'))
    enable_h = bool(config.get('enableHypervisorMode'))
    enable_a = bool(config.get('enableA', True))
    enable_zawrs = bool(config.get('enableZawrs'))
    enable_c = bool(config.get('enableC'))
    enable_svpbmt = bool(config.get('enableSvpbmt'))
    enable_zicbom = bool(config.get('enableZicbom'))
    issue_width = config.get('issueWidth', 1)
    time_tick_cycles = software.get('timeTickCycles', 1) if software else 1
    next_sstc = MASK + 1

    def cacheable(address, size=8):
        end = address + size
        return any(r_cache and not r_dev and r_read and r_base <= address and end <= r_end
                   for r_base, r_end, r_read, _, _, r_dev, _, r_cache in regions)

    def protected_read(hart, address, size, owner=None):
        if address % size != 0 or address < 0 or address > pa_limit - size:
            return False
        configs, addrs = models[hart].pmp_snapshot()
        return pmp_allowed(
            configs, addrs, address, size, 'execute' if owner and owner.get('executeRead') else 'read',
            pa_bits, owner['privilege'] if owner and 'privilege' in owner else models[hart].data_privilege())

    def invalidating_write(owner):
        return owner and (owner['event'][0] == 'management' or cacheable(owner['event'][1], 1) and
            (owner['event'][0] == 'write' or owner['event'][0] == 'atomic' and owner['operation'] != 2))

    def data_owner(hart, event, tag, expanded=False, release=False):
        candidates = [access for access in ([implicit[hart], *lsu_slots[hart].values()] if tracked_lsu else (implicit[hart], architectural[hart]))
                      if access and access['tag'] == tag and 'expected' not in access and
                      'event' in access and
                      (release or access['event'] == event or expanded and event[2] in (8, 64) and
                       event[2] <= 1 << access.get('refillSize', 0) and
                       event == ('read', access['event'][1] & -event[2], event[2], 0))]
        assert len(candidates) == 1, 'Physical data service lacks unique LSU or page-table owner'
        return candidates[0]

    shared = Consumer(shared_records(config)) if config.get('l2CacheBytes') and not legacy_scan() else None
    source_iter = reservation_lines(lines, True) if enable_zawrs else log_lines(lines)
    epoch_writes = ()
    for item in source_iter:
        if enable_zawrs:
            line, epoch_writes = item
        else:
            line = item
        if line.startswith('RESERVATION_STEP '):
            assert enable_a, 'Reservation event with A disabled'
            cycle = int(line[17:])
            if not reservation_changes:
                assert cycle in (0, 1) if reservation_cycle is None else cycle == reservation_cycle + 1, 'Reservation cycle gap'
                reservation_cycle = cycle
            else:
                reservation_step(cycle)
            continue
        fields = line.split()
        if not fields:
            continue
        kind0 = fields[0]
        if kind0 == 'CYCLE':
            assert device is not None or enable_counters, 'Unexpected platform event'
            cycle = int(fields[1])
            tick = int(fields[2], 16)
            external = int(fields[3], 16)
            effective = int(fields[4], 16)
            sleeping = int(fields[5], 16)
            if device is not None:
                device.begin_cycle(cycle, tick)
                time_value = device.time
            else:
                external_time = (external_time + int(previous_tick)) & MASK
                previous_tick = bool(tick)
                time_value = external_time
            overflow = False
            if enable_counters:
                for model in models:
                    if model.begin_cycle(cycle, time_value):
                        overflow = True
            assert tick == int(cycle % time_tick_cycles == 0), 'Platform timebase divider mismatch'
            if (overflow or interrupt_dirty or external != previous_external or
                    time_value < previous_time or time_value >= next_timer or
                    (enable_sstc and time_value >= next_sstc)):
                expected_levels, wake_mask = 0, 0
                next_sstc = MASK + 1
                for hart, model in enumerate(models):
                    levels = (device.levels(hart) | ((external >> (3 * hart)) & 4)) if device is not None else ((external >> (3 * hart)) & 7)
                    expected_levels |= levels << (3 * hart)
                    model.set_interrupts(levels)
                    wake[hart] = bool(model.csrs[0x304] & model.read_csr(0x344))
                    wake_mask |= int(wake[hart]) << hart
                    if enable_sstc and model.csrs[0x30a] >> 63:
                        cmp_s = model.csrs[0x14d]
                        if cmp_s > time_value and cmp_s < next_sstc:
                            next_sstc = cmp_s
                        if enable_h and ((model.csrs[0x60a] & (model.csrs[0x30a] | (MASK ^ (3 << 62)))) >> 63):
                            delta_h = model.csrs[0x605]
                            v_target = (model.csrs[0x24d] - delta_h) & MASK
                            if v_target > time_value and v_target < next_sstc:
                                next_sstc = v_target
                            v_wrap = (-delta_h) & MASK
                            if v_wrap > time_value and v_wrap < next_sstc:
                                next_sstc = v_wrap
                next_timer = min((value for value in device.compare if value > device.time), default=MASK + 1) if device is not None else MASK + 1
                interrupt_dirty, previous_external = False, external
            previous_time = time_value
            assert effective == expected_levels, f'Platform interrupt mismatch at cycle {cycle}'
            assert sleeping == waiting_mask, f'Architectural wait mismatch at cycle {cycle}'
            waking = waiting_mask & wake_mask
            if waking:
                waiting_mask &= ~waking
                while waking:
                    bit = waking & -waking
                    hart = bit.bit_length() - 1
                    sleep_cycles[hart] += cycle - wait_started[hart] + 1
                    waiting[hart] = False
                    waking ^= bit
            continue
        if shared and kind0 in SHARED_RECORDS:
            shared.send(fields)
        if kind0 == 'RESERVATION_WAIT':
            hart, pc, word, cycle = int(fields[1]), int(fields[2], 16), int(fields[3], 16), int(fields[4])
            assert enable_zawrs and 0 <= hart < harts and word in (0x00d00073, 0x01d00073) and cycle >= 0
            key = hart, pc, word
            wait_owners[key] = wait_owners.get(key, 0) + 1
            assert wait_owners[key] <= 64, 'Reservation wait exceeded its finite quantum'
            continue
        if kind0 == 'WRITE_ACK':
            hart, address, mask, response, exclusive = int(fields[1]), int(fields[2], 16), int(fields[3], 16), int(fields[4], 16), int(fields[5], 16)
            assert 0 <= hart < harts and address % 8 == 0 and 0 <= mask < 256 and exclusive in (0, 1) and response in range(4) and reservation_cycle is not None
            writer = maintenance if maintenance and maintenance['hart'] == hart and maintenance['bus'] else next((owner for owner in owners.values() if owner['hart'] == hart and owner['bus'] and owner['event'][0] in ('write', 'atomic')), None)
            assert writer is not None, 'Write acknowledgement lacks its accepted owner'
            expected_address = writer['address'] if writer is maintenance else writer['event'][1]
            expected_mask = writer['mask'] if writer is maintenance else ((1 << writer['event'][2]) - 1) << (expected_address % 8)
            assert address == expected_address & ~7 and mask == expected_mask and bool(exclusive) == (writer is not maintenance and writer['event'][0] == 'atomic'), 'Write acknowledgement changed address or bytes'
            if response == int(bool(exclusive)): reservation_changes.append(('write', address, mask))
            continue
        if kind0 == 'COVER':
            covers.append(list(map(int, fields[1:])))
            continue
        if kind0 == 'WORK_CYCLE':
            hart, terminal, cycle = map(int, fields[1:])
            assert 0 <= hart < harts and terminal in (0, 1) and (hart, terminal) not in work_samples, 'Duplicate or malformed work interval'
            work_samples[hart, terminal] = cycle, dict(cache_counts[hart])
            continue
        if kind0 == 'INVALIDATE':
            recipient, address, cycle = int(fields[1]), int(fields[2], 16), int(fields[3])
            assert data_cache and config.get('dCacheRefillBytes', 8) == 64 and 0 <= recipient < harts and cycle >= 0 and address % 64 == 0, 'Invalid cache invalidation recipient'
            writers = [owner for owner in owners.values() if owner and owner['event'][1] // 64 == address // 64 and (writeback or invalidating_write(owner))]
            assert len(writers) == 1, 'Invalidation lacks a unique accepted CPU write'
            assert writeback or writers[0]['event'][0] in ('atomic', 'management') or recipient != writers[0]['hart'], 'Ordinary writer invalidated its retained copy'
            recipients = writers[0].setdefault('invalidated', set())
            assert recipient not in recipients and not writers[0]['bus'], 'Duplicate or late write invalidation'
            recipients.add(recipient)
            for access in (lsu_slots[recipient].values() if tracked_lsu else (architectural[recipient],)):
                if access and 'event' in access and access['event'][0] == 'read' and 'lineValue' not in access and (
                        address // 64) % (config['dCacheBytes'] // (64 * config.get('dCacheWays', 1))) == (access['event'][1] // 64) % (config['dCacheBytes'] // (64 * config.get('dCacheWays', 1))):
                    access['invalidated'] = True
            continue
        if kind0 == 'RESULT':
            results.append((int(fields[1]), int(fields[2], 16)))
            continue
        if kind0 == 'PHYSICAL_RESULT':
            assert writeback and software, 'Unexpected physical result snapshot'
            physical_results.append((int(fields[1]), int(fields[2], 16)))
            continue
        if kind0 == 'PASS' and len(fields) == 1:
            passed = True
            continue
        if kind0 == 'CONSOLE':
            assert software and console_events and console_events.popleft() == (int(fields[1]), int(fields[2], 16)), 'Console byte without matching software service'
            continue
        if kind0 == 'EXCLUSIVE':
            assert observed_reservations is None
            observed_reservations = int(fields[1])
            continue
        if kind0 == 'CYCLES':
            assert elapsed_cycles is None
            elapsed_cycles = int(fields[1])
            continue
        if kind0 == 'READ_CONCURRENCY':
            assert read_observed is None, 'Duplicate read-concurrency summary'
            read_observed = tuple(map(int, fields[1:]))
            continue
        if kind0 == 'EXTERNAL_READS':
            assert external_memory is None, 'Duplicate external memory counters'
            external_memory = dict(zip(('reads', 'readBytes', 'dataReads', 'dataReadBytes'), map(int, fields[1:])))
            continue
        if kind0 == 'LINE_CONCURRENCY':
            assert line_observed is None, 'Duplicate line-concurrency summary'
            line_observed = tuple(map(int, fields[1:]))
            assert len(line_observed) == 2 and min(line_observed) >= 0
            continue
        if kind0 == 'RECOVERY':
            hart = int(fields[1])
            assert 0 <= hart < harts
            fetch_checks[hart].send((line, fields))
            continue
        if kind0 == 'HART':
            hart, fields = int(fields[1]), fields[2:]
        elif harts == 1 and kind0 in SINGLE_HART_EVENTS:
            hart = 0
        else:
            continue
        assert 0 <= hart < harts
        if fields and fields[0] == 'SOURCE':
            explicit_source = int(fields[1])
            fields = fields[2:]
        else:
            explicit_source = None
        if fields and fields[0] == 'TAG':
            transport_tag = int(fields[1], 16)
            fields = fields[2:]
        else:
            transport_tag = None
        kind = fields[0]
        if kind == 'LSU_CANCEL' and reservation_cycle is not None: reservation_changes.append(('clear', hart))
        if kind in ('PREDICT_CLEAR', 'PREDICT_UPDATE', 'BRANCH_RESOLVE', 'RECOVERY'):
            fetch_checks[hart].send((line, fields))
            continue
        client = int(fields[1]) if kind == 'RESPONSE' else int(fields[1] != 'fetch') if kind in ('REQUEST', 'BUS') else 0 if kind in ('FETCH', 'ARCH_REQUEST', 'ARCH_FETCH', 'ARCH_CANCEL', 'ARCH_CANCEL_YOUNGER') else 1
        source = explicit_source if explicit_source is not None else recent_source[hart] if kind == 'ACCESS_PRIVILEGE' else 2 * hart + client
        assert 0 <= source < 2 * harts and source // 2 == hart, 'Source disagrees with hart'
        if explicit_source is not None and kind in ('REQUEST', 'BUS', 'RESPONSE', 'FETCH') and not (kind == 'BUS' and fields[1] == 'writeback'):
            assert source % 2 == client, 'Source disagrees with client'
        physical_source = source
        if dual:
            if kind in ('LOCAL_REQUEST', 'LOCAL_RESPONSE'):
                transport_tag = int(fields[5 if kind == 'LOCAL_REQUEST' else 3], 16)
            candidates = [key for key in owners if key[0] == source]
            source = (source, transport_tag) if transport_tag is not None else candidates[0] if len(candidates) == 1 else (source, None)
        if explicit_source is None and (kind in ('WRITEBACK_REQUEST', 'WRITEBACK_RESPONSE') or kind == 'BUS' and fields[1] == 'writeback'):
            candidates = [index for index, owner in owners.items() if owner and owner['hart'] == hart]
            assert len(candidates) == 1, 'Legacy writeback event lacks unique ownership'
            source = candidates[0]
        if explicit_source is None and kind in ('READ', 'LINE_BEAT'):
            candidates = [index for index, owner in owners.items() if owner and owner['hart'] == hart and owner['bus']]
            assert len(candidates) == 1, 'Legacy read event lacks unique ownership'
            source = candidates[0]
        active = owners.get(source)
        if kind == 'REQUEST':
            recent_source[hart] = physical_source
        if tracked_lsu:
            tag = (int(fields[5], 16) if kind in ('ARCH_DATA_REQUEST', 'REQUEST') else int(fields[3], 16) if kind in ('ARCH_DATA_RESPONSE', 'CACHE_SAMPLE', 'CACHE_STORE') else
                   active['tag'] if active and physical_source % 2 and not active.get('walk') else None)
            architectural[hart] = lsu_slots[hart].get(tag) or (active.get('access') if active and active.get('tag') == tag and not active.get('walk') else None)
        if kind != 'TRACE' and kind in FETCH_CHECKER_EVENTS:
            if (kind not in ('TRANSLATE_REQUEST', 'TRANSLATE_RESPONSE') or fields[1] == '0') and (kind != 'BUS' or fields[1] == 'fetch'):
                fetch_checks[hart].send((line, fields))
        if kind == 'EARLY_LOAD':
            early_loads[hart][int(fields[1], 16), int(fields[2], 16)] = int(fields[3], 16)
            continue
        if kind == 'FETCH_RETIRE':
            retire_tags[hart][int(fields[1], 16)] = int(fields[2], 16)
            retirement_groups[hart] = retirement_group(fields, issue_width)
            continue
        if kind in ('ARCH_REQUEST', 'ARCH_FETCH', 'ARCH_UNPACK', 'ARCH_CANCEL', 'ARCH_CANCEL_YOUNGER'):
            if kind == 'ARCH_REQUEST':
                assert wide_fetch or active is None or active['hart'] != hart or active['event'][0] != 'fetch', 'New fetch replaced an undrained instruction owner'
                fetch_privileges[hart] = retired_privileges[hart]
                pmp_cfgs, pmp_addrs = models[hart].pmp_snapshot()
                ctx = (int(fields[2], 16), pmp_cfgs, pmp_addrs)
                fetch_protection[hart] = ctx
                fetch_protection_by_tag[hart][ctx[0]] = ctx
            tag_ctx = fetch_protection_by_tag[hart].pop(int(fields[4], 16), None) if kind == 'ARCH_FETCH' else None
            if wide_c and kind == 'ARCH_FETCH':
                wide_c_tag_ctx[hart][int(fields[4], 16)] = tag_ctx
            elif fragmented and wide_c and kind == 'ARCH_UNPACK':
                pc, fault, tag, count, parcel, rtl_carry = (int(value, 16) for value in fields[1:7])
                u_ctx = wide_c_tag_ctx[hart].pop(tag, None)
                active_carry = wide_c_carry[hart] if rtl_carry else None
                items, new_carry, _ = unpack_wide_c(pc, fault, tag, count, parcel, active_carry)
                prev_carry_ctx = active_carry[3] if active_carry is not None else None
                context = u_ctx or fetch_protection[hart]
                for idx, (virtual, word, length, itag, item_fault) in enumerate(items):
                    expected = None
                    if not item_fault:
                        physical = [instruction_pages[hart][(virtual + b) >> 12] + ((virtual + b) & 4095) if translated else virtual + b for b in range(length)]
                        assert all(address in instruction_bytes[hart] for address in physical), 'Instruction lacks independently sampled bytes'
                        expected = sum(instruction_bytes[hart][address] << (8 * b) for b, address in enumerate(physical))
                        for b in range(0, length, 2):
                            pctx = prev_carry_ctx if idx == 0 and prev_carry_ctx is not None and b == 0 else context
                            assert pctx and pmp_allowed(pctx[1], pctx[2], physical[b], 2, 'fetch', config['physicalAddressBits'], fetch_privileges[hart]), 'Instruction escaped sampled PMP permission'
                        assert word == expected, 'Instruction differs from independently sampled bytes'
                    instruction_packets[hart][itag] = virtual, expected
                wide_c_carry[hart] = (*new_carry, context) if new_carry is not None else None
            elif fragmented and kind == 'ARCH_FETCH':
                pc, fault, raw, tag = (int(value, 16) for value in fields[1:5])
                count = 1 if config.get('enableC') or len(fields) == 5 else int(fields[5], 16)
                for lane, word in enumerate([raw, *(int(value, 16) for value in fields[6:6 + count - 1])]):
                    virtual = pc + 4 * lane
                    length = 2 if config.get('enableC') and word & 3 != 3 else 4
                    expected = None
                    if not fault:
                        physical = [instruction_pages[hart][(virtual + b) >> 12] + ((virtual + b) & 4095) if translated else virtual + b for b in range(length)]
                        assert all(address in instruction_bytes[hart] for address in physical), 'Instruction lacks independently sampled bytes'
                        expected = sum(instruction_bytes[hart][address] << (8 * b) for b, address in enumerate(physical))
                        context = (tag_ctx or fetch_protection[hart]) if wide_fetch else fetch_protection[hart]
                        parcel = 2 if config.get('enableC') else 4
                        assert context and all(pmp_allowed(context[1], context[2], physical[b], parcel, 'fetch', config['physicalAddressBits'], fetch_privileges[hart]) for b in range(0, length, parcel)), 'Instruction escaped sampled PMP permission'
                        assert word == expected, 'Instruction differs from independently sampled bytes'
                    instruction_packets[hart][(tag + lane) & 255] = virtual, expected
                if not wide_fetch and not (config.get('iCacheBytes') and config.get('enableC')):
                    instruction_pages[hart].clear()
            assert kind != 'ARCH_REQUEST' or not waiting[hart], 'New architectural fetch while waiting'
            if kind in ('ARCH_CANCEL', 'ARCH_CANCEL_YOUNGER') and walks[hart][0]:
                walks[hart][0]['cancelled'] = True
            if kind == 'ARCH_CANCEL_YOUNGER':
                wide_c_tag_ctx[hart].clear()
            if kind == 'ARCH_CANCEL':
                wide_c_carry[hart] = None
                wide_c_tag_ctx[hart].clear()
                if fragmented:
                    instruction_pages[hart].clear()
                local = [owner for owner in owners.values() if owner['hart'] == hart]
                concurrent['instructionCancelDuringDataService'] += int(any(owner['event'][0] == 'fetch' for owner in local) and
                    any(owner['event'][0] != 'fetch' for owner in local))
            continue
        assert kind in VALID_HART_EVENTS, 'Unknown hart event'
        if kind == 'ATOMIC_ACCEPT':
            pc, word, address, size, fault, tag, slot = [int(value, 10 if index == 3 else 16) for index, value in enumerate(fields[1:])]
            assert config.get('enableA', True) and not fault and word & 127 == 47 and size in (4, 8), 'Invalid accepted atomic instruction'
            reservation_changes.append(('accept', hart, dict(pc=pc, word=word, address=address, size=size, fault=fault, tag=tag, slot=slot)))
            concurrent['atomicParents'] += 1
        elif kind == 'LSU_REQUEST':
            tag, pc, fetch_tag, instruction = (int(value, 16) for value in fields[1:5])
            assert tracked_lsu and (not dual or tag in (0, 1) and sum(not x.get('done') for x in lsu_order[hart]) < 2) and tag not in lsu_slots[hart], 'LSU context reused before retirement'
            access = dict(tag=tag, pc=pc, fetchTag=fetch_tag, instruction=instruction)
            if fragmented or atomic_context:
                address, input_fault = (int(value, 16) for value in fields[5:])
                raw_address = address
                mask_enabled = models[hart].pointer_mask(instruction)
                mask_virtual = bool(models[hart].csrs.get(0x280 if models[hart].data_virtual_mode(instruction) else 0x180, 0) >> 60)
                address = pointer_address(address, mask_enabled, mask_virtual)
                access.update(address=address, rawAddress=raw_address, maskEnabled=mask_enabled,
                              maskVirtual=mask_virtual, inputFault=input_fault)
            if fragmented:
                packet = instruction_packets[hart].get(fetch_tag)
                assert packet == (pc, instruction) or packet == (pc, None) and input_fault and instruction == 0, 'LSU parent lacks its sampled instruction'
                word = (compressed_instruction(instruction, config.get('floatingPointBits') == 64, config) if instruction & 3 != 3 else instruction) or 0
                guest = models[hart].guest_memory(word)
                block = ('zero' if word >> 20 == 4 else 'management') if word & 0x7fff == 0x200f and word >> 20 in (0, 1, 2, 4) else None
                access.update(address=address, inputFault=input_fault, word=word, block=block,
                              width=64 if block == 'zero' else 8 if block else 1 << (guest[1] if guest else word >> 12 & 3),
                              privilege=models[hart].data_privilege(word), executeRead=bool(guest and guest[0] == 'execute'), protection=protection(hart), translations=[])
                if fault_pair and pc in fault_pair[:2]:
                    role = fault_pair[:2].index(pc)
                    assert not input_fault and word & 0x707f == 0x3003 and word >> 15 & 31 == 10 and word >> 7 & 31 == 6 + role and address == ((models[hart].registers[10] + signed(word >> 20, 12)) & MASK) == fault_pair[2] + 64 * role, 'Fault-pair effective address'
                    concurrent['faultParent' + str(role)] += 1
                    if role: assert len(lsu_order[hart]) == 1 and not lsu_order[hart][0].get('done') and lsu_order[hart][0]['tag'] != tag, 'Fault pair did not overlap physical slots'
            lsu_slots[hart][tag] = access
            lsu_order[hart].append(access)
        elif kind == 'LSU_RESPONSE':
            tag, pc, fetch_tag, fault, cause, tval = (int(value, 16) for value in fields[1:])
            access = lsu_slots[hart].get(tag)
            assert access and not access.get('done') and (pc, fetch_tag) == (access['pc'], access['fetchTag']), 'LSU completion identity'
            assert all(value.get('done') for value in list(lsu_order[hart])[:list(lsu_order[hart]).index(access)]), 'LSU completed out of accepted order'
            assert not fragmented or 'event' not in access or 'response' in access, 'Parent completed before its child response'
            access.update(done=True, completion=(fault, cause, tval))
            lsu_slots[hart].pop(tag, None)
            if fault_pair and pc == fault_pair[0]:
                assert fault and len(lsu_order[hart]) == 2 and not lsu_order[hart][-1].get('parts') and any(owners[source]['event'] == ('read', fault_pair[2] + 64, 8, 0) for source in read_order), 'Fault pair lacked an in-flight younger AXI read'
                concurrent['faultPending'] += 1
            if fault_pair and pc == fault_pair[1]:
                assert not fault and concurrent['faultPending'] == 1 and concurrent['faultCancel'] > 0, 'Fault-pair completion lacked in-flight cancellation'
                concurrent['faultDrain'] += 1
        elif kind == 'LSU_CANCEL' and fault_pair:
            mask, responding, response_tag = (int(value, 16) for value in fields[1:])
            younger = next((parent for parent in lsu_order[hart] if parent['pc'] == fault_pair[1]), None)
            concurrent['faultCancel'] += int(younger is not None and bool(mask & (1 << younger['tag'])) and not (responding and response_tag == younger['tag']))
        elif kind == 'LSU_CANCEL':
            pass
        elif kind == 'IO_FETCH_WAIT':
            translation_counts['ioWaits'] += 1
            translation_counts['ioBusyWaits'] += not int(fields[3], 16)
            translation_counts['ioLoadWaits'] += any(not parent.get('done') and parent['instruction'] & 127 in (3, 7) for parent in lsu_order[hart])
        elif kind == 'TRANSLATE_REQUEST':
            port, address, privilege, fetch, write, satp, sum_enabled, mxr, atomic = (int(value, 16) for value in fields[1:10])
            management = int(fields[10], 16) if config.get('enableZicbom') else 0
            pbmte = int(fields[10 + bool(config.get('enableZicbom'))], 16) if config.get('enableSvpbmt') else 0
            parent = next((owner for owner in lsu_order[hart] if not owner.get('done') and 'event' not in owner), None) if port == 1 else None
            if fragmented and port == 1:
                candidates = [parent for parent in lsu_order[hart] if not parent.get('done') and 'event' not in parent and
                              not parent['inputFault'] and sum(part['event'][2] for part in parent.get('parts', [])) < parent['width'] and
                              pointer_address(parent['address'] + (0 if parent.get('block') else sum(part['event'][2] for part in parent.get('parts', []))),
                                              parent['maskEnabled'], parent['maskVirtual']) == address and
                              (not parent.get('block') or not parent['translations']) and
                              not any(part['expected'][1] for part in parent.get('parts', []))]
                assert len(candidates) == 1, 'Translation lacks a unique live child parent'
                parent = candidates[0]
            word = parent.get('word', parent['instruction']) if parent else 0
            assert translated and port in (0, 1) and walks[hart][port] is None, 'Overlapping translation port ownership'
            assert port != 0 or fetch and not write and not atomic and not management, 'Instruction translation changed its access class'
            assert privilege == (retired_privileges[hart] if port == 0 else models[hart].data_privilege(word)), 'Translation effective privilege'
            assert (satp, sum_enabled, mxr) == (models[hart].csrs[0x180], bool(models[hart].csrs[0x300] & (1 << 18)), bool(models[hart].csrs[0x300] & (1 << 19))), 'Translation context snapshot'
            assert pbmte == bool(config.get('enableSvpbmt') and models[hart].csrs[0x30a] >> 62 & 1), 'Translation PBMTE differs from architectural control'
            hcontext = hypervisor_context(fields, config)
            if config.get('enableHypervisorMode'):
                expected_context = models[hart].translation_context(bool(fetch), word)
                if fetch:
                    expected_context = (int(retired_virtual_modes[hart]), *expected_context[1:])
                assert hcontext == expected_context, 'H translation context snapshot differs from its accepted owner'
            walks[hart][port] = dict(port=port, address=address, privilege=privilege, kind='management' if management else 'fetch' if fetch else 'write' if write else 'read',
                               satp=satp, status=(sum_enabled << 18) | (mxr << 19), pbmte=pbmte, atomic=atomic, hcontext=hcontext, reads=[], acceptedHistory=tuple(translation_history[hart]))
            if atomic_context and port == 1 and not fragmented:
                candidates = [parent for parent in lsu_order[hart] if not parent.get('done') and not parent['inputFault'] and 'event' not in parent and parent['address'] == address]
                assert candidates and all(bool(atomic) == (parent['instruction'] & 127 == 47) for parent in candidates), 'Translation atomic class differs from live parent'
            if fragmented and port == 1:
                guest = models[hart].guest_memory(word)
                assert bool(management) == (parent.get('block') == 'management'), 'Translation management class differs from its parent'
                assert not fetch and bool(atomic) == (word & 127 == 47) and bool(write) == bool(parent.get('block') or guest and guest[0] == 'write' or word & 127 in (35, 39) or word & 127 == 47 and word >> 27 != 2), 'Data translation changed its parent access class'
                walks[hart][port]['parent'] = parent
            translation_counts['requests'] += 1
        elif kind == 'TRANSLATE_RESPONSE':
            port, physical, fault, cause = (int(value, 16) for value in fields[1:5])
            assert port in (0, 1), 'Unknown translation response port'
            walk = walks[hart][port]
            assert translated and walk and (implicit[hart] is None or implicit[hart]['port'] != port), 'Unowned translation response'
            memory_type = int(fields[5], 16) if config.get('enableSvpbmt') else 0
            result = (physical, fault, cause) + ((memory_type,) if config.get('enableSvpbmt') else ()) + guest_fault_context(fields, config)
            translation_counts['hits'] += check_translation_result(walk, result, config, models[hart], translation_history[hart])
            memory_types[hart][port] = memory_type
            if fragmented and port == 0 and not fault and not walk.get('cancelled'):
                instruction_pages[hart][walk['address'] >> 12] = physical & ~4095
            if fragmented and port == 1:
                walk['parent']['translations'].append((walk['address'], walk['kind'], walk['privilege'], walk['satp'],
                    walk['status'], physical, fault, cause, memory_type) + guest_fault_context(fields, config) + walk['hcontext'])
            translation_counts['responsesDuringPeerWalk'] += int(walkers[hart] is not None and walkers[hart] != port)
            walks[hart][port] = None
            if walkers[hart] == port:
                walkers[hart] = None
            translation_counts['responses'] += 1
        elif kind == 'WALK_REQUEST':
            address, tag, port = (int(value, 16) for value in fields[1:])
            assert translated and port in (0, 1) and walks[hart][port] and implicit[hart] is None and walkers[hart] in (None, port), 'Unowned page-table access'
            assert permitted_table_read(config, models[hart], address), 'Page walk escaped S-mode physical protection'
            implicit[hart] = dict(event=('read', address, 8, 0), tag=tag, walk=True, port=port)
            walkers[hart] = port
            translation_counts['pteReads'] += 1
        elif kind == 'WALK_RESPONSE':
            assert implicit[hart] and 'response' not in implicit[hart], 'Unowned PTE response'
            implicit[hart]['response'] = tuple(int(value, 16) for value in fields[1:])
            complete_walk(hart)
        elif kind == 'ARCH_DATA_REQUEST':
            access = architectural[hart]
            assert observed_data and (access is not None and not access.get('done') and 'event' not in access if tracked_lsu else access is None and pending[hart] is None), 'Overlapping architectural data requests'
            event = fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)
            assert event[0] in ('read', 'write', 'atomic', 'management') and int(fields[6], 16) == ((access['privilege'] if fragmented else models[hart].data_privilege()) != 0), 'Architectural access context'
            bare_fast = False
            if fragmented:
                assert access and not access['inputFault'], 'Faulted parent published a child'
                kind, address, size, _ = event
                word, privilege = access['word'], access['privilege']
                guest = models[hart].guest_memory(word)
                opcode, operation = word & 127, word >> 27
                block = access.get('block')
                expected_kind = 'management' if block == 'management' else 'write' if block or guest and guest[0] == 'write' else 'atomic' if opcode == 47 else 'write' if opcode in (35, 39) else 'read'
                assert (bool(block) or guest or opcode in (3, 7, 35, 39, 47)) and kind == expected_kind and size in (1, 2, 4, 8) and address % size == 0 and size <= access['width'], 'Child kind or shape differs from parent'
                pieces = tuple((offset, 8) for offset in range(0, access['width'], 8)) if block else tuple(fragment_ranges(access['address'], access['width']))
                index = len(access.get('parts', []))
                assert index < len(pieces) and not any(part['expected'][1] for part in access.get('parts', [])), 'Child followed terminal fragment'
                offset, expected_size = pieces[index]
                virtual = pointer_address(access['address'] + (0 if block else offset), access['maskEnabled'], access['maskVirtual'])
                bare_fast = (translated and config.get('loadQueueEntries', 1) == 2 and not config.get('enableHypervisorMode')
                             and (privilege == 3 or not (models[hart].csrs.get(0x180, 0) >> 60))
                             and not block and access['address'] % access['width'] == 0 and not access['translations'])
                if translated and direct_machine_access(config, models[hart], word, privilege):
                    assert not access['translations'], 'Machine access unexpectedly translated'
                    assert not (walks[hart][1] and walks[hart][1].get('parent') is access), 'Machine access started a walk'
                    bare_fast = True
                    concurrent['machineDirectChildren'] += 1
                assert not translated or bare_fast or access['translations'] and access['translations'][-1][0] == virtual, 'Child translation sequence differs from parent'
                physical = access['translations'][-1][5] if translated and not bare_fast else virtual
                assert size == expected_size and address == ((physical & -64) + offset if block else physical), 'Child range differs from parent'
                assert kind != 'atomic' or size == access['width'], 'Atomic access was split'
                permission_kind = 'execute' if access['executeRead'] else {2: 'read', 3: 'write'}.get(operation, 'atomic') if kind == 'atomic' else kind
                assert protection(hart) == access['protection'], 'PMP changed before child authorization'
                assert not config['pmpEntries'] or pmp_allowed(*access['protection'], address, size, permission_kind, config['physicalAddressBits'], privilege), 'Child escaped sampled PMP permission'
                permission = {'read': 'readable', 'write': 'writable', 'atomic': 'atomic', 'management': 'readable'}[kind]
                access['pma'] = any(int(r['base']) <= address and address + size <= int(r['base']) + int(r['size']) and r[permission] and (not access['executeRead'] or r['executable']) and
                                    (kind != 'atomic' or r['readable'] and r['writable'] and not r['device']) for r in config['memoryRegions'])
                if block:
                    assert cache_block_allowed(config, access['protection'], physical, block == 'zero', privilege), 'Block service escaped whole-block authorization'
                else:
                    assert size == access['width'] or any(not r['device'] and int(r['base']) <= address and address + size <= int(r['base']) + int(r['size']) for r in config['memoryRegions']), 'Split child reached device or debug storage'
                if translated and not bare_fast:
                    assert len(access['translations']) == (1 if block else len(access.get('parts', [])) + 1) and access['translations'][-1][6] == 0, 'Child lost its authorized translation'
            certificate = int(fields[7], 16)
            memory_type = int(fields[8], 16) if config.get('enableSvpbmt') else 0
            assert memory_type == (0 if bare_fast else memory_types[hart][1]), 'LSU lost its independently checked leaf type'
            assert not memory_type or certificate == 0, 'Non-cacheable demand enlarged its refill'
            assert certificate in (0, 3, 6), 'Invalid refill certificate'
            if fragmented: assert not access.get('block') and access['address'] % access['width'] == 0 or certificate == 0, 'Split child enlarged refill'
            if certificate:
                size = 1 << certificate
                assert data_cache and event[0] == 'read' and event[2] in (1, 2, 4, 8) and cacheable(event[1] & -size, size), 'Refill certificate has no cacheable demand'
                assert size <= config.get('dCacheRefillBytes', 8), 'Refill certificate exceeds configured span'
                assert not (fragmented and access['executeRead']) and protected_read(hart, event[1], event[2], access) and protected_read(hart, event[1] & -size, size, access), 'Refill certificate escaped PMP authorization'
            if tracked_lsu:
                access.update(event=event, refillSize=certificate, memoryType=memory_type)
                if memory_type == 2 or memory_type == 0 and any(region['device'] and int(region['base']) <= event[1] < int(region['base']) + int(region['size']) for region in config['memoryRegions']):
                    first_active = next((x for x in lsu_order[hart] if not x.get('done')), None)
                    order_list = list(lsu_order[hart])
                    older_done_ok = all(x.get('done') and not x['completion'][0] for x in order_list[:order_list.index(access)])
                    straight = 0 <= (access['pc'] - models[hart].pc) <= 4 * config.get('issueWidth', 1)
                    assert first_active is access and older_done_ok and (straight or config.get('enableBranchPrediction') or config.get('issueWidth', 1) >= 2), 'Device access preceded architectural authorization'
                    if not straight: access['deviceWait'] = config.get('issueWidth', 1)
            else:
                architectural[hart] = dict(event=event, tag=int(fields[5], 16), refillSize=certificate, memoryType=memory_type)
            cache_counts[hart]['accepted'] += 1
            cache_counts[hart]['reads'] += int(event[0] == 'read')
        elif kind in ('CACHE_SAMPLE', 'CACHE_STORE'):
            address, value, tag = (int(field, 16) for field in fields[1:4])
            size = int(fields[4])
            store = kind == 'CACHE_STORE'
            if store and reservation_cycle is not None: reservation_changes.append(('write', address & ~7, ((1 << size)-1) << (address % 8)))
            assert not store or writeback, 'Unexpected cache-local store'
            access = data_owner(hart, ('write' if store else 'read', address, size, value if store else 0), tag)
            assert data_cache and access and not access.get('physical') and 'expected' not in access, 'Unowned, duplicate or physically serviced cache sample'
            assert access.get('memoryType', 0) == 0, 'Non-cacheable access was served by private storage'
            assert size in (1, 2, 4, 8) and address % size == 0 and cacheable(address & ~7), 'Cache sample outside permitted cacheable RAM'
            assert store or access.get('walk') or protected_read(hart, address, size, access), 'Cache sample bypassed demand protection'
            reserved = sum(address < base + length and base < address + size for base, length in monitor.reservations.values()) if store else 0
            expected = (sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(size)), 0) if access.get('walk') else service(hart, access['event'])
            if store:
                assert fragmented or pending[hart] and not pending[hart][7], 'Cache-local store bypassed architectural authorization'
                expected = (0, 0)
            assert expected == (0 if store else value, 0), 'Cache sample differs from independent shared memory'
            if store:
                cached_writes.update(range(address, address + size))
                cache_counts[hart]['cachedStores'] += 1
                cache_counts[hart]['splitStores'] += int(fragmented and not access.get('walk') and access['address'] % access['width'] != 0)
                cache_counts[hart]['reservedStores'] += reserved
                if address == getattr(program, 'synchronization', {}).get('code'):
                    cache_counts[hart]['dirtyInstructionStores'] += 1
                if hasattr(program, 'dirty_pte') and address == program.dirty_pte[0]:
                    cache_counts[hart]['dirtyPteStores'] += 1
                if address == getattr(program, 'dirty_permission', None):
                    cache_counts[hart]['dirtyPermissionStores'] += 1
            access['expected'] = expected
            cache_counts[hart]['hits'] += int(not store and not access.get('walk'))
            cache_counts[hart]['splitHits'] += int(fragmented and not store and not access.get('walk') and access['address'] % access['width'] != 0)
            hit_addresses[hart][address] += int(not store and not access.get('walk'))
            cache_counts[hart]['hitsDuringPeerService'] += int(not store and not access.get('walk') and any(owner is not None for owner in owners.values() if owner and owner['hart'] != hart))
            (complete_walk if access.get('walk') else complete_data)(hart)
        elif kind == 'WRITEBACK_REQUEST':
            address, data, mask, tag, privileged = (int(v, 16) for v in fields[1:6])
            assert writeback and maintenance is None and active and tag == active['tag'], 'Unowned or overlapping writeback'
            if writeback_retry is not None:
                assert (hart, address, data, mask, tag) == writeback_retry, 'Failed writeback changed its requester or bytes'
            if address == getattr(program, 'dirty_permission', None):
                assert cache_counts[hart]['permissionChanges'] == 1 and cache_counts[hart]['permissionRejected'] == 1, 'Dirty recall preceded permission revocation or denied demand'
                cache_counts[hart]['permissionWritebacks'] += 1
            assert address % 8 == 0 and 0 < mask < 256 and cacheable(address, 8), 'Writeback outside cacheable words'
            assert any(r['writable'] and int(r['base']) <= address and address + 8 <= int(r['base']) + int(r['size']) for r in config['memoryRegions']), 'Writeback escaped physical write permission'
            assert privileged == 1, 'Writeback escaped trusted maintenance context'
            for byte in range(8):
                if mask >> byte & 1:
                    assert address + byte in cached_writes and data >> (8 * byte) & 255 == memory.get(address + byte, 0), 'Writeback lacks a cached store or carries stale bytes'
            if active['event'][0] == 'fetch' and address == getattr(program, 'synchronization', {}).get('code'):
                cache_counts[hart]['instructionWritebacks'] += 1
            maintenance = dict(hart=hart, address=address, data=data, mask=mask, tag=tag, bus=False, owner=int(fields[6], 16) if len(fields) == 7 else None)
            assert len(fields) in (6, 7) and (maintenance['owner'] is None or 0 <= maintenance['owner'] < harts), 'Invalid dirty-cache owner'
        elif kind == 'WRITEBACK_RESPONSE':
            fault, tag, last = (int(v, 16) for v in fields[1:])
            assert maintenance and maintenance['hart'] == hart and maintenance['bus'] and tag == maintenance['tag'] and last, 'Writeback completion identity'
            assert fault == maintenance['fault'], 'Writeback physical fault attribution'
            writeback_retry = (hart, maintenance['address'], maintenance['data'], maintenance['mask'], tag) if fault else None
            cache_counts[hart]['failedWritebacks' if fault else 'writebacks'] += 1
            maintenance = None
        elif kind == 'ARCH_DATA_RESPONSE':
            if int(fields[2], 16) and atomic_parents[hart] and atomic_parents[hart]['word'] >> 27 == 2: reservation_changes.append(('clear', hart))
            access = architectural[hart]
            assert observed_data and access and 'response' not in access, 'Unowned or duplicate architectural response'
            access['response'] = tuple(int(field, 16) for field in fields[1:])
            if not access.get('physical') and 'expected' not in access:
                assert access['response'][1] and pending[hart] is None, 'Architectural response without a cache sample or physical service'
                if not tracked_lsu:
                    first = len(models[hart].requests)
                    pending[hart] = architectural_step(hart)
                    assert pending[hart][7] and [event for event in models[hart].requests[first:] if event[0] != 'fetch'] == [access['event']], 'Unexpected cache-local rejection'
                access['localRejected'] = True
                access['expected'] = (0, 1)
                cache_counts[hart]['localRejections'] += 1
                cache_counts[hart]['rejectedReads'] += int(access['event'][0] == 'read')
            complete_data(hart)
        elif kind == 'REQUEST':
            assert active is None, 'Overlapping source ownership'
            event = fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)
            peers = [owner for owner in owners.values() if owner is not None]
            cache_operation = int(fields[6], 16) if len(fields) > 6 else 0
            memory_type = int(fields[7], 16) if len(fields) > 7 else 0
            assert cache_operation in (0, 1, 2, 3) and (writeback or cache_operation in (0, 3)), 'Unexpected internal cache operation'
            assert (cache_operation == 3) == (event[0] == 'management') and (cache_operation != 3 or config.get('enableZicbom')), 'Management service class differs from its request'
            assert not peers or read_slots > 0 and not cache_operation and len(peers) < read_slots and ordinary(event, memory_type) and all(not owner.get('cacheOperation') and ordinary(owner['event'], owner.get('memoryType', 0)) for owner in peers), 'Exclusive request overlapped physical service or exceeded read slots'
            tag = int(fields[5], 16)
            assert not dual or transport_tag == tag, 'Physical context tag disagrees with payload'
            same_client = [owner for key, owner in owners.items() if (key[0] if dual else key) == physical_source]
            assert len(same_client) < (2 if dual and physical_source % 2 else 1), 'Client context capacity exceeded'
            previous = architectural[hart]
            if previous and 'lineValue' in previous and event[0] != 'fetch':
                assert previous.get('invalidated') and not previous.get('retry') and event == previous['event'] and tag == previous['tag'], 'Clean line retried without matching write invalidation'
                del previous['lineValue']
                previous['physical'], previous['retry'] = False, True
                cache_counts[hart]['refillRetries'] += 1
            access = data_owner(hart, event, tag, expanded=True, release=cache_operation == 2) if observed_data and event[0] != 'fetch' else None
            expected_type = memory_types[hart][0] if event[0] == 'fetch' else access.get('memoryType', 0) if access and cache_operation != 2 else 0
            assert memory_type == expected_type and (not memory_type or event[2] <= 8), 'Physical service lost its leaf type or widened a non-cacheable access'
            if event[0] == 'fetch' and memory_type == 2:
                pcs = (models[hart].pc, (models[hart].pc + 2) & MASK) if config.get('enableC') else (models[hart].pc,)
                assert event[1] in [models[hart].translate(pc, 'fetch') for pc in pcs] and event[2] <= 4, 'IO fetch preceded architectural authorization'
            privilege = 1 if access and access.get('walk') else fetch_privileges[hart] if event[0] == 'fetch' else access['privilege'] if access and 'privilege' in access else models[hart].data_privilege()
            active = dict(hart=hart, event=event, tag=tag, cacheOperation=cache_operation, memoryType=memory_type, bus=False, response=None, expectedPrivileged=privilege != 0)
            owners[source] = active
            if fragmented and event[0] == 'fetch':
                active['instructionEpoch'] = instruction_epoch[hart]
            if fragmented and event[0] == 'fetch':
                context = fetch_protection[hart]
                assert context and pmp_allowed(context[1], context[2], event[1], event[2], 'fetch', config['physicalAddressBits'], fetch_privileges[hart]), 'Physical fetch escaped sampled PMP permission'
            if event[0] == 'fetch' and event[2] == 64:
                assert config.get('enableBurstRefill') and event[1] % 64 == 0, 'Unconfigured or unaligned line read'
                context = fetch_protection_by_tag[hart].get(tag) if wide_fetch else fetch_protection[hart]
                assert context and context[0] == tag, 'Line lacks its architectural protection owner'
                assert pmp_allowed(context[1], context[2], event[1], 64, 'fetch',
                                   config['physicalAddressBits'], privilege), 'Line escaped whole-range PMP authorization'
            if event[2] == 64:
                if event[0] == 'read':
                    assert config.get('dCacheRefillBytes', 8) == 64 and access and not access.get('walk'), 'Unconfigured data line or page-table expansion'
                active.update(chunks=deque(), beat=0, chunk=0, lineFault=False)
            if access and cache_operation in (0, 3):
                expanded = event != access['event']
                assert 'expected' not in access and not access.get('physical'), 'Physical request lacks unique architectural ownership'
                assert not expanded or not access.get('retried'), 'Expanded refill repeated after retry'
                if access.get('retry'):
                    assert not expanded and not access.get('retried'), 'Refill fault did not retry the exact demand once'
                    access['retried'] = True
                if expanded:
                    assert not access.get('executeRead') and cacheable(event[1], event[2]) and protected_read(hart, event[1], event[2], access), 'Expanded read lacks complete physical authorization'
                access['physical'] = True
                active['walk'] = access.get('walk', False)
                active['expanded'] = expanded
                active['access'] = access
                cache_counts[hart]['physicalReads'] += int(event[0] == 'read' and not active['walk'])
                cache_counts[hart]['splitPhysicalReads'] += int(fragmented and not active['walk'] and event[0] == 'read' and access['address'] % access['width'] != 0)
                if event[0] == 'read' and not active['walk']:
                    cache_counts[hart]['lineReads'] += int(event[2] == 64)
            if event[0] == 'atomic':
                instruction_address = models[hart].translate(models[hart].pc, 'fetch')
                instruction = sum(memory.get(instruction_address + byte, 0) << (8 * byte) for byte in range(4))
                operation = instruction >> 27
                assert instruction & 127 == 47 and (instruction >> 12) & 7 in (2, 3) and operation in (*ATOMIC_OPERATIONS, 2, 3)
                assert operation != 2 or (instruction >> 20) & 31 == 0
                parent = atomic_parents[hart]
                assert parent and parent['pc'] == models[hart].pc and parent['word'] >> 27 == operation and active['tag'] == parent['slot' if dual else 'tag'], 'Atomic service lacks its accepted parent'
                active.update(operation=operation, eligible=operation == 3 and parent['candidate'] == event[1:3])
            sources.add(2 * hart + int(event[0] != 'fetch'))
            if tag in tags and tags[tag] != hart:
                collisions.add(tag)
            tags[tag] = hart
        elif kind == 'ACCESS_PRIVILEGE':
            assert active and active['hart'] == hart and not active.get('privilegeMetadata'), 'Unowned access privilege'
            assert int(fields[1], 16) == active['expectedPrivileged'], 'Accepted access privilege differs from architectural context'
            active['privilegeMetadata'] = True
        elif kind == 'ATOMIC':
            assert active and active['hart'] == hart and active['event'][0] == 'atomic' and not active.get('atomicMetadata')
            assert tuple(int(value, 16) for value in fields[1:]) == (active['operation'], int(active['eligible'])), 'Atomic request metadata differs from instruction/local LR pair'
            active['atomicMetadata'] = True
        elif kind == 'LOCAL_REQUEST':
            assert device is not None and active and active['hart'] == hart and not active['bus']
            event = fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)
            assert event == active['event'] and int(fields[5], 16) == active['tag'], 'Local request identity'
            assert device.base <= event[1] < device.base + 65536, 'Local request outside platform window'
            active.update(bus=True, local=True, response=service(hart, event, local=True))
        elif kind == 'LOCAL_RESPONSE':
            assert device is not None and active and active['hart'] == hart and active.get('local') and not active.get('localResponse')
            data, fault, tag = (int(value, 16) for value in fields[1:])
            assert (data, fault) == active['response'] and tag == active['tag'], 'Local response value or identity'
            active['localResponse'] = True
        elif kind == 'BUS':
            axi_transactions += 1
            event = fields[1], int(fields[2], 16), int(fields[3]), int(fields[4], 16)
            if event[0] == 'writeback':
                assert writeback and maintenance and maintenance['hart'] == hart and not maintenance['bus'], 'Unowned physical writeback'
                assert event[1:] == (maintenance['address'], 8, maintenance['data']) and int(fields[5], 16) == maintenance['mask'], 'Physical writeback payload or strobes changed'
                maintenance['bus'] = True
                maintenance['fault'] = int(event[1] == program.faults.get('write') or writeback_failures > 0)
                writeback_failures -= int(writeback_failures > 0)
                if not maintenance['fault']:
                    if window and maintenance['owner'] is not None:
                        reservation_wb.update(h for h, (start, length) in monitor.reservations.items() if h != maintenance['owner'] and start == program.lrsc['counter'] and length == 4
                            and start & ~7 == event[1] and not any(maintenance['mask'] >> byte & 1 and start <= event[1]+byte < start+length for byte in range(8)))
                    physical_write(event[1], 8, event[3], maintenance['mask'])
                continue
            if not writeback and config.get('dCacheRefillBytes', 8) == 64 and invalidating_write(active):
                targets = set(range(harts)) - ({hart} if active['event'][0] == 'write' else set())
                assert active.get('invalidated', set()) == targets, 'CPU write escaped required cache invalidations'
            assert device is None or not device.base <= event[1] < device.base + 65536, 'Platform request escaped to AXI'
            if event[0] in ('exclusive_read', 'exclusive_write'):
                assert active and active['hart'] == hart and active['event'][0] == 'atomic'
                _, address, size, addend = active['event']
                assert event[1:3] == (address, size) and size in (4, 8)
                if event[0] == 'exclusive_read':
                    assert active['operation'] != 3 and active.get('phase') in (None, 'retry') and event[3] == 0
                    active.update(bus=True, phase='read')
                    if active['operation'] == 2: reservation_changes.append(('begin', hart, address, size))
                    read_started(source)
                else:
                    if active['operation'] == 3:
                        assert active.get('phase') is None and active['eligible'] and event[3] == addend, 'SC without a matching local LR or incorrect operand'
                        active.update(bus=True, old=sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(size)))
                    else:
                        assert active['operation'] in ATOMIC_OPERATIONS and active['phase'] == 'write' and event[3] == atomic_value(active['operation'], active['old'], addend, size)
                    active['phase'] = 'response'
                continue
            assert active and active['hart'] == hart and active['event'] == event and not active['bus']
            active['bus'] = True
            if event[0] in ('read', 'fetch'):
                read_started(source)
            if event[0] == 'read' and not active.get('walk'):
                cache_counts[hart]['axiReadAddresses'] += 1
                cache_counts[hart]['axiReadBytes'] += event[2]
            if event[0] == 'write':
                service(hart, event)
                if writeback and event[1] != program.faults.get('write'):
                    physical_write(event[1], event[2], event[3])
                active['response'] = (0, int(event[1] == program.faults.get('write')))
        elif kind == 'LINE_BEAT':
            assert active and active['hart'] == hart and active['bus'] and active['event'][0] in ('read', 'fetch') and active['event'][2] == 64, 'Unowned line beat'
            address, response, data, last = (int(value, 16) for value in fields[1:])
            bus_bytes = config['axiDataBits'] // 8
            expected_address = active['event'][1] + bus_bytes * active['beat']
            expected = sum(physical_memory.get(expected_address + byte, 0) << (8 * byte) for byte in range(bus_bytes))
            fault = expected_address <= program.faults.get(active['event'][0], -1) < expected_address + bus_bytes
            assert (address, response, data, last) == (expected_address, 2 if fault else 0, expected, int(active['beat'] == 64 // bus_bytes - 1)), 'Line beat data, order, error or last differs from independent memory'
            for byte in range(0, bus_bytes, 8):
                active['chunks'].append(((data >> (8 * byte)) & MASK, int(fault or active['lineFault'])))
            active['lineFault'] |= fault
            if active['event'][0] == 'fetch' and not fault:
                sample_instruction(hart, expected_address, bus_bytes, expected, active.get('instructionEpoch'))
            active['beat'] += 1
            line_beats += 1
            cache_counts[hart]['lineBeats'] += int(active['event'][0] == 'read')
            if last:
                read_completed(source)
        elif kind == 'READ':
            assert active and active['hart'] == hart and active['bus'] and active['response'] is None
            access, address, size, _ = active['event']
            read_completed(source)
            expected = sum(physical_memory.get(address + byte, 0) << (byte * 8) for byte in range(size))
            if writeback and cacheable(address, size):
                assert expected == sum(memory.get(address + byte, 0) << (byte * 8) for byte in range(size)), 'Physical read preceded required dirty recall'
            if access == 'atomic':
                assert active['phase'] == 'read'
                response = 2 if address <= program.faults.get('read', -1) < address + size else 0 if address == program.faults.get('exclusive') else 1
                assert tuple(int(v, 16) for v in fields[1:]) == (address, response, expected)
                active.update(old=expected, phase='write' if response == 1 else 'complete')
                if response == 1:
                    if window:
                        reservation_wb.discard(hart); reservation_peer.discard(hart)
                        reservation_peer.update(h for h, (start, length) in monitor.reservations.items() if active['operation'] == 2 and h != hart and start == address == program.lrsc['counter'] and length == size == 4)
                    monitor.reserve(hart, address, size)
                    reservation_max = max(reservation_max, len(monitor.reservations))
                    if active['operation'] == 2:
                        service(hart, active['event'])
                        active.update(response=(expected, 0), phase='complete')
                if response != 1:
                    service(hart, active['event'], atomic_fault=True)
                    active['response'] = (expected, 1)
                continue
            fault = address <= program.faults.get(access, -1) < address + size if access == 'read' else address == program.faults.get(access)
            assert tuple(int(v, 16) for v in fields[1:]) == (address, 2 if fault else 0, expected)
            if access == 'read' and not active.get('walk'):
                overtaken += sum(record is not None for h, record in enumerate(pending) if h != hart)
                if not active.get('expanded') or not fault:
                    service(hart, architectural[hart]['event'] if active.get('expanded') else active['event'])
            if access == 'fetch' and not fault:
                sample_instruction(hart, address, size, expected, active.get('instructionEpoch'))
            active['response'] = (expected, int(fault))
        elif kind == 'INTERFERE':
            assert active and active['hart'] == hart and active['phase'] == 'response' and failures > 0
            address, value = (int(v, 16) for v in fields[1:])
            previous = sum((physical_memory if writeback else memory).get(address + byte, 0) << (8 * byte) for byte in range(8))
            assert address == active['event'][1] and value == (previous + program.interference) & MASK
            for byte in range(8):
                memory[address + byte] = (value >> (8 * byte)) & 255
            if writeback:
                physical_write(address, 8, value)
            else: monitor.write(address, 8)
            failures -= 1
            active['phase'] = 'interference'
        elif kind == 'WRITE':
            assert active and active['hart'] == hart and active['phase'] in ('response', 'interference')
            address, response = (int(v, 16) for v in fields[1:])
            assert address == active['event'][1]
            fault = address == program.faults.get('write')
            success = not fault and monitor.conditional(hart, address, active['event'][2])
            assert response == (2 if fault else 1 if success else 0), 'Exclusive response differs from independent endpoint monitor'
            if writeback and success:
                value = active['event'][3] if active['operation'] == 3 else atomic_value(active['operation'], active['old'], active['event'][3], active['event'][2])
                physical_write(address, active['event'][2], value)
            active['phase'] = 'retry' if response == 0 and active['operation'] != 3 else 'complete'
            if active['operation'] == 3:
                active['scSuccess'] = success
                reservation_windows += int(success and hart in reservation_wb & reservation_peer)
                reservation_wb.discard(hart); reservation_peer.discard(hart)
                sc_results[hart, success] += int(not fault)
                service(hart, active['event'], atomic_fault=fault)
                active['response'] = (0 if success else 1, int(fault))
            elif response:
                service(hart, active['event'], atomic_fault=fault)
                active['response'] = (active['old'], int(fault))
        elif kind == 'RESPONSE':
            assert active and active['hart'] == hart, 'Response to the wrong hart'
            assert not config.get('enableUserMode') or active.get('privilegeMetadata'), 'Missing accepted access privilege'
            channel, data, fault, tag = (int(v, 16) for v in fields[1:5])
            last = int(fields[5], 16) if len(fields) > 5 else 1
            if fault and last and active.get('operation') == 2: reservation_changes.append(('clear', hart))
            if active.get('cacheOperation') == 3:
                assert channel == 1 and tag == active['tag'] and last and not active['bus'] and not fault and data == 0 and maintenance is None, 'Management completion preceded its internal service'
                if data_cache and not writeback and config.get('dCacheRefillBytes', 8) == 64:
                    assert active.get('invalidated', set()) == set(range(harts)), 'Management omitted a private-cache invalidation'
                access = architectural[hart]
                assert access and access.get('physical') and 'expected' not in access, 'Unowned management completion'
                access['expected'] = service(hart, active['event'])
                complete_data(hart)
                transactions += 1
                owners.pop(source); active = None
                continue
            if active.get('cacheOperation'):
                assert channel == 1 and tag == active['tag'] and last and not fault and data == 0 and maintenance is None, 'Internal cache operation completion'
                transactions += 1
                owners.pop(source); active = None
                continue
            if active['event'][2] == 64 and active['bus']:
                assert channel == int(active['event'][0] != 'fetch') and tag == active['tag'] and active['chunks'], 'Line chunk has wrong owner or precedes physical service'
                expected_data, expected_fault = active['chunks'].popleft()
                assert (data, fault, last) == (expected_data, expected_fault, int(active['chunk'] == 7)), 'Line chunk value, fault or terminal placement'
                if channel and active['chunk'] == (architectural[hart]['event'][1] & 63) // 8:
                    active['demandData'] = expected_data
                active['chunk'] += 1
                if not last:
                    continue
                assert active['beat'] == 64 // (config['axiDataBits'] // 8) and not active['chunks'], 'Incomplete line completion'
                transactions += 1
                if channel:
                    access = architectural[hart]
                    if active['lineFault']:
                        assert pending[hart] is None and 'response' not in access and not access.get('retry'), 'Line fault published or retried more than once'
                        access['physical'], access['retry'] = False, True
                        cache_counts[hart]['refillRetries'] += 1
                    else:
                        access['lineValue'] = (active['demandData'] >> (8 * (access['event'][1] & 7))) & ((1 << (8 * access['event'][2])) - 1)
                        complete_data(hart)
                owners.pop(source); active = None
                continue
            assert last, 'Scalar completion must be terminal'
            transactions += 1
            assert channel == int(active['event'][0] != 'fetch') and tag == active['tag']
            if not active['bus']:
                assert not active.get('expanded'), 'Authorized expanded read was locally rejected'
                if not fault and active['event'][0] == 'atomic' and active['operation'] == 3 and not active['eligible']:
                    service(hart, active['event'])
                    assert data == 1, 'SC without local reservation must fail without bus traffic'
                    sc_results[hart, False] += 1
                else:
                    assert fault, 'Locally rejected request did not fault'
                if channel and fault and tracked_lsu and not fragmented and active['event'][0] == 'read':
                    active['access']['localRejected'] = True
                    cache_counts[hart]['localRejections'] += 1
                elif channel and fault and not (fragmented and active['event'][0] in ('read', 'write')):
                    assert pending[hart] is None
                    first = len(models[hart].requests)
                    pending[hart] = architectural_step(hart)
                    requests = [event for event in models[hart].requests[first:] if event[0] != 'fetch']
                    assert requests == [active['event']], 'Unexpected locally rejected request'
                    assert pending[hart][7]
                    if active['event'][0] == 'atomic':
                        assert (models[hart].atomic_operation, models[hart].sc_eligible) == (active['operation'], active['eligible'])
                        assert not atomic_metadata or active.get('atomicMetadata'), 'Missing rejected atomic metadata'
            else:
                expected_data, expected_fault = active['response']
                assert fault == expected_fault and (fault or data == expected_data), 'Response data or fault mismatch'
                assert not active.get('local') or active.get('localResponse'), 'Core response preceded local service'
            if observed_data and channel:
                access = implicit[hart] if active.get('walk') else architectural[hart]
                assert access and access.get('physical') and 'expected' not in access
                if active.get('expanded') and fault:
                    assert pending[hart] is None and 'response' not in access and not access.get('retry'), 'Expanded fault published or retried more than once'
                    access['physical'], access['retry'] = False, True
                    cache_counts[hart]['refillRetries'] += 1
                    owners.pop(source); active = None
                    continue
                access['expected'] = (((data >> (8 * (access['event'][1] & 7))) & ((1 << (8 * access['event'][2])) - 1)), 0) if active.get('expanded') else active['response'] if active['bus'] else (1, 0) if not fault else (0, 1)
                cache_counts[hart]['expandedReads'] += int(active.get('expanded', False))
                (complete_walk if active.get('walk') else complete_data)(hart)
            owners.pop(source); active = None
        elif kind == 'IRQ':
            if device is None:
                models[hart].set_interrupts(int(fields[1], 16))
                interrupt_dirty = True
                if models[hart].csrs[0x304] & models[hart].read_csr(0x344):
                    waiting[hart] = False
            else:
                mip = models[hart].csrs[0x344]
                assert int(fields[1], 16) == (((mip >> 3) & 1) | ((mip >> 6) & 2) | ((mip >> 9) & 4)), 'Retirement IRQ disagrees with cycle sample'
        elif kind == 'TRAP_CONTEXT':
            assert enable_h and len(fields) == 7, 'Invalid H trap observation'
            observed_traps[hart].append(tuple(int(value, 16) for value in fields[1:]))
            check_trap_context(hart)
        elif kind == 'TRACE':
            assert not waiting[hart], 'Architectural event while waiting without a wakeup'
            observed = (int(fields[1], 16), int(fields[2], 16), int(fields[3], 16), int(fields[4], 16),
                        int(fields[5], 16), int(fields[6], 16), int(fields[7], 16), int(fields[8], 16),
                        int(fields[9], 16), int(fields[10], 16))
            stalled = wait_owners.pop((hart, observed[1], observed[2]), 0)
            reservation_waits[hart] += int(stalled > 0 and not observed[7])
            if observed[7]:
                wait_owners = {key: value for key, value in wait_owners.items() if key[0] != hart}
            if fault_pair: assert observed[1] != fault_pair[1], 'Cancelled younger load retired'
            rtag_cur = retire_tags[hart].get(observed[0])
            is_early = (observed[1], rtag_cur) in early_loads[hart] if rtag_cur is not None else False
            for queued in lsu_order[hart]:
                if 'deviceWait' in queued:
                    if queued['pc'] == observed[1]: del queued['deviceWait']
                    else:
                        queued['deviceWait'] -= 1
                        assert not observed[7] and queued['deviceWait'] > 0, 'Device access preceded architectural authorization'
            if tracked_lsu and not is_early and lsu_order[hart] and lsu_order[hart][0]['pc'] == observed[1]:
                access = lsu_order[hart][0]
                assert access.get('done') and access['instruction'] == observed[2], 'Retirement preceded its LSU completion'
                assert access['completion'] == (observed[7], observed[8], observed[9]), 'Retirement changed the LSU fault context'
                if not fragmented and 'event' in access:
                    assert access.get('complete'), 'Retirement preceded its data response'
                if fragmented:
                    if pending[hart] is None:
                        pending[hart] = retire_parts(hart, access)
                    else:
                        assert len(access.get('parts', [])) == 1 and access['parts'][0]['event'][0] == 'atomic', 'Ordinary parent advanced before retirement'
                elif access.get('localRejected'):
                    assert pending[hart] is None, 'Local rejection overlapped pending retirement'
                    first = len(models[hart].requests)
                    pending[hart] = architectural_step(hart)
                    assert pending[hart][7] and [event for event in models[hart].requests[first:] if event[0] != 'fetch'] == [access['event']], 'Unexpected cache-local rejection'
                elif access.get('event', (None,))[0] == 'read':
                    service(hart, access['event'], read_value=access['expected'][0], replay=True)
                elif 'event' not in access:
                    assert access['completion'][0] and pending[hart] is None, 'Unserviced LSU operation did not fault'
                    pending[hart] = architectural_step(hart)
                    assert pending[hart][7], 'LSU-local rejection differs from instruction model'
                lsu_order[hart].popleft()
                if lsu_slots[hart].get(access['tag']) is access:
                    del lsu_slots[hart][access['tag']]
            if translated and maintain_translation_history(observed, config, models[hart], translation_history[hart]):
                for walk in walks[hart]:
                    if walk:
                        walk['stale'] = True
            eligible, owned = models[hart].interrupt_cause(), pending[hart] is not None or bool(pending_prefix[hart])
            if pending_prefix[hart]:
                wanted = pending_prefix[hart].popleft()
            elif pending[hart] is not None:
                assert dual or active is None or active['hart'] != hart or active['event'][0] == 'fetch' or active.get('walk') and active['access']['port'] == 0, 'Memory operation retired before its response'
                assert dual or not observed_data or architectural[hart] is None, 'Memory operation retired before architectural response'
                wanted, pending[hart] = pending[hart], None
            elif observed[8] >> 63:
                wanted = models[hart].interrupt()
                interrupts[hart] += 1
                causes[hart, wanted[8] & 63] += 1
            else:
                first = len(models[hart].requests)
                rtag = retire_tags[hart].pop(observed[0], None)
                el_key = (observed[1], rtag) if rtag is not None else None
                if el_key in early_loads[hart]:
                    el_word = early_loads[hart].pop(el_key)
                    def early_access(address, size, kind, data):
                        assert kind == 'read' and cacheable(address & ~7) and models[hart].data_privilege() == 3, 'Early-load bypassed privilege or cacheability'
                        assert all(models[hart].pmp_config(i) & 0x98 == 0 for i in range(config['pmpEntries'])), 'Early-load bypassed active PMP'
                        expected_val = sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(size))
                        observed_val = (el_word >> (8 * (address & 7))) & ((1 << (8 * size)) - 1)
                        assert observed_val == expected_val, 'Early-load cache word differs from independent shared memory'
                        return expected_val
                    models[hart].external_access = early_access
                    wanted = architectural_step(hart)
                    models[hart].external_access = no_service
                else:
                    wanted = architectural_step(hart)
                    assert not observed_data or not any(event[0] != 'fetch' for event in models[hart].requests[first:]), 'Retirement omitted an architectural data request'
            if eligible and not wanted[7]:
                deferred[hart] = defer_interrupt(wanted, retirement_groups[hart], deferred[hart], owned, config.get('loadQueueEntries', 1), bool(lsu_order[hart]))
            else:
                deferred[hart] = None
            fetch_checks[hart].send((line, fields))
            models[hart].requests.clear()
            models[hart].bus.clear()
            if hasattr(models[hart], 'request_privileges'):
                models[hart].request_privileges.clear()
            retired_privileges[hart] = getattr(models[hart], 'privilege', 3)
            retired_virtual_modes[hart] = models[hart].virtual_mode
            assert observed == wanted, f'{name} hart {hart}:\nactual {observed}\nexpected {wanted}'
            if config.get('enableHypervisorMode') and wanted[7]:
                expected_traps[hart].append(models[hart].trap_metadata)
                check_trap_context(hart)
            if config.get('enableA', True) and wanted[2] & 127 == 47 and (not wanted[7] or wanted[8] in (4, 5, 6, 7, 13, 15, 21, 23)):
                assert atomic_parents[hart] and atomic_parents[hart]['pc'] == wanted[1], 'Atomic retirement lacks accepted parent'
            if atomic_parents[hart] and atomic_parents[hart]['pc'] == wanted[1]: atomic_parents[hart] = None
            if fragmented and not wanted[7] and wanted[2] & 0x707f == 0x100f:
                instruction_epoch[hart] += 1
                instruction_bytes[hart].clear()
            if memory_outcomes and observed[1] == memory_outcomes['loadPc']:
                assert not observed[7] and observed[4:6] == (5, 1) and hart not in outcome_loads, 'Memory outcome load did not retire once'
                outcome_loads[hart] = observed[6]
            models[hart].observe_retirement(wanted)
            work = getattr(program, 'data_cache', {}).get('work')
            if work and work['begin'] <= observed[1] <= work['end']:
                work_records[hart].append(observed[1:])
            if wanted[1] == getattr(program, 'permission_update_pc', None):
                assert cache_counts[hart]['dirtyPermissionStores'] == 1 and not wanted[7], 'Permission update lacks a prior authorized cached store'
                cache_counts[hart]['permissionChanges'] += 1
            if wanted[7] and wanted[8] == 7 and wanted[9] == getattr(program, 'dirty_permission', None):
                cache_counts[hart]['permissionRejected'] += 1
            if hasattr(program, 'dirty_pte') and wanted[2] in (0x12000073, 0x16000073) and cache_counts[hart]['dirtyPteStores']:
                translation_counts['dirtyPteBarriers'] += 1
            wake[hart] = bool(models[hart].csrs[0x304] & models[hart].read_csr(0x344))
            wake_mask = (wake_mask & ~(1 << hart)) | (int(wake[hart]) << hart)
            if enable_sstc and (wanted[7] or (wanted[2] & 127) == 0x73):
                interrupt_dirty = True
            if wanted[7]:
                waiting[hart] = False
                if tracked_lsu:
                    assert all(access.get('done') for access in lsu_order[hart]), 'Trap changed context before accepted reads drained'
                    lsu_order[hart].clear(); lsu_slots[hart].clear()
            elif wanted[2] == 0x10500073:
                waiting[hart] = config['enableInterrupts'] and not wake[hart]
                if waiting[hart]:
                    wait_started[hart] = device.cycle + 1 if device is not None else models[hart].counter_cycle + 1 if enable_counters else 0
            waiting_mask = (waiting_mask & ~(1 << hart)) | (int(waiting[hart]) << hart)
            events += 1
            if harts > 1 and owners and any(owner is not None for owner in owners.values() if owner and owner['hart'] != hart):
                concurrent['trapDuringPeerService'] += int(bool(wanted[7]))
                concurrent['redirectDuringPeerService'] += int(wanted[3] != wanted[1] + 4)
            if not wanted[7] and wanted[1] == program.stop:
                finished.add(hart)
    required_cover = (0, 1) if memory_outcomes else range(6) if any(effects.values()) else (3,)
    assert len(covers) == 1 and len(covers[0]) == 6 and (harts == 1 or all(covers[0][i] for i in required_cover)), 'Missing AXI scheduling coverage'
    if software_output:
        assert passed, 'Software simulation did not finish'
        assert results == [(hart, 1) for hart in range(harts)], 'Test memory did not contain per-hart success'
        assert all(reservation_waits[hart] for hart in software.get('requiredWaitingHarts', [])), 'Software omitted a real successful reservation wait'
        if writeback:
            assert physical_results == [(hart, sum(physical_memory.get(software['results'] + 8 * hart + byte, 0) << (8 * byte) for byte in range(8))) for hart in range(harts)], 'Physical result snapshot differs from bus memory'
    if device is not None or config.get('enableCounters'):
        for hart in range(harts):
            if waiting[hart]:
                sleep_cycles[hart] += (device.cycle if device is not None else models[hart].counter_cycle) - wait_started[hart] + 1
    assert finished == set(range(harts)) and all(record is None for record in pending)
    assert all(not queue for queue in (*observed_traps, *expected_traps)), 'Missing or unowned H trap metadata'
    assert all(owner is None or owner['event'][0] == 'fetch' for owner in owners.values()), 'Unretired data access at completion'
    assert all(not slots for slots in lsu_slots) if tracked_lsu else all(access is None for access in architectural), 'Uncompleted architectural data access'
    assert not reservation_changes and not any(atomic_parents), 'Incomplete atomic observation cycle or parent'
    assert failures == 0, 'Exclusive failure stimulus was not consumed'
    assert writeback_failures == 0 and writeback_retry is None, 'Failed dirty writebacks did not complete their retries'
    if hasattr(program, 'dirty_pte'):
        assert sum(c['dirtyPteStores'] for c in cache_counts) == 1 and translation_counts['dirtyPteReads'] == 1, 'Missing dirty PTE store or synchronized page walk'
    if hasattr(program, 'dirty_permission'):
        assert sum(c['permissionWritebacks'] for c in cache_counts) == 1, 'Missing dirty recall after permission revocation'
    assert not atomic_metadata or observed_reservations == reservation_max, 'Exclusive monitor coverage differs from independent reservations'
    if harts > 1:
        assert sources == set(range(2 * harts)) and collisions, 'Missing source or cross-hart tag collision'
    expected_interrupts = (Counter({hart: 2 * program.platform['rounds'] for hart in range(harts)}) if hasattr(program, 'platform') else
                           Counter({program.interrupts.get('hart', 0): program.interrupts['mask'].bit_count()}) if hasattr(program, 'interrupts') else Counter())
    if software and software['kind'] == 'zephyr':
        assert all(causes[hart, 3] and causes[hart, 7] and not causes[hart, 11] for hart in range(harts)), 'Missing per-hart software/timer progress'
    elif software:
        expected_causes = Counter((hart, cause) for hart in range(harts) for cause in software['expectedInterruptCauses'])
        assert causes == expected_causes, f'Software interrupt causes: {causes} != {expected_causes}'
    else:
        assert interrupts == expected_interrupts, f'Interrupt isolation: {interrupts} != {expected_interrupts}'
    if hasattr(program, 'lrsc'):
        job = program.lrsc
        if window: assert reservation_windows, 'Missing held reservation across peer LR and adjacent dirty writeback'
        word = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8))
        witnesses = [[word(job['witnesses'] + hart * job['stride'] + 8 * round) for round in range(job['rounds'])] for hart in range(harts)]
        counter = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(job.get('size', 8)))
        if job.get('size') == 4:
            assert all(counter(job['counter'] - 4 + (0 if job['shared'] else 8 * hart)) == 87 for hart in range(harts)), 'Word atomic corrupted adjacent bytes'
            if writeback:
                assert sum(c['writebacks'] for c in cache_counts), 'Word atomic did not recall dirty ownership'
        if job['shared']:
            assert counter(job['counter']) == job['rounds'] * harts
            assert sorted(value for group in witnesses for value in group) == list(range(job['rounds'] * harts)), 'Lost or duplicate conditional store'
        else:
            assert all(counter(job['counter'] + 8 * hart) == job['rounds'] and witnesses[hart] == list(range(job['rounds'])) for hart in range(harts)), 'Private LR/SC result mismatch'
            assert reservation_max >= min(harts, 2), 'Independent exclusive IDs were not simultaneously live'
        assert all(sc_results[hart, True] == job['rounds'] for hart in range(harts)), 'Missing per-hart successful SC'
    elif harts > 1 and 'atomic' in name:
        word = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8))
        assert word(base + 0x1800) == 4 * harts + 14, 'Lost or duplicate atomic update'
        old = [word(base + 0x2000 + hart * 64 + i * 8) for hart in range(harts) for i in range(4)]
        assert sorted(old) == list(range(14, 14 + 4 * harts)), 'Atomic old-value uniqueness'
    if memory_outcomes: assert set(outcome_loads) == set(range(harts)), 'Missing memory outcome load'
    for hart, model in enumerate(models):
        if software:
            word = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8))
            assert word(software['results'] + 8 * hart) == 1 and successful_stores[hart] == 1, 'Software did not publish success exactly once'
            assert console[hart].decode('ascii') == software['expectedConsole'][hart], 'Missing or incorrect per-hart software console'
        elif memory_outcomes:
            assert model.registers[23] == 0 and effects[hart, memory_outcomes['addresses'][hart]] == 1, 'Memory outcome work incomplete'
        elif hasattr(program, 'parallel_reads'):
            job = program.parallel_reads
            for offset, expected in ((0, job['rounds'] * (hart + 1)), (8, hart + 1)):
                address = job['results'] + 16 * hart + offset
                assert sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8)) == expected, 'Concurrent read checksum'
                assert effects[hart, address] == 1, 'Repeated concurrent read publication'
        elif hasattr(program, 'platform'):
            rounds, tasks = program.platform['rounds'], program.platform['rounds'] * harts
            word = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8))
            assert model.registers[23:25] == [rounds, rounds], 'Missing per-hart software or timer interrupt'
            assert causes[hart, 3] == rounds and causes[hart, 7] == rounds, 'Wrong platform interrupt causes'
            assert word(base + 0x1810) == tasks and model.registers[19] == tasks * (tasks + 1) // 2, 'Distributed task checksum'
            assert [word(base + 0x2400 + 8 * ticket) for ticket in range(tasks)] == list(range(1, tasks + 1)), 'Lost platform work'
            assert all(sum(effects[h, base + 0x2400 + 8 * ticket] for h in range(harts)) == 1 for ticket in range(tasks)), 'Repeated platform work'
            assert device.software[hart] == 0 and device.compare[hart] == MASK, 'Interrupt sources left asserted'
            assert not program.platform.get('wait') or sleep_cycles[hart] >= program.platform['rounds'], 'Missing real per-hart wait cycles'
        elif hasattr(program, 'synchronization'):
            word = lambda address: sum(memory.get(address + byte, 0) << (8 * byte) for byte in range(8))
            tasks = program.synchronization['rounds'] * harts
            if program.synchronization.get('dirtyCode'):
                assert sum(c['dirtyInstructionStores'] for c in cache_counts) == 1 and sum(c['instructionWritebacks'] for c in cache_counts) == 1, 'Missing dirty instruction write and fetch-triggered recall'
            assert word(base + 0x1810) == tasks, 'Work allocation count'
            assert [word(base + 0x2000 + 8 * ticket) for ticket in range(tasks)] == list(range(1, tasks + 1)), 'Lost or duplicate work'
            assert all(sum(effects[h, base + 0x2000 + 8 * ticket] for h in range(harts)) == 1 for ticket in range(tasks)), 'Repeated task execution'
            assert effects[hart, base + 0x1810] == program.synchronization['rounds'], 'Hart did not execute every work round'
            assert all(word(base + offset) == harts for offset in (0x1800, 0x1818, 0x1820, 0x1828, 0x1830)), 'Incomplete repeated barrier'
            assert word(base + 0x2400 + 64 * hart) == 3 and word(base + 0x2408 + 64 * hart) == 9, 'Instruction publication did not replace warmed code'
            assert model.registers[19] == tasks * (tasks + 1) // 2, 'Distributed work checksum'
        elif harts > 1 and 'atomic' in name and not hasattr(program, 'lrsc'):
            assert model.registers[18] == harts * (harts + 1) // 2, 'Release/acquire publication'
        elif harts > 1 and not hasattr(program, 'lrsc') and not hasattr(program, 'data_cache') and not name.startswith('user_'):
            assert model.registers[8] == (hart + 1) % harts + 1, 'Mailbox exchange did not complete'
            assert model.registers[12] == 1 and effects[hart, base + 0x5100] == 1, 'Private data or device effect'
            assert model.registers[17] == hart and (name == 'interrupt' or model.registers[19] == hart), 'Hart identity or read-only CSR'
        if name == 'protection':
            assert effects[hart, base + 0x1800] == int(hart != 0), 'PMP isolation'
        try:
            fetch_checks[hart].send(None)
        except StopIteration:
            pass
    if data_cache:
        assert all(count['accepted'] == count['completed'] and count['reads'] == count['hits'] + count['physicalReads'] - count['refillRetries'] + count['rejectedReads'] for count in cache_counts), 'Cached read accounting differs from architectural requests'
    if data_cache and hasattr(program, 'data_cache'):
        job = program.data_cache
        assert sum(count['reservedStores'] for count in cache_counts) >= job.get('minReservedStores', 0), 'Missing cache-local store overlapping a live reservation'
        for hart, count in enumerate(cache_counts):
            addresses = job.get('addresses', ())
            count['witnessHits'] = sum(hit_addresses[hart][address] for address in addresses) if addresses else count['hits']
            assert count['witnessHits'] >= job['minHits'] and all(hit_addresses[hart][address] for address in addresses), 'Missing target-address private-cache hits'
            assert count['expandedReads'] >= job.get('minExpandedReads', 0) and count['refillRetries'] >= job.get('minRefillRetries', 0), 'Missing authorized refill or exact-demand retry'
            assert count['splitHits'] >= job.get('minSplitHits', 0) and count['splitPhysicalReads'] >= job.get('minSplitPhysicalReads', 0), 'Missing fragmented cache read witness'
            assert not writeback or count['splitStores'] >= job.get('minSplitStores', 0), 'Missing fragmented cache store witness'
            assert count['expandedReads'] <= job.get('maxExpandedReads', count['expandedReads']), 'Unexpected widened data read'
            assert count['lineReads'] <= job.get('maxLineReads', count['lineReads']), 'Data line crossed a restricted subrange'
            if 'work' in job:
                begin, before = work_samples[hart, 0]
                end, after = work_samples[hart, 1]
                assert end > begin, 'Missing forward work interval'
                assert work_records[hart], 'Missing fixed-work retirements'
                count['workRetiredInstructions'] = len(work_records[hart])
                count['workRetirementHash'] = hashlib.sha256(json.dumps(work_records[hart]).encode()).hexdigest()
                count['workCycles'] = end - begin
                for key in ('axiReadAddresses', 'axiReadBytes', 'hits'):
                    count['work' + key[0].upper() + key[1:]] = after.get(key, 0) - before.get(key, 0)
                wanted = (16 if config['dCacheBytes'] == 8192 and config.get('dCacheWays', 1) == 1 else 2) if job.get('conflict') else job['work']['reads'][config.get('dCacheRefillBytes', 8)]
                assert count['workAxiReadAddresses'] == wanted, 'Fixed-work data address count differs from expected refill behavior'
                assert count['workAxiReadBytes'] == wanted * config.get('dCacheRefillBytes', 8), 'Fixed-work overfetch byte count'
        for hart, registers in enumerate(job.get('finalRegisters', [job.get('expectedRegisters', {})] * harts)):
            assert all(models[hart].registers[int(register)] == value for register, value in registers.items()), 'Cache program register result'
        if 'witnesses' in job:
            assert all(sum(memory.get(job['witnesses'] + hart * job['stride'] + 8 * index + byte, 0) << (8 * byte) for byte in range(8)) == value
                       for hart in range(harts) for index, value in enumerate(job['values'])), 'Coherence publication witness'
    assert maintenance is None, 'Unfinished physical writeback'
    assert not console_events, 'Console service was not printed'
    assert read_observed is None or read_observed == (read_peak, read_reordered), 'Read-concurrency counters differ from independent bus events'
    assert line_observed is None or line_observed[0] == line_peak, 'Line concurrency differs from independent accepted addresses'
    if getattr(program, 'parallel_reads', False):
        assert read_peak == 2 and read_reordered > 0, 'Missing simultaneous addresses or reordered read completion'
    if dual and getattr(program, 'load_window', False) and not writeback and read_slots:
        multi_beat_line_block = config.get('dCacheRefillBytes') == 64 and config['axiDataBits'] < 512 and config.get('loadQueueEntries', 1) <= 2 and config.get('dCacheMshrs', 1) <= 2
        if multi_beat_line_block:
            assert max(data_read_peak) == 1 and read_peak == min(2, read_slots), 'Missing serialized multi-beat line read or I/D concurrency'
        else:
            assert max(data_read_peak) == min(2, read_slots) and (read_slots == 1 or sum(data_read_reordered) > 0), 'Missing data-read capacity or reversed return'
    if dual and name == 'load_cancel' and not config.get('iCacheBytes') and read_slots >= 2:
        assert concurrent['instructionCancelDuringDataService'], 'No instruction cancellation with outstanding I/D owners'
    if fault_pair:
        assert [concurrent[key] for key in ('faultParent0', 'faultParent1', 'faultPending', 'faultDrain')] == [1] * 4 and concurrent['faultCancel'] > 0 and data_read_peak == [2], 'Incomplete fault-pair schedule'
        assert all(models[0].registers[r] == value for r, value in program.expected_registers.items()), 'Fault-pair register preservation'
    return dict(**(dict(memoryOutcome=check_memory_outcome([outcome_loads[h] for h in range(harts)], memory_outcomes['allowed'])) if memory_outcomes else {}), **(dict(sharedCache=shared.result() if shared else check_shared_cache(lines, config)) if config.get('l2CacheBytes') else {}), **(dict(externalMemory=external_memory) if external_memory is not None else {}), **(dict(results=results) if software_output else {}), **(dict(dataCache=[dict(count) for count in cache_counts]) if data_cache else {}), **(dict(translation=dict(translation_counts)) if translated else {}), events=events, activeHarts=len(finished), sources=sorted(sources),
                cycles=elapsed_cycles, transactions=transactions, axiTransactions=axi_transactions, lineReadBeats=line_beats,
                readConcurrency=dict(maxOutstanding=read_peak, reorderedResponses=read_reordered),
                dataReadConcurrency=dict(maxOutstanding=data_read_peak, reorderedResponses=data_read_reordered),
                lineConcurrency=dict(maxOutstanding=line_peak, overlapCycles=line_observed[1] if line_observed else 0),
                collidingTags=len(collisions), readsBeforePeerRetirement=overtaken, concurrency=dict(concurrent),
                platformCycles=device.cycle + 1 if device is not None else models[0].counter_cycle + 1 if config.get('enableCounters') else 0,
                sleepCycles=sleep_cycles, reservationWaits=reservation_waits,
                exclusiveReservations=reservation_max, reservationWindows=reservation_windows,
                conditionalStores={str(hart): dict(success=sc_results[hart, True], failure=sc_results[hart, False]) for hart in range(harts)},
                interrupts={str(hart): {str(bit): causes[hart, bit] for bit in (1, 3, 5, 7, 9, 11, *((2, 6, 10) if config.get('enableHypervisorMode') else ()), *((13,) if config.get('hpmCounters') else ()))} for hart in range(harts)},
                console=[text.decode('ascii') for text in console] if software else [],
                busCoverage=dict(zip(('awBeforeW', 'wBeforeAw', 'awWithW', 'arStall', 'awStall', 'wStall'), covers[0])))


def _compare_multicore_schedule(task):
    binary, directory, config, name, program, seed, image_path, image_hash = task
    base = int(config['resetVector'])
    log = directory / f'{name}-{seed}.log'
    command = [binary, f'+IMAGE={image_path}', f'+BASE={base:x}', f'+STOP={program.stop:x}', f'+SEED={seed}']
    command += [f'+FAULT_{kind.upper()}={address:x}' for kind, address in program.faults.items()]
    command += [f'+{key.upper()}={getattr(program, key, 0)}' for key in ('exclusive_failures', 'interference', 'writeback_failures')]
    if hasattr(program, 'parallel_reads') or getattr(program, 'load_window', False):
        command.append('+REORDER_READS=1')
    if hasattr(program, 'data_cache') and 'work' in program.data_cache:
        command += [f'+WORK_{key.upper()}={program.data_cache["work"][key]:x}' for key in ('begin', 'end')]
    if name in ('load_cancel', 'load_fault', 'cache_conflict'):
        command.append(f'+FIXED_READ_DELAY={128 if name != "cache_conflict" else 32}')
    if hasattr(program, 'interrupts'):
        command += [f'+IRQ_{key.upper()}={value:x}' if key == 'target' else f'+IRQ_{key.upper()}={value}'
                    for key, value in program.interrupts.items()]
    sim_started = monotonic()
    run(command, log)
    sim_finished = monotonic()
    lines = log.read_text().splitlines()
    assert 'PASS' in lines, f'{name}: incomplete multicore run'
    report = dict(test=name, seed=seed, loadedMemoryHash=image_hash, performance=performance_metrics(lines, config),
                  **check_multicore(lines, config, program, name, atomic_metadata=True))
    if seed == 1 and hasattr(program, 'memory_outcomes'):
        bad = SimpleNamespace(**vars(program))
        bad.memory_outcomes = dict(program.memory_outcomes, allowed=tuple(value for value in program.memory_outcomes['allowed'] if value != tuple(report['memoryOutcome'])))
        try:
            check_multicore(lines, config, bad, name, atomic_metadata=True)
        except AssertionError as error:
            assert str(error) == 'Forbidden memory outcome', error
        else:
            raise AssertionError('Memory outcome constraint was not consumed')
        report['memoryOutcomeGuardRejected'] = True
    if (seed == 1 or name in ('atomic_lrsc_collision', 'atomic_lrsc_delayed')) and any('ATOMIC_ACCEPT ' in line for line in lines):
        targets = [(i, event_fields(line)[0]) for i, line in enumerate(lines) if event_fields(line)]
        controls = [('parentAddress', next(i for i, event in targets if event == 'ATOMIC_ACCEPT'), 3, 8, 'Atomic parent operand differs from independent instruction'), ('cycleGap', [i for i, event in targets if event == 'RESERVATION_STEP'][1], None, 0, 'Reservation cycle gap')]
        controls.append(('parentFault', next(i for i, event in targets if event == 'ATOMIC_ACCEPT'), 5, 1, 'Invalid accepted atomic instruction'))
        if any(event == 'WRITE_ACK' for _, event in targets): controls.append(('ackMask', next(i for i, event in targets if event == 'WRITE_ACK'), 3, 1, 'Write acknowledgement changed address or bytes'))
        report['reservationGuards'] = check_event_guards(lines, config, program, name, controls)
    if fault_pair_test := getattr(program, 'load_fault', None):
        records = [(i, event_fields(line)) for i, line in enumerate(lines)]
        find = lambda kind, field, value: next(i for i, record in records if record and record[0] == kind and int(record[field], 16) == value)
        young_tag = int(event_fields(lines[find('LSU_REQUEST', 2, fault_pair_test[1])])[1], 16)
        report['cancellationGuards'] = check_event_guards(lines, config, program, name, [('parentAddress', find('LSU_REQUEST', 2, fault_pair_test[1]), 5, 64, 'Fault-pair effective address'), ('childSize', find('ARCH_DATA_REQUEST', 2, fault_pair_test[2] + 64), 3, 12, 'Child range differs from parent'), ('duplicateCompletion', find('LSU_RESPONSE', 2, fault_pair_test[1]), None, 2, 'LSU completion identity'), ('missingCancellation', find('LSU_CANCEL', 1, 1 << young_tag), None, 0, 'Fault-pair completion lacked in-flight cancellation')])
    check_finished = monotonic()
    sim_s, check_s = sim_finished - sim_started, check_finished - sim_finished
    report['seconds'] = sim_s + check_s
    report['timing'] = dict(sim=sim_s, check=check_s, total=sim_s + check_s)
    return report


def compare_multicore(binary, directory, config, selected=(), platform=False, jobs=None):
    harts, base = config['hartCount'], int(config['resetVector'])
    programs = ((name, platform_program(base, harts, local_interrupt_base(config), wait=name == 'platform_wait'))
                for name in ('platform', 'platform_wait')) if platform else multicore_cases(
        base, harts, bool(config['pmpEntries']), config['enableInterrupts'], config.get('enableUserMode', False), config.get('dCacheWriteback', False),
        collision=any(n in selected for n in ('atomic_lrsc_collision', 'atomic_lrsc_delayed')))
    if harts == 1 and config.get('enableMisaligned') and config.get('loadQueueEntries') == 2 and config.get('issueWidth', 1) == 1 and (config.get('fabricReadSlots') or 0) >= 2 and not any(config.get(key) for key in ('iCacheBytes', 'dCacheBytes', 'virtualAddressBits', 'pmpEntries')):
        programs = chain(programs, [('load_fault', load_fault_program(base))])
    if platform and config.get('enableUserMode'):
        programs = chain(programs,
            ((name, program) for name, program in multicore_cases(base, harts, bool(config['pmpEntries']), config['enableInterrupts'], True) if name == 'user_isolation'),
            ((name, program) for name, program in cases(base, bool(config['pmpEntries']), config['enableInterrupts'], True, local_interrupt_base(config)) if name == 'user_device'))
    tasks, groups = [], []
    for name, program in programs:
        if selected and name not in selected or not selected and hasattr(program, 'memory_outcomes'):
            continue
        image = directory / (name + '.hex')
        image_bytes = ('\n'.join(f'{program.memory.get(base + i, 0):02x}' for i in range(65536)) + '\n').encode()
        image.write_bytes(image_bytes)
        image_hash = hashlib.sha256(image_bytes).hexdigest()
        first = len(tasks)
        for seed in (1, 17, 2026):
            tasks.append((binary, directory, config, name, program, seed, image.resolve(), image_hash))
        groups.append((name, program, first, len(tasks)))
    assert tasks, 'No selected multicore program'
    workers = min(parallel_workers(jobs), len(tasks))
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            reports = list(executor.map(_compare_multicore_schedule, tasks))
    else:
        reports = [_compare_multicore_schedule(task) for task in tasks]
    for name, program, first, last in groups:
        if hasattr(program, 'memory_outcomes'):
            assert all(sum(report['busCoverage'][key] for report in reports[first:last]) for key in reports[first]['busCoverage'] if key != 'awWithW'), 'Missing memory outcome AXI scheduling coverage'
        if name == 'atomic_lrsc_collision': assert sum(r['concurrency'].get('scWriteLossAtAccept', 0) for r in reports[first:last]), 'SC acceptance lacked simultaneous write loss'
        if harts > 1 and 'atomic' not in name and not any(hasattr(program, key) for key in ('synchronization', 'data_cache', 'parallel_reads', 'memory_outcomes')) and not platform and not name.startswith('user_'):
            concurrent = Counter()
            for report in reports[first:last]:
                concurrent.update(report['concurrency'])
            assert concurrent['trapDuringPeerService'] and concurrent['redirectDuringPeerService'], f'{name}: missing concurrent trap or redirect {dict(concurrent)}'
        print(f'  {harts} harts, {name}: {last - first} shared-memory schedules', flush=True)
    return dict(buildTiming=build_timing(directory / 'rtl', directory), events=sum(report['events'] for report in reports), cases=reports,
                slowestCases=slowest_cases(reports),
                **(dict(sharedCacheGuards=check_shared_guards(directory / f'{reports[0]["test"]}-{reports[0]["seed"]}.log', config)) if config.get('l2CacheBytes') else {}))


def check_data_oracle():
    for ordered in (False, True):
        allowed = store_buffering_program(0, ordered).memory_outcomes['allowed']
        for values in ((0, 1), (1, 0), (1, 1)): assert check_memory_outcome(values, allowed) == list(values)
        try:
            check_memory_outcome((0, 0), allowed)
        except AssertionError:
            assert ordered, 'Permitted memory outcome rejected'
        else:
            assert not ordered, 'Forbidden fenced outcome accepted'
    limit = defer_interrupt((0, 0, 0x3003), (0, 3, 0), None, True)
    assert defer_interrupt((1, 0, 0x13), (0, 3, 1), limit, False) == limit
    second = defer_interrupt((3, 0, 0x3003), (3, 5, 0), limit, True, 2)
    assert second == (5, 2, True) and defer_interrupt((4, 0, 0x13), (3, 5, 1), second, False, 2) == second
    interrupt_guards = []
    for label, record, group, previous, owned, maximum in (
            ('interruptNextGroup', (3, 0, 0x13), (3, 4, 0), limit, False, 1),
            ('interruptWithoutOwner', (0, 0, 0x13), (0, 1, 0), None, False, 1),
            ('interruptMultiplyFollower', (1, 0, 0x02004033), (0, 3, 1), limit, False, 1),
            ('interruptSingleReadLimit', (3, 0, 0x3003), (3, 5, 0), limit, True, 1),
            ('interruptThirdRead', (5, 0, 0x3003), (5, 6, 0), second, True, 2),
            ('interruptYoungerStore', (3, 0, 0x3023), (3, 4, 0), limit, True, 2),
            ('interruptDualMultiply', (5, 0, 0x02000033), (5, 6, 0), second, False, 2)):
        try:
            defer_interrupt(record, group, previous, owned, maximum)
        except AssertionError:
            interrupt_guards.append(label)
            continue
        raise AssertionError(f'Data oracle accepted {label}')
    config = dict(configuration(64), hartCount=2, enableInterrupts=False, dCacheBytes=8192, requireFetchIdentity=False)
    config['memoryRegions'][0]['dataCacheable'] = True
    instructions = (0x10000093, 0x0000b103, 0x0000b183, 0x00000013)
    memory = {4 * index + byte: (word >> (8 * byte)) & 255 for index, word in enumerate(instructions) for byte in range(4)}
    memory[0x100] = 42
    program = SimpleNamespace(memory=memory, faults={}, stop=12,
                              data_cache=dict(minHits=1, addresses=[0x100], expectedRegisters={'2': 42, '3': 42}))
    models = [Model(config, memory, {}) for _ in range(2)]
    lines = []

    def emit(hart, event):
        lines.append(f'HART {hart} {event}')

    def fetch(hart, index, complete=True):
        address, word = index * 4, instructions[index]
        emit(hart, f'REQUEST fetch {address:x} 4 0 {index:x}')
        emit(hart, 'ACCESS_PRIVILEGE 1')
        emit(hart, f'BUS fetch {address:x} 4 0')
        if complete:
            fetch_response(hart, index)

    def fetch_response(hart, index):
        address, word = index * 4, instructions[index]
        emit(hart, f'READ {address:x} 0 {word:x}')
        emit(hart, f'FETCH {address:x} 0 {word:x}')
        emit(hart, f'RESPONSE 0 {word:x} 0 {index:x}')

    def trace(hart):
        emit(hart, 'TRACE ' + ' '.join(f'{field:x}' for field in models[hart].step()))

    for hart in range(2):
        fetch(hart, 0)
        trace(hart)
        fetch(hart, 1)
        emit(hart, 'ARCH_DATA_REQUEST read 100 8 0 1 1 0')
        emit(hart, 'REQUEST read 100 8 0 1')
        emit(hart, 'ACCESS_PRIVILEGE 1')
        emit(hart, 'BUS read 100 8 0')
        emit(hart, 'READ 100 0 2a')
        emit(hart, 'RESPONSE 1 2a 0 1')
        emit(hart, 'ARCH_DATA_RESPONSE 2a 0 1')
        trace(hart)
        fetch(hart, 2)
        emit(hart, 'ARCH_DATA_REQUEST read 100 8 0 2 1 0')
    fetch(1, 3, complete=False)
    for hart in range(2):
        emit(hart, 'CACHE_SAMPLE 100 2a 2 8')
        emit(hart, 'ARCH_DATA_RESPONSE 2a 0 2')
        trace(hart)
    fetch(0, 3)
    fetch_response(1, 3)
    trace(0)
    trace(1)
    lines += ['COVER 1 1 1 1 1 1', 'EXCLUSIVE 0', 'PASS']
    report = check_multicore(lines, config, program, 'data_oracle', atomic_metadata=True)
    assert report['dataCache'][0]['hitsDuringPeerService'] == 1
    assert report['readConcurrency'] == dict(maxOutstanding=2, reorderedResponses=1)
    line_log = []
    for line in lines:
        hart = int(line.split()[1]) if line.startswith('HART ') else 0
        if line.endswith('ARCH_DATA_REQUEST read 100 8 0 1 1 0'):
            line = line[:-1] + '6'
        elif line.endswith('REQUEST read 100 8 0 1') or line.endswith('BUS read 100 8 0'):
            line = line.replace('read 100 8 ', 'read 100 64 ')
        elif line.endswith('READ 100 0 2a'):
            for chunk in range(8):
                address, value, last = 0x100 + 8 * chunk, 42 if chunk == 0 else 0, int(chunk == 7)
                line_log += [f'HART {hart} LINE_BEAT {address:x} 0 {value:x} {last:x}',
                             f'HART {hart} RESPONSE 1 {value:x} 0 1 {last:x}']
            continue
        elif line.endswith('RESPONSE 1 2a 0 1'):
            continue
        line_log.append(line)
    line_config = dict(config, dCacheRefillBytes=64)
    assert all(count['lineReads'] == 1 and count['lineBeats'] == 8 for count in
               check_multicore(line_log, line_config, program, 'data_oracle', atomic_metadata=True)['dataCache'])
    line_guards = check_burst_guards(line_log, line_config, program, 'data_oracle')
    completion = line_log.index('HART 0 ARCH_DATA_RESPONSE 2a 0 1')
    for label, inserted in (('unownedInvalidation', 'INVALIDATE 0 100 0'),
                            ('unjustifiedRetry', 'HART 0 REQUEST read 100 8 0 1')):
        try:
            check_multicore([*line_log[:completion], inserted, *line_log[completion:]], line_config, program, 'data_oracle', atomic_metadata=True)
        except AssertionError:
            line_guards.append(label)
            continue
        raise AssertionError(f'Line oracle accepted {label}')
    sample = lines.index('HART 0 CACHE_SAMPLE 100 2a 2 8')
    request = lines.index('HART 0 ARCH_DATA_REQUEST read 100 8 0 2 1 0')
    response = sample + 1
    physical = lines.index('HART 0 REQUEST fetch c 4 0 3')
    bus_response = lines.index('HART 0 READ c 0 13')
    mutations = dict(
        staleSample=(sample, ['HART 0 CACHE_SAMPLE 100 29 2 8']),
        sampleTag=(sample, ['HART 0 CACHE_SAMPLE 100 2a 3 8']),
        sampleSize=(sample, ['HART 0 CACHE_SAMPLE 100 2a 2 4']),
        duplicateSample=(sample, [lines[sample], lines[sample]]),
        missingRequest=(request, []),
        invalidRefillSpan=(request, ['HART 0 ARCH_DATA_REQUEST read 100 8 0 2 1 1']),
        unconfiguredLineGrant=(request, ['HART 0 ARCH_DATA_REQUEST read 100 8 0 2 1 6']),
        missingSample=(sample, []),
        wrongResponse=(response, ['HART 0 ARCH_DATA_RESPONSE 29 0 2']),
        missingResponse=(response, []),
        responseTag=(response, ['HART 0 ARCH_DATA_RESPONSE 2a 0 3']),
        repeatedPhysicalOwner=(physical, [lines[physical], lines[physical]]),
        overlappingWrite=(physical, ['HART 0 REQUEST write c 8 0 3']),
        earlyOwnerReuse=(bus_response, [lines[bus_response], lines[physical]]),
        wrongReadOwner=(bus_response, ['HART 1 READ c 0 12']))
    for name, (index, replacement) in mutations.items():
        try:
            check_multicore([*lines[:index], *replacement, *lines[index + 1:]], config, program, 'data_oracle', atomic_metadata=True)
        except AssertionError:
            continue
        raise AssertionError(f'Data oracle accepted {name}')
    program.data_cache['addresses'] = [0x108]
    try:
        check_multicore(lines, config, program, 'data_oracle', atomic_metadata=True)
    except AssertionError:
        return [*mutations, 'missingTargetHit', *interrupt_guards, *('dataLine' + label for label in line_guards)]
    raise AssertionError('Data oracle credited unrelated cache hits')


def load_software(image, config_path):
    from elftools.elf.elffile import ELFFile

    document = json.loads(config_path.read_text())
    config = document.get('parameters', document)
    for region in config['memoryRegions']:
        region.setdefault('dataCacheable', False)
    manifest = json.loads(image.with_name('manifest.json').read_text())
    assert hashlib.sha256(config_path.read_bytes()).hexdigest() == manifest['configurationHash'], 'Software configuration changed'
    assert hashlib.sha256(image.read_bytes()).hexdigest() == manifest['imageHash'], 'Software image changed'
    assert all(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest for name, digest in manifest['sourceHashes'].items()), 'Stale software sources'
    required = manifest.get('requiredExtensions', [])
    instructions = manifest.get('requiredInstructions', [])
    counter_features = dict(Zicntr=config.get('enableCounters'), Zihpm=config.get('enableCounters'),
        Sscounterenw=config.get('enableCounters') and config.get('enableSupervisorMode'),
        Sscofpmf=config.get('enableCounters') and config.get('hpmCounters', 0) > 0 and config.get('enableInterrupts'),
        Sstc=config.get('enableSstc') and config.get('enableCounters') and config.get('enableSupervisorMode') and config.get('enableInterrupts'))
    counter_features.update({name: config.get('enable' + ('Ssnpm' if name == 'Supm' else name)) for name in ('Svinval', 'Svpbmt', 'Svnapot', 'Ssnpm', 'Supm')})
    counter_features['H'] = config.get('enableHypervisorMode')
    assert len(instructions) == len(set(instructions)) and set(instructions) <= SCALAR_ENCODINGS.keys() | FLOATING_ENCODINGS.keys(), 'Unsupported required instruction witnesses'
    assert set(required) <= {'M', 'A', 'C', 'F', 'D', 'Zba', 'Zbb', 'Zbs', 'Zicond', 'Zimop', 'Zcb', 'Zcmop', 'Zfa', 'Zfhmin', 'Zawrs', 'Zicbom', 'Zicboz', 'Zihintpause', 'Zihintntl'} | counter_features.keys() and all((counter_features[name] if name in counter_features else config.get('floatingPointBits', 0) >= (64 if name == 'D' else 32) if name in ('F', 'D') else name in ('Zihintpause', 'Zihintntl') or config.get('enable' + name, name in ('M', 'A'))) for name in required), 'Software requires disabled extensions'
    counter_csrs = manifest.get('requiredCsrs', [])
    assert len(counter_csrs) == len(set(counter_csrs)) and all(type(address) is int and address in Model(config, {}, {}).csrs for address in counter_csrs), 'Unsupported required CSR witnesses'
    base, harts, memory, spans, payloads = manifest.get('entryAddress', int(config['resetVector'])), config['hartCount'], {}, [], []
    ram = next(r for r in config['memoryRegions'] if int(r['base']) == base and r['readable'] and r['writable'] and r['executable'] and not r['device'])
    memory_bytes = max(65536, int(ram['size']))
    assert memory_bytes <= 1048576, 'Software RAM exceeds supported test profile'
    layout, code = manifest.get('layout', {}), []
    kind = layout.get('kind', 'runtime')
    assert kind in ('runtime', 'arch-test', 'zephyr'), 'Unknown software layout'
    with image.open('rb') as stream:
        elf = ELFFile(stream)
        assert elf.elfclass == 64 and elf.little_endian and elf['e_machine'] == 'EM_RISCV' and elf['e_type'] == 'ET_EXEC', 'Unsupported executable format'
        assert (elf['e_flags'] & 6) in (0, *([2] if config.get('floatingPointBits', 0) >= 32 else []), *([4] if config.get('floatingPointBits') == 64 else [])) and (kind == 'arch-test' or config.get('enableC') or not elf['e_flags'] & 1), 'Unsupported compressed or floating-point ABI'
        table = elf.get_section_by_name('.symtab')
        assert table is not None, 'Software symbols are missing'
        all_symbols = {symbol.name: symbol for symbol in table.iter_symbols() if symbol['st_shndx'] != 'SHN_UNDEF'}
        symbols = {name: symbol['st_value'] for name, symbol in all_symbols.items() if symbol['st_info']['bind'] in ('STB_GLOBAL', 'STB_WEAK')}
        assert symbols == manifest['symbols'], 'Software symbols changed'
        entry, alias = layout.get('entrySymbol', '_start'), layout.get('entryAlias', '_start')
        assert symbols[entry] == symbols[alias] == elf['e_entry'] == base, 'Invalid software entry'
        for segment in elf.iter_segments():
            if segment['p_type'] != 'PT_LOAD':
                continue
            address, size, files, flags = (segment[key] for key in ('p_paddr', 'p_memsz', 'p_filesz', 'p_flags'))
            assert segment['p_vaddr'] == address and files <= size and segment['p_offset'] + files <= image.stat().st_size, 'Invalid load segment'
            assert base <= address <= address + size <= base + memory_bytes, 'Load segment exceeds test memory'
            assert any(not r['device'] and int(r['base']) <= address and address + size <= int(r['base']) + int(r['size'])
                       and (not flags & 4 or r['readable']) and (not flags & 2 or r['writable']) and (not flags & 1 or r['executable'])
                       for r in config['memoryRegions']), 'Load segment violates memory attributes'
            assert all(address + size <= low or high <= address for low, high, _ in spans), 'Overlapping load segments'
            payload = segment.data()
            assert len(payload) == files, 'Truncated load segment'
            memory.update((address + offset, payload[offset] if offset < files else 0) for offset in range(size))
            spans.append((address, address + size, flags))
            payloads.append((address, address + files))
        if kind in ('arch-test', 'zephyr'):
            spec = importlib.util.spec_from_file_location('architecture_image', 'scripts/build_arch_tests.py')
            builder = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(builder)
            integer = 'rv64i2p1_zicsr2p0_zifencei2p0'
            architecture = 'rv64i2p1_a2p1_zicsr2p0_zifencei2p0_zaamo1p0_zalrsc1p0' if kind == 'zephyr' else manifest.get('instructionArchitecture', integer)
            assert kind != 'arch-test' or architecture in (integer, builder.M_ARCHITECTURE, builder.C_ARCHITECTURE, *builder.A_ARCHITECTURES.values(), *builder.B_ARCHITECTURES.values(), *builder.FP_ARCHITECTURES.values(), *builder.SCALAR_ARCHITECTURES.values()), 'Unsupported software architecture profile'
            assert architecture != builder.M_ARCHITECTURE or config.get('enableM', True), 'Software requires disabled arithmetic'
            assert architecture not in builder.A_ARCHITECTURES.values() or config.get('enableA', True), 'Software requires disabled atomics'
            assert architecture != builder.C_ARCHITECTURE or config.get('enableC'), 'Software requires disabled compressed instructions'
            assert all(architecture != value or config.get('floatingPointBits', 0) >= (32 if name == 'F' else 64) for name, value in builder.FP_ARCHITECTURES.items()), 'Software requires disabled floating precision'
            assert all(architecture != value or config.get('enable' + name) for name, value in builder.B_ARCHITECTURES.items()), 'Software requires disabled bit manipulation'
            code = builder.code_spans(elf, architecture, (integer,) if kind == 'zephyr' else ('rv64i2p1_f2p2_zicsr2p0',) if config.get('floatingPointBits', 0) >= 32 else ())
            if kind == 'arch-test':
                assert code == manifest['codeSpans'] and hashlib.sha256(table.data()).hexdigest() == manifest['symbolTableHash'], 'Executable mappings changed'
            implemented_csrs = Model(config, {}, {}).csrs
            for span in code:
                section = elf.get_section_by_name(span['section'])
                data = section.data()
                for address, word in builder.instructions(data, span['start'] - section['sh_addr'], span['end'] - section['sh_addr'], config.get('enableC', False)):
                    if word & 3 != 3:
                        word = compressed_instruction(word, config.get("floatingPointBits") == 64, config)
                        assert word, 'Unsupported compressed software instruction'
                    opcode, funct3, funct7 = word & 127, (word >> 12) & 7, word >> 25
                    assert opcode in (3, 7, 15, 19, 23, 27, 35, 39, 47, 51, 55, 59, 67, 71, 75, 79, 83, 99, 103, 111, 115), 'Unsupported software instruction family'
                    assert not (opcode in (51, 59) and funct7 == 1) or config.get('enableM', True), 'Software requires disabled arithmetic'
                    if opcode in (19, 27, 51, 59):
                        try:
                            integer_value(word, 0, 0, config)
                        except Fault as error:
                            raise AssertionError('Unsupported software integer encoding') from error
                    elif opcode in (7, 39, 67, 71, 75, 79, 83):
                        assert floating_decode(word, config.get('floatingPointBits', 0), config) is not None, 'Unsupported software floating encoding'
                    elif opcode == 15 and funct3 == 2:
                        assert any(owner in ('Zicbom', 'Zicboz') and config.get('enable' + owner) and word & mask == encoding
                                   for owner, encoding, mask in SCALAR_ENCODINGS.values()), 'Unsupported software block instruction'
                    elif opcode in (3, 15, 35, 99, 103):
                        assert funct3 in {3: range(7), 15: (0, 1), 35: range(4), 99: (0, 1, 4, 5, 6, 7), 103: (0,)}[opcode], 'Unsupported software memory/control encoding'
                    elif opcode == 47:
                        assert config.get('enableA', True) and funct3 in (2, 3) and word >> 27 in (*ATOMIC_OPERATIONS, 2, 3) and (word >> 27 != 2 or (word >> 20) & 31 == 0), 'Unsupported software atomic instruction'
                    elif opcode == 115:
                        if is_mop(word):
                            assert config.get('enableZimop'), 'Software requires disabled MOPs'
                            continue
                        update = funct3 & 3 == 1 or (word >> 15) & 31 != 0
                        assert word in (0x73, 0x00100073, 0x30200073, 0x10500073) or word in (0x00d00073, 0x01d00073) and config.get('enableZawrs') or (funct3 in (1, 2, 3, 5, 6, 7) and word >> 20 in implemented_csrs and (not update or word >> 30 != 3)), 'Unsupported software system instruction'
        if kind == 'zephyr':
            stacks = layout['stacks']
            actual = {name for name, symbol in all_symbols.items() if symbol['st_size'] and name.endswith(('_stack', '_stacks'))
                      and isinstance(symbol['st_shndx'], int) and elf.get_section(symbol['st_shndx'])['sh_flags'] & 3 == 3
                      and not elf.get_section(symbol['st_shndx'])['sh_flags'] & 4}
            assert {stack['symbol'] for stack in stacks} == actual, 'Missing or unrelated stack objects'
            for stack in stacks:
                symbol = all_symbols[stack['symbol']]
                count = harts if stack['symbol'].endswith('_stacks') else 1
                assert stack == dict(symbol=stack['symbol'], address=symbol['st_value'], size=symbol['st_size'], count=count, stride=symbol['st_size'] // count), 'Stack object layout changed'
                assert stack['size'] % count == 0
            assert all_symbols['__test_results']['st_size'] == 8 * harts, 'Result array has the wrong hart count'
        else:
            assert symbols['__hart_count'] == harts and symbols['__stack_top'] - symbols['__stack_bottom'] == harts * symbols['__stack_bytes']
            stacks = [dict(symbol='__stack_bottom', address=symbols['__stack_bottom'], size=harts * symbols['__stack_bytes'], count=harts, stride=symbols['__stack_bytes'])]
            assert base == symbols['__ram_base'] and symbols['__stack_top'] <= base + symbols['__ram_bytes'] <= base + memory_bytes
            if kind == 'arch-test':
                assert harts == 1 and stacks == layout['stacks'], 'Architecture test stack layout changed'
                low, high = symbols['__stack_bottom'], symbols['__stack_top']
                assert all(high <= start or end <= low for start, end in payloads), 'Loaded bytes overlap reserved stack'
                assert all(high <= span['start'] or span['end'] <= low for span in code), 'Code overlaps reserved stack'
    assert any(low <= base < high and flags & 1 for low, high, flags in spans), 'Entry is not executable'
    assert symbols['__test_halt'] % (2 if config.get('enableC') else 4) == 0 and any(low <= symbols['__test_halt'] < high and flags & 1 for low, high, flags in spans)
    bss = symbols['__bss_start'], symbols['__bss_end']
    assert base <= bss[0] <= symbols['__test_results'] <= symbols['__test_results'] + 8 * harts <= bss[1] <= base + memory_bytes
    assert symbols['__test_results'] % 8 == 0 and all(memory.get(address) == 0 for address in range(*bss)), 'ELF BSS was not zero-filled'
    assert not layout or (layout['bssStart'], layout['bssEnd']) == bss
    ranges = []
    for stack in stacks:
        low, high = stack['address'], stack['address'] + stack['size']
        assert stack['size'] > 0 and low % 16 == 0 and high % 16 == 0 and bss[1] <= low < high <= base + memory_bytes
        if kind == 'zephyr':
            assert any(start <= low and high <= end and flags & 2 for start, end, flags in spans), 'Stack has no writable load allocation'
        assert any(not r['device'] and r['readable'] and r['writable'] and int(r['base']) <= low < high <= int(r['base']) + int(r['size']) for r in config['memoryRegions']), 'Stacks exceed writable RAM'
        assert all(high <= start or end <= low for start, end in ranges), 'Stack objects overlap'
        ranges.append((low, high))
    output = manifest.get('console', dict(transport='word', base=symbols.get('__console_base')))
    console = output['base']
    assert output['transport'] == 'word' and isinstance(console, int) and console % 4 == 0, 'Unsupported console transport'
    assert any(r['device'] and r['writable'] and not r['executable'] and not r['atomic'] and int(r['base']) <= console and
               console + 4 * harts <= int(r['base']) + int(r['size']) for r in config['memoryRegions']), 'Console mapping is invalid'
    expected = manifest.get('expectedConsole', [f'hart {hart:x} online\n' for hart in range(harts)])
    assert len(expected) == harts and all(text and text.endswith('\n') and text.isascii() for text in expected), 'Invalid expected console bytes'
    waiting_harts = manifest.get('requiredWaitingHarts', [])
    assert len(set(waiting_harts)) == len(waiting_harts) and all(type(hart) is int and 0 <= hart < harts for hart in waiting_harts), 'Invalid reservation-wait targets'
    interrupt_causes = manifest.get('expectedInterruptCauses', [])
    assert isinstance(interrupt_causes, list) and all(type(cause) is int and 0 <= cause < 64 for cause in interrupt_causes), 'Invalid expected software interrupt causes'
    frequency = manifest.get('timebaseHz', 100000000)
    clock = manifest.get('clockHz', 100000000)
    assert 0 < frequency <= clock <= 1000000000 and clock % frequency == 0, 'Unsupported software timebase'
    if kind == 'zephyr':
        assert frequency == 10000000 and local_interrupt_base(config) is not None and config['enableInterrupts']
        assert all(hashlib.sha256(image.with_name(name).read_bytes()).hexdigest() == digest for name, digest in manifest['generatedHashes'].items()), 'Generated software configuration changed'
    return config, SimpleNamespace(memory=memory, faults={}, entry=base, stop=symbols['__test_halt'],
        software=dict(kind=kind, console=console, results=symbols['__test_results'], bss=bss, expectedConsole=expected, expectedInterruptCauses=interrupt_causes, requiredExtensions=required, requiredInstructions=instructions, requiredCsrs=counter_csrs, requiredWaitingHarts=waiting_harts, testInstruction=manifest.get('testInstruction'),
                      memoryBytes=memory_bytes, clockHz=clock, timebaseHz=frequency, timeTickCycles=clock // frequency,
                      idleCycles=4 * clock // 100 if kind == 'zephyr' else 0)), manifest


def test_source_hashes():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for name in
            ('verify.py', 'trace_replay.py', 'contracts.py', 'model.py', 'floating.py', 'programs.py', 'core_tb.sv', 'memory_tb.sv')
            for p in (Path('test') / name,)}


def legacy_scan():
    return os.getenv('DITDAH_LEGACY_TRACE_SCAN') == '1'


def check_software_output(lines, config, program, console, *, performance=False):
    report = {}
    if legacy_scan():
        if performance:
            report['performance'] = performance_metrics(lines, config)
        report.update(check_multicore(lines, config, program, 'software', atomic_metadata=True, software_output=True))
    else:
        metrics = Consumer(metric_records(config)) if performance else None
        witness = Consumer(software_witnesses(config, program))

        source = iter(log_lines(lines))
        metric_set = METRIC_RECORDS
        def route():
            while True:
                try:
                    line = next(source)
                except StopIteration:
                    return
                except Exception as error:
                    if metrics and metrics.error is None:
                        metrics.error = error
                    raise
                if not line.startswith(('RESERVATION_STEP ', 'CYCLE ')):
                    first = line.partition(' ')[0]
                    if first == 'HART' or first in metric_set:
                        try:
                            hart, fields = hart_record(line)
                        except (IndexError, ValueError) as error:
                            for consumer in (metrics, witness):
                                if consumer and consumer.error is None:
                                    consumer.error = error
                        else:
                            kind = fields[0] if fields else ''
                            if metrics and kind in metric_set:
                                metrics.send((hart, fields))
                            if kind == 'TRACE':
                                witness.send((hart, fields))
                        if metrics and metrics.error is not None:
                            raise metrics.error
                yield line

        try:
            report = check_multicore(route(), config, program, 'software', atomic_metadata=True, software_output=True)
        except Exception:
            if metrics and metrics.error is None:
                deque(route(), maxlen=0)
                metrics.result()
            raise
        if metrics:
            report = dict(performance=metrics.result(), **report)
    assert Counter(console.read_text().splitlines()) == Counter(f'[hart {hart}] {line}' for hart, text in enumerate(program.software['expectedConsole']) for line in text.splitlines()), 'Console log differs from software bytes'
    report.update(consume(software_witnesses(config, program), map(hart_record, log_lines(lines))) if legacy_scan() else witness.result())
    return report


METRIC_RECORDS = frozenset(('TRACE', 'CYCLES', 'METRICS', 'METRIC_WIDTH', 'REFILL_WAIT', 'REFILL_STALL', 'READ_OCCUPANCY', 'READ_STALL'))


def software_witnesses(config, program):
    required_ext_list = program.software.get('requiredExtensions', [])
    required = set(required_ext_list) & {'C', 'F', 'D', 'Zba', 'Zbb', 'Zbs', 'Zicond', 'Zimop', 'Zcb', 'Zcmop', 'Zfa', 'Zfhmin', 'Zawrs', 'Zicbom', 'Zicboz', 'Zihintpause', 'Zihintntl', 'Zicntr', 'Zihpm', 'Sscounterenw', 'Sscofpmf', 'Sstc'}
    target = program.software.get('testInstruction') if program.software['kind'] == 'arch-test' else None
    if target in FLOATING_ENCODINGS:
        required -= {'F', 'D'}
    elif target and target.startswith('c.f'):
        required.discard('F')
    required_instructions = set(program.software.get('requiredInstructions', []))
    check_h = 'H' in required_ext_list
    fp_bits = config.get('floatingPointBits', 0)
    fp64 = fp_bits == 64
    req_checks = tuple((name, name in SCALAR_ENCODINGS, *(SCALAR_ENCODINGS[name][1:] if name in SCALAR_ENCODINGS else FLOATING_ENCODINGS[name][:2]))
                       for name in required_instructions)
    bitmanip_checks = tuple(BITMANIP_ENCODINGS.values())
    scalar_checks = tuple(SCALAR_ENCODINGS.values())
    fp_feature_checks = tuple((extension, FLOATING_ENCODINGS[name][0], FLOATING_ENCODINGS[name][1]) for name, extension in FLOATING_FEATURES.items())
    target_scalar = SCALAR_ENCODINGS[target][1:] if target in SCALAR_ENCODINGS else None
    target_fp = FLOATING_ENCODINGS[target][:2] if target in FLOATING_ENCODINGS else None
    csr_ext_map = {**{a: 'Zicntr' for a in range(0xc00, 0xc03)},
                   **{a: 'Zihpm' for a in (*range(0xb03, 0xb20), *range(0xc03, 0xc20))},
                   0x106: 'Sscounterenw', 0xda0: 'Sscofpmf', 0x14d: 'Sstc'}
    observed, exercised, witnessed, csr_witnesses = set(), set(), set(), set()
    maintenance, guest_memory = set(), set()
    insn_cache = {}
    while (record := (yield)) is not None:
        hart, fields = record
        if not fields or fields[0] != 'TRACE' or int(fields[8], 16):
            continue
        instruction = int(fields[3], 16)
        info = insn_cache.get(instruction)
        if info is None:
            maint_val = None
            if instruction in (0x18000073, 0x18100073) or instruction & 0xfe007fff == 0x16000073:
                maint_val = instruction & 0xfe007fff if instruction & 0xfe007fff == 0x16000073 else instruction
            obs = []
            if instruction & 3 != 3:
                obs.append('C')
                canonical = compressed_instruction(instruction, fp64, config)
            else:
                canonical = instruction
            guest_val = None
            if check_h:
                encoding = canonical & (0xfe007fff if canonical >> 25 & 1 else 0xfff0707f)
                if encoding in HYPERVISOR_MEMORY:
                    guest_val = encoding
            csr_val = None
            if canonical & 127 == 0x73 and (canonical >> 12) & 7 in (1, 2, 3, 5, 6, 7):
                csr_val = canonical >> 20
                csr_ext = csr_ext_map.get(csr_val)
                if csr_ext is not None:
                    obs.append(csr_ext)
            wit = []
            for name, is_scalar, encoding, mask in req_checks:
                if (instruction if is_scalar else canonical) & mask == encoding:
                    wit.append(name)
            for extension, encoding, mask in bitmanip_checks:
                if canonical & mask == encoding:
                    obs.append(extension)
            for extension, encoding, mask in scalar_checks:
                if instruction & mask == encoding:
                    obs.append(extension)
            hit_target = False
            if target_scalar is not None and instruction & target_scalar[1] == target_scalar[0]:
                hit_target = True
            floating = floating_decode(canonical, fp_bits, config) if fp_bits and (canonical & 127) in (7, 0x27, 0x43, 0x47, 0x4b, 0x4f, 0x53) else None
            if floating:
                for extension, encoding, mask in fp_feature_checks:
                    if canonical & mask == encoding:
                        obs.append(extension)
                obs.append('F' if floating[-1] == 32 else 'D')
            if target_fp is not None and canonical & target_fp[1] == target_fp[0]:
                hit_target = True
            info = (maint_val, guest_val, csr_val, tuple(wit), tuple(obs), hit_target)
            insn_cache[instruction] = info
        maint_val, guest_val, csr_val, wit, obs, hit_target = info
        if maint_val is not None:
            maintenance.add((hart, maint_val))
        if guest_val is not None:
            guest_memory.add((hart, guest_val))
        if csr_val is not None:
            csr_witnesses.add((hart, csr_val))
        if wit:
            for name in wit:
                witnessed.add((hart, name))
        if obs:
            for ext in obs:
                observed.add((hart, ext))
        if hit_target:
            exercised.add(hart)
    assert {(hart, name) for hart in range(config['hartCount']) for name in required_instructions} <= witnessed, 'Software instruction target did not retire on every hart'
    assert {(hart, address) for hart in range(config['hartCount']) for address in program.software.get('requiredCsrs', [])} <= csr_witnesses, 'Software CSR target did not retire on every hart'
    if 'H' in program.software.get('requiredExtensions', []):
        assert config.get('enableHypervisorMode') and {(hart, encoding) for hart in range(config['hartCount']) for encoding in HYPERVISOR_MEMORY} <= guest_memory, 'Guest memory instruction did not retire on every hart'
    if 'Svinval' in program.software.get('requiredExtensions', []):
        assert {(hart, word) for hart in range(config['hartCount']) for word in (0x16000073, 0x18000073, 0x18100073)} <= maintenance, 'Supervisor maintenance did not retire on every hart'
    assert target not in SCALAR_ENCODINGS or exercised == set(range(config['hartCount'])), 'Architecture test did not retire its scalar target'
    assert target not in FLOATING_ENCODINGS or exercised == set(range(config['hartCount'])), 'Architecture test did not retire its floating target'
    assert {(hart, name) for hart in range(config['hartCount']) for name in required} <= observed, 'Software profile lacks extension retirement on every hart'
    report = {}
    report['instructionWitnesses'] = {str(hart): sorted(name for owner, name in witnessed if owner == hart) for hart in range(config['hartCount'])}
    report['csrWitnesses'] = {str(hart): sorted(address for owner, address in csr_witnesses if owner == hart) for hart in range(config['hartCount'])} if program.software.get('requiredCsrs') else {}
    if 'H' in program.software.get('requiredExtensions', []):
        report['guestMemoryEncodings'] = {str(hart): sorted(f'{encoding:08x}' for owner, encoding in guest_memory if owner == hart) for hart in range(config['hartCount'])}
    return report


def _collect_software_guards(lines, config, *, translation=False, writeback=False, counter=False, cache_block=False):
    enable_h = bool(config.get('enableHypervisorMode'))
    enable_svpbmt = bool(config.get('enableSvpbmt'))
    enable_zicbom = bool(config.get('enableZicbom'))
    need_atomic_cls = translation and bool(atomic_translation_entries(config))
    need_cbo_inval = cache_block and bool(config.get('dCacheBytes') and not config.get('dCacheWriteback') and config.get('dCacheRefillBytes') == 64)

    def paged_request(fields):
        hcontext = hypervisor_context(fields, config)
        guest = bool(hcontext and hcontext[0])
        root = hcontext[1] if guest else int(fields[6], 16)
        return int(fields[3], 16) != 3 and root >> 60 in (8, 9) or guest and hcontext[2] >> 60 in (8, 9)

    paged = False
    first_paged_fields = None
    cached_response = None
    contexts = {}
    first_tr = {}
    first_walk = None
    first_atomic_tr = None
    h_request = h_response = h_trap = h_last_trap = None
    wb_first = {}
    wb_release = wb_release_error = None
    cnt_target = cnt_cycle = None
    cbo_mgmt = cbo_zero_prefix = cbo_child = cbo_inval = None

    for index, line in enumerate(journal(lines)):
        if line.startswith('RESERVATION_STEP '):
            continue
        if line.startswith('CYCLE '):
            if counter and cnt_cycle is None:
                cnt_cycle = index
            continue
        raw = line.split()
        if not raw:
            continue
        hart = int(raw[1]) if raw[0] == 'HART' else 0
        fields = raw[2:] if raw[0] == 'HART' else raw
        ev_fields = fields[2:] if fields[:1] == ['SOURCE'] else fields
        if ev_fields[:1] == ['TAG']:
            ev_fields = ev_fields[2:]
        if not ev_fields:
            continue
        ev0 = ev_fields[0]

        if counter:
            if cnt_cycle is None and fields[:1] == ['CYCLE']:
                cnt_cycle = index
            elif cnt_target is None and fields[:1] == ['TRACE']:
                word = int(fields[3], 16)
                if word & 127 == 0x73 and word >> 20 == 0xc02 and int(fields[6], 16) and not int(fields[8], 16):
                    cnt_target = index

        if translation:
            if ev0 == 'TRANSLATE_REQUEST':
                is_paged = paged_request(ev_fields)
                if is_paged:
                    paged = True
                    if first_paged_fields is None:
                        first_paged_fields = fields
                if cached_response is None:
                    contexts[hart, int(fields[1])] = dict(paged=is_paged)
                first_tr.setdefault('TRANSLATE_REQUEST', index)
                if need_atomic_cls and first_atomic_tr is None and ev_fields[1] == '1':
                    first_atomic_tr = index
                if enable_h and h_request is None and hypervisor_context(ev_fields, config)[0]:
                    h_request = index
            elif ev0 == 'WALK_REQUEST':
                if first_walk is None:
                    first_walk = index
                first_tr.setdefault('WALK_REQUEST', index)
                if cached_response is None and (hart, int(fields[3])) in contexts:
                    contexts[hart, int(fields[3])]['walked'] = True
            elif ev0 == 'WALK_RESPONSE':
                first_tr.setdefault('WALK_RESPONSE', index)
            elif ev0 == 'ARCH_DATA_REQUEST':
                first_tr.setdefault('ARCH_DATA_REQUEST', index)
            elif ev0 == 'ARCH_CANCEL' and cached_response is None and (hart, 0) in contexts:
                contexts[hart, 0]['cancelled'] = True
            elif ev0 == 'TRANSLATE_RESPONSE':
                first_tr.setdefault('TRANSLATE_RESPONSE', index)
                if cached_response is None and (hart, int(fields[1])) in contexts:
                    context = contexts.pop((hart, int(fields[1])))
                    if context['paged'] and not context.get('walked') and not context.get('cancelled') and not int(fields[3], 16):
                        cached_response = index
                if enable_h and h_response is None and int(ev_fields[4], 16) == 20:
                    h_response = index
            elif enable_h and ev0 == 'TRAP_CONTEXT':
                if h_trap is None and int(ev_fields[2], 16) == 20:
                    h_trap = index
                h_last_trap = index

        if writeback and len(ev_fields) >= 2:
            wb_ev = 'BUS writeback' if ev0 == 'BUS' and ev_fields[1] == 'writeback' and len(ev_fields) > 2 else ev0
            if wb_ev in ('CACHE_STORE', 'WRITEBACK_REQUEST', 'WRITEBACK_RESPONSE', 'RESULT', 'PHYSICAL_RESULT', 'BUS writeback'):
                wb_first.setdefault(wb_ev, (index, ev_fields))
            elif wb_ev == 'REQUEST' and wb_release is None and wb_release_error is None:
                try:
                    if ev_fields[6] == '2':
                        wb_release = index
                except IndexError as error:
                    wb_release_error = error
            elif wb_ev == 'ACCESS_PRIVILEGE' and wb_release is not None:
                wb_first.setdefault('releasePrivilege', (index, ev_fields))

        if cache_block:
            if cbo_mgmt is None and ev0 == 'REQUEST' and len(ev_fields) > 1 and ev_fields[1] == 'management':
                cbo_mgmt = index
            if cbo_zero_prefix is None and ev0 == 'LSU_REQUEST' and int(ev_fields[4], 16) & 0xfff07fff == 0x0040200f:
                cbo_zero_prefix = f'HART {raw[1]} ' if raw[0] == 'HART' else ''
            elif cbo_zero_prefix is not None and cbo_child is None and line.startswith(cbo_zero_prefix) and ev0 == 'ARCH_DATA_REQUEST' and len(ev_fields) > 1 and ev_fields[1] == 'write':
                cbo_child = index
            if need_cbo_inval and cbo_mgmt is not None and cbo_inval is None and index > cbo_mgmt and ev0 == 'INVALIDATE':
                cbo_inval = index

    tr_edits, h_edits, wb_edits, cnt_edits, cbo_edits = [], [], [], [], []
    if translation:
        tr_specs = [('contextPrivilege', 'TRANSLATE_REQUEST', 3, 1),
                    ('contextRoot', 'TRANSLATE_REQUEST', 6, 1),
                    ('physicalResult', 'TRANSLATE_RESPONSE', 2, 0x1000),
                    ('lsuAddress', 'ARCH_DATA_REQUEST', 2, 8)]
        if first_walk is not None:
            tr_specs += [('pteAddress', 'WALK_REQUEST', 1, 8),
                         ('pteOwner', 'WALK_REQUEST', 3, 1), ('pteData', 'WALK_RESPONSE', 1, 1)]
        else:
            assert not paged, 'Paged translation omitted page-table service'
        if need_atomic_cls:
            tr_specs.append(('atomicClass', 'TRANSLATE_REQUEST', 9, 1))
        if enable_svpbmt:
            tr_specs.append(('pbmteControl', 'TRANSLATE_REQUEST', 10 + bool(enable_zicbom), 1))
        if config.get('tlbEntries') and paged:
            assert cached_response is not None, 'Translation cache was not exercised'
            tr_specs.append(('cachedResult', 'TRANSLATE_RESPONSE', 2, 8))
        for label, event, field, mask in tr_specs:
            idx = cached_response if label == 'cachedResult' else first_atomic_tr if label == 'atomicClass' else first_tr.get(event)
            if idx is None:
                raise StopIteration
            tr_edits.append((label, idx, field, mask))
        if enable_h:
            if h_request is None or h_last_trap is None:
                raise StopIteration
            offset = 10 + bool(enable_zicbom) + bool(enable_svpbmt)
            message = 'H translation context snapshot differs from its accepted owner'
            h_edits = [(label, h_request, offset + field, 1, message) for field, label in enumerate(
                ('guestMode', 'vsRoot', 'gRoot', 'vsSum', 'vsMxr', 'vsPbmte', 'executeRead'))]
            if h_response is not None:
                offset = 5 + bool(enable_svpbmt)
                message = 'Guest translation result lacks matching ownership, permissions or fault metadata'
                h_edits += [(label, h_response, offset + field, 1, message) for field, label in enumerate(('guestFaultValue', 'implicitRead'))]
            if h_trap is not None:
                message = 'Consuming CSR trap metadata differs from its architectural owner'
                h_edits += [(label, h_trap, field + 1, 1, message) for field, label in enumerate(
                    ('trapPc', 'trapCause', 'trapValue', 'trapGva', 'trapGuestValue', 'trapImplicitRead'))]
            h_edits.append(('missingTrapContext', h_last_trap, None, 0, 'Missing or unowned H trap metadata'))

    if writeback:
        for event, label, field, mask in (
                ('CACHE_STORE', 'cachedStoreData', 2, 1), ('CACHE_STORE', 'cachedStoreTag', 3, 1),
                ('CACHE_STORE', 'missingCachedStore', None, 0),
                ('WRITEBACK_REQUEST', 'writebackData', 2, None),
                ('WRITEBACK_REQUEST', 'writebackPrivilege', 5, 1),
                ('WRITEBACK_RESPONSE', 'writebackTag', 2, 1),
                ('WRITEBACK_RESPONSE', 'missingWritebackReply', None, 0),
                ('RESULT', 'coherentResult', 2, 1), ('PHYSICAL_RESULT', 'physicalResult', 2, 1),
                ('BUS writeback', 'writebackStrobes', 5, 1)):
            if event not in wb_first:
                continue
            idx, flds = wb_first[event]
            if mask is None:
                dirty = int(flds[3], 16)
                mask = 1 << (8 * ((dirty & -dirty).bit_length() - 1))
            wb_edits.append((label, idx, field, mask))
        if wb_release_error is not None:
            raise wb_release_error
        if wb_release is not None:
            if 'releasePrivilege' not in wb_first:
                raise StopIteration
            wb_edits.append(('releasePrivilege', wb_first['releasePrivilege'][0], 1, 1, 'Accepted access privilege differs from architectural context'))

    if counter:
        if cnt_target is None or cnt_cycle is None:
            raise StopIteration
        cnt_edits = [('counterReadValue', cnt_target, 7, 1), ('counterCycle', cnt_cycle, None, 0)]

    if cache_block:
        if cbo_mgmt is None or cbo_child is None:
            raise StopIteration
        cbo_edits = [('managementClass', cbo_mgmt, 6, 3, 'Management service class differs from its request'),
                     ('zeroChildRange', cbo_child, 2, 8, 'Child range differs from parent')]
        if need_cbo_inval:
            if cbo_inval is None:
                raise StopIteration
            cbo_edits.append(('managementInvalidation', cbo_inval, None, 0, 'Management omitted a private-cache invalidation'))

    return dict(paged=paged, first_paged_fields=first_paged_fields,
                tr=tr_edits, h=h_edits, wb=wb_edits, cnt=cnt_edits, cbo=cbo_edits)


def _check_fabricated_hit(config, first_paged_fields):
    fields = first_paged_fields
    context = dict(port=int(fields[1]), address=int(fields[2], 16), privilege=int(fields[3], 16),
                   kind='fetch' if int(fields[4]) else 'write' if int(fields[5]) else 'read',
                   satp=int(fields[6], 16), status=(int(fields[7]) << 18) | (int(fields[8]) << 19),
                   hcontext=hypervisor_context(fields, config), reads=[])
    permitted = dict(config, pmpEntries=0)
    try:
        check_translation_result(context, (context['address'], False, 0) + ((0,) if config.get('enableSvpbmt') else ()) +
            ((0, 0) if config.get('enableHypervisorMode') else ()), permitted, Model(permitted, {}, {}), [])
    except AssertionError:
        return True
    raise AssertionError('Translation oracle accepted an unfilled cache hit')


def check_software_guards(lines, config, program, *, translation=False, writeback=False, counter=False, cache_block=False):
    if not (translation or writeback or counter or cache_block):
        return [], [], [], []
    collected = _collect_software_guards(lines, config, translation=translation, writeback=writeback,
                                         counter=counter, cache_block=cache_block)
    tr_labels = {edit[0] for edit in collected['tr']}
    all_edits = [*collected['tr'], *collected['h'], *collected['wb'], *collected['cnt'], *collected['cbo']]
    if all_edits:
        def replace(line, edit):
            label, _, field, mask, *_ = edit
            if field is None:
                return [line] * mask
            fields = line.split()
            offset = (2 if fields[0] == 'HART' else 0) if label in tr_labels else len(fields) - len(event_fields(line))
            decimal = label == 'invalidationRecipient'
            value = int(fields[offset + field], 10 if decimal else 16) ^ mask
            fields[offset + field] = str(value) if decimal else f'{value:x}'
            return [' '.join(fields)]

        def check(stream):
            return check_multicore(stream, config, program, 'software', atomic_metadata=True, software_output=True)

        _, errors = Replay(lines, all_edits, replace, limit=min(6, max(4, parallel_workers(cap=6))), verify_clean=False).run(check, 'Event')
        for label, _, _, _, *expected in all_edits:
            if expected:
                assert errors[label] == expected[0], (label, errors[label])
    guards = [edit[0] for edit in collected['tr']] + [edit[0] for edit in collected['h']]
    if translation and config.get('tlbEntries') and collected['paged']:
        if _check_fabricated_hit(config, collected['first_paged_fields']):
            guards.append('fabricatedHit')
    return (guards, [edit[0] for edit in collected['wb']],
            [edit[0] for edit in collected['cnt']], [edit[0] for edit in collected['cbo']])


def check_counter_guards(lines, config, program):
    collected = _collect_software_guards(lines, config, counter=True)
    return check_event_guards(lines, config, program, 'software', collected['cnt'], 'Counter')


def check_translation_guards(lines, config, program):
    guards, _, _, _ = check_software_guards(lines, config, program, translation=True)
    return guards


def check_cache_block_guards(lines, config, program):
    collected = _collect_software_guards(lines, config, cache_block=True)
    return check_event_guards(lines, config, program, 'software', collected['cbo'])


def software_schedule(task):
    binary, image, output, config, program, seed, transaction_limit, cycle_limit, timeout = task
    console, log = output / f'console-{seed}.log', output / f'software-{seed}.log'
    sim_started = monotonic()
    run([binary, f'+IMAGE={image.resolve()}', f'+BASE={int(config["resetVector"]):x}', f'+STOP={program.stop:x}', f'+SEED={seed}',
         f'+CONSOLE_BASE={program.software["console"]:x}', f'+CONSOLE_LOG={console.resolve()}',
         f'+RESULTS={program.software["results"]:x}', f'+TRANSACTIONS={transaction_limit}', f'+CYCLE_LIMIT={cycle_limit}'], log, timeout=timeout)
    sim_finished = monotonic()
    report = dict(seed=seed, consoleLog=str(console), **check_software_output(log, config, program, console, performance=True))
    check_finished = monotonic()
    sim_s, check_s = sim_finished - sim_started, check_finished - sim_finished
    report['seconds'] = sim_s + check_s
    report['timing'] = dict(sim=sim_s, check=check_s, total=sim_s + check_s)
    return report


def verify_software(args):
    total_start = monotonic()
    args.output.mkdir(parents=True, exist_ok=True)
    summary_path = args.output / 'summary.json'
    summary_path.unlink(missing_ok=True)
    config, program, software = load_software(args.elf, args.config)
    assert program.software['clockHz'] == 100000000, 'Use the platform harness for this software clock'
    software_manifest_hash = hashlib.sha256(args.elf.with_name('manifest.json').read_bytes()).hexdigest()
    if args.poison_bss:
        program.memory.update((address, 0xa5) for address in range(*program.software['bss']))
    test_hashes = test_source_hashes()
    config_path, rtl = args.output / 'input.json', args.output / 'rtl'
    config_path.write_text(json.dumps(config, indent=2) + '\n')
    rtl_start = monotonic()
    if not args.use_generated:
        run(['build-ditdah-a1', '--trace', '--config', config_path, '--output', rtl], args.output / 'build.log')
    rtl_seconds = monotonic() - rtl_start
    manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
    assert manifest['top'] == 'DitDahA1' and manifest['validationScope'] == 'system'
    assert set(software.get('requiredExtensions', [])) <= set(manifest['implementation']['extensions']), 'Software extension profile exceeds RTL capabilities'
    assert all(manifest['parameters'][key] == value for key, value in config.items() if key != 'enableTrace'), 'Stale software RTL configuration'
    assert all(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest for name, digest in manifest['sourceHashes'].items()), 'Stale software RTL sources'
    assert not args.burst_refill or config.get('enableBurstRefill'), 'Software configuration does not enable burst refill'
    assert args.dcache_refill_bytes == 8 or config.get('dCacheRefillBytes') == args.dcache_refill_bytes, 'Software configuration does not enable data line refill'
    assert not args.branch_prediction or config.get('enableBranchPrediction'), 'Software configuration does not enable branch prediction'
    assert not args.branch_predictor_entries or config.get('branchPredictorEntries') == args.branch_predictor_entries, 'Software predictor capacity mismatch'
    profile = program.software
    if profile['kind'] != 'runtime':
        assert args.software_transactions is not None, 'Set a measured or bounded --software-transactions probe budget'
    transaction_limit = args.software_transactions or 640 * config['hartCount']
    software_timeout = args.software_timeout or 600
    assert transaction_limit > 0
    cycle_limit = transaction_limit * 128 + profile['idleCycles'] if args.software_transactions else (50000 if config['hartCount'] == 1 else transaction_limit * 128)
    assert cycle_limit < 1 << 31, 'Software budget exceeds simulator counter width'
    workers = parallel_workers(args.jobs)
    contracts_seconds = 0.0
    compile_start = monotonic()
    if getattr(args, 'software_hypervisor_matrix', False):
        if workers > 1:
            compile_jobs = max(1, min(4, workers - 1))
            with ThreadPoolExecutor(max_workers=2) as pool:
                c_fut = pool.submit(verify_contracts, rtl, args.output.parent / 'contracts',
                                    ['DitDahA1Decode', 'DitDahA1Execute', 'DitDahA1Csr', 'DitDahA1Lsu', 'DitDahA1Translation', 'DitDahA1Pmp'])
                b_fut = pool.submit(compile_tb, rtl, args.output, config['axiDataBits'], config['physicalAddressBits'], software=profile, jobs=compile_jobs)
                unit_contracts = c_fut.result()
                binary = b_fut.result()
            contracts_seconds = monotonic() - compile_start
        else:
            c_start = monotonic()
            unit_contracts = verify_contracts(rtl, args.output.parent / 'contracts',
                              ['DitDahA1Decode', 'DitDahA1Execute', 'DitDahA1Csr', 'DitDahA1Lsu', 'DitDahA1Translation', 'DitDahA1Pmp'])
            contracts_seconds = monotonic() - c_start
            compile_start = monotonic()
            binary = compile_tb(rtl, args.output, config['axiDataBits'], config['physicalAddressBits'], software=profile, jobs=workers)
    else:
        unit_contracts = None
        binary = compile_tb(rtl, args.output, config['axiDataBits'], config['physicalAddressBits'], software=profile, jobs=workers)
    compile_seconds = monotonic() - compile_start
    base, harts = int(config['resetVector']), config['hartCount']
    image = args.output / 'software.hex'
    image.write_text('\n'.join(f'{program.memory.get(base + i, 0):02x}' for i in range(profile['memoryBytes'])) + '\n')
    tasks = [(binary, image, args.output, manifest['parameters'], program, seed, transaction_limit, cycle_limit, software_timeout)
             for seed in args.seeds]
    sched_workers = min(workers, len(tasks))
    if sched_workers > 1:
        with ProcessPoolExecutor(max_workers=sched_workers) as executor:
            reports = list(executor.map(software_schedule, tasks))
    else:
        reports = [software_schedule(task) for task in tasks]
    guard_start = monotonic()
    first_log = args.output / f'software-{args.seeds[0]}.log'
    guards, writeback_guards, counter_guards, block_guards = check_software_guards(
        first_log, manifest['parameters'], program,
        translation=bool(config.get('virtualAddressBits') in (39, 48) and config['hartCount'] == 1 and not config['dCacheBytes']),
        writeback=bool(config.get('dCacheWriteback')),
        counter=0xc02 in profile.get('requiredCsrs', []),
        cache_block={'cbo.clean', 'cbo.zero'} <= set(profile.get('requiredInstructions', [])))
    guard_seconds = monotonic() - guard_start
    hashes = {**manifest['sourceHashes'], **test_hashes, **software['sourceHashes']}
    assert all(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest for name, digest in hashes.items()), 'Sources changed during software verification'
    assert hashlib.sha256(args.elf.read_bytes()).hexdigest() == software['imageHash'], 'Image changed during software verification'
    assert hashlib.sha256(args.config.read_bytes()).hexdigest() == software['configurationHash'], 'Configuration changed during software verification'
    assert hashlib.sha256(args.elf.with_name('manifest.json').read_bytes()).hexdigest() == software_manifest_hash, 'Software manifest changed during verification'
    timing = dict(rtl_gen=rtl_seconds, contracts=contracts_seconds, compile=compile_seconds,
                  sim=sum(r['timing']['sim'] for r in reports), check=sum(r['timing']['check'] for r in reports),
                  guards=guard_seconds, total=monotonic() - total_start)
    summary = dict(buildTiming=build_timing(rtl, args.output), guardSeconds=guard_seconds, timing=timing,
        slowestCases=slowest_cases(reports),
        scope='implemented scalar software execution and console', sourceHashes=hashes,
        software=software, poisonBss=args.poison_bss, zeroLoadedBssBytes=program.software['bss'][1] - program.software['bss'][0],
        issueWidth=config.get('issueWidth', 1), hartCount=harts, axiDataBits=config['axiDataBits'], clockHz=100000000, timebaseHz=profile['timebaseHz'],
        cyclesPerTimeTick=profile['timeTickCycles'], transactionLimit=transaction_limit, cycleLimit=cycle_limit,
        idleCycles=profile['idleCycles'], wallSecondsPerSchedule=software_timeout, translationOracleGuards=guards, writebackOracleGuards=writeback_guards, counterOracleGuards=counter_guards, cacheBlockOracleGuards=block_guards, cases=reports,
        **(dict(unitContracts=unit_contracts) if unit_contracts is not None else {}))
    summary_path.write_text(json.dumps(summary, indent=2) + '\n')
    print(f'{harts}-hart ELF software and console passed {len(reports)} bus schedules', flush=True)
    return summary


def verify_software_matrix(args):
    total_start = monotonic()
    args.output.mkdir(parents=True, exist_ok=True)
    summary_path = args.output / 'summary.json'
    summary_path.unlink(missing_ok=True)
    document = json.loads(args.config.read_text())
    template = document.get('parameters', document)
    if args.l2_cache_bytes is not None:
        template = dict(template, l2CacheBytes=args.l2_cache_bytes)
    hashes = {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in (args.config, Path('Makefile'))}
    memory, hypervisor = args.software_memory_matrix, getattr(args, 'software_hypervisor_matrix', False)
    specs = []
    for harts in args.harts or (1, 2, 16):
        for selection in ((0,) if hypervisor else (False, True) if memory else (2, 4) if args.software_read_matrix else (8, 64) if args.software_refill_matrix else (1, 2, 3)):
            width = min(harts, 3) if hypervisor else (3 if selection or harts == 16 else harts) if memory else args.issue_width if args.software_refill_matrix or args.software_read_matrix else selection
            refill = (8 if harts == 1 else 64) if hypervisor else (8 if harts == 1 and not selection else 64) if memory else selection if args.software_refill_matrix else args.dcache_refill_bytes
            directory = args.output / (f'h{harts}' if hypervisor else f'{"sv39" if selection else "bare"}-h{harts}' if memory else f'd{selection}-h{harts}' if args.software_read_matrix else f'r{refill}-h{harts}' if args.software_refill_matrix else f'w{width}-h{harts}')
            directory.mkdir(parents=True, exist_ok=True)
            config_path = directory / 'input.json'
            config = dict(template, hartCount=harts, issueWidth=width, enableBranchPrediction=args.branch_prediction, branchPredictorEntries=args.branch_predictor_entries,
                axiDataBits=512 if harts == 16 else 64, iCacheBytes=args.icache_bytes,
                dCacheBytes=args.dcache_bytes, dCacheWays=args.dcache_ways, dCacheRefillBytes=refill, dCacheWriteback=args.dcache_writeback, enableBurstRefill=args.burst_refill, loadQueueEntries=args.load_queue_entries,
                **(dict(fabricReadSlots=selection) if args.software_read_matrix else {}))
            if memory:
                cached = harts != 1 or selection
                writeback = harts == 2 or harts == 16 and selection
                config.update(axiDataBits=64, pmpEntries=16, enableM=True, enableA=True, enableC=True,
                    enableZba=True, enableZbb=True, enableZbs=True, enableUserMode=True, enableSupervisorMode=True,
                    enableZawrs=True, enableZicbom=True, enableZicboz=True, enableMisaligned=True,
                    virtualAddressBits=39 if selection else 0, tlbEntries=4 if selection else 0,
                    iTlbEntries=2 if selection else 0, dTlbEntries=2 if selection else 0, asidBits=0,
                    iCacheBytes=8192 if selection or harts == 16 else 0, enableBurstRefill=bool(selection or harts == 16),
                    dCacheBytes=8192 if cached else 0, dCacheWays=2 if writeback else 1, dCacheWriteback=bool(writeback),
                    loadQueueEntries=2 if cached else 1, l2CacheBytes=131072 if selection else 0)
            if hypervisor:
                entries = 0 if harts == 1 else 2 if harts == 2 else 4
                config.update(physicalAddressBits=32, axiDataBits=64, pmpEntries=16, enableM=False, enableA=True, enableC=False,
                    enableUserMode=True, enableSupervisorMode=True, enableHypervisorMode=True, enableInterrupts=True,
                    enableCounters=True, hpmCounters=1, enableSstc=True, floatingPointBits=64, enableJtag=False,
                    enableSvinval=True, enableSvpbmt=True, enableSvnapot=True, enableSsnpm=True,
                    enableZicbom=True, enableZicboz=True, enableMisaligned=True, virtualAddressBits=39,
                    tlbEntries=entries, iTlbEntries=entries, dTlbEntries=entries, asidBits=4 if entries else 0,
                    iCacheBytes=8192 if entries else 0, dCacheBytes=8192 if entries else 0, dCacheWays=2 if harts == 2 else 1,
                    dCacheWriteback=bool(entries), enableBurstRefill=bool(entries), loadQueueEntries=2 if entries else 1,
                    fabricReadSlots=2, l2CacheBytes=131072 if harts == 16 else 0,
                    memoryRegions=[dict(r) for r in template['memoryRegions']])
                ram = next(r for r in config['memoryRegions'] if int(r['base']) == int(config['resetVector']) and r['writable'] and r['executable'])
                ram['size'] = str(max(int(ram['size']), 1048576 if harts == 16 else 524288))
            config_path.write_text(json.dumps(config, indent=2) + '\n')
            specs.append((harts, selection, width, refill, directory, config_path, config))

    total_workers = parallel_workers(args.jobs)
    outer_workers = min(total_workers, len(specs))
    inner_jobs = max(1, total_workers // outer_workers)

    def run_profile(spec):
        harts, selection, width, refill, directory, config_path, config = spec
        software = directory / 'software'
        program = 'hypervisor.S' if hypervisor else 'virtual_memory.S' if memory and selection else 'atomic.c' if memory else 'integer.c'
        run(['python3', 'scripts/build_software.py', '--config', config_path,
             '--program', 'software/tests/' + program, '--stack-bytes', '512',
             '--console-base', '0x10000000', '--output', software] +
            (['--isa', 'rv64iafd', '--scalar', 'Zicbom', 'Zicboz'] if hypervisor else ['--isa', 'rv64imac', '--bitmanip', 'Zba', 'Zbb', 'Zbs', '--scalar', 'Zawrs', 'Zicbom', 'Zicboz'] +
             (['--expected-interrupt', '3'] if selection else []) if memory else []), directory / 'software-build.log')
        run_args = SimpleNamespace(**{**vars(args), 'jobs': inner_jobs, 'elf': software / 'software.elf',
                                     'config': config_path, 'output': directory / 'verification', 'dcache_refill_bytes': refill,
                                     'software_transactions': args.software_transactions or (524288 if harts == 1 else 200000 * harts) if hypervisor else args.software_transactions or 2048 * harts if memory else args.software_transactions})
        summary = verify_software(run_args)
        payload = hashlib.sha256((run_args.output / 'software.hex').read_bytes()).hexdigest()
        return spec, run_args.output, summary, payload

    if outer_workers > 1:
        with ThreadPoolExecutor(max_workers=outer_workers) as pool:
            results = list(pool.map(run_profile, specs))
    else:
        results = [run_profile(spec) for spec in specs]

    profiles = []
    expected_by_harts = {}
    last_config = None
    for (harts, selection, width, refill, directory, config_path, config), out_dir, summary, payload in results:
        last_config = config
        for report in summary['cases']:
            if args.software_read_matrix:
                assert report['readConcurrency']['maxOutstanding'] == selection, 'Software did not exercise the configured read capacity'
            if args.software_refill_matrix:
                assert all(bool(count.get('lineReads')) == (refill == 64) and count['hits'] > 0 for count in report['dataCache']), 'Software did not consume the selected refill mode and cache hits'
                if harts == 16 and refill == 64 and not args.dcache_writeback:
                    assert report['lineConcurrency']['maxOutstanding'] == 2 and report['lineConcurrency']['overlapCycles'] > 0, 'Software did not exercise simultaneous line reads'
            if args.dcache_writeback:
                assert sum(count.get('cachedStores', 0) for count in report['dataCache']) > 0, 'Software did not exercise cached stores'
            observed = None if memory or hypervisor else payload, report['results'], report['console']
            if harts not in expected_by_harts:
                expected_by_harts[harts] = observed
            assert observed == expected_by_harts[harts], 'Loaded software, per-hart results or console differ across paired configurations or schedules'
        for path, digest in summary['sourceHashes'].items():
            assert path not in hashes or hashes[path] == digest, 'Mixed matrix source snapshots'
            hashes[path] = digest
        report_path = out_dir / 'summary.json'
        profiles.append(dict(issueWidth=width, dCacheRefillBytes=refill, hartCount=harts, summary=str(report_path),
                             summaryHash=hashlib.sha256(report_path.read_bytes()).hexdigest(),
                             loadedMemoryHash=payload, seconds=summary['timing']['total'], timing=summary['timing'],
                             **(dict(unitContracts=summary['unitContracts']) if hypervisor else {})))
    assert all(hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest for path, digest in hashes.items()), 'Matrix sources changed'
    if hypervisor:
        def run_hypervisor_extra(kind):
            sub = args.output / kind
            sub.mkdir(exist_ok=True)
            cfg_file = sub / 'input.json'
            if kind == 'disabled':
                cfg_file.write_text(json.dumps(dict(last_config, enableHypervisorMode=False), indent=2) + '\n')
                mod = ['DitDahA1Decode']
            else:
                cfg_file.write_text(json.dumps(dict(last_config, enableJtag=True, jtagIdcode=0xa1000000 | (0x13579b << 1) | 1,
                                                    debugBase='1048576'), indent=2) + '\n')
                mod = ['DitDahA1Csr']
            run(['build-ditdah-a1', '--top', 'DitDahA1Backend', '--config', cfg_file, '--output', sub / 'rtl'], sub / 'build.log')
            return verify_contracts(sub / 'rtl', sub / 'contracts', mod)
        if total_workers > 1:
            with ThreadPoolExecutor(max_workers=2) as pool:
                disabled_contracts, debug_contracts = list(pool.map(run_hypervisor_extra, ('disabled', 'debug')))
        else:
            disabled_contracts = run_hypervisor_extra('disabled')
            debug_contracts = run_hypervisor_extra('debug')
    dimension = 'Hypervisor' if hypervisor else 'Memory' if memory else 'ReadSlots' if args.software_read_matrix else 'Refills' if args.software_refill_matrix else 'Widths'
    summary_path.write_text(json.dumps(dict(scope='guest execution, effective controls and console at each hart count' if hypervisor else 'software memory contracts at each hart count' if memory else f'same software across {dimension.lower()} for each hart count',
        sourceHashes=hashes, configurations=profiles, busSchedules=len(profiles) * len(args.seeds),
        timing=dict(total=monotonic() - total_start),
        **(dict(resultsEqualAcrossSchedules=True, consoleEqualAcrossSchedules=True, disabledContracts=disabled_contracts, debugContracts=debug_contracts) if hypervisor else
           {key + dimension: True for key in (('resultsEqualAcross', 'consoleEqualAcross') if memory else ('loadedBytesEqualAcross', 'resultsEqualAcross', 'consoleEqualAcross'))})), indent=2) + '\n')
    print(f'Software matrix passed {len(profiles)} configurations and {len(profiles) * len(args.seeds)} schedules', flush=True)


def verify_shared_arrays(args):
    total_start = monotonic()
    args.output.mkdir(parents=True, exist_ok=True)
    inputs, sources = test_source_hashes(), None
    widths = list(args.width or (64, 128, 256, 512))

    def run_width(width):
        t0 = monotonic()
        directory = args.output / f'axi{width}'
        directory.mkdir(parents=True, exist_ok=True)
        pa = 32 if width <= 128 else 56
        config = dict(configuration(width), resetVector='0', physicalAddressBits=pa, pmpEntries=0, l2CacheBytes=131072,
            memoryRegions=[dict(base='0', size=str((1 << pa) - 65536), dataCacheable=True),
                           dict(base=str((1 << pa) - 65536), size='65536', device=True, executable=False)])
        config_path, rtl = directory / 'input.json', directory / 'rtl'
        config_path.write_text(json.dumps(config, indent=2) + '\n')
        run(['build-ditdah-a1', '--top', 'DitDahA1SharedCache', '--config', config_path, '--output', rtl], directory / 'build.log')
        t_rtl = monotonic()
        manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
        contracts = verify_contracts(rtl, directory / 'contracts', ('DitDahA1SharedCache',))
        t_contracts = monotonic()
        storage = verify_storage(rtl, directory / 'storage')
        t_end = monotonic()
        return manifest['sourceHashes'], dict(axiDataBits=width, parameters=manifest['parameters'],
            contracts=contracts, storage=storage, seconds=t_end - t0,
            timing=dict(rtl_gen=t_rtl - t0, contracts=t_contracts - t_rtl, storage=t_end - t_contracts, total=t_end - t0))

    workers = min(parallel_workers(args.jobs), len(widths))
    if workers > 1:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            outcomes = list(pool.map(run_width, widths))
    else:
        outcomes = [run_width(w) for w in widths]
    reports = []
    for src, report in outcomes:
        assert sources is None or sources == src, 'Mixed shared-array sources'
        sources = src
        reports.append(report)
    assert inputs == test_source_hashes(), 'Shared-array checker changed'
    (args.output / 'summary.json').write_text(json.dumps(dict(sourceHashes=sources | inputs, configurations=reports,
        timing=dict(total=monotonic() - total_start)), indent=2) + '\n')


def comparison_cases(current, baseline, parameter, value):
    assert current['sourceHashes'] == baseline['sourceHashes'], 'Comparison sources differ'
    for new, old in zip(current['configurations'], baseline['configurations'], strict=True):
        assert new['parameters'][parameter] == value and old['parameters'][parameter] == 0
        assert new['parameters'] | {parameter: 0} == old['parameters'], 'Comparison configurations differ'
        for after, before in zip(new['cases'], old['cases'], strict=True):
            assert tuple(after[k] for k in ('test', 'seed', 'loadedMemoryHash')) == tuple(before[k] for k in ('test', 'seed', 'loadedMemoryHash')), 'Comparison workload differs'
            yield after, before


def shared_cache_comparison(current, baseline):
    reports = []
    for after, before in comparison_cases(current, baseline, 'l2CacheBytes', 131072):
        if after['test'] == 'cache_conflict':
            assert [(c['workRetiredInstructions'], c['workRetirementHash']) for c in after['dataCache']] == [(c['workRetiredInstructions'], c['workRetirementHash']) for c in before['dataCache']], 'Shared-cache fixed-work retirements differ'
            assert after['sharedCache']['dataHits'] > 0
            assert all(after['externalMemory'][k] < before['externalMemory'][k] for k in ('dataReads', 'dataReadBytes')), 'Shared cache did not reduce physical shared reads'
            reports.append(dict(seed=after['seed'], before=before['externalMemory'], after=after['externalMemory']))
    assert reports, 'Missing fixed shared-cache workload'
    return reports


def translation_cache_comparison(current, baseline):
    reports = []
    for after, before in comparison_cases(current, baseline, 'tlbEntries', 4):
        if after['test'] == 'sv39_working_set':
            assert (after['events'], after['retirementHash']) == (before['events'], before['retirementHash']), 'Translation fixed-work retirements differ'
            assert after['translation']['pteReads'] < before['translation']['pteReads'], 'Shared translation did not reduce page walks'
            reports.append(dict(seed=after['seed'], before=before['translation']['pteReads'], after=after['translation']['pteReads']))
    assert reports, 'Missing fixed translation workload'
    return reports


def verify_cache_matrix(args):
    total_start = monotonic()
    args.output.mkdir(parents=True, exist_ok=True)
    summary_path = args.output / 'summary.json'
    summary_path.unlink(missing_ok=True)
    test_hashes = test_source_hashes()
    specs = [(capacity, refill, writeback)
             for capacity in ((args.dcache_bytes,) if args.dcache_bytes else (8192, 16384, 32768, 65536))
             for refill in (8, 64) for writeback in (False, True)]

    def run_entry(spec):
        capacity, refill, writeback = spec
        t0 = monotonic()
        directory = args.output / f'c{capacity}-r{refill}-w{int(writeback)}'
        directory.mkdir(parents=True, exist_ok=True)
        config = dict(configuration(64 if capacity == 8192 else 128),
            dCacheBytes=capacity, dCacheWays=args.dcache_ways, dCacheRefillBytes=refill, dCacheWriteback=writeback,
            loadQueueEntries=args.load_queue_entries,
            memoryRegions=[dict(base='0', size=str(1 << 48), dataCacheable=True),
                           dict(base=str(1 << 48), size='65536')])
        config['physicalAddressBits'] = 56
        config_path = directory / 'input.json'
        config_path.write_text(json.dumps(config, indent=2) + '\n')
        rtl = directory / 'rtl'
        if not args.use_generated:
            run(['build-ditdah-a1', '--top', 'DitDahA1DataCache', '--config', config_path,
                 '--output', rtl], directory / 'build.log')
        t_rtl = monotonic()
        manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
        assert all(manifest['parameters'][key] == value for key, value in config.items() if key != 'memoryRegions'), 'Stale cache matrix configuration'
        assert len(manifest['parameters']['memoryRegions']) == len(config['memoryRegions'])
        assert all(all(actual[key] == value for key, value in expected.items())
                   for actual, expected in zip(manifest['parameters']['memoryRegions'], config['memoryRegions'])), 'Stale cache matrix regions'
        assert all(hashlib.sha256(Path(key).read_bytes()).hexdigest() == value for key, value in manifest['sourceHashes'].items()), 'Stale cache matrix sources'
        arrays = verify_storage(rtl, directory / 'storage')
        t_storage = monotonic()
        contracts = verify_contracts(rtl, directory / 'contracts', ['DitDahA1DataCache'])
        t_end = monotonic()
        return manifest['sourceHashes'], dict(parameters=manifest['parameters'], arrays=arrays, contracts=contracts,
            seconds=t_end - t0, timing=dict(rtl_gen=t_rtl - t0, storage=t_storage - t_rtl, contracts=t_end - t_storage, total=t_end - t0))

    workers = min(parallel_workers(args.jobs), len(specs))
    if workers > 1:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            outcomes = list(pool.map(run_entry, specs))
    else:
        outcomes = [run_entry(spec) for spec in specs]
    reports, sources = [], None
    for src, report in outcomes:
        sources = sources or src
        assert src == sources, 'Mixed cache matrix sources'
        reports.append(report)
    assert test_source_hashes() == test_hashes, 'Cache checker inputs changed'
    summary_path.write_text(json.dumps(dict(sourceHashes=sources, testSourceHashes=test_hashes,
        configurations=reports, timing=dict(total=monotonic() - total_start)), indent=2) + '\n')
    print(f'Cache array matrix passed {len(reports)} configurations', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--width', type=int, choices=(64, 128, 256, 512), action='append')
    parser.add_argument('--no-m', action='store_true')
    parser.add_argument('--no-a', action='store_true')
    parser.add_argument('--issue-width', type=int, choices=(1, 2, 3), default=1)
    parser.add_argument('--load-queue-entries', type=int, choices=(1, 2, 4, 6, 8), default=1)
    parser.add_argument('--fabric-read-slots', type=int, choices=(1, 2, 3, 4, 6, 8))
    parser.add_argument('--use-generated', action='store_true')
    parser.add_argument('--elf', type=Path)
    parser.add_argument('--software-matrix', action='store_true')
    parser.add_argument('--software-refill-matrix', action='store_true')
    parser.add_argument('--software-read-matrix', action='store_true')
    parser.add_argument('--software-memory-matrix', action='store_true')
    parser.add_argument('--software-hypervisor-matrix', action='store_true')
    parser.add_argument('--cache-matrix', action='store_true')
    parser.add_argument('--shared-cache-arrays', action='store_true')
    parser.add_argument('--config', type=Path)
    parser.add_argument('--poison-bss', action='store_true')
    parser.add_argument('--software-transactions', type=int)
    parser.add_argument('--software-timeout', type=int)
    parser.add_argument('--seeds', type=int, nargs='+', default=(1, 17, 2026))
    parser.add_argument('--jobs', type=int, choices=range(1, 17), default=None)
    parser.add_argument('--user-mode', action='store_true')
    parser.add_argument('--supervisor-mode', action='store_true')
    paging = parser.add_mutually_exclusive_group()
    paging.add_argument('--sv39', action='store_true')
    paging.add_argument('--sv48', action='store_true')
    parser.add_argument('--svinval', action='store_true')
    parser.add_argument('--svpbmt', action='store_true')
    parser.add_argument('--svnapot', action='store_true')
    parser.add_argument('--ssnpm', action='store_true')
    parser.add_argument('--compressed', action='store_true')
    parser.add_argument('--floating-point-bits', type=int, choices=(0, 32, 64), default=0)
    parser.add_argument('--scalar', nargs='+', choices=('Zicond', 'Zimop', 'Zcb', 'Zcmop', 'Zfa', 'Zfhmin', 'Zawrs', 'Zicbom', 'Zicboz'), default=[])
    parser.add_argument('--misaligned', action='store_true')
    parser.add_argument('--counters', action='store_true')
    parser.add_argument('--hpm-counters', type=int, choices=range(30), default=0)
    parser.add_argument('--sstc', action='store_true')
    parser.add_argument('--bitmanip', nargs='+', choices=('Zba', 'Zbb', 'Zbs'), default=[])
    parser.add_argument('--burst-refill', action='store_true')
    parser.add_argument('--branch-prediction', action='store_true')
    parser.add_argument('--branch-predictor-entries', type=int, choices=(0, 8, 16, 64, 128, 256, 512), default=0)
    parser.add_argument('--tlb-entries', type=int, choices=(0, 2, 4), default=0)
    for name in ('i-tlb-entries', 'd-tlb-entries', 'asid-bits'):
        parser.add_argument('--' + name, type=int, choices=(0, 4) if name == 'asid-bits' else (0, 2, 4), default=0)
    parser.add_argument('--multicore-only', action='store_true')
    parser.add_argument('--platform-only', action='store_true')
    parser.add_argument('--harts', type=int, choices=(1, 2, 3, 16), action='append')
    parser.add_argument('--output', type=Path, default=Path('result/verify'))
    parser.add_argument('--interrupts', action='store_true', help='Run only enabled interrupt profiles')
    parser.add_argument('--pmp-entries', type=int, choices=(0, 16))
    parser.add_argument('--icache-bytes', type=int, choices=(0, 8192, 16384, 32768, 65536), default=0)
    parser.add_argument('--dcache-bytes', type=int, choices=(0, 8192, 16384, 32768, 65536), default=0)
    parser.add_argument('--dcache-writeback', action='store_true')
    parser.add_argument('--dcache-ways', type=int, choices=(1, 2), default=1)
    parser.add_argument('--dcache-refill-bytes', type=int, choices=(8, 64), default=8)
    parser.add_argument('--l2-cache-bytes', type=int, choices=(0, 131072))
    parser.add_argument('--case', dest='selected', action='append', default=[])
    parser.add_argument('--traffic-baseline', type=Path)
    parser.add_argument('--prediction-baseline', type=Path)
    parser.add_argument('--cache-baseline', type=Path)
    parser.add_argument('--shared-cache-baseline', type=Path)
    parser.add_argument('--translation-baseline', type=Path)
    args = parser.parse_args()
    if args.shared_cache_arrays:
        verify_shared_arrays(args)
        return
    if args.cache_matrix:
        verify_cache_matrix(args)
        return
    if args.fabric_read_slots is not None and args.elf:
        parser.error('Software read slots use their configuration')
    if args.l2_cache_bytes is not None and args.elf:
        parser.error('Software shared cache uses its configuration')
    if args.burst_refill and not args.icache_bytes and not args.elf:
        parser.error('--burst-refill requires --icache-bytes')
    if (args.dcache_refill_bytes == 64 or args.software_refill_matrix) and not args.dcache_bytes and not args.elf:
        parser.error('Data line refill requires --dcache-bytes')
    if args.dcache_writeback and not args.dcache_bytes and not args.elf:
        parser.error('Writeback requires --dcache-bytes')
    matrix = args.software_matrix or args.software_refill_matrix or args.software_read_matrix or args.software_memory_matrix or args.software_hypervisor_matrix
    if sum((args.software_matrix, args.software_refill_matrix, args.software_read_matrix, args.software_memory_matrix, args.software_hypervisor_matrix)) > 1:
        parser.error('Select one software matrix dimension')
    if args.software_read_matrix and args.harts != [16]:
        parser.error('Read capacity software requires --harts 16')
    if matrix and any((args.svpbmt, args.svnapot, args.svinval, args.ssnpm)):
        parser.error('Configure supervisor memory extensions through --config for software matrices')
    if (args.svpbmt or args.svnapot) and not args.sv48:
        args.sv39 = True
    if any((args.tlb_entries, args.i_tlb_entries, args.d_tlb_entries, args.asid_bits)) and not (args.sv39 or args.sv48):
        parser.error('Translation cache and ASID options require --sv39 or --sv48')
    if args.sv39 or args.sv48 or args.svinval or args.ssnpm:
        args.supervisor_mode = True
    if args.supervisor_mode:
        args.user_mode = args.interrupts = True
    if args.hpm_counters and not (args.counters and args.interrupts):
        parser.error('--hpm-counters requires --counters and --interrupts')
    if args.sstc and not (args.counters and args.supervisor_mode):
        parser.error('--sstc requires --counters and --supervisor-mode')
    if len(set(args.seeds)) != len(args.seeds) or any(not 0 < seed < 1 << 32 for seed in args.seeds):
        parser.error('--seeds requires distinct nonzero 32-bit integers')
    if not (args.elf or matrix) and tuple(args.seeds) != (1, 17, 2026):
        parser.error('--seeds requires --elf')
    if args.software_timeout is not None and (not (args.elf or matrix) or args.software_timeout <= 0):
        parser.error('--software-timeout requires --elf and a positive integer')
    if matrix:
        if args.elf or not args.config or args.harts and (len(set(args.harts)) != len(args.harts) or any(hart not in (1, 2, 16) for hart in args.harts)):
            parser.error('Software matrix requires --config, no --elf, and distinct hart counts from 1, 2, 16')
        verify_software_matrix(args)
        return
    assert bool(args.elf) == bool(args.config), 'ELF execution requires its configuration'
    assert not args.poison_bss or args.elf, 'BSS poisoning requires an ELF image'
    if args.elf:
        verify_software(args)
        return
    assert not (args.multicore_only and args.platform_only), 'Select one shared-memory profile family'
    args.output.mkdir(parents=True, exist_ok=True)
    Path('result').mkdir(exist_ok=True)
    summary_path = args.output / 'summary.json'
    summary_path.unlink(missing_ok=True)
    test_hashes = test_source_hashes()
    main_start = monotonic()
    workers = parallel_workers(args.jobs)
    summary = {'scope': 'implemented scalar subset; simulation and assertions', 'selectedCases': args.selected,
               'fetchOracleGuards': check_fetch_oracle(), 'dataOracleGuards': check_data_oracle(), 'configurations': []}
    frozen_sources = None

    def freeze_sources(manifest):
        nonlocal frozen_sources
        assert manifest.get('sourceHashes'), 'Generated RTL has no source provenance'
        if frozen_sources is None:
            frozen_sources = manifest['sourceHashes']
        assert manifest['sourceHashes'] == frozen_sources, 'Mixed generated source snapshots'

    core_profiles = {}
    profiles = [(width, entries, False) for entries in ((args.pmp_entries,) if args.pmp_entries is not None else (0, 16))
                for width in args.width or (64, 128, 256, 512) if entries == 0 or width in (64, 512)]
    if args.interrupts or args.multicore_only or args.platform_only:
        profiles = []
    profiles += [(width, entries, True) for width, entries in (() if args.multicore_only or args.platform_only else ((64, 0), (512, 16)))
                 if (not args.width or width in args.width) and (args.pmp_entries is None or entries == args.pmp_entries)]
    if args.supervisor_mode and not (args.multicore_only or args.platform_only):
        profiles = [(width, args.pmp_entries if args.pmp_entries is not None else 16, True)
                    for width in args.width or (64, 512)]
    assert profiles or args.multicore_only or args.platform_only, 'No configurations match the requested profile'
    for width, entries, interrupts in profiles:
        prof_start = monotonic()
        directory = args.output / f'{"irq-" if interrupts else ""}{"pmp16-" if entries else ""}axi{width}'
        directory.mkdir(parents=True, exist_ok=True)
        config = configuration(width)
        config.update(enableMisaligned=args.misaligned, enableCounters=args.counters, hpmCounters=args.hpm_counters, enableSstc=args.sstc, enableSvinval=args.svinval, enableSvpbmt=args.svpbmt, enableSvnapot=args.svnapot, enableSsnpm=args.ssnpm)
        config.update({'enable' + name: name in args.scalar for name in ('Zicond', 'Zimop', 'Zcb', 'Zcmop', 'Zfa', 'Zfhmin', 'Zawrs', 'Zicbom', 'Zicboz')})
        config.update({'enable' + name: name in args.bitmanip for name in ('Zba', 'Zbb', 'Zbs')})
        config.update(enableM=not args.no_m, enableA=not args.no_a, enableC=args.compressed, floatingPointBits=args.floating_point_bits, l2CacheBytes=args.l2_cache_bytes or 0, issueWidth=args.issue_width, loadQueueEntries=args.load_queue_entries, pmpEntries=entries, enableInterrupts=interrupts, iCacheBytes=args.icache_bytes, dCacheBytes=args.dcache_bytes, dCacheWays=args.dcache_ways, dCacheRefillBytes=args.dcache_refill_bytes, dCacheWriteback=args.dcache_writeback, tlbEntries=args.tlb_entries, iTlbEntries=args.i_tlb_entries, dTlbEntries=args.d_tlb_entries, asidBits=args.asid_bits, enableBurstRefill=args.burst_refill, enableBranchPrediction=args.branch_prediction, branchPredictorEntries=args.branch_predictor_entries)
        if args.fabric_read_slots is not None:
            config['fabricReadSlots'] = args.fabric_read_slots
        config['memoryRegions'][0]['dataCacheable'] = bool(args.dcache_bytes)
        if args.user_mode:
            config['enableUserMode'] = True
        if args.supervisor_mode:
            config['enableSupervisorMode'] = True
        if args.sv39 or args.sv48:
            config['virtualAddressBits'] = 48 if args.sv48 else 39
        config_path = directory / 'input.json'
        config_path.write_text(json.dumps(config, indent=2) + '\n')
        rtl = directory / 'rtl'
        core = directory / 'core'
        core_config = dict(config, axiDataBits=256, dCacheBytes=0, dCacheRefillBytes=8, dCacheWriteback=False, l2CacheBytes=0)
        core_key = json.dumps(core_config, sort_keys=True)
        need_core = core_key not in core_profiles
        if need_core:
            core.mkdir(exist_ok=True)
            core_input = core / 'input.json'
            core_input.write_text(json.dumps(core_config, indent=2) + '\n')
        rtl_start = monotonic()
        if not args.use_generated:
            print(f'Generating AXI{width} RTL', flush=True)
            if need_core and workers > 1:
                with ThreadPoolExecutor(max_workers=2) as pool:
                    f_axi = pool.submit(run, ['build-ditdah-a1', '--trace', '--config', config_path, '--output', rtl], directory / 'build.log')
                    f_core = pool.submit(run, ['build-ditdah-a1', '--top', 'DitDahA1Core', '--trace', '--config', core_input, '--output', core / 'rtl'], core / 'build.log')
                    f_axi.result()
                    f_core.result()
            else:
                run(['build-ditdah-a1', '--trace', '--config', config_path, '--output', rtl], directory / 'build.log')
                if need_core:
                    run(['build-ditdah-a1', '--top', 'DitDahA1Core', '--trace', '--config', core_input, '--output', core / 'rtl'], core / 'build.log')
        rtl_seconds = monotonic() - rtl_start
        manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
        freeze_sources(manifest)
        assert manifest['top'] == 'DitDahA1' and manifest['validationScope'] == 'system'
        assert manifest.get('sourceHashes'), 'Generated RTL has no source provenance'
        for name, digest in manifest['sourceHashes'].items():
            assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, f'Stale RTL source: {name}'
        for key, value in config.items():
            assert manifest['parameters'][key] == value, f'Stale RTL configuration: {key}'
        core_manifest = None
        if need_core:
            core_manifest = json.loads((core / 'rtl/ditdah_a1_config.json').read_text())
            assert core_manifest['top'] == 'DitDahA1Core' and core_manifest['validationScope'] == 'core'
            assert all(core_manifest['parameters'][k] == v for k, v in core_config.items()), 'Stale Core configuration'
            assert core_manifest['sourceHashes'] == manifest['sourceHashes'], 'Stale Core sources'
            assert not (core / 'rtl/DitDahA1Axi.sv').exists(), 'AXI dependency in standalone Core'
        prep_start = monotonic()
        if workers > 1:
            compile_j = max(1, min(2, workers // 2))
            with ThreadPoolExecutor(max_workers=min(4, workers)) as pool:
                f_contracts = pool.submit(verify_contracts, rtl, directory / 'contracts')
                f_storage = pool.submit(verify_storage, rtl, directory / 'storage')
                f_bin = pool.submit(compile_tb, rtl, directory, width, config['physicalAddressBits'], jobs=compile_j)
                f_core_bin = (pool.submit(compile_tb, core / 'rtl', core, width, config['physicalAddressBits'], 'memory_tb',
                                          Path('test/memory_tb.sv').resolve(), [(rtl / 'DitDahA1Memory.sv').resolve()], jobs=compile_j)
                              if need_core else None)
                interface_contracts = f_contracts.result()
                storage = f_storage.result()
                binary = f_bin.result()
                core_binary = f_core_bin.result() if f_core_bin is not None else None
            prep_seconds = monotonic() - prep_start
        else:
            interface_contracts = verify_contracts(rtl, directory / 'contracts')
            storage = verify_storage(rtl, directory / 'storage')
            binary = compile_tb(rtl, directory, width, config['physicalAddressBits'], jobs=args.jobs)
            core_binary = (compile_tb(core / 'rtl', core, width, config['physicalAddressBits'], 'memory_tb',
                                      Path('test/memory_tb.sv').resolve(), [(rtl / 'DitDahA1Memory.sv').resolve()], jobs=args.jobs)
                           if need_core else None)
            prep_seconds = monotonic() - prep_start
        print(f'Checking AXI{width}', flush=True)
        report = compare(binary, directory, manifest['parameters'], selected=args.selected, jobs=args.jobs)
        report['interfaceContracts'] = interface_contracts
        report['instructionStorage'] = storage
        report.update(issueWidth=args.issue_width, loadQueueEntries=args.load_queue_entries, axiDataBits=width, physicalAddressBits=config['physicalAddressBits'], pmpEntries=entries, enableInterrupts=interrupts, iCacheBytes=args.icache_bytes, dCacheBytes=args.dcache_bytes, dCacheWays=args.dcache_ways, dCacheRefillBytes=args.dcache_refill_bytes, dCacheWriteback=args.dcache_writeback,
                      branchPredictorEntries=args.branch_predictor_entries, enableBranchPrediction=args.branch_prediction, parameters=manifest['parameters'])
        if not need_core:
            report['coreReuse'] = core_profiles[core_key]
        else:
            report['core'] = compare(core_binary, core, core_manifest['parameters'], 'memory', args.selected, jobs=args.jobs)
            core_profiles[core_key] = str(core)
        report['timing'] = dict(rtl_gen=rtl_seconds, compile_and_contracts=prep_seconds,
                                sim=sum(c['timing']['sim'] for c in report['cases']),
                                check=sum(c['timing']['check'] for c in report['cases']),
                                total=monotonic() - prof_start)
        summary['configurations'].append(report)
    if args.multicore_only or args.platform_only:
        shared_profiles = ((1, 64, 0, True), (2, 64, 0, True), (3, 128, 16, True), (16, 512, 16, True)) if args.platform_only else (
            (2, 64, 0, False), (2, 512, 16, True), (3, 64, 16, True), (16, 512, 16, True))
        if args.multicore_only and args.harts and args.width and args.pmp_entries is not None:
            shared_profiles = tuple((h, w, args.pmp_entries, bool(args.interrupts or args.pmp_entries))
                                    for h in args.harts for w in args.width)
        for harts, width, entries, interrupts in shared_profiles:
            if (args.harts and harts not in args.harts) or (args.width and width not in args.width):
                continue
            if args.pmp_entries is not None and entries != args.pmp_entries:
                continue
            prof_start = monotonic()
            directory = args.output / f'harts{harts}-axi{width}'
            directory.mkdir(parents=True, exist_ok=True)
            config = dict(configuration(width), enableM=not args.no_m, enableA=not args.no_a, l2CacheBytes=args.l2_cache_bytes or 0, issueWidth=args.issue_width, loadQueueEntries=args.load_queue_entries, hartCount=harts, pmpEntries=entries, enableInterrupts=interrupts, iCacheBytes=args.icache_bytes, dCacheBytes=args.dcache_bytes, dCacheWays=args.dcache_ways, dCacheRefillBytes=args.dcache_refill_bytes, dCacheWriteback=args.dcache_writeback, tlbEntries=args.tlb_entries, iTlbEntries=args.i_tlb_entries, dTlbEntries=args.d_tlb_entries, asidBits=args.asid_bits, enableBurstRefill=args.burst_refill, enableBranchPrediction=args.branch_prediction, branchPredictorEntries=args.branch_predictor_entries)
            config.update({'enable' + name: name in args.scalar for name in ('Zicond', 'Zimop', 'Zcb', 'Zcmop', 'Zfa', 'Zfhmin', 'Zawrs', 'Zicbom', 'Zicboz')})
            config.update(enableMisaligned=args.misaligned, enableCounters=args.counters, hpmCounters=args.hpm_counters, enableSstc=args.sstc, enableSvinval=args.svinval, enableSvpbmt=args.svpbmt, enableSvnapot=args.svnapot, enableSsnpm=args.ssnpm)
            config.update(enableC=args.compressed, floatingPointBits=args.floating_point_bits, **{'enable' + name: name in args.bitmanip for name in ('Zba', 'Zbb', 'Zbs')})
            if args.fabric_read_slots is not None:
                config['fabricReadSlots'] = args.fabric_read_slots
            config['memoryRegions'][0]['dataCacheable'] = bool(args.dcache_bytes)
            if args.user_mode:
                config['enableUserMode'] = True
            if args.supervisor_mode:
                config.update(enableSupervisorMode=True, enableInterrupts=True)
            if args.sv39 or args.sv48:
                config['virtualAddressBits'] = 48 if args.sv48 else 39
            if args.platform_only:
                local_base = int(config['resetVector']) + 0x10000
                config.update(localInterruptBase=str(local_base))
                config['memoryRegions'].append(dict(base=str(local_base), size=str(65536), readable=True,
                                                    writable=True, executable=False, device=True, atomic=False, dataCacheable=False))
            config_path, rtl = directory / 'input.json', directory / 'rtl'
            config_path.write_text(json.dumps(config, indent=2) + '\n')
            rtl_start = monotonic()
            if not args.use_generated:
                run(['build-ditdah-a1', '--trace', '--config', config_path, '--output', rtl], directory / 'build.log')
            rtl_seconds = monotonic() - rtl_start
            manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
            freeze_sources(manifest)
            assert manifest['implementation']['hartCount'] == harts
            assert all(manifest['parameters'][key] == value for key, value in config.items())
            assert all(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest for name, digest in manifest['sourceHashes'].items())
            contract_modules = ('DitDahA1MemoryArbiter', 'DitDahA1MemoryFabric', *(('DitDahA1ReadQueue',) if config.get('fabricReadSlots') or harts > 1 else ()),
                                *(('DitDahA1Backend', 'DitDahA1Lsu') if args.load_queue_entries == 2 and not (args.sv39 or args.sv48) else ()),
                                *(('DitDahA1DataCache', 'DitDahA1Coherence') if args.dcache_bytes else ()),
                                *(('DitDahA1LocalInterrupts',) if args.platform_only else ()))
            prep_start = monotonic()
            if workers > 1:
                compile_j = max(1, min(3, workers - 1))
                with ThreadPoolExecutor(max_workers=min(3, workers)) as pool:
                    f_bin = pool.submit(compile_tb, rtl, directory, width, config['physicalAddressBits'], jobs=compile_j)
                    f_contracts = pool.submit(verify_contracts, rtl, directory / 'contracts', modules=contract_modules)
                    f_storage = pool.submit(verify_storage, rtl, directory / 'storage')
                    binary = f_bin.result()
                    interface_contracts = f_contracts.result()
                    storage = f_storage.result()
                prep_seconds = monotonic() - prep_start
            else:
                binary = compile_tb(rtl, directory, width, config['physicalAddressBits'], jobs=args.jobs)
                interface_contracts = verify_contracts(rtl, directory / 'contracts', modules=contract_modules)
                storage = verify_storage(rtl, directory / 'storage')
                prep_seconds = monotonic() - prep_start
            report = compare_multicore(binary, directory, manifest['parameters'], args.selected, args.platform_only, jobs=args.jobs)
            report['interfaceContracts'] = interface_contracts
            report['instructionStorage'] = storage
            report['timing'] = dict(rtl_gen=rtl_seconds, compile_and_contracts=prep_seconds,
                                    sim=sum(c['timing']['sim'] for c in report['cases']),
                                    check=sum(c['timing']['check'] for c in report['cases']),
                                    total=monotonic() - prof_start)
            report.update(parameters=manifest['parameters'], issueWidth=args.issue_width, loadQueueEntries=args.load_queue_entries, hartCount=harts, axiDataBits=width, pmpEntries=entries, enableInterrupts=interrupts, iCacheBytes=args.icache_bytes, dCacheBytes=args.dcache_bytes, dCacheWays=args.dcache_ways, dCacheRefillBytes=args.dcache_refill_bytes, dCacheWriteback=args.dcache_writeback)
            if not args.icache_bytes and not args.dcache_bytes and not args.platform_only:
                for count in ((15, 16) if harts == 16 else (harts,)):
                    Path(f'result/harts{count}-input.json').write_text(json.dumps(dict(config, hartCount=count), indent=2) + '\n')
            summary['configurations'].append(report)
        assert summary['configurations'], 'No selected multicore profile'
    else:
        frontend_config = dict(configuration(128), issueWidth=2, axiDataBits=512, iCacheBytes=8192, enableInterrupts=True)
        Path('result/frontend-input.json').write_text(json.dumps(frontend_config, indent=2) + '\n')
        fabric_config = dict(frontend_config, resetVector='2', hartCount=16, virtualAddressBits=48, pmpEntries=16)
        Path('result/fabric-input.json').write_text(json.dumps(fabric_config, indent=2) + '\n')
        backend_config = dict(fabric_config, issueWidth=1, pmpEntries=0, enableInterrupts=False,
                              virtualAddressBits=0, iCacheBytes=0)
        Path('result/backend-input.json').write_text(json.dumps(backend_config, indent=2) + '\n')
    assert frozen_sources
    for name, digest in frozen_sources.items():
        assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, f'Source changed during verification: {name}'
    summary['sourceHashes'] = dict(frozen_sources)
    for name, digest in test_hashes.items():
        assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, f'Test changed during verification: {name}'
    summary['sourceHashes'].update(test_hashes)
    if args.translation_baseline:
        summary['translationComparison'] = translation_cache_comparison(summary, json.loads(args.translation_baseline.read_text()))
    if args.shared_cache_baseline:
        summary['sharedCacheComparison'] = shared_cache_comparison(summary, json.loads(args.shared_cache_baseline.read_text()))
    if args.traffic_baseline:
        baseline = json.loads(args.traffic_baseline.read_text())
        assert args.icache_bytes and baseline['sourceHashes'] == summary['sourceHashes'], 'Traffic baseline uses different sources'
        comparison = []
        keys = ('axiDataBits', 'physicalAddressBits', 'pmpEntries', 'enableInterrupts')
        for profile in summary['configurations']:
            previous = [entry for entry in baseline['configurations'] if not entry['iCacheBytes']
                        and all(entry[key] == profile[key] for key in keys)]
            assert len(previous) == 1, 'Missing matching uncached traffic profile'
            for observed in profile['cases']:
                if observed['test'] != 'pipeline_reuse':
                    continue
                wanted = next(entry for entry in previous[0]['cases'] if entry['test'] == observed['test'] and entry['seed'] == observed['seed'])
                old, new = wanted['fetches']['accepted'], observed['fetches']['accepted']
                assert new < old, 'Repeated instruction hits did not reduce external fetches'
                comparison.append(dict(**{key: profile[key] for key in keys}, seed=observed['seed'],
                                       uncachedFetches=old, cachedFetches=new,
                                       uncachedCycles=wanted['cycles'], cachedCycles=observed['cycles']))
        assert comparison, 'No repeated workload for traffic comparison'
        summary['instructionCacheComparison'] = comparison
    if args.cache_baseline:
        baseline = json.loads(args.cache_baseline.read_text())
        assert baseline['sourceHashes'] == summary['sourceHashes'], 'Cache comparison sources differ'
        comparison = []
        for current, previous in zip(summary['configurations'], baseline['configurations'], strict=True):
            assert current['parameters']['dCacheWays'] == 2 and previous['parameters']['dCacheWays'] == 1
            assert current['parameters'] | dict(dCacheWays=1) == previous['parameters'], 'Cache comparison configurations differ'
            for new, old in zip(current['cases'], previous['cases'], strict=True):
                assert (new['test'], new['seed'], new['events'], new['loadedMemoryHash']) == (old['test'], old['seed'], old['events'], old['loadedMemoryHash']), 'Cache comparison workload differs'
                if new['test'] == 'cache_conflict':
                    after, before = new['dataCache'][0], old['dataCache'][0]
                    assert after['workAxiReadAddresses'] < before['workAxiReadAddresses'] and after['workHits'] > before['workHits'], 'Associativity did not retain conflicting lines'
                    comparison.append(dict(seed=new['seed'], before=before, after=after))
        assert comparison, 'Missing conflicting cache workload'
        summary['cacheComparison'] = comparison
    if args.prediction_baseline:
        baseline = json.loads(args.prediction_baseline.read_text())
        assert args.branch_predictor_entries and baseline['sourceHashes'] == summary['sourceHashes'], 'Prediction baseline uses different sources'
        comparison = []
        for current, previous in zip(summary['configurations'], baseline['configurations'], strict=True):
            assert previous['branchPredictorEntries'] == 0 and previous['enableBranchPrediction']
            assert current['parameters'] | dict(branchPredictorEntries=0) == previous['parameters'], 'Prediction window configuration differs'
            for transport in ('axi', 'core'):
                observed = current if transport == 'axi' else current['core']
                expected = previous if transport == 'axi' else previous['core']
                for new, old in zip(observed['cases'], expected['cases'], strict=True):
                    assert (new['test'], new['seed'], new['events']) == (old['test'], old['seed'], old['events'])
                    if new['test'] in ('branch_window', 'return_window'):
                        assert new['pipeline']['workCycles'] < old['pipeline']['workCycles'], 'Prediction did not improve the fixed window'
                        comparison.append(dict(test=new['test'], seed=new['seed'], transport=transport, before=old['pipeline']['workCycles'], after=new['pipeline']['workCycles']))
        assert comparison, 'Missing prediction window'
        summary['predictionComparison'] = comparison
    all_cases = [case for cfg in summary['configurations']
                 for case in (*cfg.get('cases', ()), *cfg.get('core', {}).get('cases', ()))]
    summary['timing'] = dict(total=monotonic() - main_start)
    summary['slowestCases'] = slowest_cases(all_cases)
    summary_path.write_text(json.dumps(summary, indent=2) + '\n')
    print('Scalar RTL verification passed', flush=True)


if __name__ == '__main__':
    main()
