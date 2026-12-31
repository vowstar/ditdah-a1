# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Prove execution and transaction safety on generated RTL."""

import argparse
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
from time import monotonic
import subprocess
import tempfile

from dag_runner import Task, worker_limit, schedule, __file__ as scheduler_file
from artifact_cache import artifact, cache_key, digest as file_digest, tool as cache_tool
import click
from contracts import axi_cache_attributes, backend_control_signals, translation_banks, atomic_translation_entries, __file__ as binding_helper_file
from model import BITMANIP_ENCODINGS, SCALAR_ENCODINGS, HYPERVISOR_MEMORY, Model, __file__ as model_file
from programs import amo, sd


DMI_BRIDGE = r'''
  reg initialized = 0;
  always @($global_clock) begin
    initialized <= 1;
    if (!initialized) assume(reset); else assume(!reset);
  end
  reg q_source_past = 0, q_system_past = 0;
  reg q_owned = 0, q_epoch = 0, q_sent = 0, q_replied = 0;
  reg [40:0] q_request;
  reg [33:0] q_response;
  reg q_stalled = 0, q_once = 0;
  wire q_send = downstream_request_valid && downstream_request_ready;
  wire q_reply = downstream_response_valid && downstream_response_ready;
  always @(posedge tck) begin
    q_source_past <= 1;
    if (reset) begin q_owned <= 0; q_epoch <= 0; q_stalled <= 0; q_once <= 0; end
    else begin
      if (q_source_past && $past(!reset && upstream_request_valid && !upstream_request_ready)) begin
        assume(upstream_request_valid);
        assume($stable({upstream_request_bits_address, upstream_request_bits_data, upstream_request_bits_op}));
      end
      if (q_source_past && $past(!reset && upstream_response_valid && !upstream_response_ready)) begin
        assert(upstream_response_valid);
        assert($stable({upstream_response_bits_data, upstream_response_bits_status}));
      end
      if (upstream_request_valid && upstream_request_ready) begin
        assert(!q_owned);
        q_owned <= 1; q_epoch <= !q_epoch; q_stalled <= 0;
        q_request <= {upstream_request_bits_address, upstream_request_bits_data, upstream_request_bits_op};
      end
      if (q_owned) assert(!upstream_request_ready);
      if (upstream_response_valid) begin
        assert(q_owned && q_replied == q_epoch);
        assert({upstream_response_bits_data, upstream_response_bits_status} == q_response);
        if (!upstream_response_ready) q_stalled <= 1;
        else begin
          q_owned <= 0; q_once <= 1;
          cover(q_stalled && upstream_response_bits_status == 2);
          cover(q_once && !q_epoch);
        end
      end
    end
  end
  always @(posedge clock) begin
    q_system_past <= 1;
    if (reset) begin q_sent <= 0; q_replied <= 0; end
    else begin
      if (q_system_past && $past(!reset && downstream_request_valid && !downstream_request_ready)) begin
        assert(downstream_request_valid);
        assert($stable({downstream_request_bits_address, downstream_request_bits_data, downstream_request_bits_op}));
      end
      if (q_system_past && $past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid);
        assume($stable({downstream_response_bits_data, downstream_response_bits_status}));
      end
      assume(!downstream_response_valid || q_sent != q_replied || q_send);
      assert(!downstream_response_ready || q_sent != q_replied || q_send);
      if (downstream_request_valid) begin
        assert(q_owned && q_sent != q_epoch);
        assert({downstream_request_bits_address, downstream_request_bits_data, downstream_request_bits_op} == q_request);
      end
      if (q_send) q_sent <= q_epoch;
      if (q_reply) begin
        q_replied <= q_epoch;
        q_response <= {downstream_response_bits_data, downstream_response_bits_status};
      end
    end
  end
'''


FETCH = r'''
  reg past_valid = 0;
  reg outstanding;
  reg killed;
  reg have_request;
  reg response_seen;
  reg [63:0] accepted_pc;
  reg [7:0] accepted_tag;
  reg accepted_privileged;
  always @(posedge clock) begin
    past_valid <= 1;
    if (!past_valid) assume(reset);
    else assume(!reset);
    if (reset) begin
      outstanding <= 0;
      killed <= 0;
      have_request <= 0;
      response_seen <= 0;
    end else begin
      assume(!memory_response_valid || outstanding);
      if (past_valid && $past(!reset && memory_response_valid && !memory_response_ready)) begin
        assume(memory_response_valid);
        assume($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));
      end
      if (memory_response_valid && memory_response_ready) begin
        assert(outstanding);
        outstanding <= 0;
        response_seen <= 1;
      end
      if (memory_request_valid && memory_request_ready) begin
        assert(!outstanding || (memory_response_valid && memory_response_ready));
        outstanding <= 1;
      end
      if (output_valid && output_ready) have_request <= 0;
      if (cancel) killed <= 1;
      if (request_valid && request_ready) begin
        assert(!have_request || killed || (output_valid && output_ready));
        have_request <= 1;
        killed <= 0;
        response_seen <= 0;
        accepted_pc <= request_bits_pc;
        accepted_tag <= request_bits_tag;
        accepted_privileged <= PRIVILEGED;
      end
      assert(!memory_response_ready || outstanding);
      if (memory_request_valid) assert(!memory_request_bits_atomic && !memory_request_bits_atomicOperation && !memory_request_bits_scEligible);
      if (memory_request_valid) assert(memory_request_bits_privileged == accepted_privileged);
      if (output_valid) begin
        assert(have_request);
        assert(response_seen || accepted_pc[1:0] != 0);
        assert(output_bits_pc == accepted_pc && output_bits_tag == accepted_tag);
      end
      if (killed || cancel) assert(!output_valid);
      if (past_valid && $past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address, memory_request_bits_data,
          memory_request_bits_size, memory_request_bits_mask, memory_request_bits_tag,
          memory_request_bits_write, memory_request_bits_fetch, memory_request_bits_privileged, memory_request_bits_atomic,
          memory_request_bits_atomicOperation, memory_request_bits_scEligible}));
      end
      cover(past_valid && $past(!reset && memory_request_valid && !memory_request_ready)
        && cancel && memory_request_valid && !memory_request_ready);
      cover(killed && outstanding && memory_response_valid && memory_response_ready && memory_response_bits_fault);
      cover(killed && request_ready);
      cover(output_valid && output_ready && !output_bits_fault);
      cover(output_valid && output_ready && output_bits_fault && response_seen);
    end
  end
'''


def debug_module_case(parameters):
    count, base = parameters['hartCount'], int(parameters['debugBase'])
    owner = 'owner' if count > 1 else '0'
    def hart_signal(index, signal):
        return ' || '.join(f'({index} == {n} && {signal.format(n)})' for n in range(count))
    selected = 'selected' if count > 1 else '0'
    state = '{data, command, autoexec' + (', selected, owner}' if count > 1 else '}')
    body = f'''
  reg q_past = 0, q_dmi = 0, q_memory = 0;
  reg [1:0] q_status;
  reg [7:0] q_tag;
  reg q_denied;
  reg q_auto = 0;
  reg [31:0] q_read_data;
  wire q_dmi_in = dmi_request_valid && dmi_request_ready;
  wire q_dmi_out = dmi_response_valid && dmi_response_ready;
  wire q_memory_in = memory_request_valid && memory_request_ready;
  wire q_memory_out = memory_response_valid && memory_response_ready;
  wire q_control_clear = q_dmi_in && dmi_request_bits_op == 2 && dmi_request_bits_address == 'h10 && !dmi_request_bits_data[0];
  wire q_selected_halted = {hart_signal(selected, 'harts_{}_mode')};
  wire q_selected_reset = {hart_signal(selected, 'hartsResetVec_{}')};
  wire q_owner_reset = hartsReset || {hart_signal(owner, 'hartsResetVec_{}')};
  wire q_owner_halted = {hart_signal(owner, 'harts_{}_mode')};
  wire q_owner_requested = {hart_signal(owner, 'harts_{}_haltedByReq')};
  wire q_abort = busy && (q_owner_reset || (quickState == 1 && q_owner_halted && !q_owner_requested));
  wire q_resume = quickState == 3 && !q_owner_halted;
  wire q_increment = completing && !error && command[31:24] == 0 && command[19];
  wire q_forbidden = !memory_request_bits_debug || memoryHart >= {count} || memory_request_bits_address < 64'h{base:x} ||
    memory_request_bits_address >= 64'h{base+4096:x} || memory_request_bits_atomic || memory_request_bits_cacheOperation != 0 ||
    (memory_request_bits_address >= 64'h{base+0x1a0:x} && memory_request_bits_address < 64'h{base+0x1a8:x} && (!busy || memoryHart != {owner}));
  always @(posedge clock) begin
    q_past <= 1;
    if (!q_past) assume(reset); else assume(!reset);
    if (reset) begin q_dmi <= 0; q_memory <= 0; q_auto <= 0; end
    else begin
      assert(autoexec == q_auto);
      if (!active || q_control_clear) q_auto <= 0;
      else if (q_dmi_in && dmi_request_bits_op == 2 && dmi_request_bits_address == 'h18 && !busy)
        q_auto <= dmi_request_bits_data[0];
      if (q_dmi_in && dmi_request_bits_op == 1) begin
        if (dmi_request_bits_address == 4) q_read_data <= data[31:0];
        if (dmi_request_bits_address == 'h18) q_read_data <= {{8'b0, autoexecProgbuf, 12'b0, autoexecDataHi, q_auto}};
      end
      if (dmi_response_valid && q_past && $past(q_dmi_in && dmi_request_bits_op == 1 &&
          (dmi_request_bits_address == 4 || dmi_request_bits_address == 'h18)))
        assert(dmi_response_bits_data == q_read_data);
      if (q_past && $past(!reset && active && busy && !hartsReset && !q_control_clear)) begin
        assert($stable(autoexec));
        if ($past(q_increment))
          assert(command == {{$past(command[31:16]), $past(command[15:0]) + 16'd1}});
        else assert($stable(command));
        cover($past(q_increment));
      end
      if (q_past && $past(!reset && active && !busy && !hartsReset && !error && autoexec &&
          q_dmi_in && (dmi_request_bits_op == 1 || dmi_request_bits_op == 2) && dmi_request_bits_address == 4 &&
          command == 'h40000 && q_selected_halted && !q_selected_reset) && !hartsReset) begin
        assert(busy && !started);
        cover(busy);
      end
      assert(dmi_response_valid == q_dmi);
      if (q_dmi_out) q_dmi <= 0;
      if (q_dmi_in) begin
        assert(!q_dmi || q_dmi_out); q_dmi <= 1;
        q_status <= (dmi_request_bits_op == 1 || dmi_request_bits_op == 2) ? 0 : 2;
      end
      if (dmi_response_valid) assert(dmi_response_bits_status == q_status);
      if (q_past && $past(!reset && dmi_response_valid && !dmi_response_ready)) begin
        assert(dmi_response_valid);
        assert($stable({{dmi_response_bits_data, dmi_response_bits_status}}));
      end
      if (hartsReset) q_memory <= 0;
      else begin
        assert(memory_response_valid == q_memory);
        if (q_memory_out) q_memory <= 0;
        if (q_memory_in) begin
          assert(!q_memory || q_memory_out); q_memory <= 1;
          q_tag <= memory_request_bits_tag; q_denied <= q_forbidden;
        end
        if (memory_response_valid) begin
          assert(memory_response_bits_tag == q_tag && memory_response_bits_last);
          if (q_denied) assert(memory_response_bits_fault);
        end
        if (q_past && $past(!reset && !hartsReset && memory_response_valid && !memory_response_ready)) begin
          assert(memory_response_valid);
          assert($stable({{memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag}}));
        end
      end
      if (q_past && $past(!reset && !hartsReset && active && !q_dmi_in && q_memory_in && q_forbidden)) begin
        assert($stable({state}));
        if ($past(q_abort)) assert(!busy && !started && error == 4);
        else if ($past(q_resume)) assert(!busy && !started && $stable(error));
        else assert($stable({{busy, started, error}}));
      end
      cover(dmi_response_valid && !dmi_response_ready && !active);
      cover(memory_response_valid && q_denied && !memory_response_ready && !hartsReset);
    end
  end
'''
    if count > 1:
        body += '''  always @(posedge clock) if (q_past && $past(!reset && active && busy && !hartsReset && !q_control_clear))
    assert($stable({selected, owner}));\n'''
    body = re.sub(r'\$stable\(([^()]+)\)', r'(\1 == $past(\1))', body)
    return ('DebugModule', body, 'assign memory_response_bits_tag = tag;', "assign memory_response_bits_tag = 8'h0;")

def compressed_fetch_case(source, parameters):
    assert parameters.get('enableC') and not parameters['iCacheBytes'] and not parameters['pmpEntries'] and not parameters.get('enableUserMode') and parameters.get('virtualAddressBits') not in (39, 48)
    assignment = re.search(r'assign output_valid\s*=\s*[^;]+;', source).group()
    assert '& ~cancel' in assignment or '& ~discard' in assignment
    mutated = assignment.replace('& ~cancel', '') if '& ~cancel' in assignment else assignment.replace('& ~discard', '& ~killed')
    body = r'''
  reg past_valid=0, active, owned, killed, second, seen;
  reg [63:0] pc, expected_tval;
  reg [7:0] tag;
  reg [15:0] first;
  reg [31:0] expected_instruction;
  reg expected_fault;
  always @(posedge clock) begin
    past_valid<=1;
    if (!past_valid) assume(reset); else assume(!reset);
    if (reset) begin active<=0; owned<=0; killed<=0; second<=0; seen<=0; end
    else begin
      assume(!memory_response_valid || owned);
      assume(!memory_response_valid || memory_response_bits_last);
      if ($past(!reset && memory_response_valid && !memory_response_ready)) begin
        assume(memory_response_valid);
        assume($stable({memory_response_bits_data,memory_response_bits_fault,memory_response_bits_tag}));
      end
      if (memory_request_valid && memory_request_ready) begin assert(!owned); owned<=1; end
      if (memory_response_valid && memory_response_ready) begin
        assert(owned); owned<=0; seen<=1;
        expected_fault<=memory_response_bits_fault || memory_response_bits_tag!=tag;
        expected_tval<=(memory_response_bits_fault || memory_response_bits_tag!=tag) ? pc+(second ? 2 : 0) : 0;
        expected_instruction<=(memory_response_bits_fault || memory_response_bits_tag!=tag) ? 0 : second ? {memory_response_bits_data[15:0],first} :
          !pc[1] && memory_response_bits_data[1:0]==3 ? memory_response_bits_data[31:0] : {16'b0,memory_response_bits_data[15:0]};
        if (pc[1] && !second && !memory_response_bits_fault && memory_response_bits_tag==tag && memory_response_bits_data[1:0]==3) begin first<=memory_response_bits_data[15:0]; second<=1; end
      end
      if (output_valid && output_ready) active<=0;
      if (cancel) killed<=1;
      if (request_valid && request_ready) begin
        assert(!active || killed || output_valid && output_ready);
        active<=1; killed<=0; second<=0; seen<=0; pc<=request_bits_pc; tag<=request_bits_tag;
      end
      assert(!memory_response_ready || owned);
      if (memory_request_valid) begin
        assert(active && memory_request_bits_address==pc+(second ? 2 : 0));
        assert(memory_request_bits_size==(pc[1] ? 1 : 2) && memory_request_bits_tag==tag && memory_request_bits_fetch && memory_request_bits_privileged);
        assert(!memory_request_bits_write && !memory_request_bits_atomic && !memory_request_bits_mask && !memory_request_bits_data);
        if (second) assert(seen && first[1:0]==3);
      end
      if (output_valid) begin
        assert(active && !killed && !cancel && output_bits_pc==pc && output_bits_tag==tag);
        assert(output_bits_length==((second || seen && !pc[1] && expected_instruction[1:0]==3) ? 4 : 2));
        if (pc[0]) assert(output_bits_fault && output_bits_cause==0 && output_bits_tval==pc && output_bits_instruction==0);
        else begin
          assert(seen && output_bits_instruction==expected_instruction && output_bits_fault==expected_fault);
          assert(output_bits_cause==(expected_fault ? 1 : 0) && output_bits_tval==expected_tval);
        end
      end
      if (killed || cancel) assert(!output_valid);
      if ($past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address,memory_request_bits_size,memory_request_bits_tag,memory_request_bits_privileged}));
      end
      if ($past(!reset && output_valid && !output_ready) && !cancel) begin
        assert(output_valid);
        assert($stable({output_bits_pc,output_bits_tag,output_bits_instruction,output_bits_length,output_bits_fault,output_bits_cause,output_bits_tval}));
      end
      cover(output_valid && output_ready && !output_bits_fault && output_bits_length==2);
      cover(output_valid && output_ready && !output_bits_fault && output_bits_length==4 && !pc[1]);
      cover(output_valid && output_ready && !output_bits_fault && output_bits_length==4 && pc[5:0]==62);
      cover(output_valid && output_bits_fault && second && output_bits_tval==pc+2);
      cover(killed && owned && memory_response_valid && memory_response_ready);
      cover(cancel && active && seen && !owned && !second);
    end
  end
'''
    return 'CompressedFetch', body, assignment, mutated

FETCH_PHYSICAL = r'''
  reg fetch_physical_owned = 0, fetch_physical_line;
  always @(posedge clock) if (reset) fetch_physical_owned <= 0;
  else begin
    assume(!memory_response_valid || fetch_physical_owned);
    cover(observed_killed && fetch_physical_owned && memory_response_valid && memory_response_ready && memory_response_bits_fault);
    cover($past(!reset && memory_request_valid && !memory_request_ready) && (cancel || invalidate) && memory_request_valid && !memory_request_ready);
    if ($past(!reset && memory_request_valid && !memory_request_ready)) begin assert(memory_request_valid); assert($stable({memory_request_bits_address, memory_request_bits_size, memory_request_bits_tag, memory_request_bits_privileged})); end
    assume(!memory_response_valid || fetch_physical_line || memory_response_bits_last);
    if ($past(!reset && memory_response_valid && !memory_response_ready)) begin assume(memory_response_valid); assume($stable({memory_response_bits_data, memory_response_bits_tag, memory_response_bits_fault, memory_response_bits_last})); end
    if (memory_request_valid && memory_request_ready) begin assert(!fetch_physical_owned); fetch_physical_owned <= 1; fetch_physical_line <= memory_request_bits_size == 6; end
    if (memory_response_valid && memory_response_ready && memory_response_bits_last) fetch_physical_owned <= 0;
  end
'''

MULDIV = r'''
  reg past_valid = 0;
  reg pending, completed;
  reg [6:0] age;
  reg [63:0] first, second;
  reg [3:0] operation;
  wire [5:0] division_limit = operation[3] ? 6'd31 : 6'd63;
  always @(posedge clock) begin
    past_valid <= 1;
    if (!past_valid) assume(reset);
    else assume(!reset);
    if (reset) begin
      pending <= 0;
      completed <= 0;
      age <= 0;
    end else begin
      if (output_valid && output_ready) completed <= 1;
      if (input_valid && input_ready) begin
        assert(!pending || (output_valid && output_ready));
        pending <= 1;
        age <= 0;
        first <= input_bits_operand1;
        second <= input_bits_operand2;
        operation <= {input_bits_decoded_instruction_instruction[6:0] == 7'h3b,
                      input_bits_decoded_instruction_instruction[14:12]};
      end else if (output_valid && output_ready) begin
        pending <= 0;
      end else if (pending && !output_valid) age <= age + 1;
      assert(input_ready == (!pending || (output_valid && output_ready)));
      assert(pending == (busy || valid));
      assert(!(busy && valid));
      if (pending) begin
        assert(functionCode == operation[2:0] && wordOperation == operation[3]);
        if (operation[2]) begin
          assert(age <= (operation[3] ? 10 : 18));
          if (busy) begin
            assert(divPhase != 0 && remaining <= (operation[3] ? 7 : 15));
            if (divPhase == 1) begin
              assert(age == 0);
              if (operation[3]) assert(divA[63:32] == 0);
            end else if (divPhase == 2) begin
              assert(age >= 1 && age + remaining <= (operation[3] ? 8 : 16));
            end else begin
              assert(divPhase == 3 && age >= 2 && age <= (operation[3] ? 9 : 17) && remaining == 0);
            end
          end else begin
            assert(valid && divPhase == 0 && age >= 1);
          end
        end else begin
          assert(output_valid);
          assert(age == 0);
        end
      end
      if (output_valid) begin
        assert(pending);
        if (operation == 0) begin
          if (first == 0 || second == 0) assert(output_bits == 0);
          if (second == 1) assert(output_bits == first);
        end
        if (operation[3]) assert(output_bits[63:32] == {32{output_bits[31]}});
      end
      if (past_valid && $past(!reset && output_valid && !output_ready)) begin
        assert(output_valid);
        assert($stable(output_bits));
      end
      cover(output_valid && !output_ready && second == 1);
      cover(output_valid && output_ready && (first == 0 || second == 0));
      cover(output_valid && !operation[2] && second == 1);
      cover(pending && age > 2 && input_valid && !input_ready);
      cover(completed && input_valid && input_ready);
      cover(output_valid && operation[2] && age == 18);
      cover(output_valid && operation[3] && age == 10 && output_bits[31]);
      cover(output_valid && operation[2] && second == 0);
    end
  end
'''


def muldiv_latency(source, mode, compressed=False):
    source = source.replace(');', ', output formal_busy, output [9:0] formal_control);', 1).replace(
        'endmodule', "assign formal_busy=busy;\nassign formal_control={6'd0,wordOperation,functionCode};\nendmodule", 1)
    text, connections = 'module formal_muldiv_pair(input clock, reset);\n', [[], []]
    for direction, width, name in module_ports(source):
        if name not in ('clock', 'reset'):
            text += f'  {"(* anyseq *) reg" if direction == "input" else "wire"} {width} {name};\n'
        separate = direction == 'output' or name in ('input_bits_operand1', 'input_bits_operand2')
        if separate:
            text += f'  {"(* anyseq *) reg" if direction == "input" else "wire"} {width} paired_{name};\n'
        for index in range(2):
            connections[index].append(f'.{name}({"paired_" if index and separate else ""}{name})')
    text += '\n'.join(f'  DitDahA1MulDiv dut{index}({", ".join(pins)});' for index, pins in enumerate(connections))
    text += r'''
  reg past_valid=0, distinct_pair, word_pair, compressed_pair;
  wire word_operation=input_bits_decoded_instruction_instruction[6:0]==7'h3b;
  always @(posedge clock) begin
    past_valid<=1;
    if(!past_valid) assume(reset); else assume(!reset);
    if(reset) begin distinct_pair<=0;word_pair<=0;compressed_pair<=0;end
    else begin
      assume((input_bits_decoded_instruction_length==4 && input_bits_decoded_instruction_instruction[31:25]==1 && ((!word_operation && input_bits_decoded_instruction_instruction[6:0]==7'h33 &&
        input_bits_decoded_instruction_instruction[14:12]<4) ||
        (word_operation && input_bits_decoded_instruction_instruction[14:12]==0))) ||
        (COMPRESSED && input_bits_decoded_instruction_length==2 &&
         (input_bits_decoded_instruction_instruction & 32'hfc63)==32'h9c41));
      assert(input_ready==paired_input_ready && output_valid==paired_output_valid && formal_busy==paired_formal_busy);
      if(!input_ready) assert(formal_control==paired_formal_control && !formal_control[2]);
      if(input_valid && input_ready) begin
        word_pair<=word_operation;
        compressed_pair<=input_bits_decoded_instruction_length==2;
        distinct_pair<=input_bits_operand2==1 && paired_input_bits_operand2==
          (word_operation ? 64'h80000000 : 64'h8000000000000000);
      end
      cover(output_valid && distinct_pair && !word_pair);
      cover(output_valid && distinct_pair && word_pair);
    end
  end
'''
    text = text.replace('COMPRESSED', str(int(compressed)))
    if compressed:
        text += '  always @(posedge clock) if(!reset) cover(output_valid && distinct_pair && compressed_pair);\n'
    if any(pin == 'input_bits_decoded_functionCode' for _, _, pin in module_ports(source)):
        text += "  always @* assume(input_bits_decoded_operation==14 && input_bits_decoded_functionCode==(input_bits_decoded_instruction_length==2 ? 4'd0 : {input_bits_decoded_instruction_instruction[30],input_bits_decoded_instruction_instruction[14:12]}));\n"
    if mode.startswith('mutation'):
        word = mode.endswith('-word')
        instruction = 0x9c45 if mode.endswith('-compressed') else 0x0220833b if word else 0x02208333
        text += f"  always @* assume(input_valid && input_bits_decoded_instruction_length=={2 if mode.endswith('-compressed') else 4} && input_bits_decoded_instruction_instruction==32'h{instruction:x} && input_bits_operand2==1 && paired_input_bits_operand2==64'h{1 << (31 if word else 63):x});\n"
    return source, text + 'endmodule\n'


def backend_names(text, source):
    late, early = backend_control_signals(source)
    text = re.sub(r'\bearlyRedirect\b', early, text)
    text = re.sub(r'\bredirect_0\b', late, text)
    text = re.sub(r'\b(instruction|decoded|issued|result|memory|commit)Packet_', r'\1Packets_0_', text)
    for name in ('instruction', 'decoded', 'issued', 'result', 'memory', 'commit'):
        text = re.sub(rf'\b{name}Valid\b', f'({name}Count != 0)', text)
    for name in ('issued', 'executed', 'issueCount', 'retireCount', 'memoryAdvance', 'resultAdvance', 'isDiv'):
        candidates = re.findall(rf'\bwire\s+(?:\[[^\]]+\]\s+)?({name}(?:_layerCapture|_\d+)?)\s*=', source)
        if candidates:
            text = re.sub(rf'\b{name}\b', candidates[-1], text)
        elif name == 'issued' and re.search(r'\bwire\s+(?:\[[^\]]+\]\s+)?issueCount(?:_layerCapture)?\s*=', source):
            # For a single lane the gated prefix and the count are the
            # same bit. FIRRTL can inline the handshake into its users.
            text = re.sub(r'\bissued\b', '(issueCount != 0)', text)
        elif name == 'issueCount' and re.search(r'\bissueCount\b', text):
            # Issue now tests the first lane of the prefix directly. Bind
            # the count to the full-width value loaded on that handshake.
            counts = re.findall(r'\bissuedCount\s*<=\s*(\w+)\s*;', source)
            if not counts:
                counts = re.findall(r'\bwire\s+issued\s*=\s*\|(\w+)\s*;',
                                    source)
            count, = counts
            text = re.sub(r'\bissueCount\b', count, text)
    if not re.search(r'\bwire\s+(?:\[[^\]]+\]\s+)?decodeCount\b', source):
        m = re.search(r"\bwire\s+(?:\[[^\]]+\]\s+)?(\w+)\s*=\s*[^;]*\?\s*\d+'h0\s*:\s*rawDecodeCount\s*;", source)
        if m:
            text = re.sub(r'\bdecodeCount\b', m.group(1), text)
    text = re.sub(r'\breceived\b', '(instruction_valid && instruction_ready)', text)
    text = text.replace('commit_output_valid_layerCapture', '_commit_output_valid')
    for old_sig, new_sig in (('takeInterrupt_layerCapture', 'takeInterrupt'),
                             ('csr_trapVector_layerCapture', '_csr_trapVector'),
                             ('csr_interruptCause_layerCapture', '_csr_interruptCause')):
        if not re.search(rf'\b{old_sig}\b', source) and re.search(rf'\b{new_sig}\b', source):
            text = text.replace(old_sig, new_sig)
    for module_name, prefix in (('DitDahA1Commit', '_commit_'), ('DitDahA1Lsu', '_lsu_')):
        for _, pins in instance_ports(source, module_name):
            for pin, value in pins.items():
                if pin.startswith('output') and re.fullmatch(r'\w+', value):
                    text = re.sub(rf'\b{prefix}{pin}\b', value, text)
    for _, pins in instance_ports(source, 'DitDahA1Lsu'):
        if 'input_bits_instruction_pc' in pins:
            text = re.sub(r'\blsu_input_pc\b', '(' + pins['input_bits_instruction_pc'] + ')', text)
        if 'input_bits_instruction_tag' in pins:
            text = re.sub(r'\blsu_input_tag\b', '(' + pins['input_bits_instruction_tag'] + ')', text)
        if 'output_ready' in pins and not re.search(r'\bwire\s+lsu_output_ready\b', source):
            text = re.sub(r'\blsu_output_ready\b', '(' + pins['output_ready'] + ')', text)
    for _, pins in instance_ports(source, 'DitDahA1MulDiv'):
        if 'input_valid' in pins:
            text = re.sub(r'\bmulDiv_input_valid\b', '(' + pins['input_valid'] + ')', text)
    for name in ('divFire', 'execHasMul', 'lateRedirect', 'resultMulPending'):
        if not re.search(rf'\b(?:wire|reg)\s+(?:\[[^\]]+\]\s+)?{name}\b', source):
            text = re.sub(rf'\b{name}\b', "1'b0", text)
    ring_decls = []
    for stage, ring, head in (('instruction', 'instructionRing', 'icHead'), ('decoded', 'decodedRing', 'decHead')):
        if not re.search(rf'\breg\b[^;]*\b{ring}_0_', source):
            continue
        indices = sorted({int(m) for m in re.findall(rf'\b{ring}_(\d+)_', source)})
        cap = max(indices) + 1
        has_head = bool(re.search(rf'\breg\s+(?:\[[^\]]+\]\s+)?{head}\b', source))
        widths = {}
        for m in re.finditer(r'\breg\s+(\[[^\]]+\])?\s*([^;]+);', source):
            w = m.group(1) or ''
            for item in m.group(2).split(','):
                item = item.strip()
                if item.startswith(f'{ring}_0_'):
                    widths[item[len(f'{ring}_0_'):]] = w
        for lane, field in sorted(set(re.findall(rf'\b{stage}Packets_(\d+)_(\w+)\b', text))):
            alias = f'{stage}Packets_{lane}_{field}'
            if field not in widths or re.search(rf'\b(?:wire|reg)\s+(?:\[[^\]]+\]\s+)?{alias}\b', source + '\n' + text):
                continue
            w = (widths[field] + ' ') if widths[field] else ''
            l = int(lane)
            if has_head and cap > 1:
                expr = f'{ring}_{(cap - 1 + l) % cap}_{field}'
                for h in range(cap - 2, -1, -1):
                    expr = f'({head} == {h} ? {ring}_{(h + l) % cap}_{field} : {expr})'
            else:
                expr = f'{ring}_{l}_{field}'
            ring_decls.append(f'  wire {w}{alias} = {expr};')
    if ring_decls:
        text = '\n'.join(ring_decls) + '\n' + text
    return text


def pipeline_identity_bits(parameters):
    return 161 if parameters.get('branchPredictorEntries') else 97 if parameters.get('enableBranchPrediction') else 96


def pipeline_bits_proof(text, parameters, bit):
    dual = parameters.get('loadQueueEntries', 1) == 2
    width = parameters['issueWidth']
    ic_cap = 2 * width
    bits = pipeline_identity_bits(parameters)
    size = (bits - 1).bit_length()
    enable_late = width >= 2
    lower_stages = ('commit', 'memory', *(('extra',) if dual else ()), 'result', 'issued')
    low_w = (len(lower_stages) + 1) * width
    mid_w = width + ic_cap
    up_w = ic_cap + width
    prediction = parameters.get('enableBranchPrediction', False)
    dynamic = bool(parameters.get('branchPredictorEntries'))
    step = 4 if width == 3 else 8
    off_bits = (step - 1).bit_length()
    selector = (f"wire [{size-1}:0] pipeline_bit = {size}'d{bit};" if bit >= bits - 1 else
                f"(* anyconst *) reg [{off_bits-1}:0] pipeline_offset; wire [{size-1}:0] pipeline_bit = pipeline_offset + {size}'d{bit};")

    start = text.index('  reg pipeline_past = 0;')
    end = text.index('    if (!reset) begin\n      assume(pipeline_owned')
    prefix, suffix = text[:start], text[end:]
    block = text[start:end]

    # Collect existing pipeline_input assigns and pipeline_<stage>_<lane> wires from block
    inp_decls = re.findall(r'  assign pipeline_input\[\d+\] = [^;]+;\n', block)
    stage_wires = re.findall(r'  wire \[\d+:0\] pipeline_[a-z]+_\d+ = [^;]+;\n', block)
    stage_asserts = re.findall(
        r'  always @\(posedge clock\) if \(!reset && ([a-z]+)Count > (\d+)([^)]*)\)\n    assert\(pipeline_[a-z]+_\d+\[pipeline_bit\] == pipeline_fifo\[[^;]+;',
        block)
    guard_map = {(st, int(ln)): gd for st, ln, gd in stage_asserts}

    def pack_mux(prev_expr, vec_expr, count_expr, total_w, max_k):
        cb = max_k.bit_length()
        expr = f'{prev_expr}'
        for k in range(max_k, 0, -1):
            expr = f"({count_expr} == {cb}'d{k} ? {{{prev_expr}[{total_w - 1 - k}:0], {vec_expr}[{k - 1}:0]}} : {expr})"
        return expr

    lines = [
        '  reg pipeline_past = 0;',
        f'  reg [{((6 + parameters.get("loadQueueEntries", 1)) * width).bit_length()-1}:0] pipeline_owned;',
        f'  {selector}',
        f'  wire [{bits-1}:0] pipeline_input[{width}];',
        f'  wire [{width.bit_length()-1}:0] pipeline_added = received ? instruction_bits_count : 0;',
        f'  wire [{((6 + parameters.get("loadQueueEntries", 1)) * width).bit_length()-1}:0] pipeline_lane_drop = ' + (
            'memoryAdvance && laneMemFault_layerCapture && memoryLane1Mem_layerCapture && memoryCount == 3 ? 1 : 0;' if width >= 3 else '0;'),
        f'  wire [{((6 + parameters.get("loadQueueEntries", 1)) * width).bit_length()-1}:0] pipeline_discarded = ' + (
            '(memoryAdvance && memoryFault ? extraCount : 0) + pipeline_lane_drop;' if dual else 'pipeline_lane_drop;'),
        f'  wire [{((6 + parameters.get("loadQueueEntries", 1)) * width).bit_length()-1}:0] pipeline_early_drop = ' + (
            f'(lateRedirect ? instructionCount + decodedCount + issuedCount : earlyRedirect ? instructionCount + decodedCount + (lane0Mispred ? issuedCount - 1 : {"lane1Mispred ? issuedCount - 2 : " if width >= 3 else ""}0) : 0);'
            if enable_late else
            f'(earlyRedirect ? instructionCount + decodedCount + (lane0Mispred ? issuedCount - 1 : {"lane1Mispred ? issuedCount - 2 : " if width >= 3 else ""}0) : 0);'),
        f'  wire [{((6 + parameters.get("loadQueueEntries", 1)) * width).bit_length()-1}:0] pipeline_remaining = pipeline_owned - retireCount - pipeline_early_drop - pipeline_discarded;',
        f'  always @* assume(pipeline_bit < {bits});',
    ]
    lines += [s.rstrip('\n') for s in inp_decls]
    lines += [s.rstrip('\n') for s in stage_wires]

    def vec_bits(name, count):
        return '{' + ', '.join(f'{name}_{k}[pipeline_bit]' for k in reversed(range(count))) + '}'

    lines.append(f'  wire [{width-1}:0] _pin = ' + '{' + ', '.join(f'pipeline_input[{k}][pipeline_bit]' for k in reversed(range(width))) + '};')
    for st in (*lower_stages, 'decoded'):
        lines.append(f'  wire [{width-1}:0] _b_{st} = {vec_bits("pipeline_" + st, width)};')
    lines.append(f'  wire [{ic_cap-1}:0] _b_instruction = {vec_bits("pipeline_instruction", ic_cap)};')

    lines.append(f"  wire [{low_w-1}:0] _l_init = {{{low_w - width}'d0, _b_decoded}};")
    prev = '_l_init'
    for idx, st in enumerate(reversed(lower_stages)):
        nxt = f'_l{idx}'
        lines.append(f'  wire [{low_w-1}:0] {nxt} = {pack_mux(prev, "_b_" + st, st + "Count", low_w, width)};')
        prev = nxt
    lines.append(f'  wire [{low_w-1}:0] _la0 = {prev} >> retireCount;')
    la = '_la0'
    if width >= 3:
        lines.append(f"  wire [{low_w-1}:0] _la1 = pipeline_lane_drop != 0 ? {{1'b0, _la0[{low_w-1}:3], _la0[1:0]}} : _la0;")
        la = '_la1'
    if dual:
        # On memoryAdvance && memoryFault, commitCount == retireCount so memory starts at bit 0 of la and extra follows at memoryCount
        drop_expr = la
        for mc in range(1, width + 1):
            for ec in range(1, width + 1):
                shifted = f"{{{ec}'d0, {la}[{low_w-1}:{mc+ec}], {la}[{mc-1}:0]}}"
                drop_expr = f"(memoryCount == {width.bit_length()}'d{mc} && extraCount == {width.bit_length()}'d{ec} ? {shifted} : {drop_expr})"
        lines.append(f'  wire [{low_w-1}:0] _la2 = (memoryAdvance && memoryFault) ? {drop_expr} : {la};')
        la = '_la2'

    lines.append(f"  wire [{mid_w-1}:0] _m_init = {{{mid_w - ic_cap}'d0, _b_instruction}};")
    lines.append(f'  wire [{mid_w-1}:0] _m0 = {pack_mux("_m_init", "_b_decoded", "decodedCount", mid_w, width)};')
    lines.append(f'  wire [{mid_w-1}:0] _ma = _m0 >> issueCount;')
    lines.append(f"  wire [{up_w-1}:0] _u_init = {{{up_w - width}'d0, _pin}};")
    lines.append(f'  wire [{up_w-1}:0] _u0 = {pack_mux("_u_init", "_b_instruction", "instructionCount", up_w, ic_cap)};')
    lines.append(f'  wire [{up_w-1}:0] _ua = _u0 >> decodeCount;')

    low_cnt_w = (len(lower_stages) * width).bit_length()
    lines += [
        f'  reg [{low_w-1}:0] _exp_low;',
        f'  reg [{width-1}:0] _exp_mid;',
        f'  reg [{ic_cap-1}:0] _exp_up;',
        f'  reg [{low_cnt_w-1}:0] _exp_low_cnt;',
        f'  reg [{width.bit_length()-1}:0] _exp_mid_cnt;',
        f'  reg [{ic_cap.bit_length()-1}:0] _exp_up_cnt;',
        '  reg _prev_ok;',
    ]
    has_atomic = bool(re.search(r'\bwire pipeline_atomic_complete\b', suffix))
    if has_atomic:
        m_at = re.search(r'  wire pipeline_atomic_complete = [^;]+;\n', suffix)
        assert m_at
        suffix = suffix.replace(m_at.group(0), '', 1)
        lines.append(m_at.group(0).rstrip('\n'))
        lines.append('  reg _prev_atomic_complete, _prev_mem0_bit;')

    low_sum = ' + '.join(f"{{{low_cnt_w - width.bit_length()}'d0, {st}Count}}" for st in lower_stages)
    lines.append(f'  wire [{low_cnt_w-1}:0] _low_cnt = {low_sum};')
    pf_prev = '_exp_low'
    pf_names = {lower_stages[0]: '_exp_low'}
    for prev_st, cur_st in zip(lower_stages, lower_stages[1:]):
        pf_cur = f'_pf_{cur_st}'
        lines.append(f'  wire [{low_w-1}:0] {pf_cur} = {pf_prev} >> {prev_st}Count;')
        pf_names[cur_st] = pf_cur
        pf_prev = pf_cur

    early_tail = f"(lane0Mispred ? issuedCount - 1 : {'lane1Mispred ? issuedCount - 2 : ' if width >= 3 else ''}0)"
    early_low = f"(lateRedirect ? issuedCount : {early_tail})" if enable_late else early_tail
    flushed = '(earlyRedirect || lateRedirect)' if enable_late else 'earlyRedirect'

    lines += [
        '  always @(posedge clock) begin',
        '    pipeline_past <= 1;',
        '    if (!pipeline_past) assume(reset); else assume(!reset);',
        '    if (reset || redirect_0) begin',
        '      pipeline_owned <= 0; _prev_ok <= 0;' + (' _prev_atomic_complete <= 0;' if has_atomic else ''),
        '    end else begin',
        '      pipeline_owned <= pipeline_remaining + pipeline_added;',
        '      _prev_ok <= 1;' + (' _prev_atomic_complete <= pipeline_atomic_complete; _prev_mem0_bit <= pipeline_memory_0[pipeline_bit];' if has_atomic else ''),
        f'      _exp_low <= {la};',
        f'      _exp_mid <= _ma[{width-1}:0];',
        f'      _exp_up <= _ua[{ic_cap-1}:0];',
        f'      _exp_low_cnt <= _low_cnt - retireCount - pipeline_discarded + ({flushed} ? -{early_low} : issueCount);',
        f"      _exp_mid_cnt <= {flushed} ? {width.bit_length()}'d0 : decodedCount - issueCount + decodeCount;",
        f"      _exp_up_cnt <= {flushed} ? {ic_cap.bit_length()}'d0 : instructionCount - decodeCount + pipeline_added;",
        '    end',
        '  end',
        '  always @* if (!reset && _prev_ok) begin',
        '    assert(_low_cnt == _exp_low_cnt && decodedCount == _exp_mid_cnt && instructionCount == _exp_up_cnt);',
    ]
    if has_atomic:
        lines.append('    if (_prev_atomic_complete) assert(pipeline_commit_0[pipeline_bit] == _prev_mem0_bit);')
    for st in (*lower_stages, 'decoded', 'instruction'):
        lanes = ic_cap if st == 'instruction' else width
        src_vec = pf_names[st] if st in pf_names else '_exp_mid' if st == 'decoded' else '_exp_up'
        for ln in range(lanes):
            gd = guard_map.get((st, ln), '')
            lines.append(f'    if ({st}Count > {ln}{gd}) assert(pipeline_{st}_{ln}[pipeline_bit] == {src_vec}[{ln}]);')
    lines.append('  end')
    lines.append('  always @* begin')

    new_body = backend_names('\n'.join(lines) + '\n', prefix)
    # Convert stateless always @(posedge clock) assumes in suffix to combinational always @* for depth-1 induction
    suffix = re.sub(r'always @\(posedge clock\) if \(!reset([^)]*)\) assume\(([^$;\n]+)\);',
                    r'always @* if (!reset\1) assume(\2);', suffix)
    if has_atomic:
        suffix = suffix.replace('assert(pipeline_commit_0[pipeline_bit] == $past(pipeline_memory_0[pipeline_bit]));', 'assert(1);')
    return prefix + new_body + suffix


def pipeline_case(source, parameters):
    dual = parameters.get('loadQueueEntries', 1) == 2
    width = parameters['issueWidth']
    enable_late = width >= 2
    ic_cap = 2 * width
    capacity = (6 + parameters.get('loadQueueEntries', 1)) * width
    stages = ('commit', 'memory', *(('extra',) if dual else ()), 'result', 'issued', 'decoded', 'instruction')
    prediction = parameters.get('enableBranchPrediction', False)
    dynamic = bool(parameters.get('branchPredictorEntries'))
    identity_bits = pipeline_identity_bits(parameters)
    identity = lambda p, live=True, target=True: '{' + ((p + '_predictedPc' if live and target else "64'd0") + ', ' if dynamic else '') + ((p + '_predictedTaken' if live else "1'b0") + ', ' if prediction else '') + p + '_pc, ' + p + '_instruction}'
    lane_drop_expr = 'memoryAdvance && laneMemFault_layerCapture && memoryLane1Mem_layerCapture && memoryCount == 3 ? 1 : 0' if width >= 3 else '0'
    early_drop_tail = (
        f'(lane0Mispred ? issuedCount - 1 : {"lane1Mispred ? issuedCount - 2 : " if width >= 3 else ""}0)'
        if width >= 2 else '0')
    early_drop_expr = (
        f'(lateRedirect ? instructionCount + decodedCount + issuedCount : earlyRedirect ? instructionCount + decodedCount + {early_drop_tail} : 0)'
        if enable_late else f'(earlyRedirect ? instructionCount + decodedCount + {early_drop_tail} : 0)')
    body = f'''
  reg pipeline_past = 0;
  reg [{capacity.bit_length()-1}:0] pipeline_owned;
  reg pipeline_fifo[{capacity}];
  (* anyconst *) reg [{(identity_bits-1).bit_length()-1}:0] pipeline_bit;
  wire [{identity_bits-1}:0] pipeline_input[{width}];
  wire [{width.bit_length()-1}:0] pipeline_added = received ? instruction_bits_count : 0;
  wire [{capacity.bit_length()-1}:0] pipeline_lane_drop = {lane_drop_expr};
  wire [{capacity.bit_length()-1}:0] pipeline_discarded = {"(memoryAdvance && memoryFault ? extraCount : 0)" if dual else '0'} + pipeline_lane_drop;
  wire [{capacity.bit_length()-1}:0] pipeline_discard_at = pipeline_lane_drop != 0 ? commitCount + 2 - retireCount : commitCount + memoryCount - retireCount;
  wire [{capacity.bit_length()-1}:0] pipeline_early_drop = {early_drop_expr};
  wire [{capacity.bit_length()-1}:0] pipeline_remaining = pipeline_owned - retireCount - pipeline_early_drop - pipeline_discarded;
  always @* assume(pipeline_bit < {identity_bits});
'''
    for lane in range(width):
        body += f'  assign pipeline_input[{lane}] = {identity(f"instruction_bits_packets_{lane}")};\n'
    def control_encoding(word, length):
        ordinary = f"({word}[6:0] == 7'h6f || ({word}[6:0] == 7'h67 && {word}[14:12] == 0) || ({word}[6:0] == 7'h63 && ({word}[14:12] == 0 || {word}[14:12] == 1 || {word}[14])))"
        if not parameters.get('enableC'):
            return ordinary
        compact = f"(({word}[1:0]==1 && ({word}[15:13]==5 || {word}[15:13]>=6)) || (({word} & 32'he07f)==32'h8002 && {word}[11:7]!=0))"
        return f"({length}==2 ? {compact} : {ordinary})"
    def memory_encoding(word, length, opcode):
        ordinary = f"{word}[6:0] == 7'h{opcode}"
        if int(opcode, 16) not in (3, 0x23):
            return ordinary
        store = int(opcode, 16)==0x23
        if parameters.get('floatingPointBits'):
            ordinary = f"({ordinary} || {word}[6:0]==7'h{int(opcode, 16)+4:x})"
        if not parameters.get('enableC'):
            return ordinary
        stack = "1'b1" if store else f"{word}[11:7]!=0"
        compact = f"(({word}[1:0]==0 || ({word}[1:0]==2 && ({stack}))) && ({word}[15:13]=={6 if store else 2} || {word}[15:13]=={7 if store else 3}))"
        if parameters.get('floatingPointBits')==64:
            compact += f" || (({word}[1:0]==0 || {word}[1:0]==2) && {word}[15:13]=={5 if store else 1})"
        if parameters.get('enableZcb'):
            compact += f" || (({word} & 32'hfc03)==32'h{0x8800 if store else 0x8000:x}) || (({word} & 32'h{0xfc43 if store else 0xfc03:x})==32'h{0x8c00 if store else 0x8400:x})"
        return f"({length}==2 ? ({compact}) : ({ordinary}))"
    older = '0'
    for stage in stages:
        suffix = '_decoded_instruction' if stage == 'issued' else '' if stage == 'instruction' else '_instruction'
        stage_lanes = ic_cap if stage == 'instruction' else width
        for lane in range(stage_lanes):
            has_pred = prediction and (stage in ('instruction', 'decoded', 'issued') or lane == 0 or bool(re.search(rf'\b{stage}Packets_{lane}_instruction_predictedTaken\b', source)))
            guard = " && pipeline_bit < 96" if prediction and not has_pred else " && pipeline_bit < 97" if dynamic and stage not in ('instruction', 'decoded', 'issued') else ""
            body += f'''  wire [{identity_bits-1}:0] pipeline_{stage}_{lane} = {identity(f'{stage}Packets_{lane}' + suffix, has_pred, stage in ('instruction', 'decoded', 'issued'))};
  always @(posedge clock) if (!reset && {stage}Count > {lane}{guard})
    assert(pipeline_{stage}_{lane}[pipeline_bit] == pipeline_fifo[{older} + {lane}]);
'''
        older += f' + {stage}Count'
    commit_ctrl = control_encoding('commitPackets_0_instruction_instruction', 'commitPackets_0_instruction_length')
    body += f'''
  integer pipeline_i;
  always @(posedge clock) begin
    pipeline_past <= 1;
    if (!pipeline_past) assume(reset); else assume(!reset);
    if (reset || redirect_0) pipeline_owned <= 0;
    else begin
      pipeline_owned <= pipeline_remaining + pipeline_added;
      for (pipeline_i = 0; pipeline_i < {capacity}; pipeline_i = pipeline_i + 1) begin
        if (pipeline_i < pipeline_remaining)
          pipeline_fifo[pipeline_i] <= pipeline_fifo[pipeline_i + retireCount +
            (pipeline_discarded != 0 && pipeline_i >= pipeline_discard_at ? pipeline_discarded : 0)];
        else if (pipeline_i < pipeline_remaining + pipeline_added)
          pipeline_fifo[pipeline_i] <= pipeline_input[pipeline_i - pipeline_remaining][pipeline_bit];
      end
    end
    if (!reset) begin
      assert(pipeline_owned <= {capacity} && pipeline_owned == ({older}));
      assert(retireCount <= commitCount && issueCount <= decodedCount);
      if (redirect_0) assert(!received && !issued && !executed && !data_request_valid);
      assert(retireCount == (_commit_output_valid ? (_commit_output_bits_instruction_fault ? 1 : commitCount) : 0));
      if (_commit_output_valid && !commitPackets_0_instruction_fault && {commit_ctrl}) assert(!redirect_0);
      if (earlyRedirect) assert(!redirect_0 && !received && !issued && executed && issuedCount >= 1);
      {"if (lateRedirect) assert(!redirect_0 && !received && !issued && resultAdvance && resLateValid);" if enable_late else ""}
      cover(earlyRedirect && memoryPending);
      cover(!commitPackets_0_instruction_fault && {commit_ctrl} && retireCount != 0 && !redirect_0);
      if (memoryPending) assert(memoryCount >= 1 && !redirect_0);
      {"assert(memoryPending == (memoryValid && memoryCompletion));" if not dual else ""}
      if (lsu_input_valid) assert(resultCount >= 1 || issuedCount >= 1);
      {'if (divFire) assert(issuedCount == 1);' if parameters.get('enableM', True) else ''}
      cover(pipeline_owned == {5 * width} && received && retireCount == {width});
      cover(memoryPending && decodedValid && !issued);
      cover(issueCount == {width} && retireCount == {width});
      cover(issueCount == 0 && pipeline_owned != 0);
'''
    if width > 1:
        body += f'      cover(issueCount > 0 && issueCount < {width} && decodedCount == {width});\n'
    if dual:
        mem_load_m = mem_active('load') if width >= 2 and re.search(r'\bmemoryPackets_1_load\b', source) else 'memoryPackets_0_load'
        mem_store_m = mem_active('store') if width >= 2 and re.search(r'\bmemoryPackets_1_store\b', source) else 'memoryPackets_0_store'
        mem_fault_m = mem_active('instruction_fault') if width >= 2 and re.search(r'\bmemoryPackets_1_instruction_fault\b', source) else 'memoryPackets_0_instruction_fault'
        mem_atomic_m = mem_active('atomic') if width >= 2 and re.search(r'\bmemoryPackets_1_atomic\b', source) else 'memoryPackets_0_atomic'
        def extra_active(field):
            expr = f'extraPackets_0_{field}'
            if width >= 2 and re.search(r'\bextraLane1Mem\b', source) and re.search(rf'\bextraPackets_1_{field}\b', source):
                expr = f'(extraLane1Mem ? extraPackets_1_{field} : {expr})'
            if width >= 3 and re.search(r'\bextraLane2Mem\b', source) and re.search(rf'\bextraPackets_2_{field}\b', source):
                expr = f'(extraLane2Mem ? extraPackets_2_{field} : {expr})'
            return expr
        ext_load_m, ext_store_m, ext_fault_m, ext_atomic_m = extra_active('load'), extra_active('store'), extra_active('instruction_fault'), extra_active('atomic')
        body += f'''      assert(!extraPending || extraCount != 0);
      if (commitCount != 0 && (memoryPending || extraPending))
        assert(!commitPackets_0_atomic && !commitPackets_0_instruction_fault && !commitPackets_0_csrWrite && !commitPackets_0_mret && !commitPackets_0_sret && !commitPackets_0_wfi && !commitPackets_0_fenceI && !commitPackets_0_sfenceVma);
      if (memoryPending) assert(({mem_load_m} || {mem_store_m}) && !{mem_fault_m});
      if (extraPending) assert(!{ext_fault_m} && ({ext_load_m} || {ext_store_m}) && !{ext_atomic_m} && !{mem_atomic_m});
      if (extraCount != 0) begin
        assert(memoryCount != 0);
        assert(!{ext_atomic_m} && !extraPackets_0_csrWrite);
      end
      if (memoryFault) begin
        assert(!lsu_input_valid);
        if (data_request_valid) assert(!data_request_bits_write && !data_request_bits_atomic);
        if (extraPending) assert(!memoryAdvance);
      end
      cover(extraCount != 0 && memoryPending && extraPending);
      cover(memoryFault && extraPending);
'''
    body += '    end\n  end\n'
    for stage in stages:
        stage_max = ic_cap if stage == 'instruction' else width
        body += f'  always @(posedge clock) if (!reset) assert({stage}Count <= {stage_max});\n'
        if stage == 'instruction' and re.search(r'\breg\s+(?:\[[^\]]+\]\s+)?icHead\b', source):
            ic_sum = f'({{2\'b0, icHead}} + {{1\'b0, instructionCount}})'
            body += f'  always @(posedge clock) if (!reset) assert(icHead < {ic_cap} && icTail < {ic_cap} && ({ic_sum} >= {ic_cap} ? {ic_sum} - {ic_cap} : {ic_sum}) == {{2\'b0, icTail}});\n'
        if stage == 'decoded' and re.search(r'\breg\s+(?:\[[^\]]+\]\s+)?decHead\b', source):
            body += f'  always @(posedge clock) if (!reset) assert(decHead < {width});\n'
        if stage in ('issued', 'result', 'memory', 'commit'):
            for lane in range(width):
                fault = f'{stage}Packets_{lane}_' + ('decoded_' if stage == 'issued' else '') + 'instruction_fault'
                if stage != 'commit' or lane != 0:
                    body += f'  always @(posedge clock) if (!reset && {stage}Count > 1 && {stage}Count > {lane}) assert(!{fault});\n'
    for stage in ('result', 'memory', 'commit'):
        p = stage + 'Packets_0'
        effects = ' || '.join(f'{p}_{field}' for field in ('atomic', 'csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma')
                             if re.search(rf'\b{p}_{field}\b', source))
        body += f'  always @(posedge clock) if (!reset && {stage}Count > 1) assert(!({effects}));\n'
        for lane in range(1, width):
            pl = f'{stage}Packets_{lane}'
            leffects = ' || '.join(f'{pl}_{field}' for field in ('atomic', 'csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma')
                                   if re.search(rf'\b{pl}_{field}\b', source))
            if leffects:
                body += f'  always @(posedge clock) if (!reset && {stage}Count > {lane}) assert(!({leffects}));\n'
        if stage in ('result', 'memory') and width >= 2:
            body += f'  always @(posedge clock) if (!reset && {stage}Count > 1 && ({stage}Packets_0_load || {stage}Packets_0_store)) assert(!({stage}Packets_1_load || {stage}Packets_1_store));\n'
        if stage in ('result', 'memory') and width >= 3:
            body += f'  always @(posedge clock) if (!reset && {stage}Count > 2 && ({stage}Packets_0_load || {stage}Packets_0_store || {stage}Packets_1_load || {stage}Packets_1_store)) assert(!({stage}Packets_2_load || {stage}Packets_2_store));\n'
    if width >= 2:
        mem_ops = lambda lane: ' || '.join(f'issuedPackets_{lane}_decoded_operation == {op}' for op in (8, 9, 18, 19, 20, 26, 27))
        body += f'  always @(posedge clock) if (!reset && issuedCount > 1 && ({mem_ops(0)})) assert(!({mem_ops(1)}));\n'
        if width >= 3:
            body += f'  always @(posedge clock) if (!reset && issuedCount > 2 && (({mem_ops(0)}) || ({mem_ops(1)}))) assert(!({mem_ops(2)}));\n'
    if enable_late:
        res_lane_ok = f"(resLateLane == 1{' || (resLateLane == 2 && resultCount > 2)' if width >= 3 else ''})" if re.search(r'\bresLateLane\b', source) else "1'b1"
        iss_lane_ok = f"(issLateLane == 1{' || (issLateLane == 2 && issuedCount > 2)' if width >= 3 else ''})" if re.search(r'\bissLateLane\b', source) else "1'b1"
        body += f'''  always @(posedge clock) if (!reset) begin
    if (resLateValid) assert(resultCount > 1 && {res_lane_ok});
    if (issLateValid) assert(issuedCount > 1 && {iss_lane_ok});
  end
'''
    if parameters.get('enableM', True):
        body += f'''  always @(posedge clock) if (!reset && resultMulPending)
    assert(resultCount != 0{" && (resultMulLane == 0 || (resultMulLane == 1 && resultCount > 1)" + (" || (resultMulLane == 2 && resultCount > 2)" if width >= 3 else "") + ")" if width >= 2 else ""});
'''
    for stage in ('result', 'memory', 'commit'):
        p = f'{stage}Packets_0_instruction'
        control = control_encoding(p + '_instruction', p + '_length')
        effects = ' || '.join(f'{stage}Packets_0_{field}' for field in ('load', 'store', 'atomic', 'csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma')
                             if re.search(rf'\b{stage}Packets_0_{field}\b', source))
        body += f'  always @(posedge clock) if (!reset && {stage}Count != 0 && !{p}_fault && {control}) assert(!({effects}));\n'
        if dual:
            p = f'{stage}Packets_0'
            body += f'''  always @(posedge clock) if (!reset && {stage}Count != 0 && !{p}_atomic) begin
    if ({p}_load) assert({memory_encoding(p + '_instruction_instruction', p + '_instruction_length', '03')});
    if ({p}_store) assert({memory_encoding(p + '_instruction_instruction', p + '_instruction_length', '23')});
  end
'''
    if dual:
        for stage in ('result', 'memory', 'extra', 'commit'):
            p = f'{stage}Packets_0'
            effects = ' || '.join(p + '_' + field for field in ('csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma')
                                  if re.search(rf'\b{p}_{field}\b', source))
            body += f'''  always @(posedge clock) if (!reset && {stage}Count != 0 && ({p}_load || {p}_store)) begin
    assert({p}_nextPc == {p}_instruction_pc + {p}_instruction_length);
    assert(!({effects}));
    if (!{p}_atomic) assert(!({p}_load && {p}_store));
  end
'''

    gpr = instance_ports(source, 'DitDahA1Gpr')[0][1]
    commit = instance_ports(source, 'DitDahA1Commit')[0][1]
    for lane in range(width):
        p = f'commitPackets_{lane}'
        value = commit['output_bits_value'] if lane == 0 else p + '_value'
        body += f'''  always @(posedge clock) if (!reset) begin
    assert(({gpr[f'we_{lane}']}) == (retireCount > {lane} && {p}_rdWrite && {p}_rd != 0 && !{p}_instruction_fault));
    if ({gpr[f'we_{lane}']}) assert(({gpr[f'waddr_{lane}']}) == {p}_rd && ({gpr[f'wdata_{lane}']}) == ({value}));
  end
'''
    issues = [pins for _, pins in instance_ports(source, 'DitDahA1Issue')]
    assert len(issues) == width
    for lane in range(width):
        d = f'decodedPackets_{lane}'
        for stage, packet in (('decoded', d), ('issued', f'issuedPackets_{lane}_decoded')):
            simple = ' || '.join(f'{packet}_operation == {op}' for op in (1, 2, 3, 4, 21, 22, 23, 24))
            body += f'  wire pipeline_simple_{stage}_{lane} = !{packet}_instruction_fault && ({simple});\n'
            control = ' || '.join(f'{packet}_operation == {op}' for op in (5, 6, 7, 25))
            body += f'  always @(posedge clock) if (!reset && {stage}Count > {lane}) assert(({control}) == {control_encoding(packet + "_instruction_instruction", packet + "_instruction_length")});\n'
            if lane == 0 and re.search(rf'\b{packet}_exCtrl\b', source):
                body += f"  always @(posedge clock) if (!reset && {stage}Count > 0 && {packet}_operation == 7) assert({packet}_exCtrl[4:1] == 4'd0);\n"
            if dual and lane == 0:
                for operations, opcode in (((8, 18, 19, 26), 3), ((9, 20, 27), 0x23), ((15, 30), 0x2f)):
                    selected = ' || '.join(f'{packet}_operation == {op}' for op in operations)
                    body += f"  always @(posedge clock) if (!reset && {stage}Count != 0 && ({selected})) assert({memory_encoding(packet + '_instruction_instruction', packet + '_instruction_length', f'{opcode:x}')});\n"

        for stage, packet in (('decoded', d), ('issued', f'issuedPackets_{lane}_decoded')):
            memory = ' || '.join(f'{packet}_operation == {op}' for op in (8, 9, 18, 19, 20, 26, 27))
            aligned = (f'!({packet}_instruction_pc[0] ^ {packet}_immediate[0])' if parameters.get('enableC') else
                       f'(({packet}_instruction_pc[1:0] + {packet}_immediate[1:0]) == 2\'b00)')
            ctrl_ok = f'(({packet}_operation == 5 || {packet}_operation == 25 || {packet}_operation == 6) && {aligned})'
            if parameters.get('enableC'):
                ctrl_ok = f'({ctrl_ok} || ({packet}_operation == 7))'
            mul_bit = f'{packet}_functionCode[2]' if parameters.get('enableC') else f'{packet}_instruction_instruction[14]'
            mul_ok = f' || ({packet}_operation == 14 && !{mul_bit})' if parameters.get('enableM', True) else ''
            floating = f'!{packet}_floating && ' if parameters.get('floatingPointBits') else ''
            body += f'  wire pipeline_lane_ok_{stage}_{lane} = pipeline_simple_{stage}_{lane} || (!{packet}_instruction_fault && !{packet}_serializing && {floating}(({memory}) || {ctrl_ok}{mul_ok}));\n'
        body += f'  always @(posedge clock) if (!reset && issuedCount > 1 && issuedCount > {lane}) assert(pipeline_lane_ok_issued_{lane});\n'
        # Compute same-group results from the reference operands, independent
        # of the RTL bypass selects and issue outputs. Only the head can
        # forward a logical result. A copy must read an independent source.
        if lane < width - 1:
            a, b = (f'pipeline_operand_{lane}_{n}' for n in (1, 2))
            copy2 = f'({d}_operation == 4 && {d}_rs1 == 0)'
            copy = (f'({copy2} || ({d}_operation == 4 && {d}_rs2 == 0)'
                    f' || ({d}_operation == 3 && {d}_immediate == 0))')
            if lane:
                src = f'({copy2} ? {d}_rs2 : {d}_rs1)'
                copy += (f' && (!decodedPackets_0_writesRd || {src} == 0'
                         f' || {src} != decodedPackets_0_rd)')
            value = f'({copy2} ? {b} : {a})'
            if lane == 0:
                fn = (f'{d}_functionCode[2:0]' if parameters.get('enableC')
                      else f'{d}_instruction_instruction[14:12]')
                plain = (' && decodedPackets_0_exCtrl == 0'
                         if re.search(r'\bdecoded(?:Packets|Ring)_0_exCtrl\b', source) else '')
                logical = (f'({d}_operation == 22{plain} && '
                           f'({fn} == 4 || {fn} == 6 || {fn} == 7))')
                copy = f'({copy} || {logical})'
                bits = f'({fn} == 4 ? {a} ^ {b} : {fn} == 6 ? {a} | {b} : {a} & {b})'
                value = f'({logical} ? {bits} : {value})'
            body += f"""  wire pipeline_early_{lane} = {d}_operation == 1 || {d}_operation == 2 || ({copy});
  wire [63:0] pipeline_value_{lane} = {d}_operation == 1 ? {d}_immediate :
    {d}_operation == 2 ? {d}_instruction_pc + {d}_immediate : {value};
"""
        blocked = []
        mem_d = ' || '.join(f'{d}_operation == {op}' for op in (8, 9, 18, 19, 20, 26, 27))
        flt_d = f'!{d}_floating && ' if parameters.get('floatingPointBits') else ''
        early_consumer = f'(pipeline_simple_decoded_{lane} || (!{d}_instruction_fault && !{d}_serializing && {flt_d}(({mem_d})' + (f' || {d}_operation == 7' if parameters.get('enableC') else '') + ')))'
        def dec_conflict(prev):
            p = f'decodedPackets_{prev}'
            return f'({p}_writesRd && {p}_rd != 0 && (({d}_usesRs1 && {p}_rd == {d}_rs1) || ({d}_usesRs2 && {p}_rd == {d}_rs2) || ({d}_writesRd && {p}_rd == {d}_rd)))'
        for operand in (1, 2):
            writers = []
            for previous in reversed(range(lane)):
                p = f'decodedPackets_{previous}'
                extra_guard = ''
                if lane == 2 and previous == 1:
                    extra_guard = f' && !{dec_conflict(0)}'
                elif lane == 2 and previous == 0:
                    extra_guard = f' && !{dec_conflict(1)} && !(decodedPackets_1_writesRd && decodedPackets_1_rd == {p}_rd)'
                present = (f'issueCount > {lane} && {early_consumer} && pipeline_simple_decoded_{previous} && {p}_writesRd && {p}_rd != 0'
                           f' && pipeline_early_{previous}{extra_guard} && {d}_rs{operand} == {p}_rd')
                value = f'pipeline_value_{previous}'
                writers.append((present, "1'b1", value))
            for stage in ('issued', 'result', *(('extra',) if dual else ()), 'memory', 'commit'):
                for previous in reversed(range(width)):
                    p = f'{stage}Packets_{previous}'
                    if stage == 'issued':
                        p += '_decoded'
                        mul_bit = f'{p}_functionCode[2]' if parameters.get('enableC') else f'{p}_instruction_instruction[14]'
                        exec_mul = (('isMulDecoded' if re.search(r'\bisMulDecoded\b', source) else 'execHasMul') if previous == 0 else f'({p}_operation == 14 && !{mul_bit})') if parameters.get('enableM', True) else "1'b0"
                        exec_late = (f'(issLateValid && issLateLane == {previous})' if re.search(r'\bissLateLane\b', source) else 'issLateValid') if enable_late and previous > 0 else "1'b0"
                        simple_ops = ' || '.join(f'{p}_operation == {op}' for op in ((1, 2, 3, 4, 21, 22, 23, 24) + ((6,) if parameters.get('enableC') else ())))
                        exec_flt = f' && !{p}_floating' if parameters.get('floatingPointBits') else ''
                        exec_slow = f' && !{p}_exCtrl[24]' if (parameters.get('enableZbb') or parameters.get('enableZbc')) and re.search(rf'\b{p}_exCtrl\b', source) else ''
                        ready = f'_execute_output_valid && !{p}_instruction_fault && !{p}_serializing && ({simple_ops}){exec_flt}{exec_slow} && !{exec_mul} && !{exec_late}'
                        value = ('ep_value' if re.search(r'\bep_value\b', source) else '_execute_output_bits_value') if previous == 0 else f'pipeline_execution_{previous}'
                        if previous == 0 and parameters.get('floatingPointBits'):
                            value = f"isFloating ? ({instance_ports(source, 'DitDahA1Fpu')[0][1]['output_bits_value']}) : ({value})"
                    elif stage == 'result':
                        res_mem0 = 'memoryOperation' if re.search(r'\bmemoryOperation\b', source) else 'isResMem'
                        is_res_mem = (f'({res_mem0}' + (' && !resultLane1Mem' if width >= 2 else '') + (' && !resultLane2Mem' if width >= 3 else '') + ')') if previous == 0 else f'resultLane{previous}Mem'
                        ready = f'!{is_res_mem} && !{p}_instruction_fault'
                        value = f'resultOutPackets_{previous}_value' if re.search(rf'\bresultOutPackets_{previous}_value\b', source) else f'{p}_value'
                    elif stage == 'memory':
                        mem_lane_expr = lambda p: f'memoryLane{p}Mem_layerCapture' if re.search(rf'\bmemoryLane{p}Mem_layerCapture\b', source) else f'(memoryCount > {p} && (memoryPackets_{p}_load || memoryPackets_{p}_store))'
                        is_mem_lane = (('!' + mem_lane_expr(1) + (' && !' + mem_lane_expr(2) if width >= 3 else '')) if width >= 2 else "1'b1") if previous == 0 else mem_lane_expr(previous)
                        lsu_rdy = '(!memoryPending || _lsu_output_valid)' if dual else '(!memoryCompletion || (memoryPending && _lsu_output_valid))'
                        comp_fault = 'completion_instruction_fault' if re.search(r'\bcompletion_instruction_fault\b', source) else f'(memoryPending && _lsu_output_valid ? _lsu_output_bits_instruction_fault : {p}_instruction_fault)'
                        ready = f'(!({is_mem_lane}) || {lsu_rdy}) && !({is_mem_lane} ? {comp_fault} : {p}_instruction_fault)'
                        mem_val = ('memoryPending && _lsu_output_valid ? _lsu_output_bits_value : ' if dual else 'memoryPending ? _lsu_output_bits_value : ') + f'{p}_value'
                        value = f'({is_mem_lane} ? ({mem_val}) : {p}_value)'
                    elif stage == 'extra':
                        is_ex_mem = (('!extraLane1Mem' + (' && !extraLane2Mem' if width >= 3 else '')) if width >= 2 and re.search(r'\bextraLane1Mem\b', source) else "1'b1") if previous == 0 else (f'extraLane{previous}Mem' if re.search(rf'\bextraLane{previous}Mem\b', source) else "1'b0")
                        ready = f'(!({is_ex_mem}) || !extraPending) && !{p}_instruction_fault'
                        value = f'{p}_value'
                    else:
                        ready = f'!{p}_instruction_fault'
                        value = f'{p}_value'
                    present = f'{stage}Count > {previous} && {p}_{"writesRd" if stage == "issued" else "rdWrite"} && {p}_rd != 0 && {d}_rs{operand} == {p}_rd'
                    writers.append((present, ready, value))
            stem = f'pipeline_operand_{lane}_{operand}'
            body += f'  reg [63:0] {stem};\n  reg {stem}_blocked;\n  always @* begin\n'
            body += f'    {stem} = {d}_usesRs{operand} ? _gpr_rdata{operand}_{lane} : 0; {stem}_blocked = 0;\n'
            body += f'    if ({d}_usesRs{operand} && {d}_rs{operand} != 0) begin\n'
            for index, (present, ready, value) in enumerate(writers):
                body += f'      {"else " if index else ""}if ({present}) begin {stem} = {value}; {stem}_blocked = !({ready}); end\n'
            integer_operand = (f' && (!{d}_floating || {d}_usesRs1)' if operand == 1 else f' && !{d}_floating') if parameters.get('floatingPointBits') else ''
            body += f'''    end
  end
  always @(posedge clock) if (!reset && issueCount > {lane}{integer_operand}) begin
    assert(!{stem}_blocked && ({issues[lane][f'output_bits_operand{operand}']}) == {stem});
  end
'''
            blocked.append(stem + '_blocked')
        conflict = []
        raw_any = []
        waw = []
        for previous in range(lane):
            p = f'decodedPackets_{previous}'
            const_ok = f'(pipeline_simple_decoded_{previous} && ({p}_operation == 1 || {p}_operation == 2))'
            raw = f'(({d}_usesRs1 && {p}_rd == {d}_rs1) || ({d}_usesRs2 && {p}_rd == {d}_rs2))'
            raw_any.append(f'({p}_writesRd && {p}_rd != 0 && ({raw} || ({d}_writesRd && {p}_rd == {d}_rd)))')
            conflict.append(f'({p}_writesRd && {p}_rd != 0 && (({d}_writesRd && {p}_rd == {d}_rd && !({const_ok} && {raw})) || ({raw} && !{const_ok})))')
            waw.append(f'({p}_writesRd && {p}_rd != 0 && {d}_writesRd && {p}_rd == {d}_rd && !({d}_usesRs1 && {p}_rd == {d}_rs1) && !({d}_usesRs2 && {p}_rd == {d}_rs2))')
        if lane == 2:
            conflict.append(f'({raw_any[0]} && {raw_any[1]})')
        if lane:
            body += f'  always @(posedge clock) if (!reset && issueCount > {lane}) assert(!({" || ".join(waw if enable_late else conflict)}));\n'
    for lane in range(1, width):
        match = re.search(rf'resultPackets_{lane}_value <=\s*([^;]+);', source)
        assert match
        body += f'  wire [63:0] pipeline_execution_{lane} = {match[1]};\n'
    sleeping = 'sleep' if parameters.get('enableInterrupts') else "1'b0"
    pending = 'executePending' if parameters.get('enableM', True) else "1'b0"
    csr_live = ' || '.join(f"({stage}Count != 0 && {packet}[6:0]==7'h73 && {packet}[13:12]!=0)"
        for stage, packet in ((stage, f'{stage}Packets_0_' + ('decoded_' if stage == 'issued' else '') + 'instruction_instruction')
                              for stage in ('issued', 'result', 'memory', 'commit')))
    late_red = 'lateRedirect' if enable_late else "1'b0"
    body += f'''  wire pipeline_csr_live={csr_live};
  wire pipeline_available = (!issuedValid || executed) && !{pending} && !pipeline_csr_live && !redirect_0 && !earlyRedirect && !{late_red} && !{sleeping};
  always @(posedge clock) if (!reset) begin
    if (!pipeline_available) assert(issueCount == 0);
    if (decodedCount != 0 && pipeline_available && !(pipeline_operand_0_1_blocked || pipeline_operand_0_2_blocked) && !(decodedPackets_0_serializing && (issuedValid || resultValid || memoryValid || commitValid))) assert(issueCount >= 1);
  end
'''
    offset = 'issuedPackets_0_decoded_instruction_length'
    if parameters.get('enableBranchPrediction'):
        offset = 'issuedPackets_0_decoded_instruction_predictedTaken ? issuedPackets_0_decoded_immediate : ' + offset
    expected_pc = ('issuedPackets_0_decoded_instruction_predictedTaken ? issuedPackets_0_decoded_instruction_predictedPc : '
                   'issuedPackets_0_decoded_instruction_pc + issuedPackets_0_decoded_instruction_length') if dynamic else f'issuedPackets_0_decoded_instruction_pc + ({offset})'
    body += f"""  wire pipeline_control = issuedPackets_0_decoded_operation == 5 || issuedPackets_0_decoded_operation == 6 ||
    issuedPackets_0_decoded_operation == 7 || issuedPackets_0_decoded_operation == 25;
  wire [63:0] pipeline_expected_pc = {expected_pc};
  always @(posedge clock) if (!reset) assert({"lane0Mispred" if width >= 2 else "earlyRedirect"} == (executed && pipeline_control &&
    !_execute_output_bits_instruction_fault && _execute_output_bits_nextPc != pipeline_expected_pc));
"""
    if dynamic:
        body += '''  always @(posedge clock) if (!reset) begin
    assert(prediction_clear == redirect_0);
    if (prediction_valid && !''' + ('uLate' if enable_late else "1'b0") + ''' && ''' + ('pick0' if width >= 2 else "1'b1") + ''') begin
      assert(prediction_pc == issuedPackets_0_decoded_instruction_pc && prediction_nextPc == _execute_output_bits_nextPc);
      assert(prediction_conditional == (issuedPackets_0_decoded_operation == 5 || issuedPackets_0_decoded_operation == 25));
      assert(prediction_conditional ? (issuedPackets_0_decoded_immediate == {61'd0, issuedPackets_0_decoded_instruction_length} || prediction_taken == (_execute_output_bits_nextPc != issuedPackets_0_decoded_instruction_pc + issuedPackets_0_decoded_instruction_length)) : prediction_taken);
    end
  end
'''
    before = re.search(r'commitPackets_0_instruction_pc <=\s*[^;]+;', source).group()
    def mem_active(field):
        ml = lambda p: f'memoryLane{p}Mem_layerCapture' if re.search(rf'\bmemoryLane{p}Mem_layerCapture\b', source) else f'(memoryCount > {p} && (memoryPackets_{p}_load || memoryPackets_{p}_store))'
        if width >= 3:
            return f'({ml(2)} ? memoryPackets_2_{field} : {ml(1)} ? memoryPackets_1_{field} : memoryPackets_0_{field})'
        if width == 2:
            return f'({ml(1)} ? memoryPackets_1_{field} : memoryPackets_0_{field})'
        return f'memoryPackets_0_{field}'
    lsu = instance_ports(source, 'DitDahA1Lsu')[0][1]
    lsu_out = lambda f: lsu.get(f'output_bits_{f}')
    if dual:
        lsu_id_checks = ''.join(f'    assert({lsu_out(f)} == (memoryPending ? {mem_active(f)} : extraPackets_0_{f}));\n'
                                for f in ('instruction_pc', 'instruction_tag', 'instruction_instruction')
                                if lsu_out(f) and lsu_out(f) != '/* unused */')
        body += f'''  always @(posedge clock) if (!reset && backend_memory_owned != 0) begin
    assert(memoryPending || extraPending);
{lsu_id_checks}  end
'''
    else:
        lsu_id_checks = ''.join(f'    assert({mem_active(f)} == {lsu_out(f)});\n'
                                for f in ('instruction_pc', 'instruction_tag', 'instruction_instruction')
                                if lsu_out(f) and lsu_out(f) != '/* unused */')
        body += f'''  always @(posedge clock) if (!reset) assert(memoryPending == backend_memory_owned);
  always @(posedge clock) if (!reset && memoryPending) begin
{lsu_id_checks}  end
'''
    for field in ('load', 'store', 'atomic', 'csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma', 'instruction_predictedTaken', 'fpWrite', 'fpFlags', *(('nextPc', 'instruction_length') if dual else ('instruction_length',) if parameters.get('enableC') else ())):
        if not re.search(rf'\b_lsu_output_bits_{field}\b', source):
            continue
        expected = f'memoryPackets_0_{field}'
        if not re.search(rf'\b{expected}\b', source):
            expected = lsu[f'input_bits_{field}']
            assert re.fullmatch(r"\d+'[hbd][0-9a-fA-F]+", expected), expected
        elif width >= 2 and re.search(rf'\bmemoryPackets_1_{field}\b', source):
            expected = mem_active(field)
        if dual:
            ext_expected = extra_active(field) if re.search(rf'\bextraPackets_0_{field}\b', source) else expected
            expected = f'(memoryPending ? {expected} : {ext_expected})'
        body += f'  always @(posedge clock) if (!reset && {"backend_memory_owned != 0" if dual else "memoryPending"}) assert({expected} == _lsu_output_bits_{field});\n'
    if parameters.get('enableMisaligned') and not dual:
        body += '''  reg [2:0] pipeline_fragments;
  always @(posedge clock) begin
    if (reset || !memoryPending) pipeline_fragments <= 0;
    else if (data_request_valid && data_request_ready && data_request_bits_write) pipeline_fragments <= pipeline_fragments + 1;
    cover(memoryPending && !reset && _lsu_output_valid && _lsu_output_bits_store && !_lsu_output_bits_instruction_fault && pipeline_fragments == 4);
  end
'''
    if parameters.get('enableA', True):
        body += f'''
  wire pipeline_atomic_complete = memoryPending && memoryPackets_0_atomic && _lsu_output_valid && ({lsu['output_ready']});
  always @(posedge clock) if (pipeline_past && !reset && $past(!reset)) begin
    if ($past(pipeline_atomic_complete)) begin
      assert(retireCount == 1);
      assert({commit['output_bits_instruction_fault']} == $past(_lsu_output_bits_instruction_fault));
      assert(pipeline_commit_0[pipeline_bit] == $past(pipeline_memory_0[pipeline_bit]));
    end
    cover($past(pipeline_atomic_complete) && retireCount == 1);
  end
  always @(posedge clock) if (pipeline_past && !reset && memoryPending && memoryPackets_0_atomic) begin
    assert(!({lsu['input_valid']}));
    cover(!pipeline_atomic_complete && resultCount != 0 && resultPackets_0_load && !resultPackets_0_atomic);
  end
'''
        if parameters.get('virtualAddressBits') in (39, 48):
            body += f'''  always @(posedge clock) if (pipeline_past && !reset && memoryPending && memoryPackets_0_atomic && ({lsu['translation_request_valid']})) begin
    assert(({lsu['translation_request_bits_address']}) == memoryPackets_0_address && ({lsu['translation_request_bits_atomic']}) && ({lsu['translation_request_bits_write']}) == memoryPackets_0_store);
    cover(({lsu['translation_request_ready']}) && !pipeline_atomic_complete);
  end
'''
    if 'earlyLoad_reqValid' in source:
        amoadd_in_issued = ' || '.join(
            f"(issuedCount > {l} && issuedPackets_{l}_decoded_operation == 5'd15)"
            for l in range(parameters['issueWidth'])
        )
        body += f'''  always @(posedge clock) if (pipeline_past && !reset && issuedValid && ({amoadd_in_issued})) begin
    assert(!earlyLoad_reqValid);
  end
'''
    return ('PipelineBackend', backend_names(body, source), before, "commitPackets_0_instruction_pc <= 64'h0;")


RESOURCE = r'''
  reg pending, valid;
  reg [63:0] data;
  (* anyseq *) reg finish;
  (* anyseq *) reg [63:0] result;
  assign input_ready = !pending;
  assign output_valid = valid;
  assign output_bits = data;
  always @(posedge clock) begin
    if (reset) begin pending <= 0; valid <= 0; end
    else begin
      if (input_valid && input_ready) pending <= 1;
      if (pending && !valid && finish) begin valid <= 1; data <= result; end
      if (output_valid && output_ready) begin pending <= 0; valid <= 0; end
    end
  end
'''

BACKEND = r'''
  reg past_valid = 0;
  reg owned, mul_owned, cancelled, cancelled_late;
  reg [63:0] owner_pc;
  reg [7:0] owner_tag;
  reg [4:0] owner_rd;
  wire md_div_in = divFire && _mulDiv_input_ready;
  wire md_mul_in = executed && execHasMul && _mulDiv_input_ready;
  wire md_out = _mulDiv_output_valid && mulDiv_output_ready;
  always @(posedge clock) begin
    past_valid <= 1;
    if (!past_valid) assume(reset);
    else assume(!reset);
    if (reset) begin owned <= 0; mul_owned <= 0; cancelled <= 0; cancelled_late <= 0; end
    else begin
      if (md_div_in) begin
        assert(!owned && (!mul_owned || md_out));
        owned <= 1;
        cancelled <= 0;
        cancelled_late <= 0;
        owner_pc <= issuedPacket_decoded_instruction_pc;
        owner_tag <= issuedPacket_decoded_instruction_tag;
        owner_rd <= issuedPacket_decoded_rd;
      end
      if (md_mul_in) begin
        assert(!owned && (!mul_owned || md_out));
        mul_owned <= 1;
      end
      if (redirect_0 && owned) cancelled <= 1;
      if (lateRedirect && owned) cancelled_late <= 1;
      if (md_out) begin
        assert(owned || mul_owned);
        if (mul_owned) begin
          if (!md_mul_in) mul_owned <= 0;
        end else owned <= 0;
      end
      assert(owned == executePending && mul_owned == resultMulPending && !(owned && mul_owned) && (!mul_owned || (_mulDiv_output_valid && resultValid)));
      if (owned) begin
        assert(!issued && !mulDiv_input_valid);
        if (!cancelled && !cancelled_late) begin
          assert(issuedPacket_decoded_instruction_pc == owner_pc);
          assert(issuedPacket_decoded_instruction_tag == owner_tag && issuedPacket_decoded_rd == owner_rd);
        end
        if (cancelled) assert(!issuedValid && !executed && !commitValid && !data_request_valid);
        else if (cancelled_late) assert(!issuedValid && !executed);
      end
      if (redirect_0) assert(!executed && !mulDiv_input_valid);
      cover(owned && !cancelled && !cancelled_late && _mulDiv_output_valid && !mulDiv_output_ready);
      cover(owned && redirect_0 && !_mulDiv_output_valid);
      cover(owned && redirect_0 && _mulDiv_output_valid);
      cover(owned && cancelled && _mulDiv_output_valid && mulDiv_output_ready);
      cover(owned && cancelled && instruction_valid && instruction_ready);
    end
  end
'''


def header(text):
    return text[text.index('module '):text.index(');') + 2]


def platform_memory_case():
    body = r'''
  reg q_past = 0, q_read = 0, q_write = 0;
  reg [ID_BITS-1:0] q_read_id, q_write_id;
  reg [8:0] q_read_left, q_write_beats;
  reg [9:0] q_data_beats = 0;
  wire q_ar = axi_ar_valid && axi_ar_ready;
  wire q_aw = axi_aw_valid && axi_aw_ready;
  wire q_w = axi_w_valid && axi_w_ready;
  wire q_r = axi_r_valid && axi_r_ready;
  wire q_b = axi_b_valid && axi_b_ready;
  always @(posedge clock) begin
    q_past <= 1;
    if (!q_past) assume(reset);
    if (reset) begin q_read <= 0; q_write <= 0; q_data_beats <= 0; end
    else begin
      if (q_past && !$past(reset)) begin
        if ($past(axi_ar_valid && !axi_ar_ready)) begin
          assume(axi_ar_valid);
          assume($stable({axi_ar_bits_addr,axi_ar_bits_id,axi_ar_bits_len,axi_ar_bits_size,axi_ar_bits_burst,axi_ar_bits_lock}));
        end
        if ($past(axi_aw_valid && !axi_aw_ready)) begin
          assume(axi_aw_valid);
          assume($stable({axi_aw_bits_addr,axi_aw_bits_id,axi_aw_bits_len,axi_aw_bits_size,axi_aw_bits_burst,axi_aw_bits_lock}));
        end
        if ($past(axi_w_valid && !axi_w_ready)) begin
          assume(axi_w_valid);
          assume($stable({axi_w_bits_data,axi_w_bits_strb,axi_w_bits_last}));
        end
        if ($past(axi_r_valid && !axi_r_ready)) begin
          assert(axi_r_valid);
          assert($stable({axi_r_bits_data,axi_r_bits_id,axi_r_bits_resp,axi_r_bits_last}));
        end
        if ($past(axi_b_valid && !axi_b_ready)) begin
          assert(axi_b_valid);
          assert($stable({axi_b_bits_id,axi_b_bits_resp}));
        end
      end
      assert(q_read == (reading || axi_r_valid));
      assert(q_write == (aw_held || axi_b_valid));
      assert(!(aw_held && axi_b_valid));
      if (axi_r_valid) assert(reading == !axi_r_bits_last);
      if (q_read) begin
        assert(q_read_id == read_id && q_read_left > 0 && q_read_left <= 256);
      end
      if (q_write) begin
        assert(q_write_id == write_id && q_write_beats > 0 && q_write_beats <= 256 && q_write_beats >= (aw_held ? {1'b0,write_left}+9'd1 : 9'd0));
      end
      assert(q_data_beats == (w_held ? 1 : 0) +
          (q_write ? q_write_beats - (aw_held ? {1'b0,write_left}+1 : 0) : 0));
      if (q_read) assert(q_read_left == {1'b0,read_left}+1 + (axi_r_valid && !axi_r_bits_last ? 1 : 0));
      if (axi_r_valid) begin
        assert(q_read && axi_r_bits_id == q_read_id);
        assert(axi_r_bits_last == (q_read_left == 1));
      end
      if (axi_b_valid) begin
        assert(q_write && q_data_beats >= q_write_beats);
        assert(axi_b_bits_id == q_write_id);
      end
      q_data_beats <= q_data_beats + q_w - (q_b ? q_write_beats : 0);
      if (q_ar) begin
        assert(!q_read); q_read <= 1; q_read_id <= axi_ar_bits_id;
        q_read_left <= {1'b0,axi_ar_bits_len}+1;
      end
      if (q_r) begin q_read_left <= q_read_left-1; if (axi_r_bits_last) q_read <= 0; end
      if (q_aw) begin
        assert(!q_write); q_write <= 1; q_write_id <= axi_aw_bits_id;
        q_write_beats <= {1'b0,axi_aw_bits_len}+1;
      end
      if (q_b) q_write <= 0;
      cover(axi_b_valid && !axi_b_ready && q_write_id == {ID_BITS{1'b1}});
      cover(axi_r_valid && !axi_r_ready && !axi_r_bits_last);
    end
  end
'''
    return 'PlatformMemory', body, 'axi_b_bits_id <= write_id;', "axi_b_bits_id <= '0;"


def module_ports(source):
    direction, width = None, ''
    for item in header(source).split('(', 1)[1].rsplit(');', 1)[0].split(','):
        match = re.fullmatch(r'\s*(?:(input|output)\s+)?(\[\d+:\d+\])?\s*(\w+)\s*', item)
        assert match, item
        new_direction, new_width, name = match.groups()
        if new_direction:
            direction, width = new_direction, new_width or ''
        yield direction, width, name


def observation_wrapper(source, top, license_text):
    ports = list(module_ports(source))
    assert ports and len({name for _, _, name in ports}) == len(ports)
    inputs = [f'input {width} {name}' for direction, width, name in ports if direction == 'input']
    pins = [f'.{name}({name if direction == "input" else ""})' for direction, _, name in ports]
    module = header(source).split('(', 1)[0].split()[-1]
    return license_text + f'module {top}({", ".join(inputs)});\n{module} dut({", ".join(pins)});\nendmodule\n'



def witness_wrapper(source, body, values):
    text, assignments = 'module formal_witness(input clock, reset);\n', ''
    for direction, width, name in module_ports(source):
        if name not in ('clock', 'reset'):
            text += f'  wire {width} {name};\n'
            if direction == 'input':
                value = values.get(name, "'0")
                assignments += f'  assign {name} = {value};\n'
    module = header(source).split('(', 1)[0].split()[-1]
    return text + body + assignments + f'  {module} dut (.*);\nendmodule\n'


def resource_witness(parameters, mode):
    body = r'''
  reg [1:0] packet = 0;
  reg pending = 0;
  (* anyseq *) reg respond;
  always @(posedge clock) if (!reset) begin
    if (instruction_valid && instruction_ready && packet != 3) packet <= packet + 1;
    if (data_request_valid && data_request_ready) pending <= 1;
    if (data_response_valid && data_response_ready) pending <= 0;
  end
'''
    first = "32'h00003023"
    if parameters['pmpEntries']:
        body += '  (* anyconst *) reg permission;\n'
        first = "(permission ? 32'h3a001073 : 32'h00003023)"
    return body, dict(instruction_valid=1, instruction_bits_count=1,
                      instruction_bits_packets_0_pc=f"64'h{int(parameters['resetVector']):x}",
                      instruction_bits_packets_0_length=4,
                      instruction_bits_packets_0_instruction=f"packet == 0 ? {first} : packet == 1 ? 32'h020040b3 : 32'h13",
                      data_request_ready=1, data_response_valid='pending && respond',
                      data_response_bits_fault=1, data_response_bits_last=1)


def pipeline_witness(parameters, mode):
    atomic_retirement = mode == 'cover-atomic-retirement' or mode.startswith('mutation-atomic-')
    width = parameters['issueWidth']
    body = r'''
  (* anyconst *) reg [2:0] scenario;
  (* anyseq *) reg respond;
  reg started = 0, pending = 0;
  reg [1:0] wait_cnt = 0;
  reg [63:0] pc = 64'h100;
  always @(posedge clock) if (!reset) begin
    if (instruction_valid && instruction_ready) begin started <= 1; pc <= pc + 4 * instruction_bits_count; end
    if (data_request_valid && data_request_ready) begin pending <= 1; wait_cnt <= 0; end
    else if (pending && wait_cnt != 3) wait_cnt <= wait_cnt + 1;
    if (data_response_valid && data_response_ready) pending <= 0;
  end
'''
    scenario = 1 if atomic_retirement else 3 if mode.startswith('mutation-recovery') or mode in ('cover-recovery', 'mutation-store-cancel') else 4 if mode.startswith('mutation-memory') else {'cover-memory': 1, 'cover-dependency': 2, 'cover-dual': 5, 'cover-drain': 6, 'mutation-dual-owner': 5, 'mutation-dual-drain': 6}.get(mode, 0)
    body = body.replace('(* anyconst *) reg [2:0] scenario;', f"wire [2:0] scenario = {scenario};")
    values = dict(instruction_valid=1, instruction_bits_count=f'scenario == 3 || (scenario == 1 && !started) ? 1 : {width}',
                  data_request_ready=1, data_response_valid='pending && wait_cnt >= 2' if mode in ('cover-recovery', 'mutation-recovery-owner') else 'pending && (scenario == 3 || respond)', data_response_bits_last=1, data_response_bits_fault='scenario == 4')
    for lane in range(width):
        packet = f'instruction_bits_packets_{lane}_'
        word = (1 << 20) | ((lane + 1) << 7) | 0x13
        values[packet + 'instruction'] = (f"scenario == 4 && !started ? 32'h00803083 : scenario == 3 ? (!started ? 32'h00003023 : pc == 64'h108 ? 32'h0080006f : 32'h{word:x}) : scenario == 1 && !started ? 32'h00003023 : 32'h{word:x}" if lane == 0 else
                                         f"scenario == 2 ? 32'h{(1 << 20) | (1 << 7) | 0x13:x} : 32'h{word:x}" if lane == 1 else f"32'h{word:x}")
        values[packet + 'pc'], values[packet + 'length'] = f'pc + {4 * lane}', 4
        if parameters.get('enableMisaligned') and not atomic_retirement and (mode.startswith('cover') or mode == 'mutation-store-cancel'):
            values[packet + 'instruction'] = values[packet + 'instruction'].replace("32'h00003023", f"32'h{sd(0, 0, 1):08x}")
        if atomic_retirement:
            if parameters.get('virtualAddressBits') in (39, 48) and parameters.get('loadQueueEntries', 1) == 2:
                if lane == 0:
                    values[packet + 'instruction'] = (
                        f"pc == 64'h100 ? 32'h00800093 : pc == 64'h104 ? 32'h03c09093 : "
                        f"pc == 64'h108 ? 32'h18009073 : pc == 64'h10c ? 32'h00020137 : "
                        f"pc == 64'h110 ? 32'h30012073 : pc == 64'h114 ? 32'h{amo(2, 5, 0):08x} : 32'h00803083")
                    body = body.replace('if (instruction_valid && instruction_ready) begin started <= 1; pc <= pc + 4 * instruction_bits_count; end',
                                        'if (redirect) pc <= redirectPc; else if (instruction_valid && instruction_ready) begin started <= 1; pc <= pc + 4 * instruction_bits_count; end')
            else:
                values[packet + 'instruction'] = values[packet + 'instruction'].replace("32'h00003023", f"32'h{amo(2, 5, 0):08x}")
                if lane == 0: values[packet + 'instruction'] = values[packet + 'instruction'].replace(f"32'h{word:x}", "32'h00803083")
    if mode == 'cover-recovery':
        values['instruction_bits_packets_0_instruction'] = values['instruction_bits_packets_0_instruction'].replace("pc == 64'h108", "pc == 64'h104")
    if mode == 'mutation-store-cancel':
        values['data_response_valid'] = 'pending && respond'
        values['instruction_bits_packets_0_instruction'] = values['instruction_bits_packets_0_instruction'].replace("pc == 64'h108", "pc == 64'h104")
    if mode in ('mutation', 'mutation-forward', 'mutation-dependency'):
        for lane in range(width):
            rd = 1 if mode == 'mutation-dependency' and lane == 1 else lane + 1
            rs1 = rd if mode == 'mutation-forward' else 0
            values[f'instruction_bits_packets_{lane}_instruction'] = f"32'h{(1 << 20) | (rs1 << 15) | (rd << 7) | 0x13:x}"
    if mode == 'mutation-recovery-retirement':
        values['instruction_bits_packets_0_instruction'] = "!started ? 32'h0080006f : 32'h13"
    if parameters.get('loadQueueEntries', 1) == 2 and scenario in (5, 6):
        body += '''  reg [1:0] read_pending = 0;
  reg both_seen = 0;
  always @(posedge clock) if (!reset) begin
    if (data_request_valid && data_request_ready) read_pending[data_request_bits_tag[0]] <= 1;
    if (data_response_valid && data_response_ready) read_pending[data_response_bits_tag[0]] <= 0;
    if (&read_pending) both_seen <= 1;
  end
'''
        values.update(instruction_bits_count=1,
                      data_response_valid='both_seen && (|read_pending)',
                      data_response_bits_tag='scenario == 5 ? (read_pending[1] ? 1 : 0) : (read_pending[0] ? 0 : 1)',
                      data_response_bits_fault='scenario == 6 && data_response_bits_tag == 0')
        values['instruction_bits_packets_0_instruction'] = "pc == 64'h100 ? 32'h00003083 : pc == 64'h104 ? 32'h00803103 : 32'h00100193"
    if parameters.get('virtualAddressBits') in (39, 48):
        body += r'''
  reg translation_pending = 0;
  reg [63:0] translation_address;
  always @(posedge clock) if (!reset) begin
    if (translation_request_valid && translation_request_ready) begin translation_pending <= 1; translation_address <= translation_request_bits_address; end
    if (translation_response_valid && translation_response_ready) translation_pending <= 0;
  end
'''
        values.update(translation_request_ready=1, translation_response_valid='translation_pending',
                      translation_response_bits_address='translation_address')
    return body, values


def protection_cases(parameters):
    width = parameters['physicalAddressBits'] - 2
    fetch_sizes = ([4] if parameters.get('iCacheBytes') and parameters['issueWidth'] >= 2 else []) + ([6] if parameters.get('enableBurstRefill') else [])
    line_size = ''.join(f' || (size == {size} && fetch && !write && !atomic)' for size in fetch_sizes)
    data_line = parameters.get('dCacheRefillBytes', 8) == 64
    span_sizes = sorted(set(fetch_sizes + ([6] if data_line else [])))
    if data_line:
        line_size += ' || (size == 6 && !fetch && !write && !atomic)'
    machine = "privilege == 3" if parameters.get('enableUserMode') else "1'b1"
    supported = 'size <= 3' + ''.join(f' || size == {size}' for size in span_sizes)
    less_chunks = ' || '.join(
        f'(a[{min(lo + 2, width - 1)}:{lo}] < b[{min(lo + 2, width - 1)}:{lo}])'
        if min(lo + 2, width - 1) == width - 1 else
        f'((a[{min(lo + 2, width - 1)}:{lo}] < b[{min(lo + 2, width - 1)}:{lo}]) && (a[{width - 1}:{lo + 3}] == b[{width - 1}:{lo + 3}]))'
        for lo in range(0, width, 3))
    has_page_size = bool(parameters.get('enableSupervisorMode') and parameters.get('virtualAddressBits') in (39, 48) and parameters.get('iCacheBytes', 0) != 0)
    has_aligned_access = bool(parameters.get('enableVector') and 64 < parameters.get('vectorMemBits', 0) <= parameters.get('axiDataBits', 64))
    span_expr = "(pageSize == 1 ? 65'd4096 : pageSize == 2 ? 65'd65536 : pageSize == 3 ? 65'd2097152 : pageSize == 4 ? 65'd1073741824 : (65'd1 << size))" if has_page_size else "(65'd1 << size)"
    page_assume = '    assume(pageSize <= 4);\n' if has_page_size else ''
    if has_aligned_access:
        page_assume += f'    if (alignedAccess) assume(({{1\'b0, address}} & ({span_expr} - 65\'d1)) == 0);\n'
    decode_supported = f'pageSize != 0 || {supported}' if has_page_size else supported
    pmp_range = f'pageSize != 0 || size <= 3{line_size}' if has_page_size else f'size <= 3{line_size}'
    decode = f'''
  function automatic formal_less(input [{width - 1}:0] a, input [{width - 1}:0] b);
    formal_less = {less_chunks};
  endfunction
  wire [15:0] formal_sb = {{PMP_SB_SIGNALS}};
  wire [15:0] formal_lb = {{PMP_LB_SIGNALS}};
  wire [15:0] formal_si = {{PMP_SI_SIGNALS}};
  wire [15:0] formal_li = {{PMP_LI_SIGNALS}};
  reg formal_napot_carry;
  reg [7:0] cfg;
  reg [64:0] point, low, high, length, start_w, last_w, end_a, wmask;
  integer i, b;
  always @* begin
{page_assume}    start_w = {{1'b0, address}} >> 2;
    end_a = {{1'b0, address}} + {span_expr};
    last_w = (end_a - 65'd1) >> 2;
    cfg = 0; point = 0; low = 0; high = 0; length = 0; wmask = 0; formal_napot_carry = 0;
    if (({decode_supported}) && end_a <= (65'd1 << {width + 2})) begin
      assert(formal_less(state_address[0 +: {width}], state_address[{width} +: {width}]) ==
        (state_address[0 +: {width}] < state_address[{width} +: {width}]));
      for (i = 0; i < 16; i = i + 1) begin
        cfg = state_config[i*8 +: 8];
        point = state_address[i*{width} +: {width}];
        length = 7; formal_napot_carry = 1;
        for (b = 0; b < {width}; b = b + 1) begin
          formal_napot_carry = formal_napot_carry & point[b];
          length[b+3] = formal_napot_carry;
        end
        wmask = cfg[3] ? (length >> 2) : 65'd0;
        assume(state_napotMask[i*{width + 1} +: {width + 1}] == (~wmask[{width}:0]));
        if (i == 0) begin
          low = cfg[3] ? ((point << 2) & ~length) : (point << 2);
          high = cfg[3] ? (low + length + 1) : (low + 4);
          assert(({{1'b0, address}} >= low && {{1'b0, address}} < high) == (((start_w ^ point) & ~wmask) == 0));
          assert(((end_a - 65'd1) >= low && (end_a - 65'd1) < high) == (((last_w ^ point) & ~wmask) == 0));
          assert((formal_si[0] || formal_li[0] || (formal_sb[0] && !formal_lb[0])) == ({{1'b0, address}} < high && end_a > low));
          assert(((formal_sb[0] || formal_si[0]) && (!formal_lb[0] || formal_li[0])) == ({{1'b0, address}} < high && end_a > low));
          assert((formal_si[0] && formal_li[0]) == ({{1'b0, address}} >= low && end_a <= high));
        end
        assert(formal_sb[i] == (start_w < point));
        assert(formal_lb[i] == (last_w < point));
        assert(formal_si[i] == (((start_w ^ point) & ~wmask) == 0));
        assert(formal_li[i] == (((last_w ^ point) & ~wmask) == 0));
      end
    end
    cover(state_config[4:3] == 3 && state_address[0]);
  end
'''
    interval = r'''
  reg any_byte, every_byte, hit;
  reg [64:0] cursor;
  integer b;
  wire [64:0] finish = {1'b0, address} + (65'd1 << size);
  always @* begin
    any_byte = 0; every_byte = 1; hit = 0; cursor = 0;
    for (b = 0; b < 8; b = b + 1) if (b < (1 << size)) begin
      cursor = {1'b0, address} + b;
      hit = cursor >= low && cursor < high;
      any_byte = any_byte | hit;
      every_byte = every_byte & hit;
    end
    if (size <= 3) begin
      assert(any_byte == (high > low && {1'b0, address} < high && finish > low));
      assert(!any_byte || every_byte == ({1'b0, address} >= low && finish <= high));
    end
    cover(any_byte && !every_byte && size == 3);
  end
'''
    if line_size:
        interval = r'''
  (* anyconst *) reg [OFFSET:0] offset;
  wire supported = SUPPORTED;
  wire [64:0] begin_address = {1'b0, address};
  wire [64:0] finish = begin_address + (65'd1 << size);
  wire [64:0] selected = begin_address + offset;
  wire overlap = high > low && begin_address < high && finish > low;
  wire contained = begin_address >= low && finish <= high;
  wire [64:0] first = begin_address >= low ? begin_address : low;
  wire [64:0] outside = begin_address < low ? begin_address : finish - 1;
  always @* if (supported) begin
    if (offset < (1 << size) && selected >= low && selected < high) assert(overlap);
    if (overlap) assert(first >= begin_address && first < finish && first >= low && first < high);
    if (offset < (1 << size) && contained) assert(selected >= low && selected < high);
    if (overlap && !contained) assert(outside >= begin_address && outside < finish && (outside < low || outside >= high));
    cover(overlap && !contained && size == EXTRA);
  end
'''.replace('OFFSET', str(max(span_sizes)-1)).replace('SUPPORTED', supported).replace('EXTRA', str(max(span_sizes)))
    execute_read = 'executeRead ? state_config[i*8] && state_config[i*8+2] : ' if parameters.get('enableHypervisorMode') else ''
    management = 'management ? state_config[i*8] || state_config[i*8+1] : ' if parameters.get('enableZicbom') else ''
    check_empty = bool(parameters.get('enableZicbom') or parameters.get('enableZicboz') or has_page_size)
    aligned_hit = '(formal_sb[i] || formal_si[i]) && (!formal_lb[i] || formal_li[i])' if check_empty else 'formal_si[i] || formal_li[i] || (formal_sb[i] && !formal_lb[i])'
    pmp = f'''
  function automatic formal_less(input [{width - 1}:0] a, input [{width - 1}:0] b);
    formal_less = a < b;
  endfunction
  wire [15:0] formal_sb = {{PMP_SB_SIGNALS}};
  wire [15:0] formal_lb = {{PMP_LB_SIGNALS}};
  wire [15:0] formal_si = {{PMP_SI_SIGNALS}};
  wire [15:0] formal_li = {{PMP_LI_SIGNALS}};
  reg expected, any_byte, every_byte, tor_nonempty, pmp_napot_carry, pmp_any_active;
  reg [64:0] end_a, pmp_len, pmp_wmask;
  integer i, b;
  always @* begin
{page_assume}    expected = {machine}; any_byte = 0; every_byte = 0; tor_nonempty = 0; pmp_napot_carry = 0; pmp_any_active = 0; pmp_len = 0; pmp_wmask = 0;
    end_a = {{1'b0, address}} + {span_expr};
    for (i = 15; i >= 0; i = i - 1) begin
      pmp_any_active = pmp_any_active || state_config[i*8+7] || (state_config[i*8+3 +: 2] != 2'd0);
      if (i == 0) tor_nonempty = state_address[0 +: {width}] != 0;
      else tor_nonempty = formal_less(state_address[(i-1)*{width} +: {width}], state_address[i*{width} +: {width}]);
      assume(state_torNonempty[i] == tor_nonempty);
      pmp_len = 7; pmp_napot_carry = 1;
      for (b = 0; b < {width}; b = b + 1) begin
        pmp_napot_carry = pmp_napot_carry & state_address[i*{width} + b];
        pmp_len[b+3] = pmp_napot_carry;
      end
      pmp_wmask = state_config[i*8 + 3] ? (pmp_len >> 2) : 65'd0;
      assume(state_napotMask[i*{width + 1} +: {width + 1}] == (~pmp_wmask[{width}:0]));
      if (state_config[i*8+3 +: 2] == 2'd1) begin
        any_byte = tor_nonempty && formal_sb[i] && (i == 0 ? 1'b1 : !formal_lb[i-1]);
        every_byte = formal_lb[i] && (i == 0 ? 1'b1 : !formal_sb[i-1]);
      end else if (state_config[i*8+4]) begin
        any_byte = {aligned_hit};
        every_byte = formal_si[i] && formal_li[i];
      end else begin
        any_byte = 1'b0;
        every_byte = 1'b0;
      end
      if (any_byte) expected = every_byte && (({machine}) && !state_config[i*8+7] ||
        ({execute_read}{management}atomic ? state_config[i*8] && state_config[i*8+1] :
          fetch ? state_config[i*8+2] : write ? state_config[i*8+1] : state_config[i*8]));
    end
    assume(state_anyActive == pmp_any_active);
    assert(allowed == (expected && ({pmp_range}) && end_a <= (65'd1 << {width + 2})));
    cover(allowed && fetch);
    cover(!allowed && write);
    cover(!allowed && size == 3 && !state_config[7]);
    cover(atomic && allowed);
    cover(atomic && !allowed && write);
  end
'''
    if line_size:
        for size in fetch_sizes:
            pmp += f"  always @* begin cover(allowed && size == {size} && fetch); cover(!allowed && size == {size} && fetch); cover(!allowed && size == {size} && write); end\n"
    if data_line:
        pmp += '  always @* begin cover(allowed && size == 6 && !fetch && !write && !atomic); cover(!allowed && size == 6 && !fetch && !write && !atomic); end\n'
        subset = f'''
  (* anyconst *) reg [5:0] subset_offset;
  (* anyconst *) reg [1:0] subset_size;
  (* anyconst *) reg whole_line;
  wire [64:0] whole_start = {{1'b0, address}}, whole_end = {{1'b0, address}} + (whole_line ? 65'd64 : 65'd8);
  wire [64:0] subset_start = whole_start + subset_offset;
  wire [64:0] subset_end = subset_start + (65'd1 << subset_size);
  wire permission = ({machine}) && !config[7] || config[0];
  wire whole_hit = config[4:3] != 0 && high > low && whole_start < high && whole_end > low;
  wire subset_hit = config[4:3] != 0 && high > low && subset_start < high && subset_end > low;
  wire whole_allowed = (whole_hit ? whole_start >= low && whole_end <= high && permission : prior_whole) && whole_end <= (65'd1 << {width+2});
  wire subset_allowed = (subset_hit ? subset_start >= low && subset_end <= high && permission : prior_subset) && subset_end <= (65'd1 << {width+2});
  always @* begin
    assume(!prior_whole || prior_subset);
    if (subset_end <= whole_end) begin
      assert(!whole_allowed || subset_allowed);
      cover(whole_line && whole_allowed && subset_allowed);
      cover(whole_line && !whole_allowed && subset_allowed);
      cover(!whole_line && whole_allowed && subset_allowed);
      cover(!whole_line && !whole_allowed && subset_allowed);
    end
  end
'''
    csr = '''
  reg past_valid = 0;
  always @(posedge clock) begin
    past_valid <= 1;
    if (!past_valid) assume(reset);
    if (past_valid && $past(reset)) assert(pmp_config == 0 && pmp_address == 0);
    if (past_valid) begin
'''
    for i in range(16):
        cfg = f'pmp_config[{i * 8} +: 8]'
        addr = f'pmp_address[{i * width} +: {width}]'
        prior = "1'b0" if i == 15 else f'(pmp_config[{(i + 1) * 8 + 7}] && pmp_config[{(i + 1) * 8 + 3} +: 2] == 1)'
        csr += f'''
      assert(({cfg} & 8'h60) == 0 && !(({cfg} & 3) == 2));
      if (!$past(reset)) begin
        if ($past({cfg}[7])) assert($stable({cfg}));
        if ($past({cfg}[7] || {prior})) assert($stable({addr}));
        if ($past(write && writeAddress == 12'h{0x3b0 + i:x} && !{cfg}[7] && !{prior}))
          assert({addr} == ($past(writeData) & {width}'h{(1 << width) - 1:x}));
      end
'''.replace(f'{cfg}[7]', f'pmp_config[{i * 8 + 7}]')
    csr += '''
      if (readAddress >= 12'h3a0 && readAddress <= 12'h3af && readAddress[0]) assert(!legal);
      if (readAddress >= 12'h3c0 && readAddress <= 12'h3ef) assert(legal && readData == 0);
      cover(pmp_config[127]);
      cover(pmp_config[15:8] == 8'h89 && write && writeAddress == 12'h3b0);
      cover($past(pmp_config[7]) && reset);
    end
  end
'''
    if parameters.get('enableUserMode'):
        csr = csr.replace("if (readAddress >=", "if (privilege == 3 && readAddress >=")
    fetch = FETCH.replace('reg outstanding;', 'reg outstanding;\n  reg local_denied;')
    fetch = fetch.replace('killed', 'observed_killed')
    fetch = fetch.replace('outstanding <= 0;', 'outstanding <= 0;\n      local_denied <= 0;', 1)
    fetch = fetch.replace('accepted_pc <= request_bits_pc;', 'local_denied <= !_pmp_allowed;\n        accepted_pc <= request_bits_pc;')
    fetch = fetch.replace('response_seen || accepted_pc[1:0] != 0', 'response_seen || accepted_pc[1:0] != 0 || local_denied')
    fetch = fetch.replace('if (observed_killed || cancel)', 'if (have_request && local_denied) assert(!memory_request_valid);\n      cover(output_valid && local_denied && output_bits_fault);\n      if (observed_killed || cancel)')
    backend = BACKEND + '''
  wire permission_update = commit_output_valid_layerCapture && _commit_output_bits_csrWrite &&
    ((_commit_output_bits_csrAddress >= 12'h3a0 && _commit_output_bits_csrAddress <= 12'h3ae) ||
     (_commit_output_bits_csrAddress >= 12'h3b0 && _commit_output_bits_csrAddress <= 12'h3ef));
  always @(posedge clock) if (!reset) begin
    if (permission_update) assert(redirect_0 && !issuedValid && !executed && !data_request_valid);
    if (past_valid && $past(!reset && permission_update))
      assert(!instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
    cover(permission_update && instructionValid);
    cover(permission_update && decodedValid);
  end
'''
    return [('PmpInterval', interval, 'high > low', "1'b0"),
            ('PmpDecode', decode, "mask = _GEN_0 ^ _GEN_0 + 62'h1;", "mask = _GEN_0 ^ _GEN_0 + 62'h3;"),
            ('Pmp', pmp, 'assign allowed =', "assign allowed = 1'h1 |"),
            ('Csr', csr, '& ~(config_0[5])', "& 1'h1"),
            ('Fetch', fetch, '& ~discard', '& ~cancel'),
            ('Backend', backend, '| _commit_output_bits_csrWrite\n', "| 1'h0 & _commit_output_bits_csrWrite\n")] + ([
                ('PmpSubset', subset, 'whole_end <= high', 'whole_start < high')]
                if data_line else [])


def interrupt_cases(parameters):
    csr = r'''
  reg irq_past = 0;
  wire [13:0] irq_levels = {IRQ_OVERFLOW, 1'b0, interrupts_external, 3'd0, interrupts_timer, 3'd0, interrupts_software, 3'd0};
  wire [13:0] irq_enabled = enables & irq_levels;
  always @(posedge clock) begin
    irq_past <= 1;
    if (!irq_past) assume(reset);
    if (irq_past) begin
      if ($past(reset)) assert(enables == 0 && status == 0);
      else begin
        assert(enables == ($past(write && writeAddress == 12'h304) ?
          ($past(writeData[13:0]) & IRQ_MASK) : $past(enables)));
        if ($past(trap)) begin
          assert(mepc == ($past(trapPc) & ~64'd3));
          assert(mcause == $past(trapCause) && mtval == $past(trapValue));
          assert(!status[3] && status[7] == $past(status[3]));
        end else if ($past(mret)) assert(status[3] == $past(status[7]) && status[7]);
        else if ($past(write && writeAddress == 12'h300)) assert(status == ($past(writeData) & 64'h88));
      end
      assert(interruptPending == (status[3] && irq_enabled != 0));
      assert(wakeup == (irq_enabled != 0));
      if (interruptPending) assert(interruptCause == (64'h8000000000000000 |
        (irq_enabled[11] ? 64'd11 : irq_enabled[3] ? 64'd3 : irq_enabled[7] ? 64'd7 : 64'd13)));
      if (readAddress == 12'h304) assert(legal && readData == {50'd0, enables});
      if (readAddress == 12'h344) assert(legal && readData == {50'd0, irq_levels});
      cover(interruptPending && interruptCause[3:0] == 11 && (irq_levels & 14'h888) == 14'h888);
      cover(interruptPending && interruptCause[3:0] == 3);
      cover(interruptPending && interruptCause[3:0] == 7);
      cover(irq_levels != 0 && !status[3] && readAddress == 12'h344);
      cover($past(mret && !reset) && interruptPending);
      cover(wakeup && !status[3]);
      cover(!wakeup && irq_levels != 0);
    end
  end
'''
    csr = csr.replace('IRQ_OVERFLOW', 'overflowPending' if parameters.get('hpmCounters') else "1'b0")
    csr = csr.replace('IRQ_MASK', f"14'h{0x888 | (0x2000 if parameters.get('hpmCounters') else 0):x}")
    if parameters.get('hpmCounters'):
        csr += "  always @(posedge clock) if (irq_past && !reset) cover(interruptPending && interruptCause == 64'h800000000000000d);\n"
    if parameters.get('enableUserMode'):
        csr = csr.replace("status == ($past(writeData) & 64'h88)",
                          "status == (($past(writeData) & 64'h220088) | ($past(writeData[12:11]) == 3 ? 64'h1800 : 0))")
        csr = csr.replace('status[3] && irq_enabled != 0', '(privilege < 3 || status[3]) && irq_enabled != 0')
        csr = csr.replace("if (readAddress ==", "if (privilege == 3 && readAddress ==")
    dual = parameters.get('loadQueueEntries', 1) == 2
    completion = ('backend_memory_owned == 1 && _lsu_output_valid && lsu_output_ready && !_lsu_output_bits_instruction_fault' if dual else
                  'irq_memory_owned && _lsu_output_valid && lsu_output_ready && !_lsu_output_bits_instruction_fault && _lsu_output_bits_instruction_tag == irq_memory_tag'
                  if parameters.get('enableMisaligned') else 'data_response_valid && data_response_ready && !data_response_bits_fault && data_response_bits_tag == irq_memory_tag')
    deadline = 2 if dual or parameters.get('enableMisaligned') else 3
    width = parameters['issueWidth']
    irq_mem_commit = ' || '.join(f'(commitCount > {i} && (commitPackets_{i}_load || commitPackets_{i}_store))' for i in range(width))
    backend = BACKEND + f'''
  reg irq_memory_owned = 0;
  reg [1:0] irq_service_age = 0;
  reg [63:0] irq_memory_pc;
  reg [7:0] irq_memory_tag;
  wire irq_memory_commit = {irq_mem_commit};
  always @(posedge clock) begin
    if (reset) begin irq_memory_owned <= 0; irq_service_age <= 0; end
    else begin
      if ({completion} && _csr_interruptPending) irq_service_age <= 1;
      else if (irq_service_age != 0) irq_service_age <= irq_service_age + 1;
      if (!_csr_interruptPending || takeInterrupt_layerCapture) irq_service_age <= 0;
      if (irq_service_age == {3 if dual else deadline} && _csr_interruptPending)
        assert(takeInterrupt_layerCapture || (commit_output_valid_layerCapture && commitPacket_instruction_fault));
      if (commit_output_valid_layerCapture && irq_memory_commit && irq_memory_owned) begin
        if (commitPacket_load || commitPacket_store)
          assert(commitPacket_instruction_pc == irq_memory_pc && commitPacket_instruction_tag == irq_memory_tag);
        if (!(lsu_input_valid && _lsu_input_ready)) irq_memory_owned <= 0;
      end
      if (lsu_input_valid && _lsu_input_ready) begin
        assert(!irq_memory_owned || (commit_output_valid_layerCapture && irq_memory_commit));
        irq_memory_owned <= 1;
        irq_memory_pc <= lsu_input_pc;
        irq_memory_tag <= lsu_input_tag;
      end
      if (takeInterrupt_layerCapture) begin
        assert(_csr_interruptPending && !irq_memory_owned && !memoryPending && !irq_memory_commit);
        assert(!commit_output_valid_layerCapture && !formal_we && !formal_write);
        assert(redirect_0 && status_trap && !lsu_input_valid && !data_request_valid);
        assert(formal_trapPc == resumePc && formal_trapCause == csr_interruptCause_layerCapture && formal_trapValue == 0);
        assert(redirectPc == csr_trapVector_layerCapture);
      end
      if (commitValid && commitPacket_instruction_fault) assert(!takeInterrupt_layerCapture);
      if (_csr_interruptPending && !irq_memory_owned && !memoryPending && !irq_memory_commit && !(commitValid && commitPacket_instruction_fault))
        assert(takeInterrupt_layerCapture);
      if (past_valid && $past(!reset && data_request_valid && !data_request_ready)) begin
        assert(data_request_valid);
        assert($stable({{data_request_bits_address, data_request_bits_data, data_request_bits_tag,
          data_request_bits_mask, data_request_bits_size, data_request_bits_write,
          data_request_bits_fetch, data_request_bits_atomic, data_request_bits_atomicOperation, data_request_bits_scEligible}}));
      end
      if (past_valid) begin
        if ($past(reset)) assert(resumePc == 64'h{int(parameters['resetVector']):x});
        else if ($past(takeInterrupt_layerCapture)) begin
          assert(resumePc == $past(csr_trapVector_layerCapture));
          assert(!instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
        end else if ($past(commit_output_valid_layerCapture)) assert(resumePc == $past(commit_output_bits_nextPc_layerCapture));
        else assert($stable(resumePc));
      end
      cover(_csr_interruptPending && memoryPending && data_request_valid && !data_request_ready);
      cover(_csr_interruptPending && memoryPending && data_request_valid && data_request_bits_atomic);
      cover(_csr_interruptPending && irq_memory_commit && !memoryPending);
      cover(takeInterrupt_layerCapture && !instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
      cover(takeInterrupt_layerCapture && executePending);
      cover(takeInterrupt_layerCapture && $past(commit_output_valid_layerCapture && irq_memory_commit));
      cover(irq_service_age == {deadline} && takeInterrupt_layerCapture);
      cover(takeInterrupt_layerCapture && issuedValid && issuedPacket_decoded_instruction_instruction[6:0] == 7'h0f);
      cover(_csr_interruptPending && memoryPending && decodedValid && decodedPacket_instruction_instruction[6:0] == 7'h0f);
    end
  end
'''
    if dual:
        start = backend.index('      if (commit_output_valid_layerCapture && irq_memory_commit && irq_memory_owned) begin')
        end = backend.index('      if (takeInterrupt_layerCapture) begin', start)
        backend = backend[:start] + backend[end:]
        backend = backend.replace('reg irq_memory_owned = 0;', 'wire irq_memory_owned = backend_memory_owned != 0 || irq_memory_commit || extraCount != 0 || (memoryValid && (memoryPacket_load || memoryPacket_store));')
        backend = backend.replace('  reg [63:0] irq_memory_pc;\n  reg [7:0] irq_memory_tag;\n', '').replace('irq_memory_owned <= 0; ', '')
        backend = backend.replace('if (_csr_interruptPending && !memoryPending && !irq_memory_commit', 'if (_csr_interruptPending && !irq_memory_owned && !memoryPending && !irq_memory_commit')
        backend += '''  reg irq_dual_seen = 0;
  always @(posedge clock) if (reset || !_csr_interruptPending || takeInterrupt_layerCapture) irq_dual_seen <= 0;
    else if (_csr_interruptPending && backend_memory_owned == 2) irq_dual_seen <= 1;
  always @(posedge clock) if (!reset) begin
    if (memoryPending) assert(memoryCount >= 1 && (memoryPackets_0_load || memoryPackets_0_store) && !memoryPackets_0_instruction_fault);
    assert(backend_memory_owned == ({1'b0, memoryPending} + {1'b0, extraPending}));
    if (extraPending) assert(extraCount != 0 && !extraPackets_0_instruction_fault && (extraPackets_0_load || extraPackets_0_store) && !extraPackets_0_atomic && !memoryPackets_0_atomic);
    if (extraCount != 0) begin
      assert(memoryCount != 0);
      if (!memoryPackets_0_instruction_fault && !extraPackets_0_instruction_fault && (extraPackets_0_load || extraPackets_0_store)) assert(extraPending);
      assert(!extraPackets_0_atomic);
    end
    if (commitCount != 0 && (memoryPending || extraPending))
      assert(!commitPackets_0_atomic && !commitPackets_0_instruction_fault && !commitPackets_0_csrWrite);
    if (resultCount != 0 && resultPackets_0_atomic) assert(resultPackets_0_load || resultPackets_0_store);
    if (memoryCount != 0 && memoryPackets_0_atomic) assert(memoryPackets_0_load || memoryPackets_0_store);
    assert((owned || mul_owned) == (!_mulDiv_input_ready || md_out) && (!_mulDiv_output_valid || owned || mul_owned));
    if (owned) assert(cancelled ? resultCount == 0 && memoryCount == 0 && extraCount == 0 : cancelled_late ? issuedCount == 0 : issuedCount == 1 && isDiv);
    if (_csr_interruptPending) assert(!lsu_input_valid);
    if (irq_service_age != 0) assert(backend_memory_owned == 0);
    cover(_csr_interruptPending && backend_memory_owned == 2);
    cover(irq_dual_seen && irq_service_age == 2 && takeInterrupt_layerCapture);
  end
'''
    if parameters.get('enableMisaligned'):
        backend += '''  reg [2:0] irq_fragments;
  always @(posedge clock) begin
    if (reset || !irq_memory_owned) irq_fragments <= 0;
    else if (data_request_valid && data_request_ready && data_request_bits_write && !data_request_bits_atomic) irq_fragments <= irq_fragments + 1;
    if (!reset) cover(irq_fragments == 4 && irq_service_age == 2 && takeInterrupt_layerCapture);
  end
'''
    return [('InterruptCsr', csr, 'status[3]\n    &', "1'h1\n    &"),
            ('InterruptBackend', backend, 'takeInterrupt_layerCapture =\n    _csr_interruptPending & ~memoryPending', 'takeInterrupt_layerCapture =\n    _csr_interruptPending')]


def user_cases():
    csr = r'''
  reg user_past = 0;
  always @(posedge clock) begin
    user_past <= 1;
    if (!user_past) assume(reset);
    if (user_past) begin
      assert(privilege == 0 || privilege == 3);
      assert(status[12:11] == 0 || status[12:11] == 3);
      assert((status & ~64'h221888) == 0);
      if (privilege == 0) assert(!status[17]);
      assert(dataPrivilege == (status[17] ? status[12:11] : privilege));
      assert(wfiLegal == (privilege == 3 || !status[21]));
      if (privilege == 0) assert(!legal);
      if (readAddress == 12'h300 && legal) assert(readData[33:32] == 2);
      if ($past(reset)) begin
        assert(privilege == 3 && !status[3] && !status[17]);
      end else if ($past(trap)) begin
        assert(privilege == 3 && status[12:11] == $past(privilege));
        assert(!status[3] && status[7] == $past(status[3]));
        assert(status[17] == $past(status[17]) && status[21] == $past(status[21]));
      end else if ($past(mret)) begin
        assert(privilege == $past(status[12:11]) && status[12:11] == 0);
        assert(status[3] == $past(status[7]) && status[7]);
        assert(status[17] == ($past(status[12:11]) == 3 && $past(status[17])));
        assert(status[21] == $past(status[21]));
      end else begin
        assert(privilege == $past(privilege));
        if ($past(write && writeAddress == 12'h300)) begin
          assert(status[12:11] == ($past(writeData[12:11]) == 3 ? 3 : 0));
          assert(status[3] == $past(writeData[3]) && status[7] == $past(writeData[7]));
          assert(status[17] == $past(writeData[17]) && status[21] == $past(writeData[21]));
        end else assert($stable(status));
      end
      cover(privilege == 0 && !status[21]);
      cover(privilege == 0 && status[21]);
      cover(privilege == 3 && dataPrivilege == 0);
      cover($past(!reset && trap && privilege == 0) && privilege == 3);
      cover($past(!reset && mret && status[17] && status[12:11] == 3) && privilege == 3 && dataPrivilege == 0);
    end
  end
'''
    execute = r'''
  wire [4:0] u_op = input_bits_decoded_operation;
  wire u_fault = input_bits_decoded_instruction_fault;
  wire [31:0] u_word = input_bits_decoded_instruction_instruction;
  wire u_wfi = u_op == 29 && u_word == 32'h10500073;
  always @* begin
    assume(privilege == 0 || privilege == 3);
    if (u_op == 12 || u_op == 13 || u_op == 29) begin
      assert(output_bits_instruction_fault == (u_fault || u_op == 12 ||
        (u_op == 13 && privilege != 3) || (u_wfi && !wfiLegal)));
      if (u_fault) begin
        assert(output_bits_instruction_cause == input_bits_decoded_instruction_cause);
        assert(output_bits_instruction_tval == input_bits_decoded_instruction_tval);
      end else if (u_op == 12) begin
        assert(output_bits_instruction_cause == (u_word == 32'h00100073 ? 3 : privilege == 0 ? 8 : 11));
        assert(output_bits_instruction_tval == (u_word == 32'h00100073 ? input_bits_decoded_instruction_pc : 0));
      end else if ((u_op == 13 && privilege != 3) || (u_wfi && !wfiLegal)) begin
        assert(output_bits_instruction_cause == 2 && output_bits_instruction_tval == {32'd0, u_word});
      end
    end
    cover(input_valid && !u_fault && u_op == 12 && privilege == 0);
    cover(input_valid && !u_fault && u_op == 12 && u_word == 32'h00100073 && privilege == 0);
    cover(input_valid && !u_fault && u_op == 13 && privilege == 0);
    cover(input_valid && !u_fault && u_op == 13 && privilege == 3);
    cover(input_valid && !u_fault && u_wfi && !wfiLegal);
  end
'''
    return [('UserCsr', csr, 'assign privilege =', 'assign privilege = 3 |'),
            ('UserExecute', execute, 'assign output_bits_instruction_cause =', 'assign output_bits_instruction_cause = 11 |')]


def supervisor_cases(parameters):
    csr = r'''
  reg supervisor_past = 0;
  wire [63:0] delegation = trapCause[63] ? mideleg : medeleg;
  wire route_supervisor = privilege != 3 && trapCause[62:6] == 0 && delegation[trapCause[5:0]];
  wire [11:0] source_pending = {interrupts_external, 3'b0, interrupts_timer, 3'b0, interrupts_software, 3'b0} |
    {2'b0, softwarePending[2], 3'b0, softwarePending[1], 3'b0, softwarePending[0], 1'b0};
  wire [11:0] active_sources = source_pending & enables;
  wire [11:0] machine_sources = active_sources & ~mideleg[11:0];
  wire [11:0] supervisor_sources = active_sources & mideleg[11:0];
  wire machine_eligible = (privilege != 3 || status[3]) && machine_sources != 0;
  wire supervisor_eligible = (privilege == 0 || privilege == 1 && status[1]) && supervisor_sources != 0;
  wire [11:0] selected_sources = machine_eligible ? machine_sources : supervisor_sources;
  wire [63:0] selected_cause = 64'h8000000000000000 | (selected_sources[11] ? 11 : selected_sources[3] ? 3 :
    selected_sources[7] ? 7 : selected_sources[9] ? 9 : selected_sources[1] ? 1 : 5);
  always @* begin
    assume(!write || writeAddress[9:8] <= privilege);
    assume(!mret || privilege == 3);
    assume(!sret || privilege == 3 || privilege == 1 && !status[22]);
    assume(!(write && (trap || mret || sret)) && !(mret && sret) && !(trap && (mret || sret)));
    if (supervisor_past) begin
    assert(dataPrivilege == (privilege == 3 && status[17] ? status[12:11] : privilege));
    assert(wfiLegal == (privilege == 3 || privilege == 1 && !status[21]));
    assert(sretLegal == (privilege == 3 || privilege == 1 && !status[22]));
    assert(trapVector == (route_supervisor ? stvec : mtvec));
    assert(returnPc == (sret ? sepc : mepc));
    assert(interruptPending == (machine_eligible || supervisor_eligible));
    assert(wakeup == (active_sources != 0));
    if (interruptPending) assert(interruptCause == selected_cause);
    if (readAddress == 12'h100) begin
      assert(legal == (privilege >= 1));
      if (legal) assert(readData == (64'h200000000 | (status & 64'h122)));
    end
    if (readAddress == 12'h180) assert(legal == (privilege == 3 || privilege == 1 && !status[20]) && readData == 0);
    if (readAddress == 12'h300 && privilege == 3) assert(legal && readData == (64'ha00000000 | status));
    if (readAddress == 12'h104 && privilege >= 1) assert(legal && readData == (enables & mideleg));
    if (readAddress == 12'h144 && privilege >= 1) assert(legal && readData == (source_pending & mideleg));
    if (readAddress[9:8] > privilege) assert(!legal);
    end
  end
  always @(posedge clock) begin
    supervisor_past <= 1;
    if (!supervisor_past) assume(reset);
    if (supervisor_past) begin
      assert(privilege == 0 || privilege == 1 || privilege == 3);
      assert(status[12:11] == 0 || status[12:11] == 1 || status[12:11] == 3);
      assert((status & ~64'h7219aa) == 0 && (medeleg & ~64'h3ff) == 0 && (mideleg & ~64'h222) == 0);
      assert((enables & ~12'haaa) == 0 && mepc[1:0] == 0 && sepc[1:0] == 0);
      if ($past(reset)) assert(privilege == 3 && status == 0 && medeleg == 0 && mideleg == 0);
      else begin
        if ($past(trap)) begin
          if ($past(route_supervisor)) begin
            assert(privilege == 1 && status[8] == ($past(privilege) == 1));
            assert(!status[1] && status[5] == $past(status[1]));
            assert(sepc == ($past(trapPc) & ~64'd3) && scause == $past(trapCause) && stval == $past(trapValue));
            assert($stable({mepc, mcause, mtval, status[12:11], status[7], status[3]}));
          end else begin
            assert(privilege == 3 && status[12:11] == $past(privilege));
            assert(!status[3] && status[7] == $past(status[3]));
            assert(mepc == ($past(trapPc) & ~64'd3) && mcause == $past(trapCause) && mtval == $past(trapValue));
            assert($stable({sepc, scause, stval, status[8], status[5], status[1]}));
          end
        end else if ($past(mret)) begin
          assert(privilege == $past(status[12:11]) && status[12:11] == 0);
          assert(status[3] == $past(status[7]) && status[7]);
          assert(status[17] == ($past(status[12:11]) == 3 && $past(status[17])));
          assert($stable({status[8], status[5], status[1]}));
        end else if ($past(sret)) begin
          assert(privilege == ($past(status[8]) ? 1 : 0) && !status[8] && !status[17]);
          assert(status[1] == $past(status[5]) && status[5]);
          assert($stable({status[12:11], status[7], status[3]}));
        end else assert($stable(privilege));
        if ($past(write && writeAddress == 12'h304)) assert(enables == ($past(writeData) & 12'haaa));
        else if ($past(write && writeAddress == 12'h104)) assert(enables == (($past(enables) & ~$past(mideleg[11:0])) | ($past(writeData[11:0]) & $past(mideleg[11:0]))));
        else assert($stable(enables));
        if ($past(write && writeAddress == 12'h344)) assert(softwarePending == {$past(writeData[9]), $past(writeData[5]), $past(writeData[1])});
        else if ($past(write && writeAddress == 12'h144 && mideleg[1])) assert(softwarePending == {$past(softwarePending[2:1]), $past(writeData[1])});
        else assert($stable(softwarePending));
      end
      cover(privilege == 1 && dataPrivilege == 1);
      cover(privilege == 3 && dataPrivilege == 1);
      cover($past(!reset && trap && route_supervisor && privilege == 0) && privilege == 1);
      cover($past(!reset && trap && route_supervisor && privilege == 1) && privilege == 1);
      cover($past(!reset && sret && status[8]) && privilege == 1);
      cover($past(!reset && sret && !status[8]) && privilege == 0);
      cover(privilege == 0 && supervisor_eligible && !status[1]);
      cover(privilege == 3 && supervisor_sources != 0 && !supervisor_eligible);
      cover(machine_eligible && supervisor_eligible);
    end
  end
'''
    if parameters.get('virtualAddressBits') in (39, 48):
        csr = csr.replace("64'h122", "64'hc0122").replace("64'h7219aa", "64'h7e19aa").replace("64'h3ff", "64'hb3ff")
        csr = csr.replace("&& readData == 0);", "&& readData == translationState_satp);")
        csr = paging_functions(parameters) + csr
        host_ppn = (1 << (parameters['physicalAddressBits'] - 12)) - 1
        satp_mask = (15 << 60) | (((1 << parameters.get('asidBits', 0)) - 1) << 44) | host_ppn
        csr += f'''
  wire supervisor_paged_write = paged_mode(writeData[63:60]);
  always @* if (supervisor_past) begin
    assert(sfenceLegal == (privilege == 3 || privilege == 1 && !status[20]));
    assert(translationState_sum == status[18] && translationState_mxr == status[19]);
    assert(translationState_satp[59:{44 + parameters.get("asidBits", 0)}] == 0);
    assert(translationState_satp[63:60] == 0 || paged_mode(translationState_satp[63:60]));
  end
  always @(posedge clock) if (supervisor_past) begin
    if ($past(reset)) assert(translationState_satp == 0);
    else begin
      if ($past(write && writeAddress == 12'h180 && writeData[63:60] == 0)) assert(translationState_satp == 0);
      else if ($past(write && writeAddress == 12'h180 && supervisor_paged_write))
        assert(translationState_satp == ($past(writeData) & 64'h{satp_mask:x}));
      else assert($stable(translationState_satp));
      if ($past(write && (writeAddress == 12'h100 || writeAddress == 12'h300)))
        assert(status[19:18] == $past(writeData[19:18]));
      else assert($stable(status[19:18]));
    end
    cover(translationState_satp[63:60] == 8 && translationState_sum && translationState_mxr);
    cover(privilege == 1 && !sfenceLegal && readAddress == 12'h180 && !legal);
    cover($past(write && writeAddress == 12'h180 && writeData[63:60] != 0 && !supervisor_paged_write) && $stable(translationState_satp));
  end
'''
    if parameters.get('enableSsnpm') and parameters.get('virtualAddressBits') not in (39, 48):
        csr = csr.replace("64'h122", "64'h80122").replace("64'h7219aa", "64'h7a19aa")
    if parameters.get('enableSvinval') and parameters.get('virtualAddressBits') not in (39, 48):
        csr += "  always @* if (supervisor_past) assert(sfenceLegal == (privilege == 3 || privilege == 1 && !status[20]));\n"
    controls = []
    if parameters.get('virtualAddressBits') in (39, 48):
        controls += [('machineFiom', 0x30a, 'writeData[0]', 'readData[0]'),
                     ('supervisorFiom', 0x10a, 'writeData[0]', 'readData[0]')]
    if parameters.get('enableSvpbmt'):
        controls += [('pbmte', 0x30a, 'writeData[62]', 'readData[62]')]
    if parameters.get('enableSsnpm'):
        controls += [('userPointerMask', 0x10a, "writeData[33:32] == 2'b10", 'readData[33]')]
        csr += '''  always @* if (supervisor_past) begin
    assert(pointerMask == (userPointerMask && dataPrivilege == 0 && !status[19]));
    if (legal && readAddress == 12'h10a) assert(!readData[32]);
    cover(pointerMask && privilege == 3);
    cover(userPointerMask && dataPrivilege == 0 && status[19] && !pointerMask);
  end
'''
    for field, address, written, returned in controls:
        csr += f'''  always @(posedge clock) if (supervisor_past) begin
    assert({field} == (!$past(reset) && ($past(write && writeAddress == 12'h{address:x}) ?
      $past({written}) : $past({field}))));
    if (legal && readAddress == 12'h{address:x}) assert({returned} == {field});
    cover({field});
  end
'''
    if parameters.get('floatingPointBits'):
        floating_status = "{49'd0, fs, 13'd0} | (fs == 3 ? 64'h8000000000000000 : 0) | "
        csr = csr.replace("64'ha00000000 | status", "64'ha00000000 | " + floating_status + 'status')
        csr = csr.replace("64'h200000000 | (status", "64'h200000000 | " + floating_status + '(status')
    execute = r'''
  wire [4:0] s_op = input_bits_decoded_operation;
  wire s_prior_fault = input_bits_decoded_instruction_fault;
  wire s_wfi = s_op == 29 && input_bits_decoded_instruction_instruction == 32'h10500073;
  wire s_illegal = s_op == 31 && !sretLegal || s_op == 13 && privilege != 3 || s_wfi && !wfiLegal;
  always @* begin
    assume(privilege == 0 || privilege == 1 || privilege == 3);
    if (s_op == 12 || s_op == 13 || s_op == 29 || s_op == 31) begin
      assert(output_bits_instruction_fault == (s_prior_fault || s_op == 12 || s_illegal));
      if (!s_prior_fault && s_op == 12) begin
        assert(output_bits_instruction_cause == (input_bits_decoded_instruction_instruction == 32'h00100073 ? 3 : privilege == 3 ? 11 : privilege == 1 ? 9 : 8));
        assert(output_bits_instruction_tval == (input_bits_decoded_instruction_instruction == 32'h00100073 ? input_bits_decoded_instruction_pc : 0));
      end
      if (!s_prior_fault && s_illegal) assert(output_bits_instruction_cause == 2 && output_bits_instruction_tval == {32'd0, input_bits_decoded_instruction_instruction});
      assert(output_bits_sret == (s_op == 31));
    end
    cover(input_valid && !s_prior_fault && s_op == 31 && sretLegal && privilege == 1);
    cover(input_valid && !s_prior_fault && s_op == 31 && !sretLegal && privilege == 1);
    cover(input_valid && !s_prior_fault && s_op == 12 && privilege == 1);
    cover(input_valid && !s_prior_fault && s_op == 12 && input_bits_decoded_instruction_instruction == 32'h00100073 && privilege == 1);
  end
'''
    if parameters.get('virtualAddressBits') in (39, 48) or parameters.get('enableSvinval'):
        invalidation = "(input_bits_decoded_instruction_instruction & 32'hfe007fff) == 32'h12000073"
        if parameters.get('enableSvinval'):
            invalidation += " || (input_bits_decoded_instruction_instruction & 32'hfe007fff) == 32'h16000073"
        execute += '  wire s_sfence = s_op == 16 && (' + invalidation + ');\n' + r'''
  always @* begin
    assert(output_bits_sfenceVma == s_sfence);
    if (s_sfence) begin
      assert(output_bits_instruction_fault == (s_prior_fault || !sfenceLegal));
      if (!s_prior_fault && !sfenceLegal) assert(output_bits_instruction_cause == 2 &&
        output_bits_instruction_tval == {32'd0, input_bits_decoded_instruction_instruction});
    end
    cover(input_valid && s_sfence && !s_prior_fault && sfenceLegal);
    cover(input_valid && s_sfence && !s_prior_fault && !sfenceLegal);
  end
'''
    if parameters.get('enableSvinval'):
        execute += r'''
  wire s_order = s_op == 16 && (input_bits_decoded_instruction_instruction == 32'h18000073 ||
    input_bits_decoded_instruction_instruction == 32'h18100073);
  always @* if (s_order) begin
    assert(!output_bits_sfenceVma);
    assert(output_bits_instruction_fault == (s_prior_fault || privilege == 0));
    if (!s_prior_fault && privilege == 0) assert(output_bits_instruction_cause == 2 &&
      output_bits_instruction_tval == {32'd0, input_bits_decoded_instruction_instruction});
    cover(input_valid && privilege == 1 && !sfenceLegal && !s_prior_fault && !output_bits_instruction_fault);
    cover(input_valid && privilege == 0 && !s_prior_fault && output_bits_instruction_fault);
  end
'''
    if translation_banks(parameters) and (atomic_translation_entries(parameters) or any(parameters.get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries'))):
        execute += "  always @* if (s_sfence) assert(output_bits_address == input_bits_operand1 && output_bits_storeData == input_bits_operand2);\n"
    if parameters.get('floatingPointBits'):
        execute += '  always @* assume(!input_bits_decoded_floating);\n'
    fetch = r'''
  reg context_past = 0, context_owned = 0, context_cancelled = 0;
  reg [1:0] retained_fetch_mode;
  wire context_lookup = state == 0 || PIPELINED && output_valid && output_ready && !output_bits_fault;
  wire [1:0] context_mode = context_lookup ? privilege : retained_fetch_mode;
  always @(posedge clock) begin
    context_past <= 1;
    if (!context_past) assume(reset); else assume(!reset);
    if (reset) context_owned <= 0;
    else begin
      if (request_valid && request_ready) begin
        context_owned <= 1; context_cancelled <= 0;
        retained_fetch_mode <= privilege;
      end else if (state == 0) context_owned <= 0;
      if (context_owned && cancel) context_cancelled <= 1;
      if (cancel || context_cancelled) assert(!output_valid);
      if (state != 0) assert(context_owned && formal_fetch_mode == context_mode);
      if (request_valid && request_ready) assert(formal_fetch_mode == privilege);
      if (formal_fetch_request_valid) assert(formal_fetch_privileged == (context_mode != 0));
      cover(state != 0 && retained_fetch_mode == 1 && privilege == 3);
      cover(formal_fetch_request_valid && retained_fetch_mode == 1 && privilege == 3);
      cover(formal_fetch_request_valid && retained_fetch_mode == 0 && privilege == 3);
    end
  end
'''
    pipelined = bool(parameters.get('iCacheBytes'))
    fetch = fetch.replace('PIPELINED', str(int(pipelined)))
    if pipelined and parameters['issueWidth'] > 1:
        banks = 4 if not parameters.get('enableC') else 1
        if banks > 1:
            fetch = fetch.replace('&& !output_bits_fault;', f'&& !output_bits_fault && output_bits_count >= {banks} - output_bits_pc[{banks.bit_length()}:2];')
    if pipelined:
        fetch += '\n  always @(posedge clock) if (!reset) cover(state != 0 && request_valid && request_ready && retained_fetch_mode != privilege);\n'
    if parameters.get('virtualAddressBits') in (39, 48):
        fetch += '''
  reg context_translation_owned = 0;
  always @(posedge clock) if (reset) context_translation_owned <= 0;
  else begin
    assume(!translation_response_valid || context_translation_owned || (translation_request_valid && translation_request_ready));
    if (translation_request_valid && translation_request_ready) context_translation_owned <= 1;
    if (translation_response_valid && translation_response_ready) context_translation_owned <= 0;
  end
'''
    return [('SupervisorCsr', csr, 'assign trapVector = supervisorTrap_1 ? stvec : mtvec;', 'assign trapVector = mtvec;'),
            ('SupervisorExecute', execute, 'assign output_bits_instruction_cause =', 'assign output_bits_instruction_cause = 11 |'),
            ('SupervisorFetch', fetch, 'wire [1:0] formal_fetch_mode =', "wire [1:0] formal_fetch_mode = 2'd3 |")]


def paging_functions(parameters):
    wide = int(parameters['virtualAddressBits'] == 48)
    return f"""
  localparam WIDE_PAGING = 1'b{wide};
  localparam MAX_LEVEL = WIDE_PAGING ? 3 : 2;
  function paged_mode(input [3:0] mode);
    paged_mode = mode == 8 || WIDE_PAGING && mode == 9;
  endfunction
  function [1:0] root_level(input [63:0] root);
    root_level = WIDE_PAGING && root[60] ? 3 : 2;
  endfunction
  function canonical_va(input [63:0] va, root);
    canonical_va = root_level(root) == 3 ? $signed(va) >>> 47 == 0 || $signed(va) >>> 47 == -1 :
                                           $signed(va) >>> 38 == 0 || $signed(va) >>> 38 == -1;
  endfunction
"""


def translation_case(parameters):
    count = parameters.get('tlbEntries', 0)
    banks = translation_banks(parameters)
    precise = bool(banks) and (atomic_translation_entries(parameters) or any(parameters.get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries')))
    asid_bits = parameters.get('asidBits', 0)
    invalidating = ('invalidate' + (' || maintenance_valid' if precise else '')) if banks else "1'b0"
    current_asid = f'state_satp[{43+asid_bits}:44]' if asid_bits else "1'b0"

    width = parameters['virtualAddressBits']
    def vpn_matches(left, right, level, pte):
        page = f'(({left}) == ({right}))'
        if parameters.get('enableSvnapot'):
            page = f'((({pte}) >> 63) ? (({left}) >> 4) == (({right}) >> 4) : {page})'
        if width == 48:
            return f'(({level}) == 3 ? (({left}) >> 27) == (({right}) >> 27) : ({level}) == 2 ? (({left}) >> 18) == (({right}) >> 18) : ({level}) == 1 ? (({left}) >> 9) == (({right}) >> 9) : {page})'
        return f'((({left}) >> 18) == (({right}) >> 18) && (({level}) == 2 || (({left}) >> 9) == (({right}) >> 9) && (({level}) == 1 || {page})))'

    ordinary = ' || '.join(f"(walk_address >= 64'h{int(region['base']):x} && walk_address <= 64'h{int(region['base']) + int(region['size']) - 8:x})"
                          for region in parameters['memoryRegions'] if region['readable'] and not region['device'] and int(region['size']) >= 8) or "1'b0"
    permit = '_pmp_allowed' if parameters['pmpEntries'] else "1'b1"
    body = paging_functions(parameters) + f'''
  wire formal_permit = {permit};
  wire ordinary = ({ordinary}) && walk_address <= 64'h{(1 << parameters['physicalAddressBits']) - 8:x};
  wire formal_invalidate = {invalidating};
''' + r'''
  reg translation_past = 0, active, client, priority_client, translation_cancelled;
  reg bus_owned, offered, denied, done, expected_fault, expected_page_fault, completed_leaf;
  reg [63:0] virtual_address, walk_address, expected_address;
  reg [1:0] effective_privilege, walk_level;
  reg fetch_access, write_access, management_access, allow_sum, allow_mxr, allow_pbmt;
  reg [1:0] expected_pbmt;
  wire cancel_now = translation_cancelled || cancelInstruction && !client;
  wire [63:0] access_cause = fetch_access ? 1 : write_access ? 7 : 5;
  wire [63:0] page_cause = fetch_access ? 12 : write_access ? 15 : 13;
  wire [63:0] formal_pte = memory_response_bits_data;
  wire leaf_pte = formal_pte[1] || formal_pte[3];
  wire access_allowed = fetch_access ? formal_pte[3] : write_access ? formal_pte[2] : formal_pte[1] || allow_mxr && formal_pte[3];
  wire mode_allowed = effective_privilege == 0 ? formal_pte[4] : !formal_pte[4] || allow_sum && !fetch_access;
  wire bad_alignment = walk_level == 3 && formal_pte[36:10] != 0 || walk_level == 2 && formal_pte[27:10] != 0 || walk_level == 1 && formal_pte[18:10] != 0;
  wire bad_pte = !formal_pte[0] || !formal_pte[1] && formal_pte[2] || PTE_RESERVED ||
    (leaf_pte ? !access_allowed || !mode_allowed || bad_alignment || !formal_pte[6] || write_access && !formal_pte[7] :
      walk_level == 0 || formal_pte[4] || formal_pte[6] || formal_pte[7]);
  wire [63:0] page_mask = walk_level == 3 ? 64'h7fffffffff : walk_level == 2 ? 64'h3fffffff : walk_level == 1 ? 64'h1fffff : 64'hfff;
  wire [63:0] leaf_address = ({8'd0, formal_pte[53:10], 12'd0} & ~page_mask) | (virtual_address & page_mask);
  wire [63:0] next_address = ((formal_pte >> 10) & 64'hfffffffffff) * 4096 +
    ((walk_level == 3 ? (virtual_address >> 30) : walk_level == 2 ? (virtual_address >> 21) : (virtual_address >> 12)) & 511) * 8;
  wire any_response = ports_0_response_valid || ports_1_response_valid;
  wire walk_response = active && (done || denied);
'''
    bad_napot = 'formal_pte[63]'
    if parameters.get('enableSvnapot'):
        bad_napot += " && (!leaf_pte || walk_level != 0 || formal_pte[13:10] != 8)"
        body = body.replace("page_mask = walk_level", "page_mask = formal_pte[63] ? 64'hffff : walk_level")
    bad_type = 'formal_pte[62:61] != 0'
    if parameters.get('enableSvpbmt'):
        bad_type = 'formal_pte[62:61] == 3 || (formal_pte[62:61] != 0 && (!leaf_pte || !allow_pbmt))'
    body = body.replace('PTE_RESERVED', f'formal_pte[60:54] != 0 || ({bad_napot}) || ({bad_type})')
    if parameters.get('enableZicbom'):
        body = body.replace('access_allowed = fetch_access', 'access_allowed = management_access ? formal_pte[1] || formal_pte[2] || allow_mxr && formal_pte[3] : fetch_access')
        body = body.replace('write_access && !formal_pte[7]', 'write_access && !management_access && !formal_pte[7]')
    for port in range(2):
        q = f'ports_{port}_request_bits'
        choices = [(f'{prefix}_{i}', f'{valid}[{i}]') for prefix, valid, position, size, owner in sorted(banks, key=lambda b: b[4] != port)
                   if owner in (None, port) for i in range(size)]
        hit = [f"({valid} && {vpn_matches(q + f'_address[{width-1}:12]', entry + '_vpn', entry + '_level', entry + '_pte')}" +
               (f" && ({entry}_asid == {current_asid} || {entry}_pte[5])" if entry.startswith('tlb_') and asid_bits else '') + ')'
               for entry, valid in choices]
        local_count = sum(size for _, _, _, size, owner in banks if owner == port)
        cached_vpn = ''.join(f'{h} ? {entry}_vpn : ' for h, (entry, _) in zip(hit, choices)) + f"{width-12}'d0"
        cached_pte = ''.join(f'{h} ? {entry}_pte : ' for h, (entry, _) in zip(hit, choices)) + "64'd0"
        cached_level = ''.join(f'{h} ? {entry}_level : ' for h, (entry, _) in zip(hit, choices)) + "2'd0"
        p = f'formal_lookup_{port}'
        body += f'''
  reg formal_held_{port};
  reg [63:0] formal_held_address_{port}, formal_held_cause_{port};
  reg formal_held_fault_{port};
  reg [1:0] formal_held_type_{port};
  wire {p}_available = !formal_held_{port} && !(active && client == {port}) && !formal_invalidate {'&& !cancelInstruction' if port == 0 else ''};
  wire {p}_paged = {q}_privilege != 3 && state_satp[63:60] != 0;
  wire {p}_invalid = {p}_paged && (!paged_mode(state_satp[63:60]) || !canonical_va({q}_address, state_satp));
  wire {p}_hit = {' || '.join(hit) or "1'b0"};
  wire {p}_local = {' || '.join(hit[:local_count]) or "1'b0"};
  wire [{width-13}:0] {p}_vpn = {cached_vpn};
  wire [63:0] {p}_pte = {cached_pte};
  wire [1:0] {p}_level = {cached_level};
  wire [63:0] {p}_mask = {f"{p}_pte[63] ? 64'hffff : " if parameters.get('enableSvnapot') else ''}{p}_level == 3 ? 64'h7fffffffff : {p}_level == 2 ? 64'h3fffffff : {p}_level == 1 ? 64'h1fffff : 64'hfff;
  wire {p}_access = {q}_fetch ? {p}_pte[3] : {q}_write ? {p}_pte[2] : {p}_pte[1] || state_mxr && {p}_pte[3];
  wire {p}_mode = {q}_privilege == 0 ? {p}_pte[4] : !{p}_pte[4] || state_sum && !{q}_fetch;
  wire {p}_denied = !{p}_access || !{p}_mode || !{p}_pte[6] || {q}_write && !{p}_pte[7];
  wire {p}_fast = !{p}_paged || {p}_invalid || {p}_hit;
  wire {p}_fault = {p}_invalid || {p}_paged && {p}_hit && {p}_denied;
  wire [63:0] {p}_address = {p}_paged && {p}_hit && !{p}_fault ?
    (({{8'd0, {p}_pte[53:10], 12'd0}}) & ~{p}_mask) | ({q}_address & {p}_mask) : {q}_address;
  wire [63:0] {p}_cause = {p}_fault ? ({q}_fetch ? 12 : {q}_write ? 15 : 13) : 0;
  wire {p}_miss = ports_{port}_request_valid && {p}_available && !{p}_fast;
  wire {p}_response = ports_{port}_request_valid && {p}_available && {p}_fast;
'''
        if parameters.get('enableZicbom'):
            body = body.replace(f'{p}_access = {q}_fetch', f'{p}_access = {q}_management ? {p}_pte[1] || {p}_pte[2] || state_mxr && {p}_pte[3] : {q}_fetch')
            body = body.replace(f'{q}_write && !{p}_pte[7]', f'{q}_write && !{q}_management && !{p}_pte[7]')
    body += r'''
  wire data_selected = formal_lookup_1_miss && (!formal_lookup_0_miss || priority_client);
  always @(posedge clock) begin
    translation_past <= 1;
    if (!translation_past) assume(reset); else assume(!reset);
    if (reset) begin
      active <= 0; priority_client <= 0; translation_cancelled <= 0;
      bus_owned <= 0; offered <= 0; denied <= 0; done <= 0;
    end else begin
      assert(state <= 4 && active == (state != 0) && priority_client == next);
      assert(bus_owned == (state == 3));
      if (active) begin
        assert(owner == client && request_address == virtual_address && request_privilege == effective_privilege);
        assert(request_fetch == fetch_access && request_write == write_access && sum == allow_sum && mxr == allow_mxr);
        assert(killed == translation_cancelled);
        if (state != 4) begin
          assert(address == walk_address && level == walk_level && walk_level <= MAX_LEVEL && !done && !denied);
          assert(expected_address == virtual_address && !expected_fault && !expected_page_fault && !completed_leaf);
          assert(!fault && !pageFault);
        end
        if (state == 2 || state == 3) assert(offered || state == 2);
        if (state != 2) assert(offered == (state == 3));
      end
      assume(!memory_response_valid || bus_owned);
      if ($past(!reset && memory_response_valid && !memory_response_ready)) begin
        assume(memory_response_valid);
        assume($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));
      end
      assert(!memory_response_ready || bus_owned);
      if (active && !done && !offered && !bus_owned && !memory_request_valid && (!ordinary || !formal_permit)) denied <= 1;
      if (active && cancelInstruction && !client) begin
        translation_cancelled <= 1;
        if (!done && !offered && !bus_owned && !memory_request_valid) done <= 1;
      end
      if (memory_request_valid) begin
        assert(active && !done && !bus_owned);
        assert(!translation_cancelled || offered);
        assert(memory_request_bits_address == walk_address);
        assert(memory_request_bits_size == 3 && memory_request_bits_data == 0 && memory_request_bits_mask == 0 && memory_request_bits_tag == 0);
        assert(memory_request_bits_privileged && !memory_request_bits_write && !memory_request_bits_fetch && !memory_request_bits_atomic && !memory_request_bits_atomicOperation && !memory_request_bits_scEligible && !memory_request_bits_refillSize);
        if (!offered) assert($past(ordinary && formal_permit));
        offered <= 1;
        if (memory_request_ready) bus_owned <= 1;
      end
      if (memory_response_valid && memory_response_ready) begin
        assert(bus_owned && active && offered && !done);
        bus_owned <= 0; offered <= 0; denied <= 0; done <= 1;
        if (!cancel_now) begin
          if (memory_response_bits_fault || memory_response_bits_tag != 0) expected_fault <= 1;
          else if (bad_pte) begin expected_fault <= 1; expected_page_fault <= 1; end
          else if (leaf_pte) begin expected_address <= leaf_address; expected_pbmt <= formal_pte[62:61]; completed_leaf <= 1; end
          else begin walk_address <= next_address; walk_level <= walk_level - 1; done <= 0; end
        end
      end
      if (walk_response) begin
        assert(!bus_owned);
        if (!done) begin done <= 1; expected_fault <= 1; end
        if (client ? ports_1_response_ready : ports_0_response_ready) begin
          active <= 0; priority_client <= !client;
        end
      end
      if ($past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address, memory_request_bits_data, memory_request_bits_size,
          memory_request_bits_mask, memory_request_bits_tag, memory_request_bits_write, memory_request_bits_fetch,
          memory_request_bits_privileged, memory_request_bits_atomic, memory_request_bits_atomicOperation, memory_request_bits_scEligible, memory_request_bits_refillSize}));
      end
      cover(memory_request_valid && !memory_request_ready && cancelInstruction && !client);
      cover(cancel_now && bus_owned && memory_response_valid && memory_response_ready && !leaf_pte);
      cover(walk_response && expected_page_fault && write_access);
      cover(walk_response && expected_fault && !expected_page_fault);
      cover(walk_response && completed_leaf && walk_level == 0);
      cover(walk_response && completed_leaf && walk_level == 1);
      cover(walk_response && completed_leaf && walk_level == 2);
      cover(formal_lookup_0_response && formal_lookup_1_response);
      cover(bus_owned && client && formal_lookup_0_response && formal_lookup_0_hit);
      cover(bus_owned && !client && formal_lookup_1_response && formal_lookup_1_hit);
    end
'''
    for port in range(2):
        if not any(owner in (None, port) for _, _, _, _, owner in banks):
            body = body.replace(f'formal_lookup_{port}_response && formal_lookup_{port}_hit);', f'formal_lookup_{port}_response);')
    for port in range(2):
        p, q, response = f'formal_lookup_{port}', f'ports_{port}_request_bits', f'ports_{port}_response_bits'
        body += f'''
    if (!reset && ports_{port}_request_valid && ports_{port}_request_ready && !{p}_fast) begin
      assert(!active);
      active <= 1; client <= {port}; translation_cancelled <= 0; offered <= 0; denied <= 0;
      bus_owned <= 0; expected_fault <= 0; expected_page_fault <= 0; completed_leaf <= 0; done <= 0;
      virtual_address <= {q}_address;
      effective_privilege <= {q}_privilege;
      fetch_access <= {q}_fetch; write_access <= {q}_write;
      management_access <= {q + '_management' if parameters.get('enableZicbom') else "1'b0"};
      allow_sum <= state_sum; allow_mxr <= state_mxr; walk_level <= root_level(state_satp);
      allow_pbmt <= {"state_pbmte" if parameters.get('enableSvpbmt') else "1'b0"}; expected_pbmt <= 0;
      expected_address <= {q}_address;
      walk_address <= (state_satp & 64'hfffffffffff) * 4096 + (({q}_address >> (root_level(state_satp) == 3 ? 39 : 30)) & 511) * 8;
    end
    if (reset) formal_held_{port} <= 0;
    else begin
      assert(ports_{port}_request_ready == ({p}_available && ({p}_fast || !active && data_selected == {port})));
      assert(ports_{port}_response_valid == (formal_held_{port} || walk_response && client == {port} || {p}_response));
      assert(!(formal_held_{port} && active && client == {port}));
      if ({p}_response) begin
        assert(ports_{port}_request_ready);
        if (!ports_{port}_response_ready) begin
          formal_held_{port} <= 1;
          formal_held_address_{port} <= {p}_address; formal_held_fault_{port} <= {p}_fault; formal_held_cause_{port} <= {p}_cause;
          formal_held_type_{port} <= {p}_paged && {p}_hit && !{p}_fault ? {p}_pte[62:61] : 0;
        end
      end
      if (formal_held_{port} && ports_{port}_response_ready) formal_held_{port} <= 0;
      if (ports_{port}_response_valid) begin
        if (formal_held_{port}) begin
          assert({response}_address == formal_held_address_{port} && {response}_fault == formal_held_fault_{port} && {response}_cause == formal_held_cause_{port});
        end else if (active && client == {port}) begin
          assert({response}_address == expected_address && {response}_fault == (expected_fault || !done));
          assert({response}_cause == ((expected_fault || !done) ? (expected_page_fault ? page_cause : access_cause) : 0));
        end else begin
          assert({p}_response && {response}_address == {p}_address && {response}_fault == {p}_fault && {response}_cause == {p}_cause);
        end
      end
      if ($past(!reset && ports_{port}_response_valid && !ports_{port}_response_ready)) begin
        assert(ports_{port}_response_valid);
        assert($stable({{{response}_address, {response}_fault, {response}_cause}}));
      end
      cover(formal_held_{port} {'&& formal_invalidate' if count else ''} && ports_{port}_response_ready);
    end
'''
        if parameters.get('enableSvpbmt'):
            body += f'''    if (!reset && translation_past) begin
      if (active) assert(pbmte == allow_pbmt && pbmt == expected_pbmt);
      if (memory_request_valid) assert(memory_request_bits_pbmt == 0);
      if (ports_{port}_response_valid) assert({response}_pbmt ==
        (formal_held_{port} ? formal_held_type_{port} : active && client == {port} ?
        ((expected_fault || !done) ? 0 : expected_pbmt) : ({p}_paged && {p}_hit && !{p}_fault ? {p}_pte[62:61] : 0)));
    end
'''
    body += '  end\n'
    if parameters.get('enableZicbom'):
        body += '  always @(posedge clock) if (!reset && translation_past && active) assert(request_management == management_access);\n'
    if atomic_translation_entries(parameters):
        body += '''\n  reg atomic_access;
  always @(posedge clock) begin
    if (!reset && (ports_0_request_valid && ports_0_request_ready && !formal_lookup_0_fast || ports_1_request_valid && ports_1_request_ready && !formal_lookup_1_fast))
      atomic_access <= data_selected ? ports_1_request_bits_atomic : ports_0_request_bits_atomic;
    if (translation_past && !reset && active) assert(request_atomic == atomic_access);
  end\n'''
    if banks:
        body += f'''
  reg cache_refill_allowed = 0, cache_global;
  reg [{max(asid_bits, 1)-1}:0] cache_asid;
  wire cache_leaf = bus_owned && memory_response_valid && memory_response_ready && !cancel_now &&
    !memory_response_bits_fault && memory_response_bits_tag == 0 && !bad_pte && leaf_pte;
  wire cache_fill = cache_leaf && cache_refill_allowed && !formal_invalidate;
  wire [63:0] cache_pte = formal_pte | {("(cache_global ? 64'd32 : 64'd0)" if precise else "64'd0")};
  always @(posedge clock) begin
    if (reset || formal_invalidate) cache_refill_allowed <= 0;
    else if (ports_0_request_valid && ports_0_request_ready && !formal_lookup_0_fast ||
             ports_1_request_valid && ports_1_request_ready && !formal_lookup_1_fast) cache_refill_allowed <= 1;
    if (ports_0_request_valid && ports_0_request_ready && !formal_lookup_0_fast ||
        ports_1_request_valid && ports_1_request_ready && !formal_lookup_1_fast) begin
      cache_asid <= {current_asid}; cache_global <= 0;
    end
    if (bus_owned && memory_response_valid && memory_response_ready && !cancel_now &&
        !memory_response_bits_fault && memory_response_bits_tag == 0 && !bad_pte && !leaf_pte)
      cache_global <= cache_global || formal_pte[5];
    if (translation_past && !reset) begin
      assert(refillAllowed == cache_refill_allowed);
      {('if (active) assert(walkAsid == cache_asid);' if count and asid_bits else '')}
      {('if (active) assert(globalMapping == cache_global);' if precise else '')}
      cover(cache_leaf && cache_refill_allowed && formal_invalidate);
      cover(walk_response && !cache_refill_allowed && !fault);
    end
  end
'''
        for prefix, valid, position, size, owner in banks:
            name = 'cache_' + prefix
            promote = (f'ports_{owner}_request_valid && ports_{owner}_request_ready && formal_lookup_{owner}_hit && '
                       f'!formal_lookup_{owner}_local && formal_lookup_{owner}_paged && !formal_lookup_{owner}_fault') if owner is not None else "1'b0"
            allocate = 'cache_fill' + (f' && client == {owner}' if owner is not None else '')
            if prefix == 'atomicTlb':
                promote = f'({promote}) && ports_1_request_bits_atomic'
                allocate += ' && atomic_access'
            body += f'''
  wire {name}_promote = {promote};
  wire {name}_allocate = ({allocate}) || {name}_promote;
  wire {name}_update = {name}_allocate;
  wire [{width-13}:0] {name}_vpn = {name}_promote ? formal_lookup_{owner or 0}_vpn : virtual_address[{width-1}:12];
  wire [63:0] {name}_pte = {name}_promote ? formal_lookup_{owner or 0}_pte : cache_pte;
  wire [1:0] {name}_level = {name}_promote ? formal_lookup_{owner or 0}_level : walk_level;
  always @(posedge clock) if (translation_past) begin
    if ($past(reset || invalidate)) assert({valid} == 0{(' && ' + position + ' == 0') if position else ''});
    else begin
'''
            if position:
                body += f'      if ($past({name}_allocate)) assert({position} == ($past({position}) + 1) % {size});\n      else assert($stable({position}));\n'
            for i in range(size):
                entry = f'{prefix}_{i}'
                space = f'({entry}_asid == cache_asid || {entry}_pte[5] || {name}_pte[5]) && ' if owner is None and asid_bits else ''
                overlap = f'({space}({vpn_matches(entry + "_vpn", name + "_vpn", entry + "_level", entry + "_pte")} || {vpn_matches(entry + "_vpn", name + "_vpn", name + "_level", name + "_pte")}))'
                selected = f'({name}_allocate' + (f' && {position} == {i}' if position else '') + ')'
                discard = "1'b0"
                if precise:
                    identity = f'{entry}_asid' if owner is None and asid_bits else current_asid
                    scope = f'(!maintenance_addressValid || canonical_va(maintenance_address, state_satp) && {vpn_matches(f"maintenance_address[{width-1}:12]", entry + "_vpn", entry + "_level", entry + "_pte")}) && (!maintenance_asidValid || !{entry}_pte[5] && {identity} == maintenance_asid)'
                    discard = f'maintenance_valid && (maintenance_fence ? ({scope}) : {int(owner is not None)})'
                body += f'''
      if ($past({discard})) assert(!{valid}[{i}]);
      else assert({valid}[{i}] == $past({name}_update ? ({selected} || {valid}[{i}] && !{overlap}) : {valid}[{i}]));
      if ($past({selected})) begin
        assert({entry}_vpn == $past({name}_vpn) && {entry}_pte == $past({name}_pte) && {entry}_level == $past({name}_level));
        {('assert(' + entry + '_asid == $past(cache_asid));' if owner is None and asid_bits else '')}
      end else assert($stable({{{entry}_vpn, {entry}_pte, {entry}_level{(', ' + entry + '_asid') if owner is None and asid_bits else ''}}}));
'''
            body += '    end\n  end\n'
            if owner is not None and count:
                body += f'  always @(posedge clock) if (translation_past && !reset) cover(cache_fill && memory_response_bits_last && client != {owner} && {name}_promote && formal_lookup_{owner}_pte != cache_pte);\n'
            if prefix == 'atomicTlb':
                body += '''  always @(posedge clock) if (translation_past && !reset) begin
    cover(cache_fill && client && atomic_access && !atomicValid);
    cover(atomicValid && cache_fill && client && !atomic_access);
    cover(atomicValid && cache_fill && !client);
  end
'''
            for i in range(size):
                entry = f'{prefix}_{i}'
                body += f'''
  always @* if (translation_past && {valid}[{i}]) begin
    assert({entry}_level <= MAX_LEVEL && {entry}_pte[60:54] == 0 && {entry}_pte[0] && {entry}_pte[6]);
    assert({entry}_pte[62:61] {'!= 3' if parameters.get('enableSvpbmt') else '== 0'});
    assert({f'!{entry}_pte[63] || ({entry}_level == 0 && {entry}_pte[13:10] == 8)' if parameters.get('enableSvnapot') else f'!{entry}_pte[63]'});
    assert(({entry}_pte[1] || {entry}_pte[3]) && ({entry}_pte[1] || !{entry}_pte[2]));
    assert({entry}_level != 3 || {entry}_pte[36:10] == 0);
    assert({entry}_level != 2 || {entry}_pte[27:10] == 0);
    assert({entry}_level != 1 || {entry}_pte[18:10] == 0);
  end
'''
    if width == 48:
        body += "  always @(posedge clock) if (translation_past && !reset) cover(walk_response && completed_leaf && walk_level == 3);\n"
    return ('Translation', body, 'assign memory_request_bits_size = 3\'h3;', "assign memory_request_bits_size = 3'h2;")


def hypervisor_translation_partitioned(parameters):
    banks = translation_banks(parameters)
    return bool(banks) and (any(b[4] is not None for b in banks) or any(parameters.get(k) for k in ('enableSvpbmt','enableSvnapot','enableZicbom')))


def hypervisor_translation_shape(source):
    checks = re.findall(r'  always @\* if \(translation_past && [^)]+\)\n\s*assert\([^;]+;', source)
    assert checks and all('_gLevel <= MAX_LEVEL' in check for check in checks)
    local = """  always @(posedge clock) if (translation_past && !reset) begin
    assert(state <= 4);
    if (state != 0) begin
      assert(level <= MAX_LEVEL && walkPhase <= 2);
      if (walkPhase != 0) assert(vsLevel <= MAX_LEVEL);
      if (walkPhase == 0) assert(walkVsPaged);
      if (walkPhase == 2 && walkVsPaged) assert(hc_valid_leaf(vsLeaf, vsLevel));
    end
  end
"""
    return checks, local

def hypervisor_translation_shaped(parameters):
    return bool(parameters.get('iTlbEntries') or parameters.get('dTlbEntries'))


def hypervisor_translation_state_split(parameters):
    return max(parameters.get('iTlbEntries', 0), parameters.get('dTlbEntries', 0)) == 4


def hypervisor_translation_control(source, mode):
    def partition(match):
        statement = match[0]
        if statement == 'assert(1);': return ';'
        response = bool(re.search(r'\bh[01]_packet\b', statement) or statement.startswith('assert(memory_request_valid && $stable({'))
        if mode == 'prove-state': return ';' if response else statement
        return statement if response else statement.replace('assert(', 'assume(', 1)
    return re.sub(r'\bassert\([^;]+;', partition, source)


def hypervisor_translation_cache(parameters):
    banks = translation_banks(parameters)
    private = any(owner is not None for _, _, _, _, owner in banks)
    asid = parameters.get('asidBits', 0)
    precise = bool(asid or atomic_translation_entries(parameters) or any(parameters.get(k) for k in ('iTlbEntries', 'dTlbEntries')))
    fields = dict(vpn=52, pte=64, level=2, guest=1, vsPaged=1, gPaged=1, gPte=64, gLevel=2, ignore=4)
    if asid: fields['asid'] = asid

    def match(entry, va):
        return f'hc_match({entry}_vpn, {entry}_pte, {entry}_gPte, {entry}_level, {entry}_gLevel, {entry}_vsPaged, {entry}_gPaged, {va})'

    declarations = f'''
  wire hc_maintenance = invalidate {'|| maintenance_valid' if precise else ''};
  reg hc_refill = 0, hc_vs, hc_atomic;
  reg [63:0] hc_leaf;
  {'reg hc_global = 0;' if precise else "wire hc_global = 1'b0;"}
  {f'reg [{asid-1}:0] hc_asid;' if asid else ''}
''' + r'''
  function [63:0] hc_mask(input [1:0] page_level);
    hc_mask = page_level == 3 ? 64'h7fffffffff : page_level == 2 ? 64'h3fffffff : page_level == 1 ? 64'h1fffff : 64'hfff;
  endfunction
  function [63:0] hc_map(input [63:0] pte_value, input [1:0] page_level, input [63:0] va_value);
    hc_map = ((pte_value[53:10] * 64'd4096) & ~hc_mask(page_level)) | (va_value & hc_mask(page_level));
  endfunction
  function hc_same_page(input [63:0] left, right, input [1:0] page_level);
    hc_same_page = (left & ~hc_mask(page_level)) == (right & ~hc_mask(page_level));
  endfunction
  function hc_match(input [51:0] key, input [63:0] vs_pte, g_pte,
      input [1:0] vs_level, g_level, input vs_paged, g_paged, input [63:0] va_value);
    hc_match = (!vs_paged || hc_same_page({key, 12'd0}, va_value, vs_level)) &&
      (!g_paged || hc_same_page(vs_paged ? hc_map(vs_pte, vs_level, {key, 12'd0}) : {key, 12'd0},
        vs_paged ? hc_map(vs_pte, vs_level, va_value) : va_value, g_level));
  endfunction
  function hc_denied(input [63:0] pte_value, input [1:0] access_mode,
      input fetching, writing, executing, access_sum, access_mxr);
    hc_denied = !(executing ? pte_value[3] : fetching ? pte_value[3] : writing ? pte_value[2] :
      pte_value[1] || access_mxr && pte_value[3]) ||
      !(access_mode == 0 ? pte_value[4] : !pte_value[4] || access_sum && !fetching) ||
      !pte_value[6] || writing && !pte_value[7];
  endfunction
'''
    if parameters.get('enableSvnapot'):
        declarations = declarations.replace('hc_mask(input [1:0] page_level)', 'hc_mask(input [1:0] page_level, input napot)')
        declarations = declarations.replace('hc_mask = page_level', "hc_mask = napot ? 64'hffff : page_level")
        declarations = declarations.replace('hc_mask(page_level)', 'hc_mask(page_level, pte_value[63])')
        declarations = declarations.replace('right, input [1:0] page_level)', 'right, input [1:0] page_level, input [63:0] pte_value)')
        declarations = declarations.replace('va_value, vs_level)', 'va_value, vs_level, vs_pte)').replace('va_value, g_level)', 'va_value, g_level, g_pte)')
        declarations = re.sub(r'hc_same_page = [^;]+;', "hc_same_page = ((left ^ right) >> (page_level == 3 ? 39 : page_level == 2 ? 30 : page_level == 1 ? 21 : pte_value[63] ? 16 : 12)) == 0;", declarations)
    if parameters.get('enableZicbom'):
        declarations = declarations.replace('executing, access_sum', 'executing, managing, access_sum')
        declarations = declarations.replace('pte_value[3] : fetching', 'pte_value[3] : managing ? pte_value[1] || pte_value[2] || access_mxr && pte_value[3] : fetching')
        declarations = declarations.replace('writing && !pte_value[7]', 'writing && !managing && !pte_value[7]')
    napot_bit = "(page_level != 2'd0 || pte_value[63] ? 1'b1 : 1'b0)" if parameters.get('enableSvnapot') else "(page_level != 2'd0 ? 1'b1 : 1'b0)"
    declarations += f'''
  function [3:0] hc_page_mask(input [1:0] page_level, input [63:0] pte_value);
    hc_page_mask = {{(page_level == 2'd3 ? 1'b1 : 1'b0), page_level[1], (page_level != 2'd0 ? 1'b1 : 1'b0), {napot_bit}}};
  endfunction
  function [3:0] hc_entry_ignore(input vs_paged, input [1:0] vs_level, input [63:0] vs_pte,
      input g_paged, input [1:0] g_level, input [63:0] g_pte);
    hc_entry_ignore = (vs_paged ? hc_page_mask(vs_level, vs_pte) : 4'hf) &
      (g_paged ? hc_page_mask(g_level, g_pte) : 4'hf);
  endfunction
'''
    if private:
        declarations += r'''
  function hc_valid_leaf(input [63:0] pte_value, input [1:0] page_level);
    hc_valid_leaf = page_level <= MAX_LEVEL && pte_value[63:54] == 0 && pte_value[0] && pte_value[6] &&
      (pte_value[1] || pte_value[3]) && (pte_value[1] || !pte_value[2]) &&
      (page_level != 3 || pte_value[36:10] == 0) && (page_level != 2 || pte_value[27:10] == 0) && (page_level != 1 || pte_value[18:10] == 0);
  endfunction
'''
        if parameters.get('enableSvpbmt') or parameters.get('enableSvnapot'):
            valid_napot = '!pte_value[63] || page_level == 0 && pte_value[13:10] == 8' if parameters.get('enableSvnapot') else '!pte_value[63]'
            declarations = declarations.replace('pte_value[63:54] == 0', f"pte_value[60:54] == 0 && ({valid_napot}) && pte_value[62:61] {'!= 3' if parameters.get('enableSvpbmt') else '== 0'}")
    lookups, captures = [], []
    for port in range(2):
        p, q = f'hc{port}', f'ports_{port}_request_bits'
        choices = [(f'{prefix}_{i}', valid if size == 1 else f'{valid}[{i}]', owner) for prefix, valid, _, size, owner in sorted(banks, key=lambda b: b[4] != port)
                   if owner in (None, port) for i in range(size)]
        hits = [f'({valid} && {entry}_guest == {q}_virtualMode && {entry}_vsPaged == h{port}_vs && {entry}_gPaged == h{port}_g && '
                f'{match(entry, q + "_address")}' + (f' && ({entry}_asid == h{port}_root[{43+asid}:44] || {entry}_pte[5])' if asid else '') + ')'
                for entry, valid, _ in choices]
        lookup = f"  wire {p}_hit = {' || '.join(hits) or '0'};\n"
        lookup += f"  wire {p}_local = {' || '.join(hit for hit, (_, _, owner) in zip(hits, choices) if owner is not None) or '0'};\n"
        for field, width in fields.items():
            selected = ''.join(f'{hit} ? {entry}_{field} : ' for hit, (entry, _, _) in zip(hits, choices)) + f"{width}'d0"
            lookup += f'  wire [{width-1}:0] {p}_{field} = {selected};\n'
        lookup += f'''
  wire {p}_vs_denied = h{port}_vs && {p}_hit && hc_denied({p}_pte, {q}_privilege, {q}_fetch, {q}_write, {q}_executeRead,
    {q}_virtualMode ? state_vsSum : state_sum, state_mxr || {q}_virtualMode && state_vsMxr);
  wire {p}_g_denied = h{port}_g && {p}_hit && hc_denied({p}_gPte, 2'd0, {q}_fetch, {q}_write, {q}_executeRead, 1'b0, state_mxr);
  wire {p}_fault = h{port}_vs_bad || h{port}_g_bad || {p}_vs_denied || {p}_g_denied;
  wire {p}_guest_fault = !h{port}_vs_bad && !{p}_vs_denied && (h{port}_g_bad || {p}_g_denied);
  wire [63:0] {p}_gpa = h{port}_vs ? hc_map({p}_pte, {p}_level, {q}_address) : {q}_address;
  wire [63:0] {p}_address = {p}_hit && !{p}_fault ? (h{port}_g ? hc_map({p}_gPte, {p}_gLevel, {p}_gpa) : {p}_gpa) : {q}_address;
  wire [63:0] {p}_cause = !{p}_fault ? 0 : {p}_guest_fault ? ({q}_fetch ? 20 : {q}_write ? 23 : 21) : ({q}_fetch ? 12 : {q}_write ? 15 : 13);
  wire [61:0] {p}_guest_value = {p}_guest_fault ? {p}_gpa[63:2] : 62'd0;
  wire {p}_promote = ports_{port}_request_valid && ports_{port}_request_ready && (h{port}_vs || h{port}_g) && {p}_hit && !{p}_fault && !{p}_local;
'''
        if parameters.get('enableZicbom'):
            lookup = lookup.replace(f'{q}_executeRead,', f'{q}_executeRead, {q}_management,')
        if parameters.get('enableSvpbmt'):
            lookup += f"  wire [1:0] {p}_type = {p}_hit && !{p}_fault ? (h{port}_vs && {p}_pte[62:61]!=0 ? {p}_pte[62:61] : h{port}_g ? {p}_gPte[62:61] : 2'd0) : 2'd0;\n"
        lookups.append(lookup)
        captures.append(f'''        hc_vs <= h{port}_vs; hc_atomic <= {q}_atomic;
        {f'hc_asid <= h{port}_root[{43+asid}:44];' if asid else ''}
''')
    hit_covers = '\n      '.join(f'cover(hc{port}_hit && ports_{port}_request_valid && ports_{port}_request_bits_virtualMode && !hc{port}_fault);'
                                for port in range(2) if any(owner in (None, port) for _, _, _, _, owner in banks))
    checks = f'''
  wire hc_complete_leaf = h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && !h_implicit &&
    (h_g_stage || !h_virtual || h_guest_root[63:60] == 0);
  wire hc_fill = hc_complete_leaf && hc_refill && !hc_maintenance;
  always @(posedge clock) begin
    if (reset || hc_maintenance) hc_refill <= 0; else if (h_admit) hc_refill <= 1;
    if (h_admit) hc_leaf <= 0;
    else if (h_enter_guest && h_leaf) hc_leaf <= h_pte | (hc_global ? 64'd32 : 64'd0);
    {'''if (reset || h_admit) hc_global <= 0;
    else if (h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && !h_leaf && !h_g_stage) hc_global <= hc_global || h_pte[5];''' if precise else ''}
    if (translation_past && !reset) begin
      assert(refillAllowed == hc_refill);
      if (active) begin
        assert(walkVsPaged == hc_vs && vsLeaf == hc_leaf);
        {'assert(walkAsid == hc_asid);' if asid else ''}
        {'assert(globalMapping == hc_global);' if precise else ''}
        {'assert(request_atomic == hc_atomic);' if atomic_translation_entries(parameters) else ''}
      end
      cover(hc_complete_leaf && hc_maintenance);
      cover(hc_complete_leaf && !hc_refill && !hc_maintenance);
      {hit_covers}
    end
  end
'''
    fill = dict(vpn='h_va[63:12]', pte="(h_g_stage ? hc_leaf : h_pte | (hc_global ? 64'd32 : 64'd0))",
                level='(h_g_stage ? vsLevel : level)', guest='h_virtual', vsPaged='hc_vs',
                gPaged="(h_virtual && h_guest_root[63:60] != 0)", gPte="(h_g_stage ? h_pte : 64'd0)", gLevel='level', asid='hc_asid')
    fill['ignore'] = f"hc_entry_ignore({fill['vsPaged']}, {fill['level']}, {fill['pte']}, {fill['gPaged']}, {fill['gLevel']}, {fill['gPte']})"
    if private:
        checks += r'''
  always @(posedge clock) if (translation_past && !reset && active && h_g_stage) begin
    assert(vsLevel == h_vs_level);
    if (walkPhase == 2 && hc_vs) assert(hc_valid_leaf(hc_leaf, vsLevel));
  end
  always @(posedge clock) if (translation_past && !reset && active) begin
    assert(h_g_stage || hc_vs);
    if (h_g_stage) assert(h_virtual && h_guest_root[63:60] != 0);
    if (h_implicit) assert(hc_vs);
  end
'''
    for prefix, valid, position, size, owner in banks:
        p = 'hc_' + prefix
        promote = f'hc{owner}_promote' if owner is not None else "1'b0"
        allocate = 'hc_fill' + (f' && client == {owner}' if owner is not None else '')
        if prefix == 'atomicTlb':
            promote += ' && ports_1_request_bits_atomic'
            allocate += ' && hc_atomic'
        checks += f'  wire {p}_promote = {promote};\n  wire {p}_allocate = ({allocate}) || {p}_promote;\n'
        for field, width in fields.items():
            checks += f'  wire [{width-1}:0] {p}_{field} = {p}_promote ? hc{owner or 0}_{field} : {fill[field]};\n'
        checks += '  always @(posedge clock) if (translation_past) begin\n'
        checks += f"    if ($past(reset || invalidate)) assert({valid} == 0{(' && ' + position + ' == 0') if position else ''});\n    else begin\n"
        if position:
            checks += f'      if ($past({p}_allocate)) assert({position} == ($past({position}) + 1) % {size}); else assert($stable({position}));\n'
        for i in range(size):
            entry = f'{prefix}_{i}'
            valid_bit = valid if size == 1 else f'{valid}[{i}]'
            same_space = f'{entry}_guest == {p}_guest' + (f' && ({entry}_asid == {p}_asid || {entry}_pte[5] || {p}_pte[5])' if asid else '')
            candidate_va, entry_va = f"{{{p}_vpn, 12'd0}}", f"{{{entry}_vpn, 12'd0}}"
            overlap = f'({same_space} && ({match(entry, candidate_va)} || {match(p, entry_va)}))'
            selected = f'({p}_allocate' + (f' && {position} == {i}' if position else '') + ')'
            discard = "1'b0"
            if precise:
                entry_canonical = f"({entry}_guest ? (paged_mode(state_vsatp[63:60]) ? canonical_va(maintenance_address, state_vsatp) : !h_bad_guest(state_hgatp, maintenance_address)) : canonical_va(maintenance_address, state_satp))"
                vs_same = f"hc_same_page({{{entry}_vpn, 12'd0}}, maintenance_address, {entry}_level{', '+entry+'_pte' if parameters.get('enableSvnapot') else ''})"
                g_same = f"hc_same_page({{{entry}_vpn, 12'd0}}, maintenance_address, {entry}_gLevel{', '+entry+'_gPte' if parameters.get('enableSvnapot') else ''})"
                scope = f"(!maintenance_addressValid || {entry_canonical} && ({entry}_vsPaged ? {vs_same} : {g_same}))"
                scope += f' && (!maintenance_asidValid || !{entry}_pte[5] && ' + (f'{entry}_asid' if asid else "1'b0") + ' == maintenance_asid)'
                discard = f'maintenance_valid && (maintenance_fence ? ({scope}) : {int(owner is not None)})'
            stored = '{' + ', '.join(f'{entry}_{field}' for field in fields) + '}'
            candidate = '{' + ', '.join(f'{p}_{field}' for field in fields) + '}'
            checks += f'''      if ($past({discard})) assert(!{valid_bit});
      else assert({valid_bit} == $past({p}_allocate ? ({selected} || {valid_bit} && !{overlap}) : {valid_bit}));
      if ($past({selected})) assert({stored} == $past({candidate})); else assert($stable({stored}));
'''
        checks += '    end\n  end\n'
        if private:
            for i in range(size):
                entry = f'{prefix}_{i}'
                bit = valid if size == 1 else f'{valid}[{i}]'
                checks += f'''  always @* if (translation_past && {bit})
    assert({entry}_level <= MAX_LEVEL && {entry}_gLevel <= MAX_LEVEL && ({entry}_vsPaged || {entry}_gPaged) &&
      (!{entry}_gPaged || {entry}_guest) && (!{entry}_vsPaged || hc_valid_leaf({entry}_pte, {entry}_level)) &&
      (!{entry}_gPaged || hc_valid_leaf({entry}_gPte, {entry}_gLevel) && {entry}_gPte[4]) &&
      {entry}_ignore == hc_entry_ignore({entry}_vsPaged, {entry}_level, {entry}_pte, {entry}_gPaged, {entry}_gLevel, {entry}_gPte));
'''
        else:
            for i in range(size):
                entry = f'{prefix}_{i}'
                bit = valid if size == 1 else f'{valid}[{i}]'
                checks += f'''  always @* if (translation_past && {bit})
    assert(({entry}_vsPaged || {entry}_gPaged) &&
      {entry}_ignore == hc_entry_ignore({entry}_vsPaged, {entry}_level, {entry}_pte, {entry}_gPaged, {entry}_gLevel, {entry}_gPte));
'''
        if owner is not None and any(bank[4] is None for bank in banks):
            checks += f'''  always @(posedge clock) if (translation_past && !reset)
    cover({p}_promote && hc_fill && client != {owner});
'''
    return dict(declarations=declarations, lookups=lookups, captures=captures, checks=checks)


def hypervisor_translation_attributes(parameters, body):
    reserved = 'h_pte[63]'
    if parameters.get('enableSvnapot'):
        reserved += ' && (!h_leaf || level != 0 || h_pte[13:10] != 8)'
        body = body.replace('h_mask = level', "h_mask = h_pte[63] ? 64'hffff : level")
        body += '''  always @(posedge clock) if (translation_past && !reset) begin
    cover(h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && h_pte[63] && !h_g_stage);
    cover(h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && h_pte[63] && h_g_stage);
  end
'''
    memory_type = 'h_pte[62:61] != 0'
    if parameters.get('enableSvpbmt'):
        memory_type = 'h_pte[62:61] == 3 || h_pte[62:61] != 0 && (!h_leaf || !(h_g_stage ? h_allow_g : h_allow_vs))'
    body = body.replace('h_pte[63:54] != 0', f'h_pte[60:54] != 0 || ({reserved}) || ({memory_type})')
    if parameters.get('enableZicbom'):
        body = '  reg h_management;\n' + body
        body = body.replace('h_read_x ? h_pte[3] : h_fetch_pte', 'h_read_x ? h_pte[3] : h_management && !h_implicit ? h_readable || h_pte[2] : h_fetch_pte')
        body = body.replace('h_write_pte && !h_pte[7]', 'h_write_pte && !h_management && !h_pte[7]')
        body = body.replace('request_executeRead}', 'request_executeRead, request_management}').replace('h_execute}', 'h_execute, h_management}')
        for port in range(2):
            body = body.replace(f'h_va <= ports_{port}_request_bits_address;', f'h_management <= ports_{port}_request_bits_management; h_va <= ports_{port}_request_bits_address;')
        body += '''  always @(posedge clock) if (translation_past && !reset)
    cover(h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && h_management && !h_implicit && h_write && h_pte[1] && !h_pte[2] && !h_pte[7]);
'''
    if parameters.get('enableSvpbmt'):
        body = '''  reg h_allow_vs, h_allow_g;
  reg [1:0] h_vs_type, h_final_type, h_table_type;
''' + body
        body = body.replace('wire h_ordinary = ', 'wire h_ordinary = h_table_type != 2 && ')
        body = body.replace('wire [191:0]', 'wire [193:0]').replace('reg [191:0]', 'reg [193:0]')
        body = body.replace('h_walk_packet = {h_guest_value', "h_walk_packet = {(fault ? 2'd0 : h_cancel ? pbmt : h_final_type), h_guest_value")
        body = body.replace('memory_request_bits_cacheOperation}));', 'memory_request_bits_cacheOperation, memory_request_bits_pbmt}));')
        for port in range(2):
            body = body.replace(f'h{port}_packet = {{ports_', f'h{port}_packet = {{ports_{port}_response_bits_pbmt, ports_')
            expected = f'hc{port}_type' if translation_banks(parameters) else "2'd0"
            body = body.replace(f'h{port}_fast_packet = {{h{port}_fast_guest', f'h{port}_fast_packet = {{{expected}, h{port}_fast_guest')
        body += '''  always @(posedge clock) if (!reset) begin
    if (h_reply && !h_cancel && !h_bus_fault && !h_bad_pte) begin
      if (h_leaf) begin
        if (!h_g_stage) h_vs_type <= h_pte[62:61];
        if ((!h_g_stage && !h_enter_guest) || (h_g_stage && !h_implicit))
          h_final_type <= h_g_stage && h_vs_type != 0 ? h_vs_type : h_pte[62:61];
        if (h_implicit) h_table_type <= h_pte[62:61];
      end else h_table_type <= 0;
    end
    if (h_enter_guest) h_table_type <= 0;
'''
        for port in range(2):
            body += f'''    if (h{port}_admit) begin
      h_allow_vs <= ports_{port}_request_bits_virtualMode ? state_vsPbmte : state_pbmte;
      h_allow_g <= state_pbmte; h_vs_type <= 0; h_final_type <= 0; h_table_type <= 0;
    end
'''
        body += '''    if (translation_past && active) begin
      assert(pbmte == h_allow_vs && guestPbmte == h_allow_g && pageTablePbmt == h_table_type);
      if (h_g_stage) assert(h_table_type == 0);
      if (walkPhase == 2 && state != 4) assert(pbmt == h_vs_type);
    end
    if (translation_past && memory_request_valid) assert(memory_request_bits_pbmt == h_table_type);
    cover(translation_past && active && state == 3 && h_allow_g != state_pbmte);
    cover(translation_past && memory_request_valid && !h_g_stage && h_table_type == 1);
    cover(h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && walkPhase == 2 && h_vs_type == 1 && h_pte[62:61] == 2);
    cover(h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && walkPhase == 2 && h_vs_type == 0 && h_pte[62:61] == 2);
  end
'''
    return body


def hypervisor_translation_case(parameters):
    assert parameters.get('enableHypervisorMode') and parameters.get('virtualAddressBits') in (39, 48)
    cache = hypervisor_translation_cache(parameters) if translation_banks(parameters) else None
    ordinary = ' || '.join(f"(address >= 64'h{int(r['base']):x} && address <= 64'h{int(r['base']) + int(r['size']) - 8:x})"
                          for r in parameters['memoryRegions'] if r['readable'] and not r['device'] and int(r['size']) >= 8) or "1'b0"
    body = paging_functions(parameters) + f'''
  wire formal_permit = {"_pmp_allowed" if parameters['pmpEntries'] else "1'b1"};
  wire h_ordinary = ({ordinary}) && address <= 64'h{(1 << parameters['physicalAddressBits']) - 8:x};
''' + r'''
  reg translation_past = 0, active = 0, client, h_turn = 0, h_cancelled = 0;
  reg bus_owned = 0, offered = 0;
  reg [63:0] h_va, h_guest_root;
  reg [1:0] h_privilege, h_vs_level;
  reg h_fetch, h_write, h_virtual, h_execute, h_sum, h_mxr, h_guest_mxr;
  wire [63:0] walk_address = address;
  wire h_cancel = h_cancelled || cancelInstruction && !client;
  wire [63:0] h_access_cause = h_fetch ? 1 : h_write ? 7 : 5;
  wire [63:0] h_page_cause = h_fetch ? 12 : h_write ? 15 : 13;
  wire [63:0] h_guest_cause = h_fetch ? 20 : h_write ? 23 : 21;
  function [63:0] h_root_address(input [63:0] root_value, va, input guest);
    h_root_address = (root_value & 64'hfffffffffff) * 4096 + ((va >> (root_level(root_value) == 3 ? 39 : 30)) & (guest ? 2047 : 511)) * 8;
  endfunction
  function h_bad_guest(input [63:0] root_value, gpa);
    h_bad_guest = !paged_mode(root_value[63:60]) || root_value[1:0] != 0 || (root_level(root_value) == 3 ? gpa[63:50] != 0 : gpa[63:41] != 0);
  endfunction
  wire [63:0] h_pte = memory_response_bits_data;
  wire h_leaf = h_pte[1] || h_pte[3];
  wire h_g_stage = walkPhase != 0, h_implicit = walkPhase == 1;
  wire h_read_x = !h_implicit && h_execute;
  wire h_fetch_pte = !h_implicit && h_fetch, h_write_pte = !h_implicit && h_write;
  wire h_readable = h_pte[1] || (h_g_stage ? (!h_implicit && h_guest_mxr) : h_mxr) && h_pte[3];
  wire h_permission = h_read_x ? h_pte[3] : h_fetch_pte ? h_pte[3] : h_write_pte ? h_pte[2] : h_readable;
  wire h_user = h_g_stage || h_privilege == 0 ? h_pte[4] : !h_pte[4] || h_sum && !h_fetch_pte;
  wire h_bad_pte = h_pte[63:54] != 0 || !h_pte[0] || !h_pte[1] && h_pte[2] ||
    (h_leaf ? !h_permission || !h_user || !h_pte[6] || h_write_pte && !h_pte[7] ||
      level == 3 && h_pte[36:10] != 0 || level == 2 && h_pte[27:10] != 0 || level == 1 && h_pte[18:10] != 0 :
      level == 0 || h_pte[4] || h_pte[6] || h_pte[7]);
  wire [63:0] h_mask = level == 3 ? 64'h7fffffffff : level == 2 ? 64'h3fffffff : level == 1 ? 64'h1fffff : 64'hfff;
  wire [63:0] h_current_va = h_g_stage ? guestAddress : h_va;
  wire [63:0] h_mapped = ({8'd0, h_pte[53:10], 12'd0} & ~h_mask) | (h_current_va & h_mask);
  wire [63:0] h_pointer = (h_pte[53:10] * 64'd4096) +
    ((h_current_va >> (level == 3 ? 30 : level == 2 ? 21 : 12)) & 511) * 8;
  wire h_reply = bus_owned && memory_response_valid && memory_response_ready;
  wire h_bus_fault = memory_response_bits_fault || memory_response_bits_tag != 0;
  wire h_enter_guest = h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && !h_g_stage &&
    h_virtual && h_guest_root[63:60] != 0;
  wire [63:0] h_target = h_leaf ? h_mapped : h_pointer;
  reg [2:0] h_next_state;
  reg [1:0] h_next_phase, h_next_level, h_next_vs_level;
  reg [63:0] h_next_address, h_next_guest_address;
  reg h_next_fault, h_next_page, h_next_guest;
  wire h_selected;
  wire [191:0] h_walk_packet;
'''
    body = paging_functions(parameters) + body
    if cache: body += cache['declarations']
    captures = ''
    for port in range(2):
        p, q, r = f'h{port}', f'ports_{port}_request_bits', f'ports_{port}_response_bits'
        captures += f'''
      if ({p}_admit) begin
        assert(!active); active <= 1; client <= {port}; h_cancelled <= 0; h_vs_level <= root_level({p}_root);
        h_va <= {q}_address; h_privilege <= {q}_privilege; h_fetch <= {q}_fetch; h_write <= {q}_write;
        h_virtual <= {q}_virtualMode; h_execute <= {q}_executeRead; h_guest_root <= state_hgatp;
        h_sum <= {q}_virtualMode ? state_vsSum : state_sum;
        h_mxr <= state_mxr || {q}_virtualMode && state_vsMxr; h_guest_mxr <= state_mxr;
{cache['captures'][port] if cache else ''}      end
'''
        body += f'''
  reg {p}_held = 0{', h1_walk_held = 0' if port == 1 else ''};
  reg [191:0] {p}_saved;
  wire [63:0] {p}_root = {q}_virtualMode ? state_vsatp : state_satp;
  wire {p}_vs = {q}_privilege != 3 && {p}_root[63:60] != 0;
  wire {p}_g = {q}_virtualMode && state_hgatp[63:60] != 0;
  wire {p}_vs_bad = {p}_vs && (!paged_mode({p}_root[63:60]) || !canonical_va({q}_address, {p}_root));
  wire {p}_g_bad = {p}_g && !{p}_vs && h_bad_guest(state_hgatp, {q}_address);
{cache['lookups'][port] if cache else ''}  wire {p}_fast = !{p}_vs && !{p}_g || {p}_vs_bad || {p}_g_bad{' || hc' + str(port) + '_hit' if cache else ''};
  wire {p}_available = !{p}_held && !(active && client == {port}) {'&& !cancelInstruction' if port == 0 else ''}{' && !hc_maintenance' if cache else ''};
  wire {p}_miss = ports_{port}_request_valid && {p}_available && !{p}_fast;
  wire {p}_instant = ports_{port}_request_valid && {p}_available && {p}_fast;
  wire {p}_admit = ports_{port}_request_valid && ports_{port}_request_ready && !{p}_fast;
  wire [63:0] {p}_first = h_root_address({p}_root, {q}_address, 0);
  wire [63:0] {p}_gpa = {p}_vs ? {p}_first : {q}_address;
  wire [61:0] {p}_fast_guest = {f'hc{port}_guest_value' if cache else f"!{p}_vs_bad && {p}_g_bad ? {q}_address[63:2] : 62'd0"};
  wire [63:0] {p}_fast_cause = {f'hc{port}_cause' if cache else f'{p}_vs_bad ? ({q}_fetch ? 12 : {q}_write ? 15 : 13) :'}
    {'' if cache else f'{p}_g_bad ? ({q}_fetch ? 20 : {q}_write ? 23 : 21) : 0'};
  wire [191:0] {p}_packet = {{{r}_guestValue, {r}_implicitRead, {r}_address, {r}_fault, {r}_cause}};
  wire [191:0] {p}_fast_packet = {{{p}_fast_guest, 1'b0, {f'hc{port}_address' if cache else q + '_address'}, ({f'hc{port}_fault' if cache else p + '_vs_bad || ' + p + '_g_bad'}), {p}_fast_cause}};
  always @(posedge clock) begin
    if (reset) begin {p}_held <= 0; {'h1_walk_held <= 0; ' if port == 1 else ''}end
    else if (translation_past) begin
      assert(ports_{port}_request_ready == ({p}_available && ({p}_fast || !active && h_selected == {port})));
      assert(ports_{port}_response_valid == ({p}_held || {p}_instant || active && state == 4 && client == {port}));
      assert(!({p}_held && active && client == {port}));
      {'assert(held_0 == (h1_held || h1_walk_held));' if port == 1 else 'assert(held == h0_held);'}
      {'assert(!h1_walk_held || (active && state == 4 && client == 1 && !h1_held && h1_saved == h_walk_packet));' if port == 1 else ''}
      if ({p}_instant && !ports_{port}_response_ready) begin {p}_held <= 1; {p}_saved <= {p}_fast_packet; end
      {'if (active && state == 4 && client == 1 && !h1_walk_held && !ports_1_response_ready) begin h1_walk_held <= 1; h1_saved <= h_walk_packet; end' if port == 1 else ''}
      if ({p}_held && ports_{port}_response_ready) {p}_held <= 0;
      {'if (h1_walk_held && ports_1_response_ready) h1_walk_held <= 0;' if port == 1 else ''}
      if (ports_{port}_response_valid) assert({p}_packet == ({'(h1_held || h1_walk_held)' if port == 1 else p + '_held'} ? {p}_saved :
        active && client == {port} ? h_walk_packet : {p}_fast_packet));
      if ($past(!reset && ports_{port}_response_valid && !ports_{port}_response_ready))
        assert(ports_{port}_response_valid && $stable({p}_packet));
      if (ports_{port}_request_valid && {q}_virtualMode) assume({q}_privilege != 3);
      cover({p}_instant && {q}_virtualMode && !{p}_vs && !{p}_g);
      cover({p}_admit && {p}_vs && !{p}_g);
      cover({p}_admit && !{p}_vs && {p}_g);
      cover({p}_admit && {p}_vs && {p}_g);
      cover({p}_held && ports_{port}_response_ready);
    end
  end
'''
    body += r'''
  assign h_selected = h1_miss && (!h0_miss || h_turn);
  wire h_admit = h0_admit || h1_admit;
  wire [61:0] h_guest_value = guestFault ? guestAddress[63:2] : 62'd0;
  assign h_walk_packet = {h_guest_value, (guestFault && walkPhase == 1), address, fault,
    (fault ? (pageFault ? (guestFault ? h_guest_cause : h_page_cause) : h_access_cause) : 64'd0)};
  always @* begin
    h_next_state = state; h_next_address = address; h_next_level = level; h_next_phase = walkPhase;
    h_next_guest_address = guestAddress; h_next_vs_level = vsLevel;
    h_next_fault = fault; h_next_page = pageFault; h_next_guest = guestFault;
    if (state == 1) begin
      h_next_state = h_ordinary && formal_permit && !h_cancel ? 2 : 4;
      if (!h_ordinary || !formal_permit || h_cancel) begin h_next_address = h_va; h_next_fault = !h_cancel; end
    end
    if (state == 2 && memory_request_ready) h_next_state = 3;
    if (h_reply) begin
      h_next_state = 4; h_next_address = h_va;
      if (!h_cancel) begin
        if (h_bus_fault) h_next_fault = 1;
        else if (h_bad_pte) begin h_next_fault = 1; h_next_page = 1; h_next_guest = h_g_stage; end
        else if (h_leaf) begin
          h_next_address = h_mapped;
          if (h_implicit) begin h_next_state = 1; h_next_phase = 0; h_next_level = vsLevel; end
        end else begin h_next_state = 1; h_next_address = h_pointer; h_next_level = level - 1; end
      end
    end
    if (h_enter_guest) begin
      h_next_guest_address = h_target; h_next_phase = h_leaf ? 2 : 1;
      h_next_vs_level = h_leaf ? level : level - 1; h_next_level = root_level(h_guest_root);
      h_next_state = 1; h_next_address = h_root_address(h_guest_root, h_target, 1);
      if (h_bad_guest(h_guest_root, h_target)) begin
        h_next_state = 4; h_next_address = h_va; h_next_fault = 1; h_next_page = 1; h_next_guest = 1;
      end
    end
    if (state == 4 && (client ? ports_1_response_ready : ports_0_response_ready)) h_next_state = 0;
'''
    for port in range(2):
        p, q = f'h{port}', f'ports_{port}_request_bits'
        body += f'''
    if ({p}_admit) begin
      h_next_state = 1; h_next_address = {p}_first; h_next_level = root_level({p}_root); h_next_phase = 0;
      h_next_fault = 0; h_next_page = 0; h_next_guest = 0;
      if ({p}_g) begin
        h_next_guest_address = {p}_gpa; h_next_vs_level = root_level({p}_root); h_next_level = root_level(state_hgatp); h_next_phase = {p}_vs ? 1 : 2;
        h_next_address = h_root_address(state_hgatp, {p}_gpa, 1);
        if (h_bad_guest(state_hgatp, {p}_gpa)) begin
          h_next_state = 4; h_next_address = {q}_address; h_next_fault = 1; h_next_page = 1; h_next_guest = 1;
        end
      end
    end
'''
    body += r'''
  end
  always @(posedge clock) begin
    translation_past <= 1;
    if (!translation_past) assume(reset); else assume(!reset);
    if (reset) begin active <= 0; h_turn <= 0; bus_owned <= 0; offered <= 0; h_cancelled <= 0; end
    else if (translation_past) begin
      assert(state <= 4 && active == (state != 0) && next == h_turn);
      assert(state == $past(reset ? 3'd0 : h_next_state));
      assert(memory_request_valid == (state == 2) && memory_response_ready == (state == 3));
      assert(bus_owned == (state == 3) && (!offered || state == 2 || state == 3));
      assert(!h_admit || !(h0_admit && h1_admit));
      if (active) begin
        assert(owner == client && killed == h_cancelled && level <= MAX_LEVEL && walkPhase <= 2 && h_vs_level <= MAX_LEVEL);
        assert({request_address, request_privilege, request_fetch, request_write, request_virtualMode, request_executeRead} ==
          {h_va, h_privilege, h_fetch, h_write, h_virtual, h_execute});
        assert(sum == h_sum && mxr == h_mxr && guestMxr == h_guest_mxr && guestRoot == h_guest_root);
        if (walkPhase == 0 && state != 4) assert(level == h_vs_level);
        if (walkPhase == 1) assert(vsLevel == h_vs_level && guestAddress[2:0] == 0);
        if (state != 4) assert(!fault && !pageFault && !guestFault && address[2:0] == 0);
        if (cancelInstruction && !client) h_cancelled <= 1;
      end
      if ($past(!reset && (active || h_admit))) begin
        assert({address, level, walkPhase, fault, pageFault, guestFault} ==
          $past({h_next_address, h_next_level, h_next_phase, h_next_fault, h_next_page, h_next_guest}));
        assert(guestAddress == $past(h_next_guest_address) && vsLevel == $past(h_next_vs_level));
      end
      if (h_reply && !h_cancel && !h_bus_fault && !h_bad_pte && !h_leaf && !h_g_stage) h_vs_level <= h_vs_level - 1;
      if (memory_request_valid) begin
        assert(active && !bus_owned && memory_request_bits_address == address);
        assert(memory_request_bits_size == 3 && memory_request_bits_data == 0 && memory_request_bits_mask == 0 && memory_request_bits_tag == 0);
        assert(memory_request_bits_privileged && !memory_request_bits_write && !memory_request_bits_fetch && !memory_request_bits_atomic);
        assert(memory_request_bits_atomicOperation == 0 && !memory_request_bits_scEligible && memory_request_bits_refillSize == 0 && memory_request_bits_cacheOperation == 0);
        if (!offered) assert($past(h_ordinary && formal_permit && !h_cancel));
        offered <= 1;
        if (memory_request_ready) bus_owned <= 1;
      end
      if (memory_response_valid) assume(bus_owned);
      if ($past(!reset && memory_response_valid && !memory_response_ready)) assume(memory_response_valid &&
        $stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));
      if (h_reply) begin bus_owned <= 0; offered <= 0; end
      if (active && state == 4 && (client ? ports_1_response_ready : ports_0_response_ready)) begin active <= 0; h_turn <= !client; end
      if ($past(!reset && memory_request_valid && !memory_request_ready))
        assert(memory_request_valid && $stable({memory_request_bits_address, memory_request_bits_data, memory_request_bits_size,
          memory_request_bits_mask, memory_request_bits_tag, memory_request_bits_write, memory_request_bits_fetch,
          memory_request_bits_privileged, memory_request_bits_atomic, memory_request_bits_atomicOperation,
          memory_request_bits_scEligible, memory_request_bits_refillSize, memory_request_bits_cacheOperation}));
      cover(h_reply && h_implicit && !h_cancel && !h_bus_fault && !h_bad_pte && h_leaf && vsLevel == 1);
      cover(active && state == 4 && guestFault && walkPhase == 1 && h_fetch);
      cover(active && state == 4 && guestFault && walkPhase == 2 && h_write);
      cover(active && state == 4 && fault && !pageFault && h_virtual);
      cover(active && state == 4 && !fault && walkPhase == 2 && !h_cancel);
      cover(active && state == 4 && !fault && walkPhase == 0 && h_virtual && !h_cancel);
      cover(active && guestRoot != state_hgatp && state == 3);
      cover(memory_request_valid && !memory_request_ready && cancelInstruction && !client);
      cover(h_reply && h_cancel && !client);
''' + captures + r'''
    end
  end
'''
    if cache: body += cache['checks']
    if any(parameters.get(k) for k in ('enableSvpbmt', 'enableSvnapot', 'enableZicbom')):
        body = hypervisor_translation_attributes(parameters, body)
    return ('HypervisorTranslation', body, "assign memory_request_bits_size = 3'h3;", "assign memory_request_bits_size = 3'h2;")


def synchronization_case(parameters):
    body = r'''
  reg sync_past = 0, sync_memory_owned, sync_bus_owned, sync_sent, sync_replied;
  reg sync_barrier_owned, sync_prior_memory, sync_after_fence;
  reg [63:0] sync_memory_pc, sync_barrier_pc;
  reg [7:0] sync_memory_tag, sync_barrier_tag;
  function sync_encoding(input [31:0] word);
    sync_encoding = word[6:0] == 7'h0f && word[14:12] <= 1;
  endfunction
  wire sync_decoded = decodedValid && !decodedPacket_instruction_fault &&
    sync_encoding(decodedPacket_instruction_instruction);
  wire sync_retired = commit_output_valid_layerCapture &&
    sync_encoding(commitPacket_instruction_instruction);
  wire sync_plain_mem = memoryValid && !memoryPacket_instruction_fault &&
    sync_encoding(memoryPacket_instruction_instruction) && !memoryPacket_instruction_instruction[12];
  wire sync_plain_commit = commitValid && !commitPacket_instruction_fault &&
    sync_encoding(commitPacket_instruction_instruction) && !commitPacket_instruction_instruction[12];
  wire sync_memory_retired = commit_output_valid_layerCapture && (commitPacket_load || commitPacket_store);
  wire [63:0] sync_sequential = commitPacket_instruction_pc + commitPacket_instruction_length;
  wire [2:0] sync_barriers =
    {2'b0, issuedValid && !issuedPacket_decoded_instruction_fault && sync_encoding(issuedPacket_decoded_instruction_instruction)} +
    {2'b0, resultValid && !resultPacket_instruction_fault && sync_encoding(resultPacket_instruction_instruction)} +
    {2'b0, memoryValid && !memoryPacket_instruction_fault && sync_encoding(memoryPacket_instruction_instruction)} +
    {2'b0, commitValid && !commitPacket_instruction_fault && sync_encoding(commitPacket_instruction_instruction)};
  always @(posedge clock) begin
    sync_past <= 1;
    if (!sync_past) assume(reset); else assume(!reset);
    if (reset) begin
      sync_memory_owned <= 0; sync_bus_owned <= 0; sync_sent <= 0; sync_replied <= 0;
      sync_barrier_owned <= 0; sync_prior_memory <= 0; sync_after_fence <= 0;
    end else begin
      assert(memoryPending == backend_memory_owned);
      assert(data_response_ready == sync_bus_owned);
      assert(!sync_replied || sync_sent);
      if (sync_bus_owned) assert(sync_sent && !sync_replied);
      if (data_request_valid) assert(sync_memory_owned && !sync_sent && !sync_replied);
      if (memoryPending) assert(sync_memory_owned);
      SINGLE_PENDING_INVARIANT
      if (sync_memory_retired && sync_memory_owned) begin
        assert(!sync_bus_owned && (!sync_sent || sync_replied));
        assert(commitPacket_instruction_pc == sync_memory_pc && commitPacket_instruction_tag == sync_memory_tag);
        assert(sync_sent || commitPacket_instruction_fault);
        sync_memory_owned <= 0; sync_prior_memory <= 1;
      end
      if (lsu_input_valid && _lsu_input_ready) begin
        assert((!sync_memory_owned || sync_memory_retired) && (!sync_barrier_owned || sync_plain_mem || sync_plain_commit));
        sync_memory_owned <= 1; sync_sent <= 0; sync_replied <= 0;
        sync_memory_pc <= resultValid ? resultPacket_instruction_pc : issuedPacket_decoded_instruction_pc;
        sync_memory_tag <= resultValid ? resultPacket_instruction_tag : issuedPacket_decoded_instruction_tag;
      end
      if (data_request_valid && data_request_ready) begin
        assert(sync_memory_owned && !sync_bus_owned && (!sync_barrier_owned || sync_plain_commit));
        sync_bus_owned <= 1; sync_sent <= 1;
      end
      if (data_response_valid && data_response_ready) begin
        assert(sync_memory_owned && sync_bus_owned);
        sync_bus_owned <= 0; sync_replied <= 1;
      end
      if (sync_memory_owned) begin
        assert(memoryPending || (commitValid && (commitPacket_load || commitPacket_store)));
        if (memoryPending) begin
          assert(memoryValid && memoryPacket_instruction_pc == sync_memory_pc && memoryPacket_instruction_tag == sync_memory_tag);
          if (commitValid)
            assert(!commitPacket_load && !commitPacket_store && !commitPacket_instruction_fault &&
              !commitPacket_csrWrite && !commitPacket_mret && !commitPacket_sret && !commitPacket_wfi && !commitPacket_fenceI);
          assert(_lsu_output_bits_load || _lsu_output_bits_store);
          assert(_lsu_output_bits_instruction_pc == sync_memory_pc && _lsu_output_bits_instruction_tag == sync_memory_tag);
        end
        if (sync_sent) assert(sync_replied != sync_bus_owned);
      end
      if (sync_bus_owned) assert(sync_memory_owned && memoryPending);
      if (decodedValid) assert((decodedPacket_operation == 17) ==
        (sync_encoding(decodedPacket_instruction_instruction) && decodedPacket_instruction_instruction[12]));
      if (issuedValid) assert((issuedPacket_decoded_operation == 17) ==
        (sync_encoding(issuedPacket_decoded_instruction_instruction) && issuedPacket_decoded_instruction_instruction[12]));
      if (resultValid) assert(resultPacket_fenceI ==
        (sync_encoding(resultPacket_instruction_instruction) && resultPacket_instruction_instruction[12]));
      if (memoryValid) assert(memoryPacket_fenceI ==
        (sync_encoding(memoryPacket_instruction_instruction) && memoryPacket_instruction_instruction[12]));
      if (commitValid) assert(commitPacket_fenceI ==
        (sync_encoding(commitPacket_instruction_instruction) && commitPacket_instruction_instruction[12]));
      if (memoryPending) assert(!_lsu_output_bits_fenceI);
      if (sync_decoded) begin
        assert(decodedPacket_operation == (decodedPacket_instruction_instruction[12] ? 17 : 16));
        assert(decodedPacket_serializing && !decodedPacket_usesRs1 && !decodedPacket_usesRs2 && !decodedPacket_writesRd);
        if (issued) begin
          assert(!sync_memory_owned && !sync_bus_owned && !issuedValid && !resultValid && !memoryValid && !commitValid);
          assert(!sync_barrier_owned);
          sync_barrier_owned <= 1;
          sync_barrier_pc <= decodedPacket_instruction_pc;
          sync_barrier_tag <= decodedPacket_instruction_tag;
        end
      end
      if (issuedValid && !issuedPacket_decoded_instruction_fault && sync_encoding(issuedPacket_decoded_instruction_instruction)) begin
        assert(sync_barrier_owned);
        assert(issuedPacket_decoded_operation == (issuedPacket_decoded_instruction_instruction[12] ? 17 : 16));
        assert(!issuedPacket_decoded_writesRd);
      end
      if (resultValid && !resultPacket_instruction_fault && sync_encoding(resultPacket_instruction_instruction)) begin
        assert(sync_barrier_owned && !resultPacket_load && !resultPacket_store && !resultPacket_rdWrite && !resultPacket_csrWrite && !resultPacket_mret);
        assert(resultPacket_fenceI == resultPacket_instruction_instruction[12]);
        assert(resultPacket_nextPc == resultPacket_instruction_pc + resultPacket_instruction_length);
      end
      if (commitValid && !commitPacket_instruction_fault && sync_encoding(commitPacket_instruction_instruction)) begin
        assert(sync_barrier_owned && !commitPacket_load && !commitPacket_store && !commitPacket_rdWrite && !commitPacket_csrWrite && !commitPacket_mret);
        assert(commitPacket_fenceI == commitPacket_instruction_instruction[12]);
        assert(commitPacket_nextPc == sync_sequential);
      end
      if (memoryValid && !memoryPacket_instruction_fault && sync_encoding(memoryPacket_instruction_instruction)) begin
        assert(sync_barrier_owned && !memoryPacket_load && !memoryPacket_store && !memoryPacket_rdWrite && !memoryPacket_csrWrite && !memoryPacket_mret && !memoryPacket_sret);
        assert(memoryPacket_instruction_pc == sync_barrier_pc && memoryPacket_instruction_tag == sync_barrier_tag);
        assert(memoryPacket_nextPc == memoryPacket_instruction_pc + memoryPacket_instruction_length);
      end
      if (memoryPending) assert(!sync_encoding(_lsu_output_bits_instruction_instruction));
      if (sync_barrier_owned) begin
        assert(sync_barriers == 1);
        if (!sync_plain_commit)
          assert(!sync_memory_owned && !sync_bus_owned && !data_request_valid);
        else
          assert(!sync_bus_owned);
        if (!(sync_plain_mem || sync_plain_commit))
          assert(!lsu_input_valid);
        assert((issuedValid && sync_encoding(issuedPacket_decoded_instruction_instruction) && !issuedPacket_decoded_instruction_fault) ||
          (resultValid && sync_encoding(resultPacket_instruction_instruction) && !resultPacket_instruction_fault) ||
          (memoryValid && sync_encoding(memoryPacket_instruction_instruction) && !memoryPacket_instruction_fault) ||
          (commitValid && sync_encoding(commitPacket_instruction_instruction) && !commitPacket_instruction_fault));
        if (issuedValid && sync_encoding(issuedPacket_decoded_instruction_instruction) && !issuedPacket_decoded_instruction_fault)
          assert(issuedPacket_decoded_instruction_pc == sync_barrier_pc && issuedPacket_decoded_instruction_tag == sync_barrier_tag);
        if (resultValid && sync_encoding(resultPacket_instruction_instruction) && !resultPacket_instruction_fault)
          assert(resultPacket_instruction_pc == sync_barrier_pc && resultPacket_instruction_tag == sync_barrier_tag);
        if (commit_output_valid_layerCapture) begin
          assert(sync_retired && !commitPacket_instruction_fault);
          assert(commitPacket_instruction_pc == sync_barrier_pc && commitPacket_instruction_tag == sync_barrier_tag);
        end
      end
      if (sync_retired) begin
        assert((!sync_memory_owned || (!commitPacket_instruction_fault && !commitPacket_instruction_instruction[12])) && !sync_bus_owned);
        assert(!commit_output_bits_rdWrite_layerCapture && !_commit_output_bits_csrWrite && !_commit_output_bits_mret);
        if (!commitPacket_instruction_fault) begin
          assert(sync_barrier_owned);
          assert(commit_output_bits_nextPc_layerCapture == sync_sequential);
          assert(_commit_output_bits_fenceI == commitPacket_instruction_instruction[12]);
          if (commitPacket_instruction_instruction[12])
            assert(redirect_0 && redirectPc == sync_sequential && !data_request_valid && !issued && !executed);
          else begin
            assert(!redirect_0);
            sync_after_fence <= 1;
          end
        end else assert(!_commit_output_bits_fenceI);
        sync_barrier_owned <= 0;
      end
      if (redirect_0) sync_barrier_owned <= 0;
      if (sync_past && $past(!reset && sync_retired && !commitPacket_instruction_fault &&
          commitPacket_instruction_instruction[12]))
        assert(!instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
      cover(sync_decoded && sync_memory_owned && data_request_valid && !data_request_ready);
      cover(sync_decoded && sync_bus_owned && !data_response_valid);
      cover(sync_prior_memory && sync_retired && !commitPacket_instruction_fault && !commitPacket_instruction_instruction[12]);
      cover(sync_prior_memory && sync_retired && !commitPacket_instruction_fault && commitPacket_instruction_instruction[12]);
      cover(sync_barrier_owned && issuedValid && issuedPacket_decoded_instruction_instruction[6:0] == 7'h23);
      cover(sync_after_fence && data_request_valid && data_request_ready);
      cover(sync_retired && commitPacket_instruction_fault && commitPacket_instruction_instruction[12]);
    end
  end
'''
    if parameters.get('enableInterrupts'):
        body += '''  always @(posedge clock) if (!reset) begin
    if (takeInterrupt_layerCapture) assert(!sync_memory_owned && !sync_bus_owned);
  end
'''
    if parameters.get('iCacheBytes'):
        body += '''  always @(posedge clock) if (!reset) begin
    assert(invalidate == (commit_output_valid_layerCapture &&
      ((sync_retired && !commitPacket_instruction_fault && commitPacket_instruction_instruction[12]) || PMP_UPDATE)));
    if (invalidate) assert(redirect_0);
  end
'''.replace('PMP_UPDATE', 'pmpUpdate' if parameters['pmpEntries'] else "1'h0")
    for lane in range(1, parameters['issueWidth']):
        p = f'decodedPackets_{lane}'
        body += f'''  always @(posedge clock) if (!reset && decodedCount > {lane}) begin
    assert(({p}_operation == 17) == (sync_encoding({p}_instruction_instruction) && {p}_instruction_instruction[12]));
    if (sync_encoding({p}_instruction_instruction) && !{p}_instruction_fault)
      assert({p}_operation == ({p}_instruction_instruction[12] ? 17 : 16) &&
        {p}_serializing && !{p}_usesRs1 && !{p}_usesRs2 && !{p}_writesRd);
  end
'''
    return ('SynchronizationBackend', body.replace('SINGLE_PENDING_INVARIANT',
        'if (memoryValid && (memoryPacket_load || memoryPacket_store) && !memoryPacket_instruction_fault) assert(memoryPending);'
        if parameters.get('loadQueueEntries', 1) == 1 else ''), '| _commit_output_bits_fenceI', "| 1'h0 & _commit_output_bits_fenceI")


def wfi_cases(parameters):
    backend = r'''
  reg wfi_past = 0, wfi_wait = 0, wfi_slept = 0;
  reg [63:0] wfi_pc;
  wire wfi_retired = commit_output_valid_layerCapture &&
    commitPacket_instruction_instruction == 32'h10500073 && !commitPacket_instruction_fault;
  always @(posedge clock) begin
    wfi_past <= 1;
    if (!wfi_past) assume(reset); else assume(!reset);
    if (reset) begin wfi_wait <= 0; wfi_slept <= 0; end
    else begin
      assert(status_sleep == wfi_wait);
      if (decodedValid) assert((decodedPacket_operation == 29) == (decodedPacket_instruction_instruction == 32'h10500073));
      if (decodedValid && decodedPacket_operation == 29) assert(!decodedPacket_writesRd && decodedPacket_serializing == !decodedPacket_instruction_fault);
      if (issuedValid) begin
        assert((issuedPacket_decoded_operation == 29) == (issuedPacket_decoded_instruction_instruction == 32'h10500073));
        if (issuedPacket_decoded_operation == 29) assert(!issuedPacket_decoded_writesRd && issuedCount == 1);
      end
      if (decodedValid && decodedPacket_instruction_instruction == 32'h10500073 && !decodedPacket_instruction_fault) begin
        assert(decodedPacket_operation == 29 && decodedPacket_serializing && !decodedPacket_writesRd);
        if (issued) assert(!issuedValid && !resultValid && !memoryValid && !commitValid && !memoryPending);
      end
      if (resultValid) assert(resultPacket_wfi == (resultPacket_instruction_instruction == 32'h10500073));
      if (resultValid && resultPacket_wfi) assert(!resultPacket_load && !resultPacket_store && !resultPacket_csrWrite && !resultPacket_rdWrite && !resultPacket_mret);
      if (memoryPending) assert(!_lsu_output_bits_wfi && _lsu_output_bits_instruction_instruction != 32'h10500073);
      if (commitValid) begin
        assert(commitPacket_wfi == (commitPacket_instruction_instruction == 32'h10500073));
        assert(_commit_output_bits_wfi == (commitPacket_wfi && !commitPacket_instruction_fault));
      end
      if (wfi_retired) begin
        assert(redirect_0 && redirectPc == commitPacket_instruction_pc + commitPacket_instruction_length);
        assert(!memoryPending && !data_request_valid && !lsu_input_valid && !issued && !executed);
        assert(!commit_output_bits_rdWrite_layerCapture && !_commit_output_bits_csrWrite && !_commit_output_bits_mret);
        wfi_wait <= IRQ_ENABLED;
        wfi_pc <= commitPacket_instruction_pc + commitPacket_instruction_length;
      end
      if (WAKE || status_trap) wfi_wait <= 0;
      if (wfi_wait) begin
        wfi_slept <= 1;
        assert(!instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
        assert(!instruction_ready && !data_request_valid && !memoryPending);
        assert(!issued && !executed && !mulDiv_input_valid);
        PC_ASSERT
      end
      if (wfi_past && $past(!reset && wfi_retired)) begin
        assert(!instructionValid && !decodedValid && !issuedValid && !resultValid && !memoryValid && !commitValid);
        RESUME_ASSERT
      end
      assert(!memoryPending || (memoryValid && !memoryPacket_instruction_fault && (memoryPacket_load || memoryPacket_store)));
      if (commitValid && memoryPending)
        assert(!commitPacket_instruction_fault && !commitPacket_csrWrite && !commitPacket_mret && !commitPacket_sret && !commitPacket_wfi);
      assert(memoryPending == backend_memory_owned);
      cover(wfi_retired && !WAKE);
      cover(wfi_retired && WAKE);
      cover(wfi_wait && !WAKE && executePending);
      cover(wfi_wait && WAKE);
      cover(wfi_slept && !wfi_wait && instruction_valid && instruction_ready);
    end
  end
'''
    for stage in ('result', 'memory', 'commit'):
        packet = stage + 'Packet'
        backend += f'''  always @(posedge clock) if (!reset && {stage}Valid) begin
    assert({packet}_wfi == ({packet}_instruction_instruction == 32'h10500073));
    if ({packet}_wfi) assert({stage}Count == 1 && !{packet}_load && !{packet}_store && !{packet}_rdWrite && !{packet}_csrWrite &&
      !{packet}_mret && !{packet}_sret && {packet}_nextPc == {packet}_instruction_pc + {packet}_instruction_length);
  end
'''
    for lane in range(1, parameters['issueWidth']):
        p = f'decodedPackets_{lane}'
        backend += f'''  always @(posedge clock) if (!reset && decodedCount > {lane}) begin
    assert(({p}_operation == 29) == ({p}_instruction_instruction == 32'h10500073));
    if ({p}_operation == 29) assert(!{p}_writesRd && {p}_serializing == !{p}_instruction_fault);
  end
'''
    interrupts = parameters.get('enableInterrupts')
    for key, value in (('IRQ_ENABLED', "1'b1" if interrupts else "1'b0"),
                       ('WAKE', '_csr_wakeup' if interrupts else "1'b0"),
                       ('PC_ASSERT', 'assert(resumePc == wfi_pc);' if interrupts else ''),
                       ('RESUME_ASSERT', 'assert(resumePc == $past(commit_output_bits_nextPc_layerCapture));' if interrupts else '')):
        backend = backend.replace(key, value)
    if not interrupts:
        backend = '\n'.join(line for line in backend.splitlines() if 'cover(' not in line) + '\n'
        backend += '  always @(posedge clock) if (!reset) cover(wfi_retired);\n'
    frontend = frontend_case(parameters)
    return [('WfiBackend', backend, 'assign status_sleep =', "assign status_sleep = 1'h0 &"),
            ('WfiFrontend', frontend, '~halt', "1'h1")]


def gpr_case(parameters):
    body = '''
  reg gpr_past = 0;
  (* anyconst *) reg [4:0] gpr_address;
  (* anyconst *) reg [5:0] gpr_bit;
  reg gpr_value;
  always @* assume(gpr_address != 0);
  always @(posedge clock) begin
    gpr_past <= 1;
    if (!gpr_past) assume(reset); else assume(!reset);
    if (reset) gpr_value <= 0;
    else begin
'''
    for lane in range(parameters['issueWidth']):
        body += f'      if (we_{lane} && waddr_{lane} == gpr_address) gpr_value <= wdata_{lane}[gpr_bit];\n'
        for operand in (1, 2):
            body += f'''      if (raddr{operand}_{lane} == 0) assert(rdata{operand}_{lane} == 0);
      if (raddr{operand}_{lane} == gpr_address) assert(rdata{operand}_{lane}[gpr_bit] == gpr_value);
'''
        body += f'      cover(we_{lane} && waddr_{lane} == gpr_address && gpr_value != wdata_{lane}[gpr_bit]);\n'
        if lane:
            body += f'      cover(we_0 && we_{lane} && waddr_0 == waddr_{lane} && waddr_0 != 0 && wdata_0 != wdata_{lane});\n'
    for register in range(1, 32):
        body += f'      if (gpr_address == {register}) assert(FORMAL_GPR_REGISTER_{register}[gpr_bit] == gpr_value);\n'
    return ('Gpr', body + '    end\n  end\n', '', '')


def predictor_state(parameters, abstract=False):
    entries = parameters['branchPredictorEntries']
    bits = (entries-1).bit_length()
    if abstract:
        body = f"  wire [{entries-1}:0] front_valid = bhtValid;\n  wire [63:0] front_tag [0:{entries-1}], front_targets [0:{entries-1}];\n  wire [1:0] front_counters [0:{entries-1}];\n  wire front_conditional [0:{entries-1}];\n  always @* if (prediction_valid) assume(prediction_pc[1:0] == 0);\n"
        for row in range(entries):
            body += f"  assign front_tag[{row}] = {{tags_{row}, {bits+2}'d{row*4}}};\n  assign front_targets[{row}] = targets_{row};\n  assign front_counters[{row}] = {{bhtHigh[{row}], bhtLow[{row}]}};\n  assign front_conditional[{row}] = btbCond_{row};\n"
        return body
    body = f'''  reg [{entries-1}:0] front_valid = 0;
  reg [63:0] front_tag [0:{entries-1}], front_targets [0:{entries-1}];
  reg [1:0] front_counters [0:{entries-1}];
  reg front_conditional [0:{entries-1}];
  wire [{bits-1}:0] front_update_index = prediction_pc[{bits+1}:2];
  wire front_update_hit = front_valid[front_update_index] && front_tag[front_update_index] == prediction_pc && front_conditional[front_update_index] == prediction_conditional;
  always @* if (prediction_valid) assume(prediction_pc[1:0] == 0);
  always @(posedge clock) begin
    if (reset || prediction_clear) front_valid <= 0;
    else if (prediction_valid) begin
      front_valid[front_update_index] <= 1;
      front_tag[front_update_index] <= prediction_pc;
      front_targets[front_update_index] <= prediction_nextPc;
      front_conditional[front_update_index] <= prediction_conditional;
      front_counters[front_update_index] <= !front_update_hit ? (prediction_taken ? 2 : 1) :
    prediction_taken ? (front_counters[front_update_index] == 3 ? 3 : front_counters[front_update_index] + 1) :
    (front_counters[front_update_index] == 0 ? 0 : front_counters[front_update_index] - 1);
    end
    if (front_past && !reset) assert(bhtValid == front_valid);
    if (!reset) begin
      cover(front_valid[0] && front_conditional[0] && front_counters[0] == 3);
      cover(front_valid[0] && !front_conditional[0]);
      cover(front_valid[0] && prediction_clear);
    end
  end
'''
    for row in range(entries):
        body += f'''  always @(posedge clock) if (front_past && !reset && front_valid[{row}]) begin
    assert(front_tag[{row}][{bits+1}:0] == {bits+2}'d{row*4});
    assert(tags_{row} == front_tag[{row}][63:{bits+2}] && targets_{row} == front_targets[{row}]);
    assert({{bhtHigh[{row}], bhtLow[{row}]}} == front_counters[{row}] && btbCond_{row} == front_conditional[{row}]);
  end
'''
    return body


def frontend_queries(source, words):
    ret_match = re.search(r'\bwire\s+retTaken\s*=[^;]*&\s*(\w+)\s*;', source)
    if ret_match and re.search(r'\bwire\s+\[63:0\]\s+finalTarget\s*=', source):
        any_wire = ret_match.group(1)
        or_match = re.search(r'\bwire\s+' + re.escape(any_wire) + r'\s*=\s*([^;]+);', source)
        lanes = [w.strip() for w in or_match.group(1).split('|')] if or_match and '|' in or_match.group(1) else [any_wire]
        assert len(lanes) == words, 'Unknown prediction priority connection'
        return [(w, w, 'finalTarget') for w in lanes]
    request = instance_ports(source, 'DitDahA1Fetch')[0][1]['request_bits_pc']
    match = re.search(r'\bwire\s+\[63:0\]\s+' + re.escape(request) + r'\s*=([^;]+);', source)
    if match:
        pairs = re.findall(r'(\w+)\s*\?\s*(\w+)\s*:', match.group(1))
    else:
        block = re.search(r'if\s*\(predicted\)\s*begin(.*?)end', source, re.S)
        assert block, 'Unknown prediction priority connection'
        pairs = re.findall(r'if\s*\((\w+)\)\s+pc\s*<=\s*(\w+);', block.group(1))
    assert len(pairs) == words, 'Unknown prediction priority connection'
    result = []
    for guard, target in pairs:
        expression = re.search(r'\bwire\s+' + guard + r'\s*=([^;]+);', source).group(1)
        taken = re.findall(r'\btaken(?:_\d+)?\b', expression)
        assert len(taken) == 1, 'Unknown prediction direction connection'
        result.append((guard, taken[0], target))
    return result


def frontend_case(parameters):
    width = parameters['issueWidth']
    words = (4 if width >= 2 else 1) if parameters.get('iCacheBytes') and not parameters.get('enableC') else 1
    two_owners = bool(parameters.get('iCacheBytes') and words > 1 and not parameters.get('enableC'))
    capacity = 2 * max(1, words - 1) if parameters.get('iCacheBytes') else width
    index_bits = (capacity + words).bit_length()
    entries = parameters.get('branchPredictorEntries', 0)
    fields = ('pc', 'tag', 'predictedTaken', *(('predictedPc',) if entries else ()), 'instruction', 'length', 'fault', 'cause', 'tval')
    packet_bits = 301 if entries else 237
    packed = lambda prefix: '{' + ', '.join(prefix + field for field in fields) + '}'
    count = '_fetch_output_bits_count' if words > 1 else '1'
    reserved = 'reserved' if words > 1 else '1'
    expected = f"{words} - pc[{words.bit_length()}:2]" if words > 1 else '1'
    expected_return = f"{words} - _fetch_output_bits_pc[{words.bit_length()}:2]" if two_owners else 'front_reserved'
    flush = 'redirect || invalidate' if parameters.get('iCacheBytes') else 'redirect'
    pending_pc = '_fetch_output_bits_pc' if two_owners else 'pendingPc' if parameters.get('iCacheBytes') else 'front_pc'
    pending_expr = '(pendingCount != 0)' if two_owners else 'pending'
    body = f'''
  reg front_past = 0;
  (* anyconst *) reg [{(packet_bits-1).bit_length()-1}:0] front_bit;
  always @* assume(front_bit < {packet_bits});
  reg [{index_bits-1}:0] front_owned = 0, front_reserved;
  reg [63:0] front_pc;
  wire formal_fetch_pending;
  wire [1:0] formal_fetch_pending_count;
  wire [2:0] formal_fetch_count;
  wire [63:0] formal_fetch_pc;
  wire front_flush = {flush};
  wire front_accept = fetch_request_valid && _fetch_request_ready;
  wire front_return = _fetch_output_valid && !front_flush{" && queueCanReceive" if two_owners else ""};
  wire front_deliver = output_valid && output_ready;
  wire [{index_bits-1}:0] front_take = front_deliver ? output_bits_count : 0;
  wire [{index_bits-1}:0] front_raw_count = front_return ? {count} : 0;
  reg [{index_bits-1}:0] front_count;
  reg front_prediction;
  reg [63:0] front_target;
  wire [63:0] front_request_pc = {"pc" if two_owners else "front_prediction ? front_target : pc"};
  wire [{index_bits-1}:0] front_expected = {expected.replace('pc[', 'front_request_pc[')};
  wire [{index_bits-1}:0] front_expected_return = {expected_return};
  wire [{index_bits-1}:0] front_buffered = {"front_owned" if two_owners else "front_owned - (formal_fetch_pending ? front_reserved : 0)"};
  reg front_reference [0:{capacity-1}];
  wire front_sequence [0:{capacity+words-1}];
  wire [{packet_bits-1}:0] front_input [0:{words-1}], front_buffer [0:{capacity-1}], front_output [0:{width-1}];
'''
    if entries:
        bits = (entries-1).bit_length()
        body += predictor_state(parameters)
    for lane in range(words):
        instruction = '_fetch_output_bits_instruction' if lane == 0 else f'_fetch_output_bits_following_{lane-1}'
        body += f"""  wire [31:0] front_word_{lane} = {instruction};
  wire front_branch_{lane} = front_word_{lane}[6:0] == 7'h63 && (front_word_{lane}[14:12] == 0 || front_word_{lane}[14:12] == 1 || front_word_{lane}[14]);
  wire front_jump_{lane} = front_word_{lane}[6:0] == 7'h6f;
  wire front_predict_{lane} = {int(parameters.get('enableBranchPrediction', False))} && !_fetch_output_bits_fault && (front_jump_{lane} || (front_branch_{lane} && front_word_{lane}[31]));
  wire signed [63:0] front_offset_{lane} = front_jump_{lane} ?
    $signed({{{{front_word_{lane}[31], front_word_{lane}[19:12], front_word_{lane}[20], front_word_{lane}[30:21], 1'b0}}}}) :
    $signed({{{{front_word_{lane}[31], front_word_{lane}[7], front_word_{lane}[30:25], front_word_{lane}[11:8], 1'b0}}}});
"""
        if entries:
            body = body.replace(f'(front_branch_{lane} && front_word_{lane}[31])',
                f'(front_branch_{lane} && (front_hit_{lane} && front_conditional[front_index_{lane}] ? front_counters[front_index_{lane}][1] : front_word_{lane}[31])) || front_indirect_hit_{lane}')
            body += f'''  wire [63:0] front_lookup_pc_{lane} = _fetch_output_bits_pc + 64'd{lane*4};
  wire [{bits-1}:0] front_index_{lane} = front_lookup_pc_{lane}[{bits+1}:2];
  wire front_hit_{lane} = front_valid[front_index_{lane}] && front_tag[front_index_{lane}][63:2] == front_lookup_pc_{lane}[63:2];
  wire front_indirect_hit_{lane} = front_word_{lane}[6:0] == 7'h67 && front_word_{lane}[14:12] == 0 && front_hit_{lane} && !front_conditional[front_index_{lane}];
  wire [63:0] front_prediction_pc_{lane} = front_indirect_hit_{lane} ? front_targets[front_index_{lane}] : front_lookup_pc_{lane} + front_offset_{lane};
'''
        target_field = f"front_predict_{lane} ? front_prediction_pc_{lane} : 64'd0, " if entries else ''
        body += f"  assign front_input[{lane}] = {{_fetch_output_bits_pc + 64'd{4*lane}, _fetch_output_bits_tag + 8'd{lane}, front_predict_{lane}, {target_field}{instruction}, 3'd4, " + (
            "_fetch_output_bits_fault, _fetch_output_bits_cause, _fetch_output_bits_tval};\n" if lane == 0 else "1'b0, 64'd0, 64'd0};\n")
    body += "  always @* begin\n    front_count = front_raw_count; front_prediction = 0; front_target = 0;\n"
    for lane in range(words):
        target = f'front_prediction_pc_{lane}' if entries else f"_fetch_output_bits_pc + 64'd{lane*4} + front_offset_{lane}"
        body += f"    if (!front_prediction && front_return && {lane} < front_raw_count && front_predict_{lane}) begin front_count = {lane+1}; front_prediction = 1; front_target = {target}; end\n"
    body += "  end\n"
    for lane in range(capacity):
        body += f'  assign front_buffer[{lane}] = {packed(f"buffer_{lane}_")};\n'
    for lane in range(width):
        body += f'  assign front_output[{lane}] = {packed(f"output_bits_packets_{lane}_")};\n'
    for slot in range(capacity + words):
        prior = f'front_reference[{slot}]' if slot < capacity else "1'b0"
        for lane in range(min(words, slot + 1)):
            prior = f'(front_buffered == {slot-lane} ? front_input[{lane}][front_bit] : {prior})'
        body += f'  assign front_sequence[{slot}] = {prior};\n'
    body += f'''
  always @(posedge clock) begin
    front_past <= 1;
    if (!front_past) assume(reset); else assume(!reset);
    if (reset || front_flush) front_owned <= 0;
    else begin
      front_owned <= front_owned + {"front_count" if two_owners else "(front_accept ? front_expected : 0) - (front_return ? front_reserved - front_count : 0)"} - front_take;
      if (front_accept) begin front_reserved <= front_expected; front_pc <= front_request_pc; end
    end
    if (!reset) begin
      assert(FORMAL_FRONT_REQUEST_PC == front_request_pc);
      {"assert(front_owned <= " + str(capacity) + " && front_owned == queued && pendingCount <= 2 && pendingCount == formal_fetch_pending_count);" if two_owners else f"assert(front_owned <= {capacity} && front_owned == queued + (pending ? {reserved} : 0));"}
      assert(queued <= {capacity} && held <= {width} && held <= queued);
      assert({pending_expr} == formal_fetch_pending && front_buffered == queued);
      {"" if two_owners else f"if (pending) assert({reserved} == front_reserved && {pending_pc} == front_pc && formal_fetch_count == front_reserved && formal_fetch_pc == front_pc);\n      if (pending) assert(front_reserved == {expected.replace('pc[', 'front_pc[')});"}
      if (front_return) assert({pending_expr} && front_count >= 1 && front_count <= front_expected_return);
      assert(front_buffered + front_count <= {capacity} && front_take <= front_buffered + front_count);
      if (front_flush || halt || faultPending) assert(!fetch_request_valid);
      assert(output_valid == (!front_flush && queued + front_count != 0));
      if (output_valid) assert(output_bits_count >= 1 && output_bits_count <= {width} && output_bits_count <= queued + front_count);
      if (front_past && $past(!reset)) begin
        if ($past(redirect)) assert(pc == $past(redirectPc));
        else if ($past(front_flush)) assert(pc == $past(queued ? buffer_0_pc : {pending_expr} ? {pending_pc} : pc));
        else if ($past(front_accept)) assert(pc == $past(front_request_pc + 64'd4 * front_expected));
        else if ($past(front_prediction)) assert(pc == $past(front_target));
        else if ($past(front_return && front_count < front_expected_return))
          assert(pc == $past(_fetch_output_bits_pc + 64'd4 * front_count));
        else assert($stable(pc));
        if ($past(output_valid && !output_ready) && !front_flush) begin
          assert(output_valid && $stable(output_bits_count));
        end
      end
      cover(front_owned == {capacity} && output_valid);
      cover(front_return && front_deliver);
      cover(front_buffered != 0 && {"front_return" if capacity > 1 else "front_accept"} && front_deliver);
      cover(halt && {pending_expr});
      cover(front_past && $past(halt) && !halt && front_accept);
'''
    if parameters.get('enableBranchPrediction'):
        body += ('      cover(front_prediction && pendingCount == 2);\n' if two_owners else '      cover(front_prediction && front_accept);\n') + '      cover(front_prediction && !front_accept);\n'
    if words > 1:
        body += f'      cover(front_return && front_count < front_expected_return);\n      cover(output_valid && output_bits_count == {width});\n'
    if parameters.get('iCacheBytes'):
        body += f'      cover(queued != 0 && invalidate && !redirect);\n      cover(queued == 0 && {pending_expr} && invalidate && !redirect);\n'
    for slot in range(capacity):
        following = "1'b0"
        for take in range(min(width + 1, capacity + words - slot)):
            following = f'(front_take == {take} ? front_sequence[{slot+take}] : {following})'
        body += f'''
      if ({slot} < front_buffered) assert(front_buffer[{slot}][front_bit] == front_reference[{slot}]);
      if (!front_flush && {slot} < front_buffered + front_count - front_take)
        front_reference[{slot}] <= {following};
'''
    for lane in range(width):
        body += f'''
      if (output_valid && {lane} < output_bits_count) assert(front_output[{lane}][front_bit] == front_sequence[{lane}]);
      if (front_past && $past(!reset && output_valid && !output_ready && {lane} < output_bits_count) && !front_flush)
        assert($stable(front_output[{lane}][front_bit]));
'''
    return body + '    end\n  end\n'


def frontend_fetch_model(source, parameters):
    words = (4 if parameters['issueWidth'] >= 2 else 1) if parameters.get('iCacheBytes') and not parameters.get('enableC') else 1
    two_owners = bool(parameters.get('iCacheBytes') and words > 1 and not parameters.get('enableC'))
    count = 'output_bits_count' if words > 1 else '1'
    expected = f"{words} - request_bits_pc[{words.bit_length()}:2]" if words > 1 else '1'
    flush = 'cancel || invalidate' if parameters.get('iCacheBytes') else 'cancel'
    body, payload = '', []
    declaration = header(source)
    for direction, width, name in module_ports(source):
        if direction == 'output':
            if name.startswith(('request_', 'output_', 'localOutputValid')):
                body += f'  (* anyseq *) reg {width} {name};\n'
                if name.startswith('output_bits_'):
                    payload.append(name)
            else:
                body += f'  assign {name} = 0;\n'
    if two_owners:
        return declaration.replace(');', ', output formal_pending, output [1:0] formal_pending_count, output [2:0] formal_count, output [63:0] formal_pc);') + body + f'''
  reg slot0_valid = 0, slot1_valid = 0, model_past = 0;
  reg [63:0] slot0_pc, slot1_pc;
  reg [7:0] slot0_tag, slot1_tag;
  reg [2:0] slot0_count, slot1_count;
  wire model_flush = {flush};
  wire live0 = slot0_valid && !cancelYounger;
  wire live1 = slot1_valid && !cancelYounger;
  assign formal_pending = live0;
  assign formal_pending_count = {{1'b0, live0}} + {{1'b0, live1}};
  assign formal_count = slot0_count;
  assign formal_pc = slot0_pc;
  always @* begin
    if (slot1_valid) assume(slot0_valid);
    if (slot0_valid) assume(slot0_count == {expected.replace('request_bits_pc', 'slot0_pc')});
    if (slot1_valid) assume(slot1_count == {expected.replace('request_bits_pc', 'slot1_pc')});
    assume(!request_ready || (!model_flush && !cancelYounger && (!slot1_valid || (localOutputValid && localOutputReady && !output_bits_fault && {count} == slot0_count))));
    assume(output_valid == (localOutputValid && !model_flush));
    if (live0) assume(output_bits_pc == slot0_pc && output_bits_tag == slot0_tag && output_bits_length == 4);
    if (localOutputValid) begin
      assume(live0);
      assume({count} >= 1 && {count} <= slot0_count && (!output_bits_fault || {count} == 1));
    end
  end
  always @(posedge clock) begin
    model_past <= 1;
    if (reset || model_flush || cancelYounger) begin slot0_valid <= 0; slot1_valid <= 0; end
    else begin
      case ({{request_valid && request_ready, output_valid && output_ready}})
        2'b01: begin
          slot0_valid <= slot1_valid; slot0_pc <= slot1_pc; slot0_tag <= slot1_tag; slot0_count <= slot1_count;
          slot1_valid <= 0;
        end
        2'b10: begin
          if (!slot0_valid) begin
            slot0_valid <= 1; slot0_pc <= request_bits_pc; slot0_tag <= request_bits_tag; slot0_count <= {expected};
          end else begin
            slot1_valid <= 1; slot1_pc <= request_bits_pc; slot1_tag <= request_bits_tag; slot1_count <= {expected};
          end
        end
        2'b11: begin
          if (slot1_valid) begin
            slot0_valid <= 1; slot0_pc <= slot1_pc; slot0_tag <= slot1_tag; slot0_count <= slot1_count;
            slot1_valid <= 1; slot1_pc <= request_bits_pc; slot1_tag <= request_bits_tag; slot1_count <= {expected};
          end else begin
            slot0_valid <= 1; slot0_pc <= request_bits_pc; slot0_tag <= request_bits_tag; slot0_count <= {expected};
            slot1_valid <= 0;
          end
        end
        default: ;
      endcase
      if (model_past && $past(!reset && output_valid && !output_ready) && !model_flush && !cancelYounger) begin
        assume(localOutputValid); assume($stable({{{', '.join(payload)}}}));
      end
    end
  end
endmodule
'''
    return declaration.replace(');', ', output formal_pending, output [1:0] formal_pending_count, output [2:0] formal_count, output [63:0] formal_pc);') + body + f'''
  reg busy = 0, killed = 0, model_past = 0;
  reg [63:0] accepted_pc;
  reg [7:0] accepted_tag;
  reg [2:0] accepted_count;
  (* anyseq *) reg drained;
  wire model_flush = {flush};
  assign formal_pending = busy && !killed;
  assign formal_pending_count = {{1'b0, formal_pending}};
  assign formal_count = accepted_count;
  assign formal_pc = accepted_pc;
  always @* begin
    assume(!request_ready || (!model_flush && (!busy || (output_valid && output_ready && !output_bits_fault && {count} == accepted_count))));
    if (output_valid) begin
      assume(busy && !killed && !model_flush);
      assume(output_bits_pc == accepted_pc && output_bits_tag == accepted_tag && output_bits_length == 4);
      assume({count} >= 1 && {count} <= accepted_count && (!output_bits_fault || {count} == 1));
    end
  end
  always @(posedge clock) begin
    model_past <= 1;
    if (reset) begin busy <= 0; killed <= 0; end
    else begin
      if (model_flush) killed <= 1;
      if ((output_valid && output_ready) || (killed && drained)) busy <= 0;
      if (request_valid && request_ready) begin
        busy <= 1; killed <= 0; accepted_pc <= request_bits_pc;
        accepted_tag <= request_bits_tag; accepted_count <= {expected};
      end
      if (model_past && $past(!reset && output_valid && !output_ready) && !model_flush) begin
        assume(output_valid); assume($stable({{{', '.join(payload)}}}));
      end
    end
  end
endmodule
'''


def wfi_witness(parameters, mode):
    body = r'''
  (* anyconst *) reg [1:0] wfi_scenario;
  reg [6:0] age = 0;
  always @(posedge clock) if (reset) age <= 0; else if (age != 127) age <= age + 1;
  always @* assume(wfi_scenario < 3);
'''
    values = dict(instruction_valid='age == 0 || age == 8 || age >= 16',
                  instruction_bits_count=1, instruction_bits_packets_0_length=4,
                  instruction_bits_packets_0_pc=f"64'h{int(parameters['resetVector']):x}",
                  instruction_bits_packets_0_cause=1,
                  instruction_bits_packets_0_fault='wfi_scenario == 2 && age == 16',
                  instruction_bits_packets_0_instruction="age == 0 ? 32'h00800093 : age == 8 ? 32'h30409073 : age == 16 ? 32'h10500073 : age == 17 ? 32'h0210c133 : 32'h13",
                  data_request_ready=1, data_response_bits_last=1,
                  interrupts_software='wfi_scenario == 1 ? age >= 17 : age >= 24')
    scenario = {'mutation': 0, 'mutation-priority': 1, 'mutation-fault': 2}.get(mode)
    if scenario is not None:
        body += f'  always @* assume(wfi_scenario == {scenario});\n'
    return body, values


def line_lsu_contract(body, parameters):
    translated = parameters.get('virtualAddressBits') in (39, 48)
    protected = bool(parameters['pmpEntries'])
    address = 'translation_response_bits_address' if translated else 'input_bits_address'
    size = 'word_size' if translated else 'input_bits_memorySize'
    load, store, atomic = ('word_load', 'word_store', 'word_atomic') if translated else ('input_bits_load', 'input_bits_store', 'input_bits_atomic')
    accepted = 'translation_response_valid && translation_response_ready' if translated else 'input_valid && input_ready'
    valid = '!translation_response_bits_fault' if translated else '!input_bits_instruction_fault && word_aligned'
    physical = 'word_physical_address' if translated else 'word_address'
    privilege = 'word_privilege' if translated else 'privilege'
    permitted = '_pmp_allowed' if protected else "1'b1"
    def region_span(count):
        return ' || '.join(f"(({address} & ~64'd{count-1}) >= 64'h{int(r['base']):x} && ({address} & ~64'd{count-1}) <= 64'h{int(r['base'])+int(r['size'])-count:x})"
                          for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= count) or "1'b0"
    body = body.replace('!word_permitted', 'word_initial_denied')
    declarations = f'''
  reg [2:0] word_check, word_grant;
  reg [1:0] word_access_privilege;
  reg word_eight_candidate;
  wire word_load_candidate = {load} && !{store} && !{atomic} && {size} <= 3;
  wire word_line_candidate = word_load_candidate && ({region_span(64)});
  wire word_word_candidate = word_load_candidate && {size} < 3 && ({region_span(8)});
  wire [2:0] word_candidate = word_line_candidate ? 6 : word_word_candidate ? 3 : 0;
  wire [63:0] word_probe_address = word_candidate == 6 ? ({address} & ~64'd63) : word_candidate == 3 ? ({address} & ~64'd7) : {address};
  wire [2:0] word_probe_size = word_candidate != 0 ? word_candidate : {size};
  wire word_initial_denied = !word_permitted && word_candidate == 0;
  always @(posedge clock) begin
    if (reset) begin word_check <= 0; word_grant <= 0; end
    else begin
      if (input_valid && input_ready) begin word_access_privilege <= privilege; word_grant <= 0; word_check <= 0; end
      if ({accepted} && ({valid})) begin
        word_eight_candidate <= word_word_candidate;
        word_grant <= {permitted} ? word_candidate : 0;
        word_check <= !{permitted} && word_candidate != 0 ?
          (word_candidate == 6 && word_word_candidate ? 6 : 7) : 0;
      end
      assert((state == 6 || state == 7) == (word_check != 0));
      if (word_check != 0) begin
        assert(state == word_check && !memory_request_valid && !output_valid);
        word_check <= word_check == 6 && !{permitted} ? 7 : 0;
        word_grant <= word_check == 6 && {permitted} ? 3 : 0;
      end
      if (memory_request_valid) begin
        assert(word_check == 0 && memory_request_bits_refillSize == word_grant);
        if (word_grant != 0) assert(word_load && !word_store && !word_atomic && word_size <= 3);
      end
      if ($past(!reset && memory_request_valid && !memory_request_ready)) assert($stable(memory_request_bits_refillSize));
      cover(memory_request_valid && word_grant == 6);
      cover(memory_request_valid && word_grant == 3);
      cover(memory_request_valid && word_grant == 0 && word_eight_candidate);
    end
  end
'''
    if protected:
        declarations += f'''
  always @* if (!reset && word_check != 0) begin
    assert(formal_pmp_address == (word_check == 6 ? ({physical} & ~64'd7) : {physical}));
    assert(formal_pmp_size == (word_check == 6 ? 3 : word_size));
    assert(formal_pmp_privilege == word_access_privilege && !formal_pmp_fetch);
    assert(formal_pmp_write == (word_check == 7 && word_store));
    assert(formal_pmp_atomic == (word_check == 7 && word_load && word_store));
  end
'''
        body = body.replace('      if (memory_request_valid) begin', f'''
      if (word_check == 7 && !{permitted}) begin
        word_done <= 1; word_fault <= 1; word_cause <= word_store ? 7 : 5; word_tval <= word_address;
      end
      if (memory_request_valid) begin''', 1)
    else:
        declarations = declarations.replace('      cover(memory_request_valid && word_grant == 0 && word_eight_candidate);', '').replace('      cover(memory_request_valid && word_grant == 3);', '')
    return declarations + body


def pointer_contract(parameters):
    if not parameters.get('enableSsnpm'):
        return ''
    virtual = 'virtualPointers' if parameters.get('virtualAddressBits') in (39, 48) else "1'b0"
    return f'''  function automatic [63:0] formal_pointer(input [63:0] address, input enabled, paged);
    formal_pointer = enabled ? {{{{7{{paged && address[56]}}}}, address[56:0]}} : address;
  endfunction
  wire [63:0] formal_input_address = formal_pointer(input_bits_address, pointerMask, {virtual});
'''


def word_cases(parameters):
    decode = r'''
  wire [31:0] word = input_bits_instruction;
  wire load = word[6:0] == 7'h03 && (word[14:12] == 2 || word[14:12] == 3 || word[14:12] == 6);
  wire store = word[6:0] == 7'h23 && (word[14:12] == 2 || word[14:12] == 3);
  always @* begin
    assert(input_ready == output_ready && output_valid == input_valid);
    if (load || store) begin
      assert(output_bits_operation == (store ? (word[12] ? 9 : 20) :
        word[14:12] == 2 ? 18 : word[14:12] == 6 ? 19 : 8));
      assert(output_bits_usesRs1 == !input_bits_fault);
      assert(output_bits_usesRs2 == (store && !input_bits_fault));
      assert(output_bits_writesRd == (load && !input_bits_fault));
      assert(!output_bits_serializing);
      assert(output_bits_immediate == (store ? {{52{word[31]}}, word[31:25], word[11:7]} :
        {{52{word[31]}}, word[31:20]}));
    end
    cover(input_valid && load && word[14:12] == 2 && !input_bits_fault);
    cover(input_valid && load && word[14:12] == 6 && !input_bits_fault);
    cover(input_valid && store && word[14:12] == 2 && !input_bits_fault);
  end
'''
    execute = r'''
  wire [4:0] op = input_bits_decoded_operation;
  wire load = op == 8 || op == 15 || op == 18 || op == 19;
  wire store = op == 9 || op == 15 || op == 20;
  always @* begin
    assert(input_ready == output_ready && output_valid == input_valid);
    if (op <= 20) begin
      assert(output_bits_load == load && output_bits_store == store);
      assert(output_bits_memorySize == (op == 18 || op == 19 || op == 20 ? 2 : 3));
      assert(output_bits_unsignedLoad == (op == 19));
    end
    if (load || store) begin
      assert(output_bits_address == input_bits_operand1 + input_bits_decoded_immediate);
      assert(output_bits_storeData == input_bits_operand2);
      assert(output_bits_nextPc == input_bits_decoded_instruction_pc + input_bits_decoded_instruction_length);
      assert(output_bits_instruction_fault == input_bits_decoded_instruction_fault);
      assert(!output_bits_csrWrite && !output_bits_mret && !output_bits_fenceI);
    end
    cover(input_valid && op == 18);
    cover(input_valid && op == 19);
    cover(input_valid && op == 20);
    cover(input_valid && op == 15);
  end
'''
    lsu = r'''
  reg word_past = 0, word_owned, word_sent, word_replied, word_done, word_fault;
  reg word_load, word_store, word_unsigned, word_atomic, word_pair, word_reservation, word_begun;
  reg [4:0] word_operation;
  reg [63:0] word_reserved_address;
  reg [2:0] word_reserved_size;
  reg [2:0] word_size;
  reg [63:0] word_address, word_data, word_value, word_cause, word_tval, word_pc;
  reg [7:0] word_tag;
  wire word_aligned = (input_bits_address & ((64'd1 << input_bits_memorySize) - 1)) == 0;
  wire word_permitted = PERMITTED;
  wire word_valid_size = word_size <= 3;
  wire word_begin = reservation_begin && word_owned && word_atomic && word_operation == 2 &&
    !word_replied && (word_sent || (memory_request_valid && memory_request_ready));
  reg [63:0] word_extended;
  always @* case (word_size)
    0: word_extended = {{56{!word_unsigned && memory_response_bits_data[7]}}, memory_response_bits_data[7:0]};
    1: word_extended = {{48{!word_unsigned && memory_response_bits_data[15]}}, memory_response_bits_data[15:0]};
    2: word_extended = {{32{!word_unsigned && memory_response_bits_data[31]}}, memory_response_bits_data[31:0]};
    default: word_extended = memory_response_bits_data;
  endcase
  always @(posedge clock) begin
    word_past <= 1;
    if (!word_past) assume(reset); else assume(!reset);
    if (reset) begin word_owned <= 0; word_sent <= 0; word_replied <= 0; word_done <= 0; word_begun <= 0; word_reservation <= 0; end
    else begin
      assert(word_owned == (state != 0));
      assert(word_reservation == reserved);
      if (word_reservation) begin
        assert(word_reserved_address == {PAD_RESERVED, reservedWord, 2'd0});
        assert(reservedDoubleword == (word_reserved_size == 3));
      end
      if (word_owned) begin
        assert(packet_address == word_address && packet_atomic == word_atomic && packet_instruction_instruction[31:27] == word_operation);
        assert(packet_memorySize == word_size && packet_instruction_tag == word_tag);
        assert(scEligible == word_pair);
      end
      assert(memory_response_ready == (word_sent && !word_replied));
      if (input_valid && input_ready) begin
        assert(!word_owned);
        word_owned <= 1; word_sent <= 0; word_replied <= 0; word_begun <= 0;
        word_done <= input_bits_instruction_fault || !word_aligned || !word_permitted;
        word_size <= input_bits_memorySize; word_unsigned <= input_bits_unsignedLoad;
        word_load <= input_bits_load; word_store <= input_bits_store;
        word_atomic <= input_bits_atomic; word_operation <= input_bits_instruction_instruction[31:27];
        word_pair <= input_bits_atomic && input_bits_instruction_instruction[31:27] == 3 && word_reservation &&
          !reservation_invalidate && input_bits_address == word_reserved_address && input_bits_memorySize == word_reserved_size;
        if (input_bits_atomic) word_reservation <= 0;
        word_address <= input_bits_address; word_data <= input_bits_storeData;
        word_value <= input_bits_value; word_tag <= input_bits_instruction_tag;
        word_pc <= input_bits_instruction_pc;
        word_fault <= input_bits_instruction_fault || !word_aligned || !word_permitted;
        word_cause <= input_bits_instruction_fault ? input_bits_instruction_cause :
          !word_aligned ? (input_bits_store ? 6 : 4) : input_bits_store ? 7 : 5;
        word_tval <= input_bits_instruction_fault ? input_bits_instruction_tval : input_bits_address;
      end
      if (memory_request_valid) begin
        assert(word_owned && !word_sent && !word_replied);
        assert(memory_request_bits_address == word_address && memory_request_bits_data == word_data);
        assert(memory_request_bits_size == word_size && memory_request_bits_tag == word_tag);
        if (word_valid_size) assert(memory_request_bits_mask == (word_store ? (9'd1 << (1 << word_size)) - 1 : 0));
        assert(memory_request_bits_write == word_store && !memory_request_bits_fetch);
        assert(memory_request_bits_atomic == word_atomic && memory_request_bits_atomicOperation == (word_atomic ? word_operation : 0));
        assert(memory_request_bits_scEligible == word_pair);
        if (word_valid_size) assert(!word_fault);
      end
      if (memory_request_valid && memory_request_ready) word_sent <= 1;
      assume(!word_begin || ((word_size == 2 || word_size == 3) && !word_fault && !word_begun));
      if (word_begin) begin
        word_begun <= 1; word_reservation <= 1;
        word_reserved_address <= word_address & MASK_RESERVED; word_reserved_size <= word_size;
      end
      if (word_owned && word_atomic && word_operation == 2 &&
          (word_sent || memory_request_valid) && (word_size == 2 || word_size == 3)) begin
        assert(reservation_address == (word_address & ~64'd7));
        assert(reservation_mask == ((word_size == 3 ? 8'hff : 8'hf) << word_address[2:0]));
      end
      if (memory_response_valid && memory_response_ready) begin
        assert(word_owned && word_sent && !word_replied);
        word_replied <= 1; word_done <= 1;
        if (word_load || word_atomic) word_value <= word_extended;
        if (word_atomic && word_operation == 2) begin
          if ((word_size == 2 || word_size == 3) && !memory_response_bits_fault &&
              memory_response_bits_tag == word_tag && memory_response_bits_last) assume(word_begun || word_begin);
          if (memory_response_bits_fault || memory_response_bits_tag != word_tag || !memory_response_bits_last) word_reservation <= 0;
        end
        if (memory_response_bits_fault || memory_response_bits_tag != word_tag) begin
          word_fault <= 1; word_cause <= word_store ? 7 : 5; word_tval <= word_address;
        end
      end
      if (word_owned && word_valid_size) assert(output_valid == word_done);
      if (output_valid) begin
        assert(word_owned && (!word_sent || word_replied));
        assert(output_bits_memorySize == word_size && output_bits_unsignedLoad == word_unsigned);
        assert(output_bits_instruction_pc == word_pc && output_bits_instruction_tag == word_tag);
        assert(output_bits_address == word_address && output_bits_storeData == word_data);
        assert(output_bits_load == word_load && output_bits_store == word_store && output_bits_atomic == word_atomic);
        if (word_valid_size) begin
          assert(output_bits_instruction_fault == word_fault && output_bits_value == word_value);
          if (word_fault) assert(output_bits_instruction_cause == word_cause && output_bits_instruction_tval == word_tval);
        end
        if (output_ready) word_owned <= 0;
      end
      if (word_past && $past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address, memory_request_bits_data, memory_request_bits_size,
          memory_request_bits_mask, memory_request_bits_tag, memory_request_bits_write, memory_request_bits_atomic,
          memory_request_bits_atomicOperation, memory_request_bits_scEligible}));
      end
      if (word_past && $past(!reset && output_valid && !output_ready)) begin
        assert(output_valid);
        assert($stable({output_bits_value, output_bits_instruction_fault, output_bits_instruction_cause,
          output_bits_instruction_tval, output_bits_memorySize, output_bits_unsignedLoad}));
      end
      cover(output_valid && word_size == 2 && word_load && !word_store && !word_unsigned && word_value[63] && !word_fault);
      cover(output_valid && word_size == 2 && word_load && word_unsigned && word_value[31] && !word_fault);
      cover(memory_request_valid && word_size == 2 && word_store && word_address[2] && !memory_request_ready);
      cover(output_valid && word_size == 2 && word_fault && !word_sent);
      cover(output_valid && word_fault && !word_sent && !output_ready);
      cover(output_valid && word_size == 3 && word_load && word_store && word_atomic && word_operation == 0 && !word_fault);
      cover(output_valid && word_size == 0 && word_load && !word_store && word_value[63] && !word_fault);
      cover(output_valid && word_size == 1 && word_load && !word_store && word_unsigned && word_value[15] && !word_fault);
      cover(memory_request_valid && word_size == 0 && word_store && word_address[2:0] == 7);
      cover(memory_request_valid && word_atomic && word_operation == 3 && word_pair);
      cover(memory_request_valid && word_atomic && word_operation == 3 && !word_pair);
      cover(output_valid && word_atomic && word_operation == 2 && !word_fault && word_reservation);
      cover(output_valid && word_atomic && word_operation == 3 && word_fault && !word_sent);
      if (reservation_invalidate) begin
        word_reservation <= 0;
        if (!memory_request_valid) word_pair <= 0;
      end
      cover(word_begin && reservation_invalidate);
      cover(input_valid && input_ready && input_bits_atomic && input_bits_store && !input_bits_load && !input_bits_instruction_fault && word_aligned &&
        input_bits_instruction_instruction[31:27] == 3 && input_bits_instruction_instruction[6:0] == 7'h2f &&
        input_bits_instruction_instruction[14:12] == input_bits_memorySize && (input_bits_memorySize == 2 || input_bits_memorySize == 3) &&
        input_bits_memorySize == word_reserved_size && input_bits_address == word_address && SC_CAPTURE_RANGE && word_reservation && reservation_invalidate);
      cover(word_begin && !reservation_invalidate && $past(!reset && reservation_invalidate && !word_begun && word_owned));
      cover(memory_response_valid && memory_response_ready && word_atomic && word_operation == 2 &&
        word_begun && !word_reservation && !word_begin && !reservation_invalidate &&
        !memory_response_bits_fault && memory_response_bits_tag == word_tag && memory_response_bits_last);
      cover(word_owned && word_sent && !word_replied && word_atomic && word_load && word_store && word_size == 3 &&
        packet_instruction_instruction == 32'h0030b12f && word_address[2:0] == 0 && !word_fault &&
        reservation_begin && !word_begin && !word_reservation);
    end
  end
'''.replace('PERMITTED', '_pmp_allowed' if parameters['pmpEntries'] else "1'b1").replace(
        'PAD_RESERVED', f"{64 - parameters['physicalAddressBits']}'d0").replace(
        'MASK_RESERVED', f"64'h{((1 << parameters['physicalAddressBits']) - 1) & ~3:x}").replace(
        'SC_CAPTURE_RANGE', 'input_bits_address == word_reserved_address' if parameters.get('virtualAddressBits') not in (39, 48) else
        'word_translated_range && word_physical_address == word_reserved_address && word_address[63:39] == {25{word_address[38]}}')
    data_line = parameters.get('dCacheRefillBytes', 8) == 64 and parameters.get('dCacheBytes')
    if parameters.get('dCacheBytes') and not data_line:
        ranges = ' || '.join(f"((input_bits_address & ~64'd7) >= 64'h{int(r['base']):x} && (input_bits_address & ~64'd7) <= 64'h{int(r['base'])+int(r['size'])-8:x})"
                            for r in parameters['memoryRegions'] if r.get('dataCacheable') and not r['device'] and int(r['size']) >= 8) or "1'b0"
        lsu += f'''
  reg word_refill_pending, word_refill_permission;
  reg [1:0] word_refill_privilege;
  wire word_refill_candidate = input_bits_load && !input_bits_store && !input_bits_atomic &&
    input_bits_memorySize < 3 && ({ranges});
  always @(posedge clock) begin
    if (reset) begin word_refill_pending <= 0; word_refill_permission <= 0; end
    else begin
      if (memory_request_valid) assert(!word_refill_pending && memory_request_bits_refillSize == (word_refill_permission ? 3 : 0));
'''
        if parameters['pmpEntries']:
            lsu += '''
      assert(word_refill_pending == (state == 6));
      if (word_refill_pending) begin
        assert(formal_pmp_address == (word_address & ~64'd7) && formal_pmp_size == 3);
        assert(!formal_pmp_write && !formal_pmp_fetch && !formal_pmp_atomic && formal_pmp_privilege == word_refill_privilege);
        word_refill_permission <= _pmp_allowed; word_refill_pending <= 0;
      end
'''
        lsu += f'''
      if (input_valid && input_ready) begin
        word_refill_pending <= {int(bool(parameters['pmpEntries']))} && word_refill_candidate &&
          !input_bits_instruction_fault && word_aligned && word_permitted;
        word_refill_permission <= {int(not parameters['pmpEntries'])} && word_refill_candidate;
        word_refill_privilege <= privilege;
      end
      cover(memory_request_valid && memory_request_bits_refillSize);
      cover(memory_request_valid && word_load && !word_store && word_size < 3 && !memory_request_bits_refillSize);
    end
  end
'''
    elif not data_line:
        lsu += '  always @* if (memory_request_valid) assert(!memory_request_bits_refillSize);\n'
    if parameters.get('virtualAddressBits') in (39, 48):
        lsu = lsu.replace(' || !word_permitted', '').replace('input_bits_address == word_reserved_address && ', '')
        lsu = lsu.replace("((64'd1 << input_bits_memorySize) - 1)", "((64'd1 << (input_bits_memorySize < 3 ? input_bits_memorySize : 3)) - 1)")
        lsu = lsu.replace('memory_request_bits_address == word_address', 'memory_request_bits_address == word_physical_address')
        lsu = lsu.replace('reservation_address == (word_address', 'reservation_address == (word_physical_address').replace('<< word_address[2:0]', '<< word_physical_address[2:0]')
        lsu = lsu.replace('word_reserved_address <= word_address &', 'word_reserved_address <= word_physical_address &')
        lsu = lsu.replace('formal_pmp_address == (word_address &', 'formal_pmp_address == (word_physical_address &')
        lsu = lsu.replace('word_reservation <= 0; end', 'word_reservation <= 0; word_translation_sent <= 0; word_translated <= 0; end')
        lsu = lsu.replace('word_owned <= 1; word_sent <= 0; word_replied <= 0;', 'word_owned <= 1; word_sent <= 0; word_replied <= 0; word_translation_sent <= 0; word_translated <= 0; word_privilege <= privilege;')
        if parameters.get('dCacheBytes') and not data_line:
            candidate = re.search(r'wire word_refill_candidate =[^;]+;', lsu).group()
            updated = candidate.replace('input_bits_address', 'translation_response_bits_address')
            for field, captured in (('load', 'load'), ('store', 'store'), ('atomic', 'atomic'), ('memorySize', 'size')):
                updated = updated.replace('input_bits_' + field, 'word_' + captured)
            lsu = lsu.replace(candidate, updated).replace('if (input_valid && input_ready) begin\n        word_refill_pending', 'if (translation_response_valid && translation_response_ready) begin\n        word_refill_pending')
            lsu = lsu.replace('!input_bits_instruction_fault && word_aligned && word_permitted', '!translation_response_bits_fault && word_permitted')
            lsu = lsu.replace('word_refill_privilege <= privilege;', 'word_refill_privilege <= word_privilege;')
        lsu = '  reg word_translation_sent, word_translated;\n  reg [63:0] word_physical_address;\n  reg [1:0] word_privilege;\n' + lsu
        lsu = ("  wire word_legal_request = word_valid_size && !word_atomic && (word_load != word_store) && word_privilege <= 1 && word_address[63:39] == {25{word_address[38]}};\n"
               + f"  wire word_translated_range = word_physical_address[63:{parameters['physicalAddressBits']}] == 0 && word_physical_address[11:0] == word_address[11:0];\n" + lsu)
        lsu = lsu.replace('cover(memory_request_valid && memory_request_bits_refillSize);', 'cover(memory_request_valid && memory_request_bits_refillSize && word_legal_request && word_translated_range);')
        lsu = lsu.replace('&& !memory_request_bits_refillSize);', '&& !memory_request_bits_refillSize && word_legal_request && word_translated_range);')
        events = r'''
      assert(translation_request_valid == (word_owned && !word_done && !word_translation_sent));
      assert(translation_response_ready == (word_owned && word_translation_sent && !word_translated));
      if (translation_request_valid) begin
        assert(translation_request_bits_address == word_address && translation_request_bits_privilege == word_privilege);
        assert(!translation_request_bits_fetch && translation_request_bits_write == word_store);
        if (translation_request_ready) word_translation_sent <= 1;
      end
      assume(!translation_response_valid || (word_translation_sent && !word_translated) || (translation_request_valid && translation_request_ready));
      if (translation_response_valid && translation_response_ready) begin
        word_translated <= 1; word_physical_address <= translation_response_bits_address;
        word_pair <= word_pair && translation_response_bits_address == word_reserved_address;
        word_done <= translation_response_bits_fault || !word_permitted;
        word_fault <= translation_response_bits_fault || !word_permitted;
        word_cause <= translation_response_bits_fault ? translation_response_bits_cause : word_store ? 7 : 5;
        word_tval <= word_address;
      end
      if (memory_request_valid) assert(word_translated && !word_fault);
      if ($past(!reset && translation_request_valid && !translation_request_ready)) begin
        assert(translation_request_valid);
        assert($stable({translation_request_bits_address, translation_request_bits_privilege, translation_request_bits_fetch, translation_request_bits_write}));
      end
      if ($past(!reset && translation_response_valid && !translation_response_ready)) begin
        assume(translation_response_valid);
        assume($stable({translation_response_bits_address, translation_response_bits_fault, translation_response_bits_cause}));
      end
      cover(memory_request_valid && word_legal_request && word_translated_range && word_physical_address != word_address && privilege == 3);
      cover(output_valid && word_legal_request && word_translated && word_translated_range && word_fault && !word_sent);
      cover(output_valid && word_legal_request && word_translated && word_fault && !word_sent && word_cause == (word_store ? 15 : 13) && output_bits_instruction_tval == word_address);
      cover(translation_request_valid && word_legal_request && !translation_request_ready && privilege == 3);
'''
        lsu = lsu.replace('      if (input_valid && input_ready) begin', events + '      if (input_valid && input_ready) begin', 1)
    if data_line:
        lsu = line_lsu_contract(lsu, parameters)
    if parameters.get('enableMisaligned'):
        lsu += '  always @* assume(input_bits_atomic || word_aligned);\n'
        if not parameters.get('enableUserMode'): lsu += '  always @* assume(privilege == 3);\n'
    if parameters.get('enableSsnpm'):
        lsu = pointer_contract(parameters) + lsu.replace('input_bits_address', 'formal_input_address')
    return [('WordDecode', decode, 'assign output_bits_usesRs2 =', "assign output_bits_usesRs2 = 1'h0 &"),
            ('WordExecute', execute, 'assign output_bits_unsignedLoad =', "assign output_bits_unsignedLoad = 1'h0 &"),
            ('Lsu', lsu, 'assign memory_request_bits_size =', "assign memory_request_bits_size = 3'h3 |")]


def lsu_context_case(parameters, source=''):
    m = re.search(r'm1Queued\s*<=\s*~(\w+)\s*&\s*\((\w+)\s*\|\s*m1Queued\)', source)
    promote, queue = (m[1], m[2]) if m else ("1'b0", "1'b0")
    body = f'''
  reg context_past = 0, context_seen = 0, context_virtual, context_execute;
  reg [1:0] context_mode;
  reg context_q_seen = 0, context_q_virtual, context_q_execute;
  reg [1:0] context_q_mode;
  wire context_input_execute = (input_bits_instruction_instruction & 32'hfff0707f) == 32'h64304073 ||
    (input_bits_instruction_instruction & 32'hfff0707f) == 32'h68304073;
  always @(posedge clock) begin
    context_past <= 1;
    if (!context_past) assume(reset); else assume(!reset);
    if (reset) begin context_seen <= 0; context_q_seen <= 0; end
    else begin
      if ({promote}) begin
        context_seen <= context_q_seen; context_mode <= context_q_mode;
        context_virtual <= context_q_virtual; context_execute <= context_q_execute;
        context_q_seen <= 0;
      end
      if (input_valid && input_ready) begin
        if ({queue}) begin
          context_q_seen <= 1; context_q_mode <= privilege; context_q_virtual <= virtualMode;
          context_q_execute <= context_input_execute;
        end else begin
          context_seen <= 1; context_mode <= privilege; context_virtual <= virtualMode;
          context_execute <= context_input_execute;
        end
      end
      if (translation_request_valid) begin
        assert(context_seen);
        assert(translation_request_bits_privilege == context_mode && translation_request_bits_virtualMode == context_virtual);
        assert(translation_request_bits_executeRead == context_execute && !translation_request_bits_fetch);
      end
      if (memory_request_valid || translation_response_valid && translation_response_ready) begin
        assert(context_seen && formal_context_pmp_privilege == context_mode);
        assert(formal_context_pmp_executeRead == context_execute);
      end
      cover(translation_request_valid && context_virtual && context_mode == 1 && context_execute &&
        !virtualMode && privilege == 3 && !translation_request_ready);
      cover(translation_request_valid && !context_virtual && context_mode == 0 && !context_execute && virtualMode);
      cover(memory_request_valid && context_virtual && context_execute && !virtualMode);
    end
  end
'''
    if not parameters['pmpEntries']:
        body = body.replace('formal_context_pmp_privilege == context_mode', 'memory_request_bits_privileged == (context_mode != 0)')
        body = body.replace('        assert(formal_context_pmp_executeRead == context_execute);\n', '')
    return 'LsuContext', body, 'assign translation_request_bits_virtualMode =', "assign translation_request_bits_virtualMode = 1'h0 &"


def lsu_fragments_case(parameters):
    dual = parameters.get('loadQueueEntries', 1) == 2
    ranges = ' || '.join(f"(f_current >= 64'd{int(r['base'])} && f_current < 64'd{int(r['base']) + int(r['size'])})"
                        for r in parameters['memoryRegions'] if not r['device'] and int(r['size']) >= 8) or "1'b0"
    fields = dict(instruction_pc=64, instruction_instruction=32, instruction_tag=8, instruction_length=3,
                  nextPc=64, rd=5, rdWrite=1, address=64, storeData=64, memorySize=3, unsignedLoad=1, load=1, store=1,
                  atomic=1, instruction_predictedTaken=1, csrWrite=1, csrAddress=12, csrData=64, mret=1, sret=1, fenceI=1, sfenceVma=1, wfi=1)
    floating = parameters.get('floatingPointBits', 0)
    if floating: fields.update(fpWrite=1, fpFlags=5)
    bits = sum(fields.values())
    body = f'''  wire [{bits-1}:0] f_input_meta = {{{', '.join('input_bits_' + n for n in fields)}}};
  wire [{bits-1}:0] f_output_meta = {{{', '.join('output_bits_' + n for n in fields)}}};
  (* anyconst *) reg [{(bits-1).bit_length()-1}:0] f_meta_bit;
  wire f_fp_input = {"input_bits_fpWrite" if floating else "1'b0"};
  wire f_box = f_fp && f_size < {3 if floating == 64 else 2 if floating else 0};
  wire f_allowed = !f_split || ({ranges});
  wire f_dual = 1'b{int(dual)};
  wire f_cancel = {"cancel" if dual else "1'b0"};
  wire [7:0] f_transport_tag = {"{7'd0, f_slot}" if dual else "f_tag"};
  always @* assume(f_meta_bit < {bits});
'''
    if not parameters.get('enableUserMode'): body += '  always @* assume(privilege == 3);\n'
    body += r'''
  reg f_past = 0, f_owned = 0, f_pending = 0, f_done = 0, f_fault = 0, f_completed = 0;
  reg f_load, f_store, f_unsigned, f_split, f_fp, f_meta, f_value;
  reg f_slot = 0, f_offered = 0, f_killed = 0, f_poison = 0, f_prepared = 0, f_local = 0, f_cancel_pending = 0, f_cancel_unsent = 0;
  reg [63:0] f_address, f_data, f_cause, f_tval;
  reg [7:0] f_tag;
  reg [2:0] f_size, f_count;
  reg [3:0] f_offset;
  (* anyconst *) reg [5:0] f_bit;
  wire [3:0] f_width = 4'd1 << f_size;
  wire [63:0] f_current = f_address + f_offset;
  wire [3:0] f_remaining = f_width - f_offset;
  wire [2:0] f_child = !f_split ? f_size :
    f_remaining >= 4 && !f_current[1:0] ? 2 : f_remaining >= 2 && !f_current[0] ? 1 : 0;
  wire [3:0] f_next = f_offset + (4'd1 << f_child);
  wire f_accept = input_valid && input_ready;
  wire f_send = memory_request_valid && memory_request_ready;
  wire f_reply = memory_response_valid && memory_response_ready;
  wire f_match = memory_response_bits_tag == f_transport_tag;
  wire f_stop = f_dual && (f_cancel || f_killed || f_poison);
  wire f_input_split = (input_bits_address & ((64'd1 << input_bits_memorySize) - 1)) != 0;
  always @* begin
    assume(input_bits_memorySize <= 3 && !input_bits_atomic && (input_bits_load != input_bits_store));
    if (f_dual) assume(f_input_split);
    assume(!memory_response_valid || ((f_pending || f_send) && memory_response_bits_last));
  end
  always @(posedge clock) begin
    f_past <= 1;
    if (!f_past) assume(reset); else assume(!reset);
    if (reset) begin
      f_owned <= 0; f_pending <= 0; f_done <= 0; f_completed <= 0;
      f_slot <= 0; f_offered <= 0; f_killed <= 0; f_poison <= 0; f_prepared <= 0; f_local <= 0;
      f_cancel_pending <= 0; f_cancel_unsent <= 0;
    end
    else begin
      if (f_dual && f_local) begin f_local <= 0; f_done <= 1; end
      if (f_dual && f_owned && f_cancel) f_killed <= 1;
      if (f_cancel && f_owned && !f_done && f_pending) f_cancel_pending <= 1;
      if (f_cancel && f_owned && !f_done && !f_local && !f_pending && !f_offered && f_allowed && !f_fault) f_cancel_unsent <= 1;
      if (f_dual && f_reply && !f_match) f_poison <= 1;
      if (f_dual && (f_poison || f_cancel)) assert(!f_accept);
      if (f_accept) begin
        assert(!f_owned && (input_bits_instruction_fault || !input_bits_store || storeAllowed));
        f_owned <= 1; f_pending <= 0; f_offset <= 0; f_count <= 0;
        f_prepared <= 0; f_local <= f_dual && input_bits_instruction_fault; f_killed <= 0; f_offered <= 0;
        f_cancel_pending <= 0; f_cancel_unsent <= 0;
        f_address <= input_bits_address; f_data <= input_bits_storeData; f_size <= input_bits_memorySize;
        f_load <= input_bits_load; f_store <= input_bits_store; f_unsigned <= input_bits_unsignedLoad;
        f_split <= f_input_split; f_fp <= f_fp_input; f_tag <= input_bits_instruction_tag;
        f_meta <= f_input_meta[f_meta_bit]; f_value <= f_input_split ? 0 : input_bits_value[f_bit];
        f_done <= input_bits_instruction_fault && !f_dual; f_fault <= input_bits_instruction_fault;
        f_cause <= input_bits_instruction_cause; f_tval <= input_bits_instruction_tval;
      end
      assert(memory_response_ready == f_pending);
      if (f_owned) begin
        assert(f_output_meta[f_meta_bit] == f_meta);
        assert(output_valid == f_done && f_offset < f_width && f_count <= 4);
        if (!f_killed) assert(output_bits_instruction_fault == f_fault);
        if (f_fault && !f_killed) assert(output_bits_instruction_cause == f_cause && output_bits_instruction_tval == f_tval);
        if (f_load && !f_fault && !f_killed) assert(output_bits_value[f_bit] == f_value);
      end
      if (f_owned && !f_done && !f_pending && !f_local) begin
        f_prepared <= 1;
        if (!f_allowed && (!f_dual || !f_prepared)) begin
          f_done <= !f_dual; f_local <= f_dual; f_fault <= 1; f_cause <= f_store ? 7 : 5; f_tval <= f_current;
        end else if (f_dual && f_prepared && f_stop && !f_offered) f_local <= 1;
      end
      if (memory_request_valid) begin
        assert(f_owned && !f_done && !f_pending && f_allowed);
        assert(memory_request_bits_address == f_current && memory_request_bits_size == f_child);
        assert(memory_request_bits_data == (f_data >> (8 * f_offset)));
        assert(memory_request_bits_mask == (f_store ? (9'd1 << (1 << f_child)) - 1 : 0));
        assert(memory_request_bits_tag == f_transport_tag && memory_request_bits_write == f_store);
        if (f_stop) assert(f_offered);
        assert(!memory_request_bits_atomic && !memory_request_bits_fetch && !memory_request_bits_refillSize);
        assert(!memory_request_bits_cacheOperation && !memory_request_bits_atomicOperation && !memory_request_bits_scEligible);
        assert(f_next <= f_width && (f_current & ((64'd1 << f_child) - 1)) == 0);
      end
      if (memory_request_valid && !memory_request_ready) f_offered <= 1;
      if (f_send) begin f_pending <= 1; f_count <= f_count + 1; f_offered <= 0; end
      if (f_reply && (!f_dual || f_match)) begin
        assert(f_owned && f_pending && !f_done);
        f_pending <= 0;
        if (f_load) begin
          if (!f_split || (f_bit >= {f_offset, 3'b0} && {1'b0, f_bit} < {f_next, 3'b0}))
            f_value <= memory_response_bits_data[f_split ? f_bit - 8 * f_offset : f_bit];
          if (f_next == f_width && {1'b0, f_bit} >= {f_width, 3'b0})
            f_value <= f_box || (!f_unsigned && memory_response_bits_data[(8 << f_child) - 1]);
        end
        if (memory_response_bits_fault || !f_match || f_poison) begin
          f_done <= 1; f_fault <= 1; f_cause <= f_store ? 7 : 5; f_tval <= f_current;
        end else if (f_next == f_width || f_stop) f_done <= 1;
        else begin f_offset <= f_next; f_prepared <= 0; end
      end
      if (output_valid) begin
        assert(f_owned && f_done && !f_pending);
        if (output_ready) begin f_owned <= 0; f_done <= 0; f_completed <= 1; f_slot <= !f_slot; end
      end
      if (f_past && $past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address, memory_request_bits_data, memory_request_bits_size,
          memory_request_bits_mask, memory_request_bits_tag, memory_request_bits_write, memory_request_bits_privileged,
          memory_request_bits_cacheOperation, memory_request_bits_atomicOperation, memory_request_bits_scEligible}));
      end
      if (f_past && $past(!reset && output_valid && !output_ready)) begin
        assert(output_valid && $stable({f_output_meta, output_bits_value, output_bits_instruction_fault,
          output_bits_instruction_cause, output_bits_instruction_tval}));
      end
      if (f_past && $past(!reset && memory_response_valid && !memory_response_ready)) begin
        assume(memory_response_valid && $stable({memory_response_bits_data, memory_response_bits_fault,
          memory_response_bits_tag, memory_response_bits_last}));
      end
      cover(output_valid && f_split && f_load && !f_fault && !f_stop && f_count == 4);
      cover(output_valid && f_split && f_store && !f_fault && !f_stop && f_count == 4);
      cover(output_valid && f_split && f_fault && f_offset != 0 && f_count == 2);
      cover(memory_request_valid && f_split && f_offset != 0 && !memory_request_ready);
      cover(output_valid && f_split && !output_ready);
      cover(output_valid && f_split && f_fault && f_count == 0);
      cover(output_valid && f_fault && !f_split && f_count == 0);
      cover(output_valid && f_split && f_fault && f_count != 0 && !f_allowed);
      cover(output_valid && !f_fault && !f_stop && f_load && f_size < 3 && !f_unsigned && f_bit == 63 && f_value);
      cover(output_valid && !f_fault && !f_stop && f_load && f_size < 3 && f_unsigned && f_bit == 63 && !f_value);
      cover(f_reply && f_split && memory_response_bits_tag != f_tag);
      cover(f_accept && f_input_split && f_completed);
    end
  end
'''
    if dual:
        body = body.replace('      cover(output_valid && f_fault && !f_split && f_count == 0);\n', '')
        body += '''  wire [2:0] f_prefix_count = {2'b0, f_offset[0]} + {2'b0, f_offset[1]} + {2'b0, f_offset[2]};
  always @(posedge clock) if (!reset) begin
    assert(head == f_slot && tail == (f_slot ^ f_owned) && splitting == f_owned);
    if (!f_owned) assert(state == 0 && !offered);
    assert({contexts_0 != 0, contexts != 0} == (f_owned ? (2'b1 << f_slot) : 0));
    if (f_owned) assert(owner == f_slot && ((f_slot ? contexts_0 : contexts) == 2) == f_pending);
    assert(poisoned == f_poison);
    if (f_owned) begin
      assert(!(f_pending && (f_done || f_local)) && !(f_done && f_local));
      if (f_poison && !f_pending) assert(f_fault);
      assert(memory_request_bits_privileged == access_privileged);
      assert((f_slot ? killed_0 : killed) == f_killed && f_split && (f_load != f_store) && !output_bits_atomic && !scEligible);
      assert(f_size != 0 && f_size <= 3 && (f_address & (f_width - 4'd1)) != 0);
      if (f_load && !f_fault && !f_killed && !f_done && !f_local) begin
        assert((output_bits_value >> {f_offset, 3'b0}) == 0);
        if (f_bit >= {f_offset, 3'b0}) assert(!f_value);
      end
      if (f_offset != 0) assert((f_current & (f_offset ^ (f_offset - 4'd1))) == 0);
      if (f_next < f_width) assert((f_offset & (4'd1 << f_child)) == 0);
      assert(f_count <= f_prefix_count + 1);
      if (!f_done && !f_local) assert(f_count == f_prefix_count + f_pending);
      assert(output_bits_address == f_address && output_bits_memorySize == f_size && output_bits_storeData == f_data);
      assert({output_bits_load, output_bits_store, output_bits_unsignedLoad} == {f_load, f_store, f_unsigned});
      assert(activeAddress == f_address && activeSize == f_size && activeStore == f_storeACTIVE_ATOMIC_GUARD);
      assert(offset == f_offset[2:0] && offered == f_offered);
      if (f_offered) assert(!f_done && !f_local && !f_pending && state == 1);
      if (f_fault) assert(f_done || f_local);
      if (!f_done && !f_local && (f_pending || f_prepared)) assert(f_allowed);
      assert(f_pending ? state == 2 : f_local ? state == 3 : f_done ? (state == 0 || state == 3) : state == (f_prepared ? 1 : 4));
    end
  end
'''.replace('access_privileged', 'access_privileged' if parameters.get('enableUserMode') else "1'b1").replace('ACTIVE_ATOMIC_GUARD', ' && !activeAtomic' if parameters.get('enableA', True) else '')
        body += ''.join(f'''  always @(posedge clock) if (!reset) begin
    cover(output_valid && f_slot == {slot} && !f_fault && !f_stop && f_count == 4);
    cover(output_valid && f_slot == {slot} && f_killed && f_cancel_pending);
    cover(memory_request_valid && !memory_request_ready && f_cancel && f_offered && f_slot == {slot});
  end
''' for slot in range(2))
        body += '  always @(posedge clock) if (!reset) begin cover(output_valid && f_killed && f_cancel_unsent && f_count == 0); cover(f_poison && !f_pending && !f_owned); end\n'
    body = body.replace('cover(f_reply && f_split && memory_response_bits_tag != f_tag);', 'cover(f_reply && f_split && !f_match);')
    body += ''.join(f'  always @(posedge clock) if (!reset) cover(output_valid && !f_fault && !f_stop && f_size == {size});\n' for size in range(1 if dual else 0, 4))
    body += ''.join(f'  always @(posedge clock) if (!reset) cover(output_valid && f_split && f_fault && f_count == {count});\n' for count in (1, 2, 4))
    if floating:
        sizes = 'input_bits_memorySize == 2' + (' || input_bits_memorySize == 3' if floating == 64 else '') + (' || input_bits_memorySize == 1' if parameters.get('enableZfhmin') else '')
        body += f"  always @* if (input_bits_fpWrite) assume(input_bits_load && !input_bits_rdWrite && !input_bits_unsignedLoad && input_bits_fpFlags == 0 && ({sizes}));\n"
        body += f'  always @(posedge clock) if (!reset) cover(output_valid && f_fp && f_size == {1 if parameters.get("enableZfhmin") else 2} && f_bit == {16 if parameters.get("enableZfhmin") else 32} && !f_fault && !f_stop && f_value);\n'
    if parameters.get('pmpEntries'):
        body = body.replace('if (!f_allowed &&', 'if ((!f_allowed || !_pmp_allowed) &&')
        body = body.replace('assert(f_owned && !f_done && !f_pending && f_allowed);', 'assert(f_owned && !f_done && !f_pending && f_allowed && f_grant);')
        body += '''  reg [1:0] f_mode;
  reg f_grant;
  wire f_check = f_owned && !f_done && !f_local && !f_pending && !f_prepared;
  always @(posedge clock) if (!reset) begin
    if (f_accept) f_mode <= privilege;
    if (f_check) f_grant <= _pmp_allowed;
    if (f_owned) begin
      assert(privilege_0 == f_mode);
      if (!f_done && !f_local && (f_prepared || f_pending)) assert(f_grant);
    end
    cover(output_valid && f_fault && !f_killed && f_prepared && f_allowed && !f_grant && f_count == 0);
    cover(output_valid && f_fault && !f_killed && f_prepared && f_allowed && !f_grant && f_count != 0);
    cover(memory_request_valid && !memory_request_ready && f_grant && !_pmp_allowed && $changed(pmp_config));
  end
'''
    if not parameters.get('enableA', True):
        body = body.replace('!scEligible', '!memory_request_bits_scEligible')
    if dual and floating:
        body += '  always @(posedge clock) if (!reset && f_owned) assert(output_bits_fpWrite == f_fp);\n'
    if parameters.get('enableSsnpm'):
        body = body.replace('input_bits_address', 'formal_input_address')
        body = body.replace('f_current = f_address + f_offset;', "f_current = formal_pointer(f_address + f_offset, f_pointer_mask, 1'b0);")
        body += '''  reg f_pointer_mask;
  always @(posedge clock) if (f_accept) f_pointer_mask <= pointerMask;
  always @(posedge clock) if (!reset && f_owned) begin
    assert(pointerMask_0 == f_pointer_mask);
    if (f_pointer_mask) assert(f_address[63:57] == 0);
    cover(f_pointer_mask && f_address[63:57] == 0 && input_bits_address[63:57] != 0);
  end
'''
        body = pointer_contract(parameters) + body
    return 'LsuFragments', body, 'assign memory_request_bits_size =', "assign memory_request_bits_size = 3'h3 |"


def lsu_reads_case(parameters):
    assert parameters.get('loadQueueEntries') == 2 and not parameters.get('pmpEntries') and parameters.get('virtualAddressBits') == 0
    floating = parameters.get('floatingPointBits') and parameters.get('enableZfhmin')
    ranges = ' || '.join(f"(input_bits_address >= 64'd{int(r['base'])} && input_bits_address <= 64'd{int(r['base']) + int(r['size']) - 8})"
                         for r in parameters['memoryRegions'] if r['readable'] and not r['device'] and int(r['size']) >= 8)
    body = r'''
  reg q_past = 0, q_head = 0, q_tail = 0, q_poison = 0;
  reg [1:0] q_live = 0, q_pending = 0, q_done = 0, q_killed = 0, q_offered = 0, q_fault = 0, q_value;
  reg [63:0] q_pc[2], q_address[2];
  reg [7:0] q_tag[2];
  (* anyconst *) reg [5:0] q_bit;
  wire q_in = input_valid && input_ready;
  wire q_out = output_valid && output_ready;
  wire q_request = memory_request_valid && memory_request_ready;
  wire q_response = memory_response_valid && memory_response_ready;
  wire q_known = memory_response_bits_tag < 2 && q_pending[memory_response_bits_tag[0]];
  wire q_bypass = q_response && q_known && memory_response_bits_tag == q_head && memory_response_bits_last;
  wire q_resp_bit = memory_response_bits_data[q_bit];
  wire q_resp_fault = q_fault[q_head] || memory_response_bits_fault || !memory_response_bits_last || q_poison;
  always @* begin
    assume(input_bits_load && !input_bits_store && !input_bits_atomic && !input_bits_instruction_fault);
    assume(input_bits_memorySize == 3 && !input_bits_address[2:0] && (RANGES));
    assume(!memory_response_valid || q_pending != 0);
  end
  always @(posedge clock) begin
    q_past <= 1;
    if (!q_past) assume(reset); else assume(!reset);
    if (reset) begin
      q_head <= 0; q_tail <= 0; q_poison <= 0;
      q_live <= 0; q_pending <= 0; q_done <= 0; q_killed <= 0; q_offered <= 0; q_fault <= 0;
    end else begin
      if ($past(!reset && memory_response_valid && !memory_response_ready)) begin
        assume(memory_response_valid);
        assume($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));
      end
      if ($past(!reset && memory_request_valid && !memory_request_ready)) begin
        assert(memory_request_valid);
        assert($stable({memory_request_bits_address, memory_request_bits_data, memory_request_bits_size, memory_request_bits_mask,
          memory_request_bits_tag, memory_request_bits_write, memory_request_bits_atomic, memory_request_bits_atomicOperation,
          memory_request_bits_cacheOperation, memory_request_bits_privileged, memory_request_bits_refillSize, memory_request_bits_scEligible}));
      end
      if ($past(!reset && output_valid && !output_ready)) begin
        assert(output_valid);
        assert($stable({output_bits_value, output_bits_address, output_bits_instruction_pc, output_bits_instruction_tag,
          output_bits_instruction_fault, output_bits_instruction_cause, output_bits_instruction_tval}));
      end
      if (q_poison || cancel) assert(!q_in);
      if (memory_request_valid) begin
        assert(memory_request_bits_tag < 2 && q_live[memory_request_bits_tag[0]] && !q_pending[memory_request_bits_tag[0]]);
        assert(!memory_request_bits_write && !memory_request_bits_atomic && !memory_request_bits_fetch && memory_request_bits_size == 3);
        assert(memory_request_bits_address == q_address[memory_request_bits_tag[0]]);
        if (q_killed[memory_request_bits_tag[0]] || cancel || q_poison) assert(q_offered[memory_request_bits_tag[0]]);
      end
      if (output_valid) begin
        assert(q_live[q_head]);
        assert(q_done[q_head] || q_bypass || (!q_pending[q_head] && !q_offered[q_head] && (q_killed[q_head] || q_poison)));
        assert(output_bits_instruction_pc == q_pc[q_head] && output_bits_instruction_tag == q_tag[q_head]);
        assert(output_bits_address == q_address[q_head]);
        if (!q_killed[q_head]) begin
          assert(output_bits_instruction_fault == (q_done[q_head] ? q_fault[q_head] : q_bypass ? q_resp_fault : q_poison));
          if (!output_bits_instruction_fault) assert(output_bits_value[q_bit] == (q_bypass ? q_resp_bit : q_value[q_head]));
        end
      end
      for (integer n = 0; n < 2; n++) begin
        if (q_response && q_known && memory_response_bits_tag == n) begin
          q_value[n] <= memory_response_bits_data[q_bit];
          q_fault[n] <= q_fault[n] || memory_response_bits_fault || !memory_response_bits_last || q_poison;
          if (memory_response_bits_last) begin q_pending[n] <= 0; q_done[n] <= 1; q_offered[n] <= 0; end
        end
        if (q_out && q_head == n) begin q_live[n] <= 0; q_done[n] <= 0; q_pending[n] <= 0; q_offered[n] <= 0; end
        if (cancel && q_live[n]) q_killed[n] <= 1;
        if (q_in && q_tail == n) begin
          assert(!q_live[n]); q_live[n] <= 1; q_done[n] <= 0; q_killed[n] <= 0; q_offered[n] <= 0; q_fault[n] <= 0;
          q_pc[n] <= input_bits_instruction_pc; q_tag[n] <= input_bits_instruction_tag; q_address[n] <= input_bits_address;
        end
        if (memory_request_valid && !memory_request_ready && memory_request_bits_tag == n) q_offered[n] <= 1;
        if (q_request && memory_request_bits_tag == n) begin
          assert(q_live[n] && !q_pending[n] && !q_done[n]); q_pending[n] <= 1;
        end
      end
      if (q_in) q_tail <= !q_tail;
      if (q_out) q_head <= !q_head;
      if (q_response && !q_known) q_poison <= 1;
      cover(q_pending == 3);
      cover(q_pending[q_head] && q_done[!q_head]);
      cover(q_pending == 3 && cancel);
      cover(q_poison && q_pending == 0 && q_live == 0);
    end
  end
'''
    if floating:
        ranges = ' || '.join(f"(input_bits_address >= 64'd{int(r['base'])} && input_bits_address <= 64'd{int(r['base']) + int(r['size'])} - (64'd1 << input_bits_memorySize))"
                             for r in parameters['memoryRegions'] if r['readable'] and not r['device'] and int(r['size']) >= 8)
        body = body.replace('reg [7:0] q_tag[2];', 'reg [7:0] q_tag[2];\n  reg [2:0] q_size[2];\n'
                            '  reg q_unsigned[2], q_fp[2], q_rdwrite[2];\n  reg [4:0] q_flags[2], q_rd[2];')
        body = body.replace('assume(input_bits_memorySize == 3 && !input_bits_address[2:0] && (RANGES));',
                            f"assume(input_bits_memorySize <= 3 && (!input_bits_fpWrite || (input_bits_memorySize >= 1 && input_bits_memorySize <= {2 if parameters['floatingPointBits'] == 32 else 3})));\n    assume((input_bits_address & ((64'd1 << input_bits_memorySize) - 1)) == 0 && (RANGES));")
        body = body.replace('memory_request_bits_size == 3', 'memory_request_bits_size == q_size[memory_request_bits_tag[0]]')
        body = body.replace('q_address[n] <= input_bits_address;', 'q_address[n] <= input_bits_address;\n'
                            '          q_size[n] <= input_bits_memorySize; q_unsigned[n] <= input_bits_unsignedLoad; q_fp[n] <= input_bits_fpWrite;\n'
                            '          q_flags[n] <= input_bits_fpFlags; q_rd[n] <= input_bits_rd; q_rdwrite[n] <= input_bits_rdWrite;')
        body = body.replace('q_value[n] <= memory_response_bits_data[q_bit];',
                            f"q_value[n] <= q_bit < (7'd8 << q_size[n]) ? memory_response_bits_data[q_bit] : q_fp[n] && (7'd8 << q_size[n]) < {parameters['floatingPointBits']} ? 1'b1 : q_unsigned[n] ? 1'b0 : memory_response_bits_data[(7'd8 << q_size[n]) - 1];")
        body = body.replace('wire q_resp_bit = memory_response_bits_data[q_bit];',
                            f"wire q_resp_bit = q_bit < (7'd8 << q_size[q_head]) ? memory_response_bits_data[q_bit] : q_fp[q_head] && (7'd8 << q_size[q_head]) < {parameters['floatingPointBits']} ? 1'b1 : q_unsigned[q_head] ? 1'b0 : memory_response_bits_data[(7'd8 << q_size[q_head]) - 1];")
        body = body.replace('assert(output_bits_address == q_address[q_head]);',
                            'assert(output_bits_address == q_address[q_head]);\n'
                            '        assert({output_bits_memorySize, output_bits_unsignedLoad, output_bits_fpWrite, output_bits_fpFlags, output_bits_rd, output_bits_rdWrite}'
                            ' == {q_size[q_head], q_unsigned[q_head], q_fp[q_head], q_flags[q_head], q_rd[q_head], q_rdwrite[q_head]});')
        body = body.replace('output_bits_instruction_cause, output_bits_instruction_tval}', 'output_bits_instruction_cause, output_bits_instruction_tval,'
                            ' output_bits_memorySize, output_bits_unsignedLoad, output_bits_fpWrite, output_bits_fpFlags, output_bits_rd, output_bits_rdWrite}')
        body = body.replace('cover(q_pending == 3);', 'cover(q_pending == 3);\n      cover(q_pending == 3 && q_fp[0] && q_fp[1] && q_size[0] == 1 && q_size[1] == 1);')
        for slot in range(2):
            body = body.replace('cover(q_poison && q_pending == 0 && q_live == 0);', f"cover(q_poison && q_pending == 0 && q_live == 0);\n      cover(output_valid && !output_bits_instruction_fault && !q_killed[q_head] && (q_done[q_head] || q_bypass) && !q_poison && !cancel && q_head == {slot} && q_fp[q_head] && q_size[q_head] == 1 && (q_address[q_head] & 6) != 0 && q_bit == 16);")
    return 'LsuReads', body.replace('RANGES', ranges), 'assign memory_request_bits_tag =', "assign memory_request_bits_tag = 8'h1 ^"


def integer_cases(parameters):
    decode = r'''
  wire [31:0] i_word = input_bits_instruction;
  wire [6:0] i_opcode = i_word[6:0], i_funct7 = i_word[31:25];
  wire [2:0] i_funct3 = i_word[14:12];
  reg [4:0] i_operation;
  reg i_checked, i_registers, i_store, i_branch, i_csr;
  reg [63:0] i_immediate;
  always @* begin
    i_operation = 0; i_checked = 1; i_registers = 0; i_store = 0; i_branch = 0; i_csr = 0;
    i_immediate = {{52{i_word[31]}}, i_word[31:20]};
    case (i_opcode)
      7'h13: begin
        if (i_funct3 == 0) i_operation = 3;
        else if ((i_funct3 == 1 && i_word[31:26] == 0) ||
          (i_funct3 == 5 && (i_word[31:26] == 0 || i_word[31:26] == 16)) ||
          (i_funct3 != 1 && i_funct3 != 5)) i_operation = 21;
      end
      7'h33: begin
        i_registers = 1;
        if (i_funct7 == 0) i_operation = i_funct3 == 0 ? 4 : 22;
        else if (i_funct7 == 32 && (i_funct3 == 0 || i_funct3 == 5)) i_operation = 22;
        else if (i_funct7 == 1) i_operation = 14;
      end
      7'h1b: if (i_funct3 == 0 || (i_funct3 == 1 && i_funct7 == 0) ||
        (i_funct3 == 5 && (i_funct7 == 0 || i_funct7 == 32))) i_operation = 23;
      7'h3b: begin
        i_registers = 1;
        if (((i_funct3 == 0 || i_funct3 == 5) && (i_funct7 == 0 || i_funct7 == 32)) ||
          (i_funct3 == 1 && i_funct7 == 0)) i_operation = 24;
        if (i_funct7 == 1 && (i_funct3 == 0 || i_funct3 >= 4)) i_operation = 14;
      end
      7'h63: begin
        i_registers = 1; i_branch = 1;
        i_immediate = {{51{i_word[31]}}, i_word[31], i_word[7], i_word[30:25], i_word[11:8], 1'b0};
        if (i_funct3 == 0) i_operation = 5;
        else if (i_funct3 == 1 || i_funct3 >= 4) i_operation = 25;
      end
      7'h03: if (i_funct3 < 7) i_operation = i_funct3 == 2 ? 18 : i_funct3 == 3 ? 8 : i_funct3 == 6 ? 19 : 26;
      7'h23: begin
        i_registers = 1; i_store = 1;
        i_immediate = {{52{i_word[31]}}, i_word[31:25], i_word[11:7]};
        if (i_funct3 < 4) i_operation = i_funct3 == 2 ? 20 : i_funct3 == 3 ? 9 : 27;
      end
      7'h2f: begin
        i_registers = i_word[31:27] != 2; i_immediate = 0;
        if (A_ENABLED && (i_funct3 == 2 || i_funct3 == 3)) begin
          if (i_word[31:27] == 0) i_operation = i_funct3 == 3 ? 15 : 30;
          else if (i_word[31:27] == 1 || i_word[31:27] == 3 || i_word[31:27] == 4 || i_word[31:27] == 8 ||
            i_word[31:27] == 12 || i_word[31:27] == 16 || i_word[31:27] == 20 || i_word[31:27] == 24 || i_word[31:27] == 28 ||
            (i_word[31:27] == 2 && i_word[24:20] == 0)) i_operation = 30;
        end
      end
      7'h73: begin
        i_csr = 1;
        if (i_funct3 == 1) i_operation = 10;
        else if (i_funct3 == 2) i_operation = 11;
        else if (i_funct3 == 3 || i_funct3 >= 5) i_operation = 28;
        else i_checked = i_funct3 != 0;
      end
      default: i_checked = 0;
    endcase
    if (i_word == 32'h00000073 || i_word == 32'h00100073) begin
      assert(output_bits_operation == 12 && !output_bits_usesRs1 && !output_bits_usesRs2 && !output_bits_writesRd && !output_bits_serializing);
    end
    if (i_opcode == 7'h73 && i_funct3 == 0 && i_word != 32'h00000073 && i_word != 32'h00100073 && i_word != 32'h30200073) begin
      assert(output_bits_operation == (i_word == 32'h10500073 ? 29 : 0));
      assert(!output_bits_usesRs1 && !output_bits_usesRs2 && !output_bits_writesRd);
      assert(output_bits_serializing == (!input_bits_fault && i_word == 32'h10500073));
    end
    if (i_checked) begin
      assert(output_bits_operation == i_operation);
      assert(output_bits_rs1 == i_word[19:15] && output_bits_rs2 == i_word[24:20] && output_bits_rd == i_word[11:7]);
      assert(output_bits_usesRs1 == (!input_bits_fault && i_operation != 0 && !(i_csr && i_funct3[2])));
      assert(output_bits_usesRs2 == (!input_bits_fault && i_operation != 0 && i_registers));
      assert(output_bits_writesRd == (!input_bits_fault && i_operation != 0 && !i_store && !i_branch));
      assert(output_bits_serializing == (!input_bits_fault && i_operation != 0 && i_csr));
      if (i_operation != 0 && ((!i_csr && !i_registers) || i_store || i_branch || i_opcode == 7'h2f)) assert(output_bits_immediate == i_immediate);
    end
    cover(input_valid && !input_bits_fault && i_checked && i_operation == 0 && i_funct7 == 1);
    cover(input_valid && i_operation == 21 && i_word[25] && i_funct3 == 5);
    cover(input_valid && i_operation == 23 && i_funct3 == 5);
    cover(input_valid && i_operation == 28 && i_word[19:15] == 0);
    cover(input_valid && i_operation == 30 && i_word[31:27] == 2 && i_word[26:25] == 3);
    cover(input_valid && i_opcode == 7'h2f && i_funct3 == 1 && i_operation == 0);
  end
'''
    if parameters.get('enableVector'):
        decode = decode.replace(
            '    cover(input_valid && !input_bits_fault',
            "    if (i_opcode == 7'h57 && i_funct3 == 3'd2 && i_word[31:26] == 6'h10) begin\n"
            "      assert(output_bits_writesRd == (!input_bits_fault && (i_word[19:15] == 5'h00 || i_word[19:15] == 5'h10 || i_word[19:15] == 5'h11)));\n"
            "    end\n"
            '    cover(input_valid && !input_bits_fault',
            1,
        )
    if parameters.get('enableSupervisorMode'):
        decode = decode.replace("i_word == 32'h10500073 ? 29 : 0", "i_word == 32'h10500073 ? 29 : i_word == 32'h10200073 ? 31 : 0")
        decode = decode.replace("!input_bits_fault && i_word == 32'h10500073", "!input_bits_fault && (i_word == 32'h10500073 || i_word == 32'h10200073)")
    if parameters.get('virtualAddressBits') in (39, 48) or parameters.get('enableSvinval'):
        invalidation = "(i_word & 32'hfe007fff) == 32'h12000073"
        if parameters.get('enableSvinval'):
            invalidation += " || (i_word & 32'hfe007fff) == 32'h16000073"
        fence = invalidation + (" || i_word == 32'h18000073 || i_word == 32'h18100073" if parameters.get('enableSvinval') else '')
        decode = decode.replace("i_word == 32'h10200073 ? 31 : 0", "i_word == 32'h10200073 ? 31 : (" + fence + ") ? 16 : 0")
        decode = decode.replace("i_word == 32'h10200073)", "i_word == 32'h10200073 || " + fence + ")")
        if translation_banks(parameters) and (atomic_translation_entries(parameters) or any(parameters.get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries'))):
            decode = decode.replace('assert(!output_bits_usesRs1 && !output_bits_usesRs2 && !output_bits_writesRd);',
                "assert(output_bits_usesRs1 == (!input_bits_fault && (" + invalidation + ")) && output_bits_usesRs2 == output_bits_usesRs1 && !output_bits_writesRd);")
    execute = r'''
  wire [4:0] i_op = input_bits_decoded_operation;
  wire [31:0] i_word = input_bits_decoded_instruction_instruction;
  wire i_wfi = i_op == 29 && i_word == 32'h10500073;
  wire [2:0] i_function = i_word[14:12];
  wire [63:0] i_a = input_bits_operand1, i_b = input_bits_operand2, i_imm = input_bits_decoded_immediate;
  wire i_small = i_op == 23 || i_op == 24;
  wire i_immediate = i_op == 21 || i_op == 23;
  wire i_compressed = I_COMPRESSED;
  wire [63:0] i_rhs = i_immediate ? i_imm : i_b;
  wire [5:0] i_shift = i_small ? {1'b0, i_rhs[4:0]} : i_rhs[5:0];
  wire signed [63:0] i_signed_a = i_small ? {{32{i_a[31]}}, i_a[31:0]} : i_a;
  wire [63:0] i_arithmetic_shift = i_signed_a >>> i_shift;
  reg [63:0] i_result, i_expected;
  reg i_taken, i_write;
  wire [63:0] i_target = input_bits_decoded_instruction_pc + i_imm;
  wire [63:0] i_sequential = input_bits_decoded_instruction_pc + input_bits_decoded_instruction_length;
  wire [63:0] i_csr_source = i_function[2] ? {59'd0, i_word[19:15]} : i_a;
  always @* begin
    assume(!i_immediate || i_compressed || i_imm[5:0] == i_word[25:20]);
    case (i_function)
      0: i_result = !i_immediate && i_word[30] ? i_a - i_rhs : i_a + i_rhs;
      1: i_result = i_a << i_shift;
      2: i_result = {63'd0, $signed(i_a) < $signed(i_rhs)};
      3: i_result = {63'd0, i_a < i_rhs};
      4: i_result = i_a ^ i_rhs;
      5: i_result = i_word[30] ? i_arithmetic_shift :
        (i_small ? {32'd0, i_a[31:0]} : i_a) >> i_shift;
      6: i_result = i_a | i_rhs;
      7: i_result = i_a & i_rhs;
    endcase
    i_expected = i_small ? {{32{i_result[31]}}, i_result[31:0]} : i_result;
    assert(output_bits_wfi == i_wfi);
    assert(output_bits_atomic == (i_op == 15 || i_op == 30));
    if (i_op == 30) begin
      assert(output_bits_load == (i_word[31:27] != 3) && output_bits_store == (i_word[31:27] != 2));
      assert(output_bits_memorySize == {1'b0, i_function[1:0]} && !output_bits_unsignedLoad);
      assert(output_bits_address == i_a + i_imm && output_bits_storeData == i_b && output_bits_nextPc == i_sequential);
      assert(output_bits_instruction_fault == input_bits_decoded_instruction_fault);
      assert(!output_bits_csrWrite && !output_bits_mret && !output_bits_fenceI && !output_bits_wfi);
    end
    if (i_op == 29) begin
      assert(output_bits_nextPc == i_sequential && output_bits_instruction_fault == input_bits_decoded_instruction_fault);
      assert(!output_bits_load && !output_bits_store && !output_bits_csrWrite && !output_bits_mret);
    end
    case (i_function)
      0: i_taken = i_a == i_b;
      1: i_taken = i_a != i_b;
      4: i_taken = $signed(i_a) < $signed(i_b);
      5: i_taken = $signed(i_a) >= $signed(i_b);
      6: i_taken = i_a < i_b;
      7: i_taken = i_a >= i_b;
      default: i_taken = 0;
    endcase
    i_write = i_function[1:0] == 1 || input_bits_decoded_rs1 != 0;
    if (i_op >= 21 && i_op <= 24 && (!i_small || i_function == 0 || i_function == 1 || i_function == 5)) begin
      assert(output_bits_value == i_expected && output_bits_nextPc == i_sequential);
      assert(output_bits_instruction_fault == input_bits_decoded_instruction_fault);
      assert(!output_bits_load && !output_bits_store && !output_bits_csrWrite);
    end
    if (i_op == 25 && (i_function == 1 || i_function >= 4)) begin
      assert(output_bits_nextPc == (i_taken ? i_target : i_sequential));
      assert(output_bits_instruction_fault == (input_bits_decoded_instruction_fault || (i_taken && i_target[1:0] != 0)));
      if (!input_bits_decoded_instruction_fault && i_taken && i_target[1:0] != 0)
        assert(output_bits_instruction_cause == 0 && output_bits_instruction_tval == i_target);
      assert(!output_bits_load && !output_bits_store && !output_bits_csrWrite);
    end
    if (i_op == 26 || i_op == 27) begin
      assert(output_bits_load == (i_op == 26) && output_bits_store == (i_op == 27));
      assert(output_bits_address == i_a + i_imm && output_bits_storeData == i_b);
      assert(output_bits_memorySize == {1'b0, i_function[1:0]});
      assert(output_bits_unsignedLoad == (i_op == 26 && i_function[2]));
    end
    if ((i_op == 28 || i_op == 10 || i_op == 11) && i_function != 0 && i_function != 4 &&
        input_bits_decoded_rs1 == i_word[19:15] &&
        (i_op == 28 ? (i_function == 3 || i_function >= 5) : i_function == (i_op == 10 ? 1 : 2))) begin
      assert(output_bits_value == csrValue && output_bits_csrData == i_csr_source && output_bits_csrWrite == i_write);
      assert(csrAddress == i_word[31:20] && output_bits_csrAddress == i_word[31:20]);
      assert(output_bits_instruction_fault == (input_bits_decoded_instruction_fault || !csrLegal || (i_write && i_word[31:30] == 3)));
      if (!input_bits_decoded_instruction_fault && (!csrLegal || (i_write && i_word[31:30] == 3)))
        assert(output_bits_instruction_cause == 2 && output_bits_instruction_tval == {32'd0, i_word});
    end
    cover(input_valid && i_op == 21 && i_function == 1 && i_rhs[5]);
    cover(input_valid && i_op == 24 && i_function == 5 && i_a[63] != i_a[31] && i_word[30]);
    cover(input_valid && i_op == 25 && i_taken && i_target[1:0] != 0);
    cover(input_valid && !input_bits_decoded_instruction_fault && i_op == 28 && i_function == 7 &&
      !i_write && csrLegal && input_bits_decoded_rs1 == i_word[19:15]);
  end
'''
    decode = decode.replace('A_ENABLED', str(int(parameters.get('enableA', True))))
    if not parameters.get('enableA', True):
        decode = decode.replace('i_operation == 30 && i_word[31:27] == 2', "i_opcode == 7'h2f && i_operation == 0 && i_word[31:27] == 2")
    if not parameters.get('enableM', True):
        decode = decode.replace('if (i_funct7 == 1', 'if (0 && i_funct7 == 1')
    if parameters.get('enableUserMode'):
        execute = execute.replace('i_sequential && output_bits_instruction_fault == input_bits_decoded_instruction_fault',
                                  'i_sequential && output_bits_instruction_fault == (input_bits_decoded_instruction_fault || (i_wfi && !wfiLegal))')
    execute = execute.replace('I_COMPRESSED', 'input_bits_decoded_instruction_length == 3\'d2' if parameters.get('enableC') else "1'b0")
    if parameters.get('enableC'):
        execute = execute.replace('i_target[1:0] != 0', 'i_target[0] != 0')
    extended = dict(BITMANIP_ENCODINGS, **{name: entry for name, entry in SCALAR_ENCODINGS.items() if entry[0] == 'Zicond'})
    excluded, classification = [], ''
    for extension, encoding, mask in extended.values():
        if not parameters.get('enable' + extension):
            continue
        predicate = f"(i_word & 32'h{mask:x}) == 32'h{encoding:x}"
        register = encoding & 127 in (0x33, 0x3b) and mask != 0xfff0707f
        classification += f'    if ({predicate}) begin i_operation={22 if register else 21}; i_registers={int(register)}; i_checked=1; end\n'
        excluded.append(predicate)
    mop = "((i_word & 32'hb3c0707f)==32'h81c04073 || (i_word & 32'hb200707f)==32'h82004073)"
    if parameters.get('enableZimop'):
        classification += f'    if ({mop}) begin i_operation=3; i_registers=0; i_csr=0; i_immediate=0; end\n'
        decode = decode.replace('output_bits_rs1 == i_word[19:15]', f'output_bits_rs1 == ({mop} ? 0 : i_word[19:15])')
    decode = decode.replace('    if (i_checked) begin', classification + '    if (i_checked) begin')
    if excluded:
        execute = execute.replace('if (i_op >= 21', 'if (input_bits_decoded_exCtrl == 0 && !(' + ' || '.join(excluded) + ') && i_op >= 21')
    if parameters.get('floatingPointBits'):
        decode += "  always @* if (i_opcode == 7'h73 || i_opcode == 7'h0f) assert(!output_bits_floating);\n"
    return [('IntegerDecode', decode, 'assign output_bits_usesRs1 =', "assign output_bits_usesRs1 = 1'h0 &"),
            ('IntegerExecute', execute, 'assign output_bits_csrData =', "assign output_bits_csrData = 64'h0 &")]




def zkt_inventory(parameters):
    entries = [('lui', 0x37, 0x7f, 4, '1'), ('auipc', 0x17, 0x7f, 4, '1')]
    for opcode, names in ((0x13, 'addi slli slti sltiu xori srli ori andi'), (0x33, 'add sll slt sltu xor srl or and')):
        for function, name in enumerate(names.split()):
            entries.append((name, opcode | function << 12, 0xfc00707f if opcode == 0x13 and function in (1, 5) else 0xfe00707f if opcode == 0x33 else 0x707f, 4, '1'))
    entries += [('srai', 0x40005013, 0xfc00707f, 4, '1'), ('sub', 0x40000033, 0xfe00707f, 4, '1'), ('sra', 0x40005033, 0xfe00707f, 4, '1')]
    for opcode, names in ((0x1b, ('addiw', 'slliw', 'srliw', 'sraiw')), (0x3b, ('addw', 'sllw', 'srlw', 'subw', 'sraw'))):
        for name in names:
            function = 1 if name.startswith('sll') else 5 if name.startswith(('srl', 'sra')) else 0
            entries.append((name, opcode | function << 12 | (0x40000000 if name.startswith(('sub', 'sra')) else 0), 0x707f if name == 'addiw' else 0xfe00707f, 4, '1'))
    if parameters.get('enableM', True):
        entries += [(name, 0x33 | 0x2000000 | function << 12, 0xfe00707f, 4, '1') for function, name in enumerate(('mul', 'mulh', 'mulhsu', 'mulhu'))]
        entries += [ ('mulw', 0x200003b, 0xfe00707f, 4, '1')]
    for name, (extension, encoding, mask) in dict(BITMANIP_ENCODINGS, **SCALAR_ENCODINGS).items():
        if name in {'andn', 'orn', 'xnor', 'rol', 'ror', 'rori', 'rolw', 'rorw', 'roriw', 'rev8', 'czero.eqz', 'czero.nez'} and parameters.get('enable' + extension):
            entries.append((name, encoding, mask, 4, '1'))
    if parameters.get('enableC'):
        immediate = '(|{raw[12],raw[6:2]})'
        entries += [(name, encoding, mask, 2, guard) for name, encoding, mask, guard in (
            ('c.addi', 0x0001, 0xe003, f'raw[11:7]!=0 && {immediate}'), ('c.addiw', 0x2001, 0xe003, 'raw[11:7]!=0'),
            ('c.lui', 0x6001, 0xe003, f'raw[11:7]!=0 && raw[11:7]!=2 && {immediate}'),
            ('c.srli', 0x8001, 0xec03, immediate), ('c.srai', 0x8401, 0xec03, immediate), ('c.andi', 0x8801, 0xec03, '1'),
            ('c.sub', 0x8c01, 0xfc63, '1'), ('c.xor', 0x8c21, 0xfc63, '1'), ('c.or', 0x8c41, 0xfc63, '1'), ('c.and', 0x8c61, 0xfc63, '1'),
            ('c.subw', 0x9c01, 0xfc63, '1'), ('c.addw', 0x9c21, 0xfc63, '1'), ('c.slli', 0x0002, 0xe003, f'raw[11:7]!=0 && {immediate}'),
            ('c.mv', 0x8002, 0xf003, 'raw[11:7]!=0 && raw[6:2]!=0'), ('c.add', 0x9002, 0xf003, 'raw[11:7]!=0 && raw[6:2]!=0'))]
        if parameters.get('enableZcb'):
            entries += [('c.not', 0x9c75, 0xfc7f, 2, '1'), ('c.zext.b', 0x9c61, 0xfc7f, 2, '1')]
            if parameters.get('enableM', True):
                entries += [('c.mul', 0x9c41, 0xfc63, 2, '1')]
    return entries


def zkt_control_case(sources, parameters):
    entries = zkt_inventory(parameters)
    text = 'module formal_zkt_control(input clock,reset);\n'
    text += '  (* anyseq *) reg [31:0] raw;\n  (* anyseq *) reg [63:0] pc,a0,b0,a1,b1;\n  (* anyseq *) reg input_valid,sink_ready;\n  (* anyseq *) reg [2:0] length;\n  (* anyseq *) reg [6:0] selected;\n'
    text += f'  always @* begin assume(selected<{len(entries)}); assume(pc[{0 if parameters.get("enableC") else 1}:0]==0);\n'
    for index, (_, encoding, mask, length, guard) in enumerate(entries):
        text += f"    if(selected=={index}) assume(length=={length} && (raw & 32'h{mask:x})==32'h{encoding:x} && ({guard}));\n"
    text += '  end\n'
    observations = {}
    for copy in range(2):
        for module, stage in (('Decode', 'd'), ('Issue', 'i'), ('Execute', 'e')):
            pins = []
            for direction, width, pin in module_ports(sources['DitDahA1' + module + '.sv']):
                if direction == 'output':
                    value = f'{stage}{copy}_{pin}'
                    text += f'  wire {width} {value};\n'
                    if not copy:
                        observations[stage, pin] = value
                elif pin in ('clock', 'reset'):
                    value = pin
                elif pin == 'output_ready':
                    value = {'d': f'i{copy}_input_ready', 'i': f'e{copy}_input_ready', 'e': 'sink_ready'}[stage]
                elif pin == 'input_valid':
                    value = {'d': 'input_valid', 'i': f'd{copy}_output_valid', 'e': f'i{copy}_output_valid'}[stage]
                elif pin.startswith('input_bits_') and stage != 'd':
                    value = f'{"d" if stage == "i" else "i"}{copy}_output_bits_' + pin.removeprefix('input_bits_')
                else:
                    value = dict(input_bits_instruction='raw', input_bits_pc='pc', input_bits_length='length', rdata1=f'read{copy}_1', rdata2=f'read{copy}_2', privilege="2'd3", csrLegal="1'b1", fpEnabled="1'b1", wfiLegal="1'b1", sretLegal="1'b1", sfenceLegal="1'b1").get(pin, "'0")
                pins.append(f'.{pin}({value})')
            text += f'  DitDahA1{module} {stage}{copy}({", ".join(pins)});\n'
        text += f'  wire [63:0] read{copy}_1=i{copy}_raddr1==0?0:a{copy};\n  wire [63:0] read{copy}_2=i{copy}_raddr2==0?0:i{copy}_raddr2==i{copy}_raddr1?read{copy}_1:b{copy};\n'
    text += '  always @* begin\n'
    for (stage, pin), value in observations.items():
        if pin not in ('output_bits_value', 'output_bits_address', 'output_bits_storeData', 'output_bits_csrData', 'output_bits_operand1', 'output_bits_operand2', 'output_bits_operand3'):
            text += f'    assert({value}=={stage}1_{pin});\n'
    text += '    assert(d0_input_ready==sink_ready && e0_output_valid==input_valid);\n'
    text += '    assert(!e0_output_bits_instruction_fault && e0_output_bits_rdWrite && e0_output_bits_nextPc==pc+length);\n'
    for field in ('load', 'store', 'atomic', 'csrWrite', 'mret', 'sret', 'wfi', 'fenceI', 'sfenceVma', 'fpWrite', 'fpFlags'):
        if ('e', 'output_bits_' + field) in observations:
            text += f'    assert(e0_output_bits_{field}==0);\n'
    if ('d', 'output_bits_floating') in observations:
        text += '    assert(!d0_output_bits_floating);\n'
    if parameters.get('enableC') and parameters.get('enableZcb') and parameters.get('enableM', True):
        text += "    if(length==2 && (raw & 32'hfc63)==32'h9c41) assert(d0_output_bits_operation==14 && d0_output_bits_functionCode==0 && d0_output_bits_usesRs1 && d0_output_bits_usesRs2 && !d0_output_bits_serializing && i0_output_bits_decoded_functionCode==0);\n"
    for index, (name, *_fields) in enumerate(entries):
        text += f'    cover(input_valid && sink_ready && selected=={index});\n'
        if name.startswith('czero.'):
            text += f'    cover(input_valid && sink_ready && selected=={index} && i0_raddr1!=0 && i0_raddr2!=0 && i0_raddr1!=i0_raddr2 && read0_1!=read1_1 && read0_2==0 && read1_2!=0);\n'
    text += '    cover(input_valid && !sink_ready && read0_1!=read1_1);\n  end\nendmodule\n'
    return 'ZktControl', text, 'assign output_valid = input_valid;', 'assign output_valid = input_valid & ~input_bits_operand1[0];'


def rvfi_execute_case(sources):
    text = 'module formal_rvfi_execute(input clock,reset);\n'
    text += "  (* anyseq *) reg [31:0] raw_fields;\n  wire [31:0] raw=(raw_fields & ~32'hfe00707f)|32'hRVFI_ENCODING;\n  (* anyseq *) reg [63:0] pc,source1,source2;\n  (* anyseq *) reg sink_ready;\n"
    stages = (('Decode', 'd'), ('Issue', 'i'), ('Execute', 'e'))
    for module, stage in stages:
        pins = []
        for direction, width, pin in module_ports(sources['DitDahA1' + module + '.sv']):
            if direction == 'output':
                value = stage + '_' + pin
                text += f'  wire {width} {value};\n'
            elif pin in ('clock', 'reset'):
                value = pin
            elif pin == 'output_ready':
                value = {'d': 'i_input_ready', 'i': 'e_input_ready', 'e': 'sink_ready'}[stage]
            elif pin == 'input_valid':
                value = {'d': "1'b1", 'i': 'd_output_valid', 'e': 'i_output_valid'}[stage]
            elif pin.startswith('input_bits_') and stage != 'd':
                value = ('d' if stage == 'i' else 'i') + '_output_bits_' + pin.removeprefix('input_bits_')
            else:
                value = dict(input_bits_instruction='raw', input_bits_pc='pc', input_bits_length="3'd4",
                             rdata1='read1', rdata2='read2', privilege="2'd3", csrLegal="1'b1",
                             fpEnabled="1'b1", wfiLegal="1'b1", sretLegal="1'b1", sfenceLegal="1'b1").get(pin, "'0")
            pins.append(f'.{pin}({value})')
        text += f'  DitDahA1{module} {stage}({", ".join(pins)});\n'
    text += r"""
  wire [63:0] read1=i_raddr1==0?0:source1;
  wire [63:0] read2=i_raddr2==0?0:i_raddr2==i_raddr1?read1:source2;
  wire spec_valid,spec_trap;
  wire [4:0] spec_rs1,spec_rs2,spec_rd;
  wire [63:0] spec_value,spec_pc;
  rvfi_insn_RVFI_MODEL spec(.rvfi_valid(1'b1),.rvfi_insn(raw),.rvfi_pc_rdata(pc),
    .rvfi_rs1_rdata(read1),.rvfi_rs2_rdata(read2),.rvfi_mem_rdata(64'd0),
    .spec_valid(spec_valid),.spec_trap(spec_trap),.spec_rs1_addr(spec_rs1),.spec_rs2_addr(spec_rs2),
    .spec_rd_addr(spec_rd),.spec_rd_wdata(spec_value),.spec_pc_wdata(spec_pc),
    .spec_mem_addr(),.spec_mem_rmask(),.spec_mem_wmask(),.spec_mem_wdata());
  always @* begin
    assume(pc[1:0]==0);
    assert(spec_valid);
    assert(i_raddr1==spec_rs1 && i_raddr2==spec_rs2);
    assert(i_output_bits_operand1==read1 && i_output_bits_operand2==read2);
    assert(d_input_ready==sink_ready && e_output_valid);
    assert(e_output_bits_instruction_instruction==raw && e_output_bits_instruction_pc==pc);
    assert(!spec_trap && !e_output_bits_instruction_fault);
    assert(e_output_bits_rd==spec_rd && e_output_bits_rdWrite);
    if(spec_rd!=0) assert(e_output_bits_value==spec_value);
    assert(e_output_bits_nextPc==spec_pc);
    assert(!e_output_bits_load && !e_output_bits_store && !e_output_bits_atomic && !e_output_bits_csrWrite &&
      !e_output_bits_mret && !e_output_bits_sret && !e_output_bits_fenceI && !e_output_bits_sfenceVma && !e_output_bits_wfi);
    cover(e_output_valid && spec_rd!=0 && source1!=source2 && sink_ready);
    cover(e_output_valid && spec_rd==0 && source1[63] && !sink_ready);
    cover(e_output_valid && spec_rs1==0 && spec_rs2!=0);
    cover(e_output_valid && spec_rs1==spec_rs2 && spec_rs1!=0);
  end
endmodule
"""
    return 'RvfiExecute', text, 'assign output_bits_value =', "assign output_bits_value = 64'h1 ^"


def debug_csr_case(parameters):
    alignment = 1 if parameters.get('enableC') else 2
    modes = [3] + ([0] if parameters.get('enableUserMode') else []) + ([1] if parameters.get('enableSupervisorMode') else [])
    valid = lambda field: '(' + ' || '.join(f"{field}==2'd{mode}" for mode in modes) + ')'
    body = f'''
  reg debug_past=0;
  always @(posedge clock) begin
    debug_past<=1;
    if(!debug_past) assume(reset); else assume(!reset);
    assume(!debug_enter || !debug_mode);
    assume(!debug_dret || debug_mode);
    assume(!(debug_enter && debug_dret));
    if(debug_mode) assume(!trap && !mret && !sret);
    if(debug_enter || debug_dret) assume(!trap && !write && !mret && !sret);
    if(debug_past && !reset) begin
      assert(dcsr[11:9]==dcsr[11:9]);
      assert({valid('dcsr[1:0]')} && {valid('privilege')});
      {"assert(" + valid('status[12:11]') + ");" if parameters.get('enableUserMode') else ''}
      if(debug_mode) assert(privilege==3 && !debug_step);
      if(readAddress>=12'h7b0 && readAddress<=12'h7b2) assert(legal==debug_mode);
      if(readAddress==12'h7b0) begin
        assert(readData[63:32]==0 && readData[31:28]==4);
        assert(readData[11:9]==dcsr[11:9] && readData[4]);
      end
      if(readAddress==12'h301) assert(legal==(privilege==3) && readData==64'h{Model(parameters, {}, {}).csrs[0x301]:016x});
      if($past(!reset && debug_enter)) begin
        assert(debug_mode);
        assert(dpc==($past(debug_pc) & 64'h{((1<<64)-(1<<alignment)):016x}));
        assert(dcsr[8:6]==$past(debug_cause) && dcsr[1:0]==$past(privilege));
      end
      if($past(!reset && debug_dret)) begin
        assert(!debug_mode && privilege==$past(dcsr[1:0]));
        if($past(dcsr[1:0])!=3) assert(!status[17]);
      end
      if($past(!reset && !debug_enter)) begin
        assert(dcsr[8:6]==$past(dcsr[8:6]));
        if(!$past(debug_mode && write && writeAddress==12'h7b1)) assert(dpc==$past(dpc));
      end
      if($past(!reset && !debug_enter && debug_mode && write && writeAddress==12'h7b1))
        assert(dpc==($past(writeData) & 64'h{((1<<64)-(1<<alignment)):016x}));
      cover(debug_mode && readAddress==12'h7b1 && legal && readData[40]);
      cover(debug_dret && dcsr[1:0]=={0 if parameters.get('enableUserMode') else 3});
      cover(!debug_mode && debug_step);
      cover(debug_mode && write && writeAddress==12'h7b0 && writeData[8:6]!=dcsr[8:6]);
    end
  end
'''
    if parameters.get('debugBase') is not None:
        body += r'''
  reg [63:0] q_scratch1;
  always @(posedge clock) begin
    if (reset) q_scratch1 <= 0;
    else if (debug_mode && write && writeAddress == 'h7b3) q_scratch1 <= writeData;
    if (!reset) assert(dscratch1 == q_scratch1);
    if (!reset && readAddress == 'h7b3) assert(legal == debug_mode && readData == q_scratch1);
  end
'''
    if parameters.get('enableHypervisorMode'):
        body += r'''
  always @(posedge clock) if (debug_past && !reset) begin
    assert(!virtualMode || privilege != 3);
    assert(!dcsr[5] || dcsr[1:0] != 3);
    if (debug_mode) begin
      assert(!virtualMode && dataPrivilege == (status[17] ? status[12:11] : 3));
      assert(dataVirtualMode == (status[17] && status[12:11] != 3 && status[39]));
    end else assert(debug_ebreak == (virtualMode ? (privilege == 1 ? dcsr[17] : dcsr[16]) :
      privilege == 3 ? dcsr[15] : privilege == 1 ? dcsr[13] : dcsr[12]));
    if ($past(!reset && debug_enter)) assert(dcsr[5] == $past(virtualMode));
    if ($past(!reset && debug_dret)) assert(virtualMode == ($past(dcsr[1:0]) != 3 && $past(dcsr[5])));
    if ($past(!reset && debug_mode && write && writeAddress == 12'h7b0 && !debug_enter && !debug_dret)) begin
      assert(dcsr[17:16] == $past(writeData[17:16]));
      assert(dcsr[5] == ($past(writeData[1:0]) != 2 && $past(writeData[1:0]) != 3 && $past(writeData[5])));
    end
    cover(debug_enter && virtualMode && privilege == 1);
    cover(debug_dret && dcsr[5] && dcsr[1:0] == 0);
    cover(!debug_mode && virtualMode && privilege == 1 && debug_ebreak);
    cover(debug_mode && dataVirtualMode && dataPrivilege == 0);
  end
'''
    return ('DebugCsr', body, 'assign debug_mode =', "assign debug_mode = 1'h0 &")


def floating_csr_case(parameters):
    supervisor = int(parameters.get('enableSupervisorMode', False))
    body = f"""
  reg fp_past=0;
  reg [1:0] fp_state;
  reg [4:0] fp_exceptions;
  reg [2:0] fp_rounding;
  always @(posedge clock) begin
    fp_past<=1;
    if(!fp_past) assume(reset); else assume(!reset);
    if(reset)begin fp_state<=0;fp_exceptions<=0;fp_rounding<=0;end
    else begin
      if(write && (writeAddress==12'h300 || ({supervisor} && writeAddress==12'h100))) fp_state<=writeData[14:13];
      if(fpDirty) begin fp_state<=3;fp_exceptions<=fp_exceptions|fpFlags;end
      if(write && fp_state!=0 && writeAddress>=1 && writeAddress<=3)begin
        fp_state<=3;
        fp_exceptions<=writeAddress==2?fp_exceptions:writeData[4:0];
        fp_rounding<=writeAddress==1?fp_rounding:writeAddress==2?writeData[2:0]:writeData[7:5];
      end
    end
  end
  always @* if(fp_past && !reset)begin
    assert((status & 64'h8000000000006000)==0);
    assert(fs==fp_state && fcsr=={{fp_rounding,fp_exceptions}});
    assert(fpEnabled==(fp_state!=0) && roundingMode==fp_rounding);
    if(readAddress>=1 && readAddress<=3)begin
      assert(legal==(fp_state!=0));
      assert(readData==(readAddress==1?{{59'd0,fp_exceptions}}:readAddress==2?{{61'd0,fp_rounding}}:{{56'd0,fp_rounding,fp_exceptions}}));
    end
    if(readAddress==12'h300 || ({supervisor} && readAddress==12'h100))
      assert(readData[14:13]==fp_state && readData[63]==(fp_state==3));
    cover(fp_state==1 && legal && readAddress==3);
    cover(fp_state==3 && fp_rounding==7 && fp_exceptions==31);
    cover(fp_state==2 && trap && mret);
    cover(fp_state==0 && !legal && readAddress==1 && fp_exceptions!=0);
  end
"""
    return ('FloatingCsr', body, 'assign fpEnabled =', "assign fpEnabled = 1'h0 &")


def floating_fpu_case(parameters):
    body = r'''
  reg fp_past=0, fp_owned, fp_complete;
  reg [1:0] fp_kind, fp_format;
  reg [68:0] fp_result;
  wire [4:0] fp_op = input_bits_instruction[31:27];
  wire [4:0] fp_rs = input_bits_instruction[24:20];
  wire [1:0] fp_fmt = input_bits_instruction[26:25];
  wire fp_regular = input_bits_instruction[6:0] == 7'h53;
  wire fp_cross = fp_regular && fp_op == 8 && (fp_rs <= 1 || fp_rs == 8);
  wire fp_move = fp_regular && (fp_op == 30 || (fp_op == 28 && !input_bits_instruction[14:12]));
  wire fp_half = ZFH && fp_fmt == 2 && !fp_cross && !fp_move;
  wire fp_double = fp_fmt == 1 || (ZFHMIN && fp_fmt == 2 && fp_cross && fp_rs == 1);
  wire [1:0] fp_target = fp_double ? 1 : fp_half ? 2 : 0;
  wire fp_div = fp_regular && (fp_op == 3 || fp_op == 11);
  wire [1:0] fp_next = fp_div ? 1 : (fp_double && FLEN == 32) ? 0 :
    (!fp_regular || fp_op <= 2) ? 2 : (fp_op == 8 || fp_op == 24 || fp_op == 26) ? 3 : 0;
  wire fp_take = input_valid && input_ready;
  always @(posedge clock) begin
    fp_past <= 1;
    if(!fp_past) assume(reset); else assume(!reset);
    if(reset) begin fp_owned <= 0; fp_complete <= 0; end
    else begin
      assert(!(busy && valid) && fp_owned == (busy || valid));
      assert(fp_complete == valid && output_valid == (fp_owned && fp_complete));
      assert(input_ready == (!fp_owned && !(fp_div && fp_double && FLEN == 32)));
      if(output_valid) assert({output_bits_value, output_bits_flags} == fp_result);
      if(fp_take) begin
        assert(!fp_owned);
        fp_owned <= 1;
        fp_complete <= !fp_next;
        fp_format <= fp_target;
        fp_kind <= fp_next;
        fp_result <= 0;
      end
      FORMAT_CHECKS
      if(output_valid && output_ready) begin fp_owned <= 0; fp_complete <= 0; end
      if($past(!reset && output_valid && !output_ready))
        assert(output_valid && $stable({output_bits_value,output_bits_flags}));
      cover(fp_take && fp_div);
      cover(output_valid && !output_ready && fp_format == STALL_FORMAT);
      cover(output_valid && output_ready && fp_format == 0);
    end
  end
'''
    body = body.replace('STALL_FORMAT', str(int(parameters['floatingPointBits'] == 64)))
    return ('FloatingFpu', body, 'assign output_valid = valid;', 'assign output_valid = valid | busy;')


def floating_format_checks(files, sources, parameters):
    checks = []
    for index, width in enumerate((32, 64, 16)):
        if width == 64 and parameters['floatingPointBits'] != 64 or width == 16 and not parameters.get('enableZfh'):
            continue
        name = f'DitDahA1Float{width}'
        _, pins = instance_ports(files['DitDahA1Fpu.sv'], name)[0]
        # Each abstract format may finish an accepted request at any later cycle.
        model = [header(sources[name + '.sv'])]
        for direction, size, pin in module_ports(sources[name + '.sv']):
            if direction == 'output' and pin.endswith(('_value', '_flags')):
                model.append(f'  (* anyseq *) reg {size} arbitrary_{pin};')
                model.append(f'  assign {pin} = arbitrary_{pin};')
        model.append('  assign divideReady = !dividePending;')
        checks.append(f'''
      assert(!({pins['divideReady']}) == (busy && fp_format == {index} && fp_kind == 1));
      if(fp_take && fp_target == {index})
        fp_result <= {{{pins['immediate_value']}, {pins['immediate_flags']}}};''')
        for kind, resource in enumerate(('divide', 'arithmetic', 'conversion'), 1):
            payload = 'division' if kind == 1 else resource
            model.append(f'''
  reg {resource}Pending;
  (* anyseq *) reg {resource}Finish;
  assign {resource}Done = {resource}Pending && {resource}Finish;
  always @(posedge clock) begin
    if(reset) {resource}Pending <= 0;
    else begin
      if({resource}Done) {resource}Pending <= 0;
      if({resource}Valid) begin assert(!{resource}Pending); {resource}Pending <= 1; end
    end
  end''')
            checks.append(f'''
      assert(({pins[resource+'Valid']}) == (fp_take && fp_target == {index} && fp_next == {kind}));
      if({pins[resource+'Done']}) begin
        assert(busy && !fp_complete && fp_format == {index} && fp_kind == {kind});
        fp_complete <= 1;
        fp_result <= {{{pins[payload+'_value']}, {pins[payload+'_flags']}}};
      end''')
        files[name+'.sv'] = '\n'.join(model + ['endmodule', ''])
    return '\n'.join(checks)


def csr_backend_case(parameters, source, trace=None):
    ports = {name: instance_ports(source, 'DitDahA1' + name)[0][1] for name in ('Commit', 'Csr', 'Execute', 'Gpr')}
    cp, cs, ex, gp = (ports[name] for name in ('Commit', 'Csr', 'Execute', 'Gpr'))
    body = f'''
  function csr_encoding(input [31:0] word);
    csr_encoding=word[6:0]==7'h73 && word[13:12]!=0;
  endfunction
  wire [31:0] csr_word=commitPacket_instruction_instruction;
  wire csr_commit=commitValid && csr_encoding(csr_word);
  wire csr_retired=({cp['output_valid']}) && ({cp['output_ready']});
  wire csr_fault=({cp['output_bits_instruction_fault']});
  wire csr_live=(issuedValid && csr_encoding(issuedPacket_decoded_instruction_instruction)) ||
    (resultValid && csr_encoding(resultPacket_instruction_instruction)) ||
    (memoryValid && csr_encoding(memoryPacket_instruction_instruction)) || csr_commit;
  wire [63:0] csr_current=({cs['readData']}), csr_written=({cs['writeData']});
  wire [63:0] csr_returned=({cp['output_bits_value']}), csr_prepared=commitPacket_csrData;
  wire [63:0] csr_canonical=({cp['output_bits_csrData']});
  wire [63:0] csr_ex_source=issuedPacket_decoded_instruction_instruction[14] ?
    {{59'd0,issuedPacket_decoded_instruction_instruction[19:15]}} : issuedPacket_operand1;
  wire csr_write=csr_word[13:12]==1 || csr_word[19:15]!=0;
  (* anyconst *) reg [5:0] csr_bit;
  reg csr_past=0, csr_owned=0, csr_source, csr_old;
  reg [31:0] csr_instruction;
  wire csr_expected=csr_word[13:12]==1 ? csr_source :
    csr_word[13:12]==2 ? csr_current[csr_bit] | csr_source : csr_current[csr_bit] & ~csr_source;
  always @(posedge clock) begin
    csr_past<=1;
    if(!csr_past) assume(reset); else assume(!reset);
    if(reset || redirect_0) csr_owned<=0;
    else begin
      if(executed && csr_encoding(issuedPacket_decoded_instruction_instruction)) begin
        assert(!csr_owned);
        csr_owned<=1; csr_source<=csr_ex_source[csr_bit];
        csr_old<=csr_current[csr_bit]; csr_instruction<=issuedPacket_decoded_instruction_instruction;
      end
      if(csr_retired && csr_commit) csr_owned<=0;
    end
    if(!reset) begin
      if(csr_past && $past(reset || redirect_0)) assert(!csr_live);
      if(csr_live) assert(issueCount==0);
      if(csr_commit) begin
        assert(csr_owned && csr_instruction==csr_word);
        if(!csr_fault) assert(csr_prepared[csr_bit]==csr_source);
        assert(({cs['readAddress']})==csr_word[31:20]);
      end
      assert(({cs['write']})==(csr_retired && csr_commit && !csr_fault && csr_write));
      if(csr_retired && csr_commit && !csr_fault) begin
        assert(csr_returned[csr_bit]==csr_current[csr_bit] && csr_canonical[csr_bit]==csr_expected);
        assert(({cp['output_bits_csrWrite']})==csr_write);
        if(csr_write) assert(csr_written[csr_bit]==csr_expected && ({cs['writeAddress']})==csr_word[31:20]);
        assert(({gp['we_0']})==(csr_word[11:7]!=0));
        if(csr_word[11:7]!=0) begin
          assert(({gp['waddr_0']})==csr_word[11:7] && ({gp['wdata_0']})==csr_returned);
        end
        cover(csr_write && !csr_word[14]);
        cover(!csr_write && csr_word[14]);
        cover(csr_current[csr_bit]!=csr_old);
      end
      if(csr_retired && csr_commit && csr_fault) assert(!({gp['we_0']}) && !({cs['write']}));
      cover(csr_owned && redirect_0);
    end
  end
'''
    if not parameters.get('enableInterrupts') and not parameters.get('enableCounters'):
        body = body.replace('        cover(csr_current[csr_bit]!=csr_old);\n', '')
    if trace:
        debug = cs.get('debug_mode', "1'b0")
        for field, bits in dict(pc=64, instruction=32, rdWrite=1, rd=5, value=64, trap=1).items():
            signal = trace[field].removeprefix('dV.')
            select = f'[{bits-1}:0]' if parameters['issueWidth'] > 1 else ''
            body += f'  wire [{bits-1}:0] csr_trace_{field}={signal}{select};\n'
        body += f'''  always @(posedge clock) if(!reset && csr_retired && csr_commit && !({debug})) begin
    assert(traceCount==1 && csr_trace_instruction==csr_word && csr_trace_rdWrite==({gp['we_0']}));
    assert(csr_trace_rd==csr_word[11:7] && csr_trace_pc==({cp['output_bits_instruction_pc']}) && csr_trace_trap==csr_fault);
    assert(csr_trace_value==(({gp['we_0']}) ? csr_returned : 64'd0));
  end
'''
    return ('CsrBackend', body, 'assign output_bits_csrData =', "assign output_bits_csrData = 64'h1 ^")


def csr_witness(parameters, mode):
    dynamic = parameters.get('enableInterrupts') or parameters.get('enableCounters')
    selected = int(mode.rsplit('-', 1)[-1]) if mode.startswith('cover-') else -1
    changing, fault = dynamic and selected == 2, selected == (3 if dynamic else 2)
    address = 0x777 if fault else (0x344 if parameters.get('enableInterrupts') else 0xb00) if changing else 0x340
    function = 6 if selected == 1 else 2 if changing or mode == 'mutation-hold' else 1
    instruction = (address << 20) | (function << 12) | (6 << 7) | 0x73
    body = '''  reg [1:0] csr_sequence=0;
  reg [3:0] csr_age=0;
  always @(posedge clock) if(reset) begin csr_sequence<=0;csr_age<=0;end
  else begin
    if(instruction_valid && instruction_ready) csr_sequence<=csr_sequence+1;
    if(csr_age!=15) csr_age<=csr_age+1;
  end
'''
    return body, dict(instruction_valid=f'csr_sequence<{2 if mode == "mutation-hold" else 1}', instruction_bits_count=1,
        instruction_bits_packets_0_pc="64'h100+{62'd0,csr_sequence}*4", instruction_bits_packets_0_length=4,
        instruction_bits_packets_0_instruction=f"csr_sequence==0 ? 32'h{instruction:x} : 32'h00100393",
        interrupts_external='csr_age>=5' if changing and parameters.get('enableInterrupts') else 0,
        data_response_bits_last=1)


def hypervisor_backend_words(parameters):
    fences = [0x12000073, 0x22000073, 0x62000073]
    if parameters.get('enableSvinval'): fences += [0x16000073, 0x26000073, 0x66000073]
    return [*(a << 20 | 0x1073 for a in (0x180, 0x280, 0x680)), *fences, *HYPERVISOR_MEMORY, 0]


def hypervisor_backend_case(parameters, sources):
    source = sources['DitDahA1Backend.sv']
    cp, cs, lp, gp = (instance_ports(source, 'DitDahA1' + n)[0][1] for n in ('Commit', 'Csr', 'Lsu', 'Gpr'))
    if 'DitDahA1Core.sv' in sources:
        core = sources['DitDahA1Core.sv']
        backend, translation = (instance_ports(core, 'DitDahA1' + n)[0][1] for n in ('Backend', 'Translation'))
        pairs = [('invalidateTranslation', 'invalidate')]
        pairs += [('translationState_' + k.removeprefix('state_'), k) for k in translation if k.startswith('state_')]
        pairs += [('translationMaintenance_' + k.removeprefix('maintenance_'), k) for k in translation if k.startswith('maintenance_')]
        assert all(backend[a] == translation[b] or
                   backend[a] == '/* unused */' and translation[b] == "1'h0" and
                   re.search(r'\bassign\s+' + re.escape(a) + r"\s*=\s*1'h0\s*;", source)
                   for a, b in pairs), 'Translation consumer connection mismatch'
    raw, fault = cp['output_bits_instruction_instruction'], cp['output_bits_instruction_fault']
    write, address, fence = (cp['output_bits_' + n] for n in ('csrWrite', 'csrAddress', 'sfenceVma'))
    words = hypervisor_backend_words(parameters)
    fences = words[3:-len(HYPERVISOR_MEMORY)-1]
    guest = ' || '.join(f"(hb_memory_word & 32'h{0xfe007fff if k[0]=='write' else 0xfff0707f:x})==32'h{w:x}" for w, k in HYPERVISOR_MEMORY.items())
    body = f'''
  reg hb_past=0;
  wire hb_retired=({cp['output_valid']}) && ({cp['output_ready']});
  wire [31:0] hb_word={raw}, hb_memory_word={lp['input_bits_instruction_instruction']};
  wire hb_fault={fault}, hb_write={write};
  wire hb_csr=hb_word[6:0]==7'h73 && hb_word[13:12]!=0;
  wire hb_csr_write=hb_word[13:12]==1 || hb_word[19:15]!=0;
  wire hb_root=hb_word[31:20]==12'h180 || hb_word[31:20]==12'h280 || hb_word[31:20]==12'h680;
  wire hb_fence={' || '.join(f"(hb_word & 32'hfe007fff)==32'h{w:x}" for w in fences)};
  wire hb_guest={guest};
  wire hb_accept=({lp['input_valid']}) && ({lp['input_ready']}) && !({lp['input_bits_instruction_fault']}) &&
    (({lp['input_bits_load']}) || ({lp['input_bits_store']}));
  wire hb_virtual=hb_guest || ({cs['dataVirtualMode']});
  always @(posedge clock) begin
    hb_past<=1;
    if(!hb_past) assume(reset); else assume(!reset);
    if(hb_past && !reset) begin
      if(hb_retired) begin
        assert(hb_fault || !hb_csr || hb_write==hb_csr_write);
        if(hb_write) assert(!hb_fault && hb_csr && hb_csr_write && ({address})==hb_word[31:20]);
        assert(hb_fault || ({fence})==hb_fence);
        if(!hb_fault && ((hb_csr && hb_csr_write && hb_root) || hb_fence)) begin
          assert(invalidateTranslation && redirect_0 && !memoryPending);
        end
        if(hb_fault) assert(!({cs['write']}) && !({gp['we_0']}));
      end
      if(hb_accept) begin
        assert(hb_memory_word[6:0]!=7'h73 || hb_guest);
        assert(hb_lsu_privilege==(hb_guest ? ({cs['guestPrivilege']}) : ({cs['dataPrivilege']})));
        assert(hb_lsu_virtualMode==hb_virtual);
'''
    if parameters.get('enableSsnpm'):
        body += f'''        assert(hb_lsu_pointerMask==(hb_guest ? ({cs['guestPointerMask']}) : ({cs['pointerMask']})));
        assert(hb_lsu_virtualPointers==((hb_virtual ? ({cs['translationState_vsatp']}) : ({cs['translationState_satp']}))>>60 != 0));
'''
    body += '      end\n'
    for word in words:
        condition = f"hb_accept && (hb_memory_word & 32'h{0xfe007fff if HYPERVISOR_MEMORY[word][0]=='write' else 0xfff0707f:x})==32'h{word:x}" if word in HYPERVISOR_MEMORY else f"hb_retired && {'hb_fault' if word==0 else '!hb_fault'} && hb_word==32'h{word:x}"
        body += f'      cover({condition});\n'
    body += '    end\n  end\n'
    driver = re.search(r'wire\s+guestRootUpdate\s*=[^;]+;', source).group()
    assert "12'h680" in driver
    return ('HypervisorBackend', body, driver, driver.replace("12'h680", "12'h681"))


def hypervisor_backend_modes(parameters):
    return ('prove-control', 'prove-memory', 'prove-wfi', *(('prove-queue-core',) if parameters['issueWidth'] == 3 else ()), 'prove-queue', 'prove-encoding', *(('prove-guest-input',) if parameters['issueWidth'] == 3 else ()), 'prove-guest', 'prove') if parameters.get('loadQueueEntries', 1) == 2 else ('prove',)


def hypervisor_backend_proof(parameters, original, mode, parents, license_text):
    backend, lsu = 'DitDahA1Backend.sv', 'DitDahA1Lsu.sv'
    pattern = r'\bassert\([^;]+;'
    effects = set(re.findall(pattern, backend_names(hypervisor_backend_case(parameters, original)[1], original[backend])))
    assertions = [(name, m[0]) for name, text in original.items() for m in re.finditer(pattern, text)]
    balance, = [statement for name, statement in assertions if name == backend and statement.startswith('assert(backend_memory_owned ==') and 'extraPending' in statement]
    assert all(name in (backend, lsu) for name, _ in assertions)
    selected = {'prove-memory': ('memory',), 'prove-wfi': ('wfi',), 'prove-queue-core': ('memory', 'wfi', 'queue'), 'prove-queue': ('memory', 'wfi', 'queue'),
                'prove-encoding': ('encoding',), 'prove-guest-input': ('encoding', 'guest'), 'prove-guest': ('encoding', 'guest'), 'prove': ('encoding', 'guest')}
    active = 'guest' if mode == 'prove-guest-input' else 'queue' if mode == 'prove-queue-core' else mode.removeprefix('prove-')
    if mode != 'prove-control':
        required = {'control', *selected[mode]} - {active}
        if mode == 'prove': required.add('queue')
        if mode == 'prove-queue' and parameters['issueWidth'] == 3: required.add('queue-core')
        if mode == 'prove-guest' and parameters['issueWidth'] == 3: required.add('guest-input')
        parents.update('prove-' + part for part in required)
    def retain(name, match):
        statement = match[0]
        if mode == 'prove-control': return ';' if statement in effects or statement == balance else statement
        if name == lsu: return statement.replace('assert(', 'assume(', 1)
        if (mode == 'prove-memory' and parameters['issueWidth'] >= 2 or mode in ('prove-queue-core', 'prove-queue') and parameters['issueWidth'] == 3) and statement not in effects and statement != balance:
            return statement.replace('assert(', 'assume(', 1)
        return statement if mode == 'prove' and statement in effects else ';'
    files = {name: re.sub(pattern, lambda m: retain(name, m), text) for name, text in original.items()}
    if mode == 'prove-control': return files, 'DitDahA1Backend', len(assertions)
    fence = re.search(r'wire hb_fence=([^;]+);', original[backend])[1]
    guest = re.search(r'wire hb_guest=([^;]+);', original[backend])[1]
    csr = lambda word: f"({word}[6:0]==7'h73 && {word}[13:12]!=0)"
    match_fence = lambda word: '(' + fence.replace('hb_word', word) + ')'
    match_guest = lambda word: '(' + guest.replace('hb_memory_word', word) + ')'
    bodies = dict.fromkeys(('memory', 'wfi', 'encoding', 'guest'), '')
    def packet(prefix, part):
        word = prefix + '_instruction_instruction'
        if part == 'memory':
            effects = ' || '.join(prefix + '_' + field for field in ('csrWrite', 'mret', 'sret', 'fenceI', 'sfenceVma') if re.search(rf'\b{prefix}_{field}\b', original[backend]))
            return f'({prefix}_nextPc=={prefix}_instruction_pc+{prefix}_instruction_length' + (f' && !({effects})' if effects else '') + ')'
        if part == 'wfi': return '!' + prefix + '_wfi' if re.search(rf'\b{prefix}_wfi\b', original[backend]) else "1'b1"
        if part == 'encoding': return f'(!{csr(word)} && !{match_fence(word)})'
        return f"({word}[6:0]!=7'h73 || {match_guest(word)})"
    dec_lanes = list(range(parameters['issueWidth']))
    dec_cond = lambda l, expr: f"(!(decodedCount > {l} && !decodedPackets_{l}_instruction_fault) || ({expr}))"
    bodies['encoding'] += '  always @(posedge clock) if (!reset) begin\n'
    bodies['encoding'] += '    assert(' + ' && '.join(dec_cond(l, f"(decodedPackets_{l}_operation==10 || decodedPackets_{l}_operation==11 || decodedPackets_{l}_operation==28) == {csr(f'decodedPackets_{l}_instruction_instruction')}") for l in dec_lanes) + ');\n'
    bodies['encoding'] += '    assert(' + ' && '.join(dec_cond(l, f"!{csr(f'decodedPackets_{l}_instruction_instruction')} || decodedPackets_{l}_operation == (decodedPackets_{l}_instruction_instruction[14:12]==1 ? 10 : decodedPackets_{l}_instruction_instruction[14:12]==2 ? 11 : 28)") for l in dec_lanes) + ');\n'
    bodies['encoding'] += '    assert(' + ' && '.join(dec_cond(l, f"!{csr(f'decodedPackets_{l}_instruction_instruction')} || decodedPackets_{l}_rs1 == decodedPackets_{l}_instruction_instruction[19:15]") for l in dec_lanes) + ');\n'
    bodies['encoding'] += '    assert(' + ' && '.join(dec_cond(l, f"!{match_fence(f'decodedPackets_{l}_instruction_instruction')} || decodedPackets_{l}_operation==16") for l in dec_lanes) + ');\n'
    bodies['encoding'] += '  end\n'
    for stage, prefix in (('decoded', 'decodedPackets_0'), ('issued', 'issuedPackets_0_decoded')):
        word, op = prefix + '_instruction_instruction', prefix + '_operation'
        if stage == 'issued':
            bodies['encoding'] += f"""  always @(posedge clock) if (!reset && {stage}Count != 0 && !{prefix}_instruction_fault) begin
    assert(({op}==10 || {op}==11 || {op}==28) == {csr(word)});
    if ({csr(word)}) begin
      assert({op} == ({word}[14:12]==1 ? 10 : {word}[14:12]==2 ? 11 : 28));
      assert({prefix}_rs1 == {word}[19:15]);
    end
    if ({match_fence(word)}) assert({op}==16);
  end
"""
        guest_lanes = []
        for lane in range(parameters['issueWidth']):
            lp = f'{stage}Packets_{lane}' + ('_decoded' if stage == 'issued' else '')
            lw, lo = lp + '_instruction_instruction', lp + '_operation'
            lmem = ' || '.join(f'{lo}=={n}' for n in (8, 9, 15, 18, 19, 20, 26, 27, 30))
            guest_lanes.append(f"(!({stage}Count > {lane} && !{lp}_instruction_fault && {lw}[6:0]==7'h73 && ({lmem})) || ({match_guest(lw)} && ({lo}==26 || {lo}==27)))")
        bodies['guest'] += f"  always @(posedge clock) if (!reset) assert({' && '.join(guest_lanes)});\n"
    for stage in ('result', 'memory', 'extra', 'commit'):
        prefix, word = stage + 'Packets_0', stage + 'Packets_0_instruction_instruction'
        lanes = [lane for lane in range(parameters['issueWidth']) if lane == 0 or re.search(rf'\b{stage}Packets_{lane}_instruction_pc\b', original[backend])]
        for part in ('memory', 'wfi'):
            lane_exprs = [f'(!({stage}Count > {lane} && ({stage}Packets_{lane}_load || {stage}Packets_{lane}_store)) || {packet(f"{stage}Packets_{lane}", part)})' for lane in lanes]
            if part == 'memory' and stage == 'result' and re.search(r'\blateBrActive\b', original[backend]):
                has_res_lane = bool(re.search(r'\bresLateLane\b', original[backend]))
                has_iss_lane = bool(re.search(r'\bissLateLane\b', original[backend]))
                res_bound = 'resultCount > resLateLane' if has_res_lane else 'resultCount > 1'
                iss_bound = 'issuedCount > issLateLane' if has_iss_lane else 'issuedCount > 1'
                lane_exprs.append(f'(!resLateValid || {res_bound}) && (!issLateValid || {iss_bound}) && (!memoryPending || memoryCount != 0) && (!extraPending || extraCount != 0)')
                for lane in lanes:
                    if lane > 0 or has_res_lane:
                        rl = f' && resLateLane == {lane}' if has_res_lane else ''
                        il = f' && issLateLane == {lane}' if has_iss_lane else ''
                        lane_exprs.append(f'!(resultCount > {lane} && (resultPackets_{lane}_load || resultPackets_{lane}_store) && resLateValid && lateBrActive{rl})')
                        lane_exprs.append(f'!(issuedCount > {lane} && !(issuedPackets_{lane}_decoded_operation == 5 || issuedPackets_{lane}_decoded_operation == 25) && issLateValid && issLateKind == 1{il})')
            if part == 'memory' and stage == 'extra':
                lane_exprs.append('(!extraCount || memoryCount != 0)')
            bodies[part] += f"  always @(posedge clock) if (!reset) assert({' && '.join(lane_exprs)});\n"
        bodies['encoding'] += f"""  always @(posedge clock) if (!reset && {stage}Count != 0 && !{prefix}_instruction_fault) begin
    assert({prefix}_csrWrite == ({csr(word)} && ({word}[13:12]==1 || {word}[19:15]!=0)));
    assert({prefix}_sfenceVma == {match_fence(word)});
    if ({prefix}_csrWrite) assert({prefix}_csrAddress == {word}[31:20]);
    if ({csr(word)} || {match_fence(word)}) assert(!{prefix}_load && !{prefix}_store);
  end
"""
        guest_stage_lanes = [f"(!({stage}Count > {lane} && !{stage}Packets_{lane}_instruction_fault && ({stage}Packets_{lane}_load || {stage}Packets_{lane}_store) && {stage}Packets_{lane}_instruction_instruction[6:0]==7'h73) || {match_guest(f'{stage}Packets_{lane}_instruction_instruction')})" for lane in lanes]
        bodies['guest'] += f"  always @(posedge clock) if (!reset) assert({' && '.join(guest_stage_lanes)});\n"
    ibuf_cap = max((int(m) + 1 for m in re.findall(r'\binstructionRing_(\d+)_pc\b', original[backend])),
                   default=2 * parameters['issueWidth'] if re.search(r'\bicRemaining\b', original[backend]) else parameters['issueWidth'])
    for stage in ('instruction', 'decoded', 'issued', 'result', 'memory', 'extra', 'commit'):
        limit = ibuf_cap if stage == 'instruction' else parameters['issueWidth']
        bodies['encoding'] += f"  always @(posedge clock) if (!reset) assert({stage}Count <= {limit});\n"
    def hb_lane(stage, field):
        expr = f'{stage}Packets_0_{field}'
        if parameters['issueWidth'] >= 2 and re.search(rf'\b{stage}Packets_1_load\b', original[backend]):
            c1 = f'({stage}Count > 1 && ({stage}Packets_1_load || {stage}Packets_1_store) && !{stage}Packets_1_instruction_fault)'
            v1 = f'{stage}Packets_1_{field}' if re.search(rf'\b{stage}Packets_1_{field}\b', original[backend]) else "1'b0"
            expr = f'({c1} ? {v1} : {expr})'
        if parameters['issueWidth'] >= 3 and re.search(rf'\b{stage}Packets_2_load\b', original[backend]):
            c2 = f'({stage}Count > 2 && ({stage}Packets_2_load || {stage}Packets_2_store) && !{stage}Packets_2_instruction_fault)'
            v2 = f'{stage}Packets_2_{field}' if re.search(rf'\b{stage}Packets_2_{field}\b', original[backend]) else "1'b0"
            expr = f'({c2} ? {v2} : {expr})'
        return expr
    bodies['queue'] = f"""  always @(posedge clock) if (!reset) begin
    if (memoryPending) assert(memoryCount != 0 && ({hb_lane('memory', 'load')} || {hb_lane('memory', 'store')}) && !{hb_lane('memory', 'instruction_fault')});
    if (extraPending) begin
      assert(extraCount != 0);
      assert(!{hb_lane('extra', 'instruction_fault')} && ({hb_lane('extra', 'load')} || {hb_lane('extra', 'store')}) && !{hb_lane('extra', 'atomic')} && !{hb_lane('memory', 'atomic')});
    end
    if (extraCount != 0) begin
      assert(memoryCount != 0);
      assert(!{hb_lane('extra', 'atomic')});
    end
    if (commitCount != 0 && (memoryPending || extraPending)) assert(!commitPackets_0_atomic && !commitPackets_0_instruction_fault && !commitPackets_0_csrWrite);
    if (memoryFault) begin
      assert(!lsu_input_valid);
      if (extraPending) assert(!memoryAdvance);
    end
    if (memoryPending || extraPending) assert(!redirect_0);
""" + '    ' + balance + '\n  end\n'
    lsu_ports = instance_ports(original[backend], 'DitDahA1Lsu')[0][1]
    for field in ('load', 'store', 'atomic'):
        sig = lsu_ports[f'output_bits_{field}']
        if sig == '/* unused */':
            sig = f'hb_lsu_out_{field}'
            if 'queue' in selected[mode]:
                m = re.search(r'  DitDahA1Lsu\s+\w+\s*\([^;]+;', files[backend])
                assert m
                inst = re.sub(rf'(\.output_bits_{field}\s*\()\s*/\* unused \*/\s*(\))', rf'\1{sig}\2', m.group(0), count=1)
                files[backend] = files[backend][:m.start()] + f'  wire {sig};\n' + inst + files[backend][m.end():]
        bodies['queue'] += f'  always @(posedge clock) if (!reset && backend_memory_owned != 0) assert({sig} == (memoryPending ? {hb_lane("memory", field)} : {hb_lane("extra", field)}));\n'
    for part in selected[mode]:
        body = bodies[part]
        if part != 'queue':
            port, wire = 'formal_' + part + '_safe', 'hb_' + part + '_safe'
            values = [f'({context}==0 || {packet(prefix, part)})' for prefix, context in (('packet', 'contexts'), ('packets', 'contexts_0'))]
            files[lsu] = files[lsu].replace(');', f', output {port});', 1).replace('endmodule', f'assign {port} = ' + ' && '.join(values) + ';\nendmodule', 1)
            files[backend], count = re.subn(r'(  DitDahA1Lsu\s+\w+\s*\()', rf'  wire {wire};\n\1.{port}({wire}),', files[backend])
            assert count == 1
            body += f'  always @(posedge clock) if (!reset) assert({wire});\n'
        if part == 'queue' and parameters['issueWidth'] == 3 and mode in ('prove-queue-core', 'prove-queue'):
            assert sum(' == (memoryPending ? ' in m[0] for m in re.finditer(pattern, body)) == 3
            body = re.sub(pattern, lambda m: m[0] if (' == (memoryPending ? ' in m[0]) == (mode == 'prove-queue') else m[0].replace('assert(', 'assume(', 1) if mode == 'prove-queue' else ';', body)
        if part == 'guest' and parameters['issueWidth'] == 3 and mode in ('prove-guest-input', 'prove-guest'):
            assert sum('_operation' in m[0] for m in re.finditer(pattern, body)) == 2
            body = re.sub(pattern, lambda m: m[0] if ('_operation' in m[0]) == (mode == 'prove-guest-input') else m[0].replace('assert(', 'assume(', 1) if mode == 'prove-guest' else ';', body)
        if part != active: body = body.replace('assert(', 'assume(')
        files[backend] = files[backend].replace('endmodule', backend_names(body, files[backend]) + '\nendmodule', 1)
    if mode == 'prove-queue' and parameters['issueWidth'] < 3:
        bound, = [statement for _, statement in assertions if 'backend_lsu_owned == backend_memory_owned' in statement]
        identity, = [statement for _, statement in assertions if statement.startswith('assert(backend_lsu_second ==')]
        body = '  always @(posedge clock) if (!reset) ' + bound.replace('assert(', 'assume(') + '\n'
        body += '  always @(posedge clock) if (!reset && memoryPending && extraPending) ' + identity.replace('assert(', 'assume(') + '\n'
        files[backend] = files[backend].replace('endmodule', body + '\nendmodule', 1)
    if mode == 'prove':
        body = '  always @(posedge clock) if (!reset && (memoryPending || extraPending)) assume(!redirect_0);\n'
        files[backend] = files[backend].replace('endmodule', backend_names(body, files[backend]) + '\nendmodule', 1)
    files['wrapper.sv'] = observation_wrapper(files[backend], 'formal_backend', license_text)
    return files, 'formal_backend', len(assertions)



def hypervisor_backend_witness(parameters, mode):
    words = hypervisor_backend_words(parameters)
    selected = int(mode.rsplit('-', 1)[-1]) if mode.startswith('cover-') else None
    program = [words[selected] if selected is not None else 0x62000073 if mode=='mutation-fence' else
               0x60004073 if mode.startswith('mutation-guest-') else 0x68001073]
    if mode=='mutation-guest-pointerMask': program = [0x00200093, 0x02009093, 0x10a09073, 0x60004073]
    body, values = csr_witness(parameters, mode)
    body = body.replace('[1:0] csr_sequence', '[2:0] csr_sequence')
    values.update(instruction_valid=f'csr_sequence<{len(program)}',
                  instruction_bits_packets_0_pc="64'h100+{61'd0,csr_sequence}*4",
                  instruction_bits_packets_0_instruction=''.join(f"csr_sequence=={n} ? 32'h{w:08x} : " for n, w in enumerate(program))+"32'h13")
    if parameters.get('loadQueueEntries', 1) == 2 and len(program) == 1:
        values.update(instruction_bits_packets_0_pc="64'h100", instruction_bits_packets_0_instruction=f"32'h{program[0]:08x}")
    return body, values


def hypervisor_csr_case(parameters, source):
    alignment = 1 if parameters.get('enableC') else 2
    body = '''  reg hc_past=0;
  wire [63:0] hc_delegation=trapCause[63] ? mideleg : medeleg;
  wire hc_hs=privilege!=3 && trapCause[62:6]==0 && hc_delegation[trapCause[5:0]];
  wire hc_vs=virtualMode && hc_hs && (trapCause[63] ? hideleg[trapCause[5:0]] : hedeleg[trapCause[5:0]]);
  wire hc_guest_fault=!trapCause[63] && (trapCause==20 || trapCause==21 || trapCause==23);
  wire [11:0] hc_write_address=virtualMode && (writeAddress==12'h100 || writeAddress==12'h104 ||
    writeAddress==12'h105 || writeAddress==12'h140 || writeAddress==12'h141 || writeAddress==12'h142 ||
    writeAddress==12'h143 || writeAddress==12'h144 || writeAddress==12'h180) ? writeAddress+12'h100 : writeAddress;
  always @* begin
    assume($onehot0({write,trap,mret,sret}));
    assume(!mret || privilege==3);
    assume(!sret || sretLegal);
    if(hc_past) begin
      assert(privilege==0 || privilege==1 || privilege==3);
      assert(status[12:11]!=2 && (!virtualMode || privilege!=3));
      assert((vsstatus & ~64'hc0122)==0 && (hedeleg & ~64'hcb1ff)==0 && (hideleg & ~64'h444)==0);
      assert((mideleg & 64'h1444)==64'h1444);
      assert(dataPrivilege==(privilege==3 && status[17] ? status[12:11] : privilege));
      assert(dataVirtualMode==(virtualMode || (privilege==3 && status[17] && status[12:11]!=3 && status[39])));
      assert(guestPrivilege==(hstatus[8] ? 1 : 0));
      assert(guestAccessLegal==(!virtualMode && (privilege!=0 || hstatus[9])));
      assert(wfiVirtual==(virtualMode && !status[21] && (privilege==0 || hstatus[21])));
      assert(wfiLegal==((privilege==3 || privilege==1 && !status[21]) && !wfiVirtual));
      assert(sretVirtual==(virtualMode && (privilege==0 || hstatus[22])));
      assert(sfenceVirtual==(virtualMode && (privilege==0 || hstatus[20])));
      assert(sretLegal==(virtualMode ? privilege==1 && !hstatus[22] : privilege==3 || privilege==1 && !status[22]));
      assert(sfenceLegal==(virtualMode ? privilege==1 && !hstatus[20] : privilege==3 || privilege==1 && !status[20]));
      assert(trapVector==(hc_hs ? (hc_vs ? vstvec : stvec) : mtvec));
      assert(returnPc==(sret ? (virtualMode ? vsepc : sepc) : mepc));
    end
  end
  always @(posedge clock) begin
    hc_past<=1;
    if(!hc_past) assume(reset);
    if(hc_past) begin
      if($past(reset)) assert(privilege==3 && !virtualMode && !hstatus && !vsstatus);
      else begin
        if($past(trap)) begin
          assert(privilege==($past(hc_hs) ? 1 : 3) && virtualMode==$past(hc_vs));
          if($past(hc_vs)) begin
            assert(vsstatus[8]==($past(privilege)==1) && !vsstatus[1] && vsstatus[5]==$past(vsstatus[1]));
            assert($stable({status,hstatus}));
          end else if($past(hc_hs)) begin
            assert(status[8]==($past(privilege)==1) && !status[1] && status[5]==$past(status[1]));
            assert(hstatus[7]==$past(virtualMode) && hstatus[6]==$past(trapGva));
            assert(hstatus[8]==($past(virtualMode) ? $past(privilege)==1 : $past(hstatus[8])));
            assert(((hstatus ^ $past(hstatus)) & ~64'h1c0)==0 && $stable(vsstatus));
            assert(((status ^ $past(status)) & ~64'h122)==0);
          end else begin
            assert(status[12:11]==$past(privilege) && status[39]==$past(virtualMode) && status[38]==$past(trapGva));
            assert(!status[3] && status[7]==$past(status[3]) && $stable({hstatus,vsstatus}));
            assert(((status ^ $past(status)) & ~64'hc000001888)==0);
          end
        end else if($past(mret)) begin
          assert(privilege==$past(status[12:11]) && virtualMode==($past(status[12:11])!=3 && $past(status[39])));
          assert(status[12:11]==0 && !status[39] && status[3]==$past(status[7]) && status[7]);
          assert(status[17]==($past(status[12:11])==3 && $past(status[17])) && $stable({hstatus,vsstatus}));
          assert(((status ^ $past(status)) & ~64'h8000021888)==0);
        end else if($past(sret)) begin
          assert(privilege==($past(virtualMode ? vsstatus[8] : status[8]) ? 1 : 0));
          assert(virtualMode==($past(virtualMode) || $past(hstatus[7])) && !status[17]);
          if($past(virtualMode)) begin
            assert(!vsstatus[8] && vsstatus[1]==$past(vsstatus[5]) && vsstatus[5] && $stable(hstatus));
            assert(((status ^ $past(status)) & ~64'h20000)==0);
          end else begin
            assert(!status[8] && status[1]==$past(status[5]) && status[5] && !hstatus[7] && $stable(vsstatus));
            assert(((hstatus ^ $past(hstatus)) & ~64'h80)==0);
            assert(((status ^ $past(status)) & ~64'h20122)==0);
          end
        end else assert($stable({privilege,virtualMode}));
        if(!$past(trap && hc_vs) && !$past(sret && virtualMode)) begin
          if($past(write && hc_write_address==12'h200)) assert(vsstatus==($past(writeData) & 64'hc0122));
          else assert($stable(vsstatus));
        end else assert(((vsstatus ^ $past(vsstatus)) & ~64'h122)==0);
        if(!$past(trap && hc_hs && !hc_vs) && !$past(sret && !virtualMode) && !$past(write && hc_write_address==12'h600)) assert($stable(hstatus));
      end
    end
  end
'''
    if parameters.get('enableZawrs'):
        body = body.replace(
            '      assert(wfiLegal==((privilege==3 || privilege==1 && !status[21]) && !wfiVirtual));\n',
            '      assert(wfiLegal==((privilege==3 || privilege==1 && !status[21]) && !wfiVirtual));\n'
            '      assert(waitVirtual==(virtualMode && !status[21] && hstatus[21]));\n'
            '      assert(waitTimeout==((privilege!=3 && status[21]) || waitVirtual));\n',
            1,
        )
    if parameters.get('enableJtag'):
        body += '  always @* begin assume(!debug_enter && !debug_dret); if(hc_past) assert(!debug_mode); end\n'
    for bank, base, route in (('m', 0x300, '!hc_hs'), ('s', 0x100, 'hc_hs && !hc_vs'), ('vs', 0x200, 'hc_vs')):
        for offset, suffix in ((5,'tvec'), (0x40,'scratch'), (0x41,'epc'), (0x42,'cause'), (0x43,'tval')):
            register, address = bank+suffix, base+offset
            bits = alignment if suffix=='epc' else 2 if suffix=='tvec' else 0
            mask = f"64'h{((1 << 64)-(1 << bits)):x}"
            trapped = {'epc':f'trapPc & {mask}', 'cause':"(trapCause[63] ? trapCause-64'd1 : trapCause)" if bank=='vs' else 'trapCause', 'tval':'trapValue'}.get(suffix)
            update = f'$past(write && hc_write_address==12\'h{address:x}) ? $past(writeData) & {mask} : $past({register})'
            if trapped: update = f'$past(trap && ({route})) ? $past({trapped}) : '+update
            body += f"  always @(posedge clock) if(hc_past) assert({register}==($past(reset) ? 64'd0 : {update}));\n"
            permission = 'privilege==3' if bank=='m' else 'privilege!=0' if bank=='s' else '!virtualMode && privilege!=0'
            value = f'(virtualMode ? vs{suffix} : s{suffix})' if bank=='s' else register
            body += f"  always @* if(hc_past && readAddress==12'h{address:x}) begin assert(legal==({permission})); if(legal) assert(readData=={value}); end\n"
    for address, register, mask in ((0x602,'hedeleg',0xcb1ff),(0x603,'hideleg',0x444)):
        body += f"  always @(posedge clock) if(hc_past) assert({register}==($past(reset) ? 0 : $past(write && hc_write_address==12'h{address:x}) ? $past(writeData) & 64'h{mask:x} : $past({register})));\n"
    body = paging_functions(parameters) + body
    host_ppn = (1 << (parameters['physicalAddressBits'] - 12)) - 1
    asid_ppn = (1 << (44 + parameters.get('asidBits', 0))) - 1
    for address, name in ((0x180, 'satp'), (0x280, 'vsatp'), (0x680, 'hgatp')):
        ppn_mask = host_ppn & ~3 if name == 'hgatp' else (host_ppn | (((1 << parameters.get('asidBits', 0)) - 1) << 44) if name == 'satp' else asid_ppn)
        mask = (15 << 60) | ppn_mask
        unsupported = f'translationState_{name}'
        body += f"""
  wire [63:0] hc_next_{name} = !write || hc_write_address != 12'h{address:x} ? translationState_{name} :
    writeData[63:60] == 0 ? 0 : paged_mode(writeData[63:60]) ? writeData & 64'h{mask:x} : {unsupported};
  always @(posedge clock) if (hc_past)
    assert(translationState_{name} == ($past(reset) ? 0 : $past(hc_next_{name})));
"""
    hstatus_value = "writeData & 64'h7003c0" + (" | (writeData[49:48]==2 ? 64'h2000000000000 : 0)" if parameters.get('enableSsnpm') else '')
    body += f"  always @(posedge clock) if(hc_past && !$past(reset) && $past(write && hc_write_address==12'h600)) assert(hstatus==$past({hstatus_value}));\n"
    for address, register, route, implicit in ((0x34b,'mtval2','!hc_hs',False),(0x643,'htval','hc_hs && !hc_vs',False),(0x34a,'mtinst','!hc_hs',True),(0x64a,'htinst','hc_hs && !hc_vs',True)):
        value = 'trapImplicitRead' if implicit else 'trapGuestValue'
        written = "writeData==64'h3000" if implicit else 'writeData[61:0]'
        body += f"  always @(posedge clock) if(hc_past) assert({register}==(!$past(reset) ? ($past(trap && ({route})) ? ($past(hc_guest_fault) ? $past({value}) : 0) : $past(write && hc_write_address==12'h{address:x}) ? $past({written}) : $past({register})) : 0));\n"
        returned = f"({register} ? 64'h3000 : 64'd0)" if implicit else register
        body += f"  always @* if(hc_past && legal && readAddress==12'h{address:x}) assert(readData=={returned});\n"
    covers = ['privilege==3 && !virtualMode','privilege==1 && !virtualMode','privilege==0 && !virtualMode',
              'privilege==1 && virtualMode','privilege==0 && virtualMode',
              'trap && !hc_hs && virtualMode && trapCause==21 && trapImplicitRead',
              'trap && hc_hs && !hc_vs && virtualMode && trapCause==23 && trapGva',
              'trap && hc_hs && !hc_vs && !virtualMode && hstatus[8]',
              "trap && hc_vs && privilege==0 && trapCause==64'h8000000000000002",
              "trap && hc_vs && privilege==1 && trapCause==64'h800000000000000a",
              'trap && hc_vs && privilege==0 && trapCause==8',
              'mret && status[12:11]==1 && status[39]','mret && status[12:11]==0 && status[39]',
              'mret && status[12:11]==3 && status[39]',
              'sret && !virtualMode && hstatus[7] && status[8]','sret && !virtualMode && hstatus[7] && !status[8]',
              'sret && virtualMode && vsstatus[8]','sret && virtualMode && !vsstatus[8]',
              "virtualMode && write && writeAddress==12'h140 && sscratch!=writeData",
              'privilege==3 && dataVirtualMode && dataPrivilege==0',
              'privilege==0 && guestAccessLegal && guestPrivilege==1',
              'virtualMode && status[21] && !wfiVirtual && !wfiLegal',
              'virtualMode && privilege==1 && hstatus[22] && !status[22] && sretVirtual']
    if parameters.get('enableZawrs'):
        covers.append('virtualMode && !status[21] && hstatus[21] && waitVirtual && waitTimeout')
    body += ''.join(f'  always @(posedge clock) if(hc_past) cover(!reset && {value});\n' for value in covers)
    before = re.search(r'assign trapVector = [^;]+;', source).group()
    return ('HypervisorCsr', body, before, 'assign trapVector = mtvec;')


def counter_csr_case(parameters, source):
    count = parameters['hpmCounters']
    mask = (1 << (count + 3)) - 1
    hypervisor = parameters.get('enableHypervisorMode', False)
    filter_bits = 5 if hypervisor else 3
    def registers(prefix):
        result = re.findall(r'\breg\s+(?:\[\d+:0\]\s+)?(' + prefix + r'(?:_\d+)?)\s*;', source)
        assert len(result) == count, (prefix, result)
        return result
    hpm, selectors, filters, flags = (registers(prefix) for prefix in ('hpm', 'selectors', 'filters', 'flags'))
    body = '''  reg cc_past=0;
  always @(posedge clock) begin
    cc_past<=1;
    if(!cc_past) assume(reset);
    if(cc_past && !$past(reset)) begin
      assert(cycle==($past(write && writeAddress==12'hb00) ? $past(writeData) :
        $past(cycle)+($past(inhibit[0]) ? 64'd0 : 64'd1)));
      assert(instret==($past(write && writeAddress==12'hb02) ? $past(writeData) :
        $past(instret)+($past(inhibit[2]) ? 64'd0 : $past(retiredCount))));
    end
  end
'''
    for address, register, allowed in [(0x320, 'inhibit', mask & ~2), *([(0x306, 'mcounteren', mask)] if parameters.get('enableUserMode') else []), *([(0x106, 'scounteren', mask)] if parameters.get('enableSupervisorMode') else []), *([(0x606, 'hcounteren', mask)] if hypervisor else [])]:
        body += f"  always @(posedge clock) if(cc_past) assert({register}==($past(reset) ? 32'd0 : $past(write && writeAddress==12'h{address:x}) ? $past(writeData[31:0]) & 32'h{allowed:x} : $past({register})));\n"
    requests = []
    for index, (counter, selector, filtering, flag) in enumerate(zip(hpm, selectors, filters, flags)):
        number = index + 3
        filtering_value = f'privilege==3 ? {filtering}[2] : privilege==1 ? {filtering}[1] : {filtering}[0]'
        if hypervisor:
            filtering_value = f'virtualMode ? (privilege==1 ? {filtering}[1] : {filtering}[0]) : privilege==3 ? {filtering}[4] : privilege==1 ? {filtering}[3] : {filtering}[2]'
        body += f'''  wire [64:0] cc_delta_{index} =
    {selector}==5'd1 ? 65'd1 :
    {selector}==5'd2 ? retiredCount :
    {selector}==5'd3 ? hpmEvents_branches :
    {selector}==5'd4 ? hpmEvents_branchMispredicts :
    {selector}==5'd5 ? hpmEvents_jumps :
    {selector}==5'd6 ? hpmEvents_loads :
    {selector}==5'd7 ? hpmEvents_stores :
    {selector}==5'd8 ? hpmEvents_atomics :
    {selector}==5'd9 ? hpmEvents_vectorOps :
    {selector}==5'd10 ? hpmEvents_iCacheMiss :
    {selector}==5'd11 ? hpmEvents_dCacheMiss :
    {selector}==5'd12 ? hpmEvents_iTlbMiss :
    {selector}==5'd13 ? hpmEvents_dTlbMiss :
    {selector}==5'd14 ? hpmEvents_sTlbMiss :
    {selector}==5'd15 ? hpmEvents_pipelineStall :
    {selector}==5'd16 ? (trap && !trapCause[63]) :
    {selector}==5'd17 ? (trap && trapCause[63]) : 65'd0;
  wire [64:0] cc_sum_{index}={{1'b0,{counter}}}+cc_delta_{index};
  wire cc_filter_{index}={filtering_value};
  wire cc_write_{index}=write && writeAddress==12'h{0xb00+number:x};
  wire cc_event_{index}=write && writeAddress==12'h{0x320+number:x};
  wire cc_run_{index}=!inhibit[{number}] && !cc_filter_{index} && !cc_write_{index};
  wire cc_wrap_{index}=cc_run_{index} && cc_sum_{index}[64];
  always @(posedge clock) if(cc_past) begin
    assert({counter}==($past(reset) ? 64'd0 : $past(cc_write_{index}) ? $past(writeData) : $past(cc_run_{index}) ? $past(cc_sum_{index}[63:0]) : $past({counter})));
    assert({flag}==(!$past(reset) && ($past(cc_event_{index}) ? $past(writeData[63]) : $past({flag}) || $past(cc_wrap_{index}))));
    if(!$past(reset)) begin
      assert({selector}==($past(cc_event_{index}) ? (($past(writeData[57:5])==53'd0 && $past(writeData[4:0])<=5'd17) ? $past(writeData[4:0]) : 5'd0) : $past({selector})));
      assert({filtering}==($past(cc_event_{index}) ? $past(writeData[62:{63-filter_bits}]) & {filter_bits}'d{31 if hypervisor else 4 | (2 if parameters.get('enableSupervisorMode') else 0) | int(parameters.get('enableUserMode', False))} : $past({filtering})));
    end
    cover(!reset && cc_wrap_{index} && !{flag});
    cover(!reset && cc_write_{index} && !inhibit[{number}] && !cc_filter_{index} && cc_sum_{index}[64] && !{flag});
  end
'''
        requests.append(f'(cc_wrap_{index} && !{flag} && !cc_event_{index})')
    if count:
        delegated_write = " || (writeAddress==12'h144 && mideleg[13])" if parameters.get('enableSupervisorMode') else ''
        if hypervisor:
            delegated_write = delegated_write.replace('mideleg[13]', 'mideleg[13] && !virtualMode')
        body += f'''  wire cc_software_pending=write && (writeAddress==12'h344{delegated_write}) ? writeData[13] : overflowPending;
  always @(posedge clock) if(cc_past) begin
    assert(overflowRequest==(!$past(reset) && $past({' || '.join(requests)})));
    assert(overflowPending==(!$past(reset) && ($past(cc_software_pending) || $past(overflowRequest))));
    cover(!reset && overflowRequest && write && writeAddress==12'h344 && !writeData[13]);
  end
'''
    access = '(privilege==3)' if not parameters.get('enableUserMode') else '(privilege==3 || (mcounteren[readAddress[4:0]]' + (' && (privilege!=0 || scounteren[readAddress[4:0]])' if parameters.get('enableSupervisorMode') else '') + '))'
    if hypervisor:
        access = access[:-2] + ' && (!virtualMode || hcounteren[readAddress[4:0]])))'
    body += f"  always @* if(!reset && readAddress>=12'hc00 && readAddress<=12'hc1f) assert(legal=={access});\n"
    values = ['cycle', '(virtualMode ? cc_guest_time : timeValue)' if hypervisor else 'timeValue', 'instret', *hpm, *['0']*(29-count)]
    for number, value in enumerate(values):
        body += f"  always @* if(!reset && legal && readAddress==12'h{0xc00+number:x}) assert(readData=={value});\n"
    if parameters.get('enableSstc'):
        body += '''  wire cc_timer_allowed=privilege==3 || (privilege==1 && stce && mcounteren[1]);
  always @(posedge clock) if(cc_past) begin
    assert(stce==(!$past(reset) && ($past(write && writeAddress==12'h30a) ? $past(writeData[63]) : $past(stce))));
    assert(stimecmp==($past(reset) ? 64'hffffffffffffffff : $past(write && writeAddress==12'h14d && cc_timer_allowed) ? $past(writeData) : $past(stimecmp)));
    cover(!reset && stce && timeValue==stimecmp);
  end
  always @* if(!reset) begin
    if(readAddress==12'h14d) assert(legal==cc_timer_allowed);
    if(readAddress==12'h344) assert(readData[5]==(stce ? timeValue>=stimecmp : softwarePending[1]));
  end
'''
    if hypervisor:
        body = '  wire [63:0] cc_guest_time=timeValue+htimedelta;\n' + body
        body += '''  always @(posedge clock) if(cc_past) begin
    assert(privilege==0 || privilege==1 || privilege==3);
    assert(status[12:11]!=2);
    assert(!virtualMode || privilege!=3);
    assert((hvip & ~14'h444)==0);
    assert(htimedelta==($past(reset) ? 64'd0 : $past(write && writeAddress==12'h605) ? $past(writeData) : $past(htimedelta)));
    cover(!reset && virtualMode && legal && readAddress==12'hc01 && {1'b0,timeValue}+{1'b0,htimedelta}>65'hffffffffffffffff);
    cover(!reset && virtualMode && readAddress==12'hc00 && mcounteren[0] && !hcounteren[0]);
    cover(!reset && virtualMode && readAddress==12'hc00 && !mcounteren[0]);
  end
  always @* if(!reset && readAddress>=12'hc00 && readAddress<=12'hc1f)
    assert(virtualInstruction==(virtualMode && mcounteren[readAddress[4:0]] &&
      (!hcounteren[readAddress[4:0]] || (privilege==0 && !scounteren[readAddress[4:0]]))));
'''
        if count:
            bits = ' | '.join(f'({flag} ? 32\'h{1 << (index+3):x} : 32\'d0)' for index, flag in enumerate(flags))
            body += f'''  always @* if(!reset && readAddress==12'hda0) begin
    assert(legal==(privilege!=0));
    if(legal) assert(readData==(({bits}) & (privilege==3 ? 32'hffffffff : mcounteren) & (virtualMode ? hcounteren : 32'hffffffff)));
  end
'''
            for privilege, virtual, bit in ((3,0,4),(1,0,3),(0,0,2),(1,1,1),(0,1,0)):
                body += f'  always @(posedge clock) if(cc_past) cover(!reset && privilege=={privilege} && virtualMode=={virtual} && {filters[0]}[{bit}] && {selectors[0]}==1);\n'
        if parameters.get('enableSstc'):
            body = body.replace('wire cc_timer_allowed=privilege==3 || (privilege==1 && stce && mcounteren[1]);', '''wire cc_qualified=stce && mcounteren[1];
  wire cc_guest_allowed=privilege==1 && cc_qualified && hstce && hcounteren[1];
  wire cc_timer_allowed=virtualMode ? cc_guest_allowed : privilege==3 || (privilege==1 && cc_qualified);
  wire cc_timer_write_allowed=virtualMode ? cc_guest_allowed : privilege==3 || cc_qualified;''')
            body = body.replace("writeAddress==12'h14d && cc_timer_allowed", "writeAddress==12'h14d && !virtualMode && cc_timer_allowed")
            body += '''  always @(posedge clock) if(cc_past) begin
    assert(hstce==(!$past(reset) && ($past(write && writeAddress==12'h60a) ? $past(writeData[63] && stce) : $past(hstce))));
    assert(vstimecmp==($past(reset) ? 64'hffffffffffffffff :
      $past(write && (writeAddress==12'h24d || (virtualMode && writeAddress==12'h14d)) && cc_timer_write_allowed) ? $past(writeData) : $past(vstimecmp)));
    cover(!reset && virtualMode && readAddress==12'h14d && cc_guest_allowed);
    cover(!reset && virtualMode && readAddress==12'h14d && cc_qualified && !cc_guest_allowed);
  end
  always @* if(!reset) begin
    if(readAddress==12'h14d) assert(virtualInstruction==(virtualMode && cc_qualified && !cc_guest_allowed));
    if(readAddress==12'h24d) begin
      assert(legal==(!virtualMode && (privilege==3 || privilege==1 && cc_qualified)));
      assert(virtualInstruction==(virtualMode && cc_qualified));
    end
    if(readAddress==12'h344) assert(readData[6]==(hvip[6] || (stce && hstce && cc_guest_time>=vstimecmp)));
  end
'''
    before = re.search(r'instret <= (?:instret \+[^;]+|addSmallPrefix[^;]+);', source).group()
    return ('CounterCsr', body, before, "instret <= instret + 64'd1;")


def counter_backend_case(parameters, source):
    cp = instance_ports(source, 'DitDahA1Commit')[0][1]
    csr = instance_ports(source, 'DitDahA1Csr')[0][1]
    slots = '+'.join(f"{{1'b0,(commitCount>{lane} && !commitPackets_{lane}_instruction_fault)}}" for lane in range(parameters['issueWidth']))
    body = f'''  reg counted_past=0;
  always @(posedge clock) begin counted_past<=1; if(!counted_past) assume(reset); end
  wire [1:0] counted_retired=({cp['output_valid']}) && ({cp['output_ready']}) && !({cp['output_bits_instruction_fault']}) ? {slots} : 2'd0;
  wire [1:0] counted_input={csr['retiredCount']};
  always @* if(!reset) assert(counted_input==counted_retired);
  always @(posedge clock) if(!reset) cover(({cp['output_valid']}) && ({cp['output_bits_instruction_fault']}));
'''
    for amount in range(parameters['issueWidth'] + 1):
        body += f"  always @(posedge clock) if(!reset) cover(counted_retired==2'd{amount});\n"
    before = f"wire [1:0] counted_input={csr['retiredCount']};"
    retire = re.search(r'wire\s+(?:\[[^]]+\]\s+)?(retireCount\w*)\s*=', source).group(1)
    return ('CounterBackend', body, before, f'wire [1:0] counted_input={retire};')


def counter_witness(parameters, mode):
    selected = int(mode.rsplit('-',1)[-1]) if mode.startswith('cover-') else 0
    values = dict(instruction_valid=1, instruction_bits_count=max(1,selected-1), data_response_bits_last=1)
    for lane in range(parameters['issueWidth']):
        for field, value in dict(instruction="32'h13", length=4, pc=0x100+4*lane, fault=int(selected==0)).items():
            values[f'instruction_bits_packets_{lane}_{field}']=value
    return '', values


def floating_backend_case(parameters, source):
    pins = {name: instance_ports(source, 'DitDahA1'+name)[0][1] for name in ('Commit', 'Csr', 'Fpu', 'MulDiv')}
    cp, fp, mp = (pins[name] for name in ('Commit', 'Fpu', 'MulDiv'))
    retired = f"({cp['output_valid']}) && ({cp['output_ready']})"
    write = f"({retired}) && !({cp['output_bits_instruction_fault']}) && ({cp['output_bits_fpWrite']})"
    body = f'''
  wire fp_retired={retired}, fp_write={write};
  wire fp_dirty=({pins['Csr']['fpDirty']});
  wire fp_accept=({fp['input_valid']}) && ({fp['input_ready']});
  wire fp_reply=({fp['output_valid']}) && ({fp['output_ready']});
  wire md_div_accept=divFire && ({mp['input_ready']});
  wire md_mul_accept=executed && execHasMul && ({mp['input_ready']});
  wire md_reply=({mp['output_valid']}) && ({mp['output_ready']});
  reg fp_past=0, fp_owner, md_owner, md_mul_owner;
  (* anyconst *) reg [4:0] fp_row;
  (* anyconst *) reg [{(parameters['floatingPointBits']-1).bit_length()-1}:0] fp_bit;
  reg fp_known, fp_stored;
  wire [31:0] fp_observations={{{', '.join('registers' + ('_'+str(n-1) if n else '')+'[fp_bit]' for n in reversed(range(32)))}}};
  wire fp_observed=fp_observations[fp_row];
  wire [63:0] fp_retired_value=({cp['output_bits_value']});
  always @(posedge clock) begin
    fp_past<=1;
    if(!fp_past) assume(reset); else assume(!reset);
    if(reset) begin fp_owner<=0;md_owner<=0;md_mul_owner<=0;fp_known<=0;end
    else begin
      assert(!(fp_owner && md_owner) && executePending==(fp_owner || md_owner) && md_mul_owner==resultMulPending && !(md_owner && md_mul_owner));
      if(fp_accept)begin assert(!fp_owner && !md_owner);fp_owner<=1;end
      if(md_div_accept)begin assert(!fp_owner && !md_owner && (!md_mul_owner || md_reply));md_owner<=1;end
      if(md_mul_accept)begin assert(!fp_owner && !md_owner && (!md_mul_owner || md_reply));md_mul_owner<=1;end
      if(fp_reply)begin assert(fp_owner);fp_owner<=0;end
      if(md_reply)begin
        assert(md_owner || md_mul_owner);
        if(md_mul_owner) begin if(!md_mul_accept) md_mul_owner<=0; end
        else md_owner<=0;
      end
      assert(write==fp_write);
      assert(fp_dirty==(fp_retired && !({cp['output_bits_instruction_fault']}) &&
        (({cp['output_bits_fpWrite']}) || |({cp['output_bits_fpFlags']}))));
      if(fp_known)assert(fp_observed==fp_stored);
      if(fp_write && ({cp['output_bits_rd']})==fp_row)begin
        fp_known<=1;fp_stored<=fp_retired_value[fp_bit];
      end
      cover(fp_owner && !issuedValid);
      cover(fp_write && ({cp['output_bits_rd']})==0);
      cover(fp_reply && issuedValid);
    end
  end
'''
    if not parameters['enableInterrupts']:
        body = body.replace('cover(fp_owner && !issuedValid);', 'cover(fp_accept);')
    return ('FloatingBackend', body, 'registers <=', "registers <= 64'h0 &")


def bitmanip_cases(parameters):
    decode, execute = '', r"""
  wire [31:0] bm_instruction = input_bits_decoded_instruction_instruction;
  wire [63:0] bm_a = input_bits_operand1, bm_b = input_bits_operand2;
  wire [5:0] bm_shift = bm_instruction[6:0] == 7'h13 || bm_instruction[6:0] == 7'h1b ? bm_instruction[25:20] : bm_b[5:0];
  function automatic [63:0] bm_count(input [63:0] x, input integer width, kind);
    integer i;
    begin
      bm_count = kind == 2 ? 0 : width;
      for (i=0; i<width; i=i+1) begin
        if (kind == 2) bm_count = bm_count + x[i];
        else if (kind == 0 && (x >> i) != 0) bm_count = width - i - 1;
        else if (kind == 1 && ((x << (63-i)) != 0) && bm_count == width) bm_count = i;
      end
    end
  endfunction
"""
    for index, (name, (extension, encoding, mask)) in enumerate(dict(BITMANIP_ENCODINGS, **{n: e for n, e in SCALAR_ENCODINGS.items() if e[0] == 'Zicond'}).items()):
        enabled = parameters.get('enable' + extension, False)
        register = encoding & 127 in (0x33, 0x3b) and mask != 0xfff0707f
        operation = 22 if register else 21
        predicate = f"(input_bits_instruction & 32'h{mask:x}) == 32'h{encoding:x}"
        decode += f"  always @* if ({predicate}) begin\n"
        decode += f"    assert(output_bits_operation == {operation if enabled else 0});\n"
        decode += f"    assert(output_bits_usesRs1 == ({int(enabled)} && !input_bits_fault));\n"
        decode += f"    assert(output_bits_usesRs2 == ({int(enabled and register)} && !input_bits_fault));\n"
        decode += f"    assert(output_bits_writesRd == ({int(enabled)} && !input_bits_fault) && !output_bits_serializing);\n"
        decode += "  end\n" + f"  always @* cover(input_valid && !input_bits_fault && ({predicate}));\n"
        if not enabled:
            continue
        word = name.endswith('w') and not name.endswith('.uw')
        width = 32 if word else 64
        a = "{32'd0, bm_a[31:0]}" if word else 'bm_a'
        shift = 'bm_shift[4:0]' if word else 'bm_shift'
        if name.startswith('czero.'):
            expression = f"bm_b {'!=' if name == 'czero.eqz' else '=='} 0 ? bm_a : 0"
        elif name.startswith('sh'):
            left = "{32'd0, bm_a[31:0]}" if name.endswith('.uw') else a
            expression = f'({left} << {name[2]}) + bm_b'
        elif name in ('add.uw', 'slli.uw'):
            expression = "{32'd0, bm_a[31:0]} " + ('+ bm_b' if name == 'add.uw' else '<< bm_shift')
        elif name in ('andn', 'orn', 'xnor'):
            expression = {'andn': 'bm_a & ~bm_b', 'orn': 'bm_a | ~bm_b', 'xnor': '~(bm_a ^ bm_b)'}[name]
        elif name.startswith(('clz', 'ctz', 'cpop')):
            expression = f"bm_count({a}, {width}, {0 if name.startswith('clz') else 1 if name.startswith('ctz') else 2})"
        elif name in ('min', 'minu', 'max', 'maxu'):
            cast = (lambda x: x) if name.endswith('u') else (lambda x: '$signed(' + x + ')')
            expression = f"{cast(a)} {'<' if name.startswith('min') else '>'} {cast('bm_b')} ? {a} : bm_b"
        elif name in ('sext.b', 'sext.h', 'zext.h'):
            bits = 8 if name == 'sext.b' else 16
            extension = f'{{{64-bits}{{bm_a[{bits-1}]}}}}' if name.startswith('sext') else f"{64-bits}'d0"
            expression = '{' + extension + f', bm_a[{bits-1}:0]' + '}'
        elif name == 'orc.b':
            expression = '{' + ','.join(f'{{8{{|bm_a[{i*8}+:8]}}}}' for i in reversed(range(8))) + '}'
        elif name == 'rev8':
            expression = '{' + ','.join(f'bm_a[{i*8}+:8]' for i in range(8)) + '}'
        elif name.startswith('ro'):
            complement = f"(({width} - {shift}) % {width})"
            expression = f'({a} << {shift}) | ({a} >> {complement})' if name.startswith('rol') else f'({a} >> {shift}) | ({a} << {complement})'
        else:
            expression = f"(bm_a >> bm_shift) & 64'd1" if name.startswith('bext') else f"bm_a {'& ~' if name.startswith('bclr') else '^' if name.startswith('binv') else '|'} (64'd1 << bm_shift)"
        execute += f'  wire [63:0] bm_expected_{index} = {expression};\n'
        expected = f"{{{{32{{bm_expected_{index}[31]}}}}, bm_expected_{index}[31:0]}}" if word else f'bm_expected_{index}'
        condition = f"(bm_instruction & 32'h{mask:x}) == 32'h{encoding:x} && input_bits_decoded_operation == {operation}"
        execute += f'  always @* if ({condition}) assert(output_bits_value == {expected});\n'
        witness = 'bm_a[63]' if mask == 0xfff0707f else f'bm_a[63] && bm_shift == {31 if name == "roriw" else 63}'
        execute += f'  always @* cover(input_valid && ({condition}) && {witness});\n'
    mutation = ('assign output_bits_writesRd =', "assign output_bits_writesRd = 1'h0 &") if any(parameters.get('enable' + name) for name in ('Zba', 'Zbb', 'Zbs', 'Zicond')) else (
        'assign output_bits_operation =', "assign output_bits_operation = input_bits_instruction == 32'h0800003b ? 5'd21 :")
    return [('BitManipDecode', decode, *mutation)] + (
        [('BitManipExecute', execute, 'assign output_bits_value =', "assign output_bits_value = 64'h1 ^")] if any(parameters.get('enable' + name) for name in ('Zba', 'Zbb', 'Zbs', 'Zicond')) else [])


def local_interrupt_case(parameters):
    base = int(parameters['localInterruptBase'])
    count = parameters['hartCount']
    body = r'''
  reg local_past = 0, local_pending, local_fault;
  reg [63:0] local_time, local_data;
  reg [7:0] local_tag;
  reg local_legal;
  reg [63:0] local_read;
  wire local_accept = memory_request_valid && memory_request_ready;
  wire local_access = !memory_request_bits_fetch && !memory_request_bits_atomic;
  wire local_word = memory_request_bits_size == 2 && (!memory_request_bits_write || memory_request_bits_mask == 15);
  wire local_double = memory_request_bits_size == 3 && (!memory_request_bits_write || memory_request_bits_mask == 255);
  wire local_timer = (local_word && memory_request_bits_address[1:0] == 2'h0) || (local_double && memory_request_bits_address[2:0] == 3'h0);
'''
    for hart in range(count):
        body += f'  reg local_software_{hart};\n  reg [63:0] local_compare_{hart};\n'
    body += '  always @* begin\n    local_legal = 0; local_read = 0;\n'
    for hart in range(count):
        body += f"    if (memory_request_bits_address == 64'h{base + 4 * hart:x} && local_word) begin local_legal = local_access; local_read = {{63'd0, local_software_{hart}}}; end\n"
        cmp_word = f"(local_word ? {{32'd0, memory_request_bits_address[2] ? local_compare_{hart}[63:32] : local_compare_{hart}[31:0]}} : local_compare_{hart})"
        body += f"    if (memory_request_bits_address[63:3] == 61'h{(base + 0x4000 + 8 * hart) >> 3:x} && local_timer) begin local_legal = local_access; local_read = {cmp_word}; end\n"
    time_word = "(local_word ? {32'd0, memory_request_bits_address[2] ? local_time[63:32] : local_time[31:0]} : local_time)"
    body += f"    if (memory_request_bits_address[63:3] == 61'h{(base + 0xbff8) >> 3:x} && local_timer) begin local_legal = local_access; local_read = {time_word}; end\n"
    body += r'''  end
  always @(posedge clock) begin
    local_past <= 1;
    if (!local_past) assume(reset); else assume(!reset);
    if (reset) begin
      local_pending <= 0; local_time <= 0;
'''
    for hart in range(count):
        body += f"      local_software_{hart} <= 0; local_compare_{hart} <= 64'hffffffffffffffff;\n"
    body += r'''    end else begin
      assert(local_time == time_0);
      assert(memory_request_ready == !local_pending && memory_response_valid == local_pending);
      if (local_pending) begin
        assert(memory_response_bits_tag == local_tag && memory_response_bits_fault == local_fault);
        assert(memory_response_bits_data == local_data);
        if (memory_response_ready) local_pending <= 0;
      end
      if (timeTick) local_time <= local_time + 1;
      if (local_accept) begin
        assert(!local_pending);
        local_pending <= 1; local_tag <= memory_request_bits_tag; local_fault <= !local_legal;
        local_data <= local_legal && !memory_request_bits_write ? local_read : 0;
        if (local_legal && memory_request_bits_write) begin
'''
    def timer_write(reg):
        return f"(local_word ? (memory_request_bits_address[2] ? {{memory_request_bits_data[31:0], {reg}[31:0]}} : {{{reg}[63:32], memory_request_bits_data[31:0]}}) : memory_request_bits_data)"
    for hart in range(count):
        body += f"          if (memory_request_bits_address == 64'h{base + 4 * hart:x}) local_software_{hart} <= memory_request_bits_data[0];\n"
        body += f"          if (memory_request_bits_address[63:3] == 61'h{(base + 0x4000 + 8 * hart) >> 3:x}) local_compare_{hart} <= {timer_write(f'local_compare_{hart}')};\n"
    body += f"          if (memory_request_bits_address[63:3] == 61'h{(base + 0xbff8) >> 3:x}) local_time <= {timer_write('local_time')};\n"
    body += '        end\n      end\n'
    for hart in range(count):
        compare = 'compare' if hart == 0 else f'compare_{hart - 1}'
        body += f'''      assert(local_compare_{hart} == {compare});
      assert(interrupts_{hart}_software == local_software_{hart});
      assert(interrupts_{hart}_timer == (local_time >= local_compare_{hart}));
      assert(!interrupts_{hart}_external);
      cover(interrupts_{hart}_software && interrupts_{hart}_timer);
'''
    body += r'''      if (local_past && $past(!reset && memory_response_valid && !memory_response_ready)) begin
        assert(memory_response_valid);
        assert($stable({memory_response_bits_tag, memory_response_bits_fault, memory_response_bits_data}));
      end
      cover(local_pending && local_fault && !memory_response_ready);
      cover(local_pending && !local_fault && !memory_response_ready && timeTick);
      cover(local_accept && local_legal && memory_request_bits_write && timeTick);
      cover(local_accept && memory_request_bits_fetch);
      cover(local_accept && memory_request_bits_atomic);
    end
  end
'''
    return ('LocalInterrupts', body, 'assign memory_response_bits_fault =',
            "assign memory_response_bits_fault = 1'h0 &")


def instance_ports(source, pattern=r'instructions_\d+x32', instance=r'\w+'):
    arrays = re.findall(pattern + r'(?:\s*#\s*\(.*?\))?\s+' + instance + r'\s*\((.*?)\n  \);', source, re.S)
    return [(array, dict(re.findall(r'\.(\w+)\s*\((.*?)\)(?=\s*,|\s*$)', array, re.S))) for array in arrays]


def wide_fetch_case(parameters):
    banks = 4 if parameters['issueWidth'] >= 2 and not parameters.get('enableC') else 1
    bits = banks.bit_length()-1
    translated = parameters.get('virtualAddressBits') in (39, 48)
    enabled = parameters['pmpEntries'] != 0
    permission = '_pmp_allowed' if enabled else "1'b1"
    def ordinary(address, size):
        return ' || '.join(f"(({address}) >= 64'h{int(r['base']):x} && ({address}) <= 64'h{int(r['base'])+int(r['size'])-size:x})"
                          for r in parameters['memoryRegions'] if r['executable'] and not r['device'] and int(r['size']) >= size) or "1'b0"
    body = re.sub(r'\bcancel\b', '(cancel || invalidate)', FETCH)
    body = re.sub(r'\bkilled\b', 'observed_killed', body)
    body = body.replace('reg outstanding;', 'reg outstanding; reg local_denied, translation_failed;')
    body = body.replace('PRIVILEGED', "privilege != 0" if parameters.get('enableUserMode') else "1'b1")
    body = body.replace('memory_request_bits_privileged == accepted_privileged',
                        "memory_request_bits_privileged == (accepting ? (privilege != 0) : accepted_privileged)" if parameters.get('enableUserMode') else 'memory_request_bits_privileged')
    body = body.replace('assert(response_seen || accepted_pc[1:0] != 0);',
                        'assert(memory_response_valid || response_seen || accepted_pc[1:0] != 0 || local_denied || translation_failed);')
    body = body.replace('output_bits_fault && response_seen', 'output_bits_fault && (response_seen || memory_response_valid)')
    body = body.replace('assume(!memory_response_valid || outstanding);', 'assert(!memory_response_valid || outstanding);')
    body = body.replace('assume(memory_response_valid);', 'assert(memory_response_valid);').replace('assume($stable({memory_response_', 'assert($stable({memory_response_')
    body = re.sub(r'      cover\(past_valid && \$past\(!reset && memory_request_valid && !memory_request_ready\)\n\s+&&[^;]+;', '', body)
    body = re.sub(r'      cover\(observed_killed && outstanding && memory_response_valid && memory_response_ready && memory_response_bits_fault\);', '', body)
    held = 'wide_physical' if translated else 'accepted_pc'
    candidate = 'translation_response_bits_address' if translated else 'request_bits_pc'
    aligned = f'{{{candidate}[63:{bits+2}], {bits+2}\'b0}}'
    full = f"({permission} && ({ordinary(aligned, 4*banks)}))"
    scalar = f"({permission} && ({ordinary(held, 4)}))"
    start = 'translation_response_valid && translation_response_ready' if translated else 'request_valid && request_ready'
    returning = f'''      end else if (state == 5) begin
        assert(translation_response_valid && translation_response_ready && !translation_response_bits_fault && {full});
        assert(memory_request_bits_address == {candidate} && memory_request_bits_tag == accepted_tag && memory_request_bits_size == {bits+2});
''' if translated else ''
    body += f'''
  reg wide_granted, wide_scalar;
  reg [63:0] wide_physical;
  reg [1:0] wide_privilege;
  wire formal_fetch_cache_owned, formal_fetch_cache_cancelled, formal_fetch_physical_owned, formal_fetch_physical_line;
  wire [63:0] formal_fetch_cache_address;
  wire [2:0] formal_fetch_cache_count;
  always @(posedge clock) if (reset) begin wide_granted <= 0; wide_scalar <= 0; local_denied <= 0; translation_failed <= 0; end
  else begin
    assert(outstanding == (state == 2));
    assert(outstanding == formal_fetch_cache_owned);
    assert(fetch_physical_owned == formal_fetch_physical_owned);
    if (fetch_physical_owned) assert(fetch_physical_line == formal_fetch_physical_line);
    if (formal_fetch_cache_owned) begin
      assert(formal_fetch_cache_address == {held});
      assert(formal_fetch_cache_count >= 1 && formal_fetch_cache_count <= {banks} - formal_fetch_cache_address[{bits+1}:2]);
      assert(memory_response_bits_count >= 1 && memory_response_bits_count <= {banks} - formal_fetch_cache_address[{bits+1}:2]);
    end
    if (formal_fetch_cache_owned && formal_fetch_cache_cancelled) assert(observed_killed);
    if (state == 0) assert(!have_request || observed_killed);
    if (state != 0) assert(have_request && packet_pc == accepted_pc && packet_tag == accepted_tag);
    if (state != 0) assert(killed == observed_killed && accepted_privileged == {'(wide_privilege != 0)' if parameters.get('enableUserMode') else '1'});
    if (state != 0) assert({'privilege_0' if parameters.get('enableUserMode') else '3'} == wide_privilege);
    if (state == 1 || state == 2) assert(wide_granted && wholeBlock == !wide_scalar);
    if (state != 0 && local_denied) assert(state == 3 && packet_fault && packet_cause == 1 && packet_tval == accepted_pc);
    if (request_valid && request_ready) begin wide_privilege <= {'privilege' if parameters.get('enableUserMode') else '3'}; wide_granted <= 0; wide_scalar <= 0; local_denied <= 0; translation_failed <= 0; end
    if ({start}) begin
      wide_granted <= {full}{' && !translation_response_bits_fault' if translated else ''};
      wide_scalar <= 0; wide_physical <= {candidate};
      {'translation_failed <= translation_response_bits_fault;' if translated else ''}
    end
    if (state == 6) begin
      wide_granted <= {scalar}; wide_scalar <= 1;
      if (!{scalar}) local_denied <= 1;
    end
    if (memory_request_valid) begin
      {"if (memory_request_bits_pbmt == 2'd2) assert(allowNonIdempotent);" if parameters.get('enableSvpbmt') else ''}
      if (accepting) begin
        assert(request_valid && {full}{' && translation_response_valid && translation_request_ready && !translation_response_bits_fault' if translated else ''});
        assert(memory_request_bits_address == {candidate} && memory_request_bits_tag == request_bits_tag && memory_request_bits_size == {bits+2});
{returning}      end else begin
        assert(wide_granted && memory_request_bits_address == {held} && memory_request_bits_tag == accepted_tag);
        assert(memory_request_bits_size == (wide_scalar ? 2 : {bits+2}));
      end
    end
    if (output_valid) begin
      assert(output_bits_count >= 1 && output_bits_count <= {banks} - accepted_pc[{bits+1}:2]);
      if (output_bits_fault) assert(output_bits_count == 1);
      if (local_denied) assert(output_bits_fault && output_bits_cause == 1 && output_bits_tval == accepted_pc);
      if (output_bits_count < {banks} - output_bits_pc[{bits+1}:2]) assert(!request_ready && !memory_request_valid);
    end
    if ($past(!reset && output_valid && !output_ready) && !cancel && !invalidate) begin
      assert(output_valid);
      assert($stable({{output_bits_pc, output_bits_instruction, output_bits_tag, output_bits_fault,
        output_bits_cause, output_bits_tval, output_bits_count, {', '.join(f'output_bits_following_{i}' for i in range(banks-1))}}}));
    end
    cover(state == 6 && {scalar}); cover(state == 6 && !{scalar});
    cover(state == 6 && (cancel || invalidate));
    cover(output_valid && output_bits_count == {banks});
    cover(output_valid && !output_bits_fault && output_bits_count == 1);
  end
'''
    if enabled:
        body += f'''  wire [63:0] formal_fetch_pmp_address = FORMAL_FETCH_PMP_address;
  wire [2:0] formal_fetch_pmp_size = FORMAL_FETCH_PMP_size;
  wire [1:0] formal_fetch_pmp_privilege = FORMAL_FETCH_PMP_privilege;
  always @* if (!reset) begin
    if ({start}) begin
      assert(formal_fetch_pmp_address == {aligned} && formal_fetch_pmp_size == {bits+2});
      assert(formal_fetch_pmp_privilege == {'(accepting ? privilege : wide_privilege)' if translated else 'privilege'});
    end
    if (state == 6) assert(formal_fetch_pmp_address == {held} && formal_fetch_pmp_size == 2 && formal_fetch_pmp_privilege == wide_privilege);
  end
'''
    if translated:
        body += '''  reg translation_owned;
  always @(posedge clock) if (reset) translation_owned <= 0;
  else begin
    assert(translation_owned == (state == 5));
    if (state == 5) assert(wholeBlock && !wide_scalar);
    if (state == 1 || state == 2 || state == 6) assert(physicalAddress == wide_physical && wide_physical[11:0] == accepted_pc[11:0]);
    if (translation_response_valid && !translation_response_bits_fault) assume(translation_response_bits_address[11:0] == (translation_owned ? accepted_pc[11:0] : request_bits_pc[11:0]));
    assume(!translation_response_valid || translation_owned || (translation_request_valid && translation_request_ready));
    if ($past(!reset && translation_response_valid && !translation_response_ready)) begin
      assume(translation_response_valid); assume($stable({translation_response_bits_address, translation_response_bits_fault, translation_response_bits_cause}));
    end
    if (translation_request_valid && translation_request_ready) begin assert(!translation_owned); translation_owned <= 1; end
    if (translation_response_valid && translation_response_ready) translation_owned <= 0;
  end
'''
    body = re.sub(r'\bmemory_(request|response)(?:_bits_\w+|_valid|_ready)\b', lambda m: 'FORMAL_FETCH_CACHE_' + m[0].replace('memory_', 'upstream_', 1), body)
    return ('WideFetch', body + FETCH_PHYSICAL, '', '')


def shared_cache_case(parameters):
    pa, width = parameters['physicalAddressBits'], parameters['axiDataBits']
    beat_bits = (width // 8).bit_length() - 1
    cap_bits = (parameters['l2CacheBytes'] - 1).bit_length()
    row_bits = (parameters['l2CacheBytes'] // (width // 8) - 1).bit_length()
    watch_set = f'sc_watch[{row_bits-1}:{6-beat_bits}]' if beat_bits < 6 else 'sc_watch'
    aw_aligned = ' || '.join(
        f"(upstream_aw_bits_size == 3'd{sz}" + (f" && upstream_aw_bits_addr[{sz-1}:0] == {sz}'d0" if sz > 0 else '') + ')'
        for sz in range(beat_bits + 1))
    aw_beats = '\n'.join(
        f"  wire [{cap_bits-1}:0] sc_aw_beat_{k} = upstream_aw_bits_addr[{cap_bits-1}:0] + ({cap_bits}'d{k} << upstream_aw_bits_size);"
        for k in range(8))
    aw_hits_watch = ' || '.join(
        f"(8'd{k} <= upstream_aw_bits_len && sc_aw_beat_{k}[{cap_bits-1}:6] == {watch_set})"
        for k in range(8))
    fields = ('addr', 'id', 'len', 'size', 'burst', 'lock', 'cache', 'prot', 'qos')
    packed = lambda prefix: '{' + ', '.join(prefix + field for field in fields) + '}'
    ids = max(1, (max(parameters['hartCount'], parameters.get('fabricReadSlots') or (2 if parameters['hartCount'] > 1 else 0)) - 1).bit_length())
    bits = pa + ids + 8 + 3 + 2 + 1 + 4 + 3 + 4
    ranges = ' || '.join(f"(sc_address >= {pa}'d{int(r['base'])} && sc_address + sc_span <= 64'd{int(r['base']) + int(r['size'])} && (sc_prot[2] ? {int(r['executable'])} : {int(r['readable'] and r.get('dataCacheable', False))}))"
                         for r in parameters['memoryRegions'] if not r['device']) or '0'
    body = f"""
  reg sc_past = 0, sc_owned, sc_bus, sc_aw, sc_w, sc_wactive, sc_bad;
  reg [{bits-1}:0] sc_metadata;
  reg [{pa-1}:0] sc_address;
  reg [{ids-1}:0] sc_id;
  reg [7:0] sc_len, sc_count;
  reg [2:0] sc_size, sc_prot;
  reg [3:0] sc_cache;
  reg sc_lock;
  (* anyconst *) reg [{row_bits-1}:0] sc_watch;
  wire sc_accept = upstream_ar_valid && upstream_ar_ready;
  wire sc_reply = downstream_r_valid && downstream_r_ready;
  wire sc_error = downstream_r_bits_id != sc_id || downstream_r_bits_resp != 0 || downstream_r_bits_last != (sc_count == sc_len);
  wire [63:0] sc_span = ({{56'd0, sc_len}} + 1) << sc_size;
  wire sc_permitted = {ranges};
  wire sc_clean = sc_owned && sc_bus && sc_reply && !sc_bad && !sc_error && downstream_r_bits_last;
  wire sc_read_cacheable = !sc_lock && sc_cache[1] && |sc_cache[3:2] && sc_permitted;
{aw_beats}
  wire sc_aw_ok_burst = (upstream_aw_bits_burst == 2'd1) && ({aw_aligned}) && (upstream_aw_bits_len <= 8'd7);
  wire sc_aw_hits_watch = {aw_hits_watch};
  always @(posedge clock) begin
    sc_past <= 1;
    if (!sc_past) assume(reset); else assume(!reset);
    if (reset) begin sc_owned <= 0; sc_bus <= 0; sc_aw <= 0; sc_w <= 0; sc_wactive <= 0; sc_bad <= 0; sc_count <= 0; end
    else begin
      assume(!downstream_r_valid || sc_bus);
      assume(!downstream_b_valid || (sc_aw && sc_w));
      if ($past(!reset && downstream_r_valid && !downstream_r_ready)) begin
        assume(downstream_r_valid); assume($stable({{downstream_r_bits_data, downstream_r_bits_id, downstream_r_bits_resp, downstream_r_bits_last}}));
      end
      if ($past(!reset && downstream_b_valid && !downstream_b_ready)) begin
        assume(downstream_b_valid); assume($stable({{downstream_b_bits_id, downstream_b_bits_resp}}));
      end
      assert(state <= 4 && sc_owned == (state != 0) && sc_bus == (state == 3));
      assert(writing == (sc_aw || sc_wactive));
      assert(awDone == sc_aw && wDone == sc_w);
      assert(!sc_owned || (!sc_aw && !sc_wactive));
      if (sc_owned) begin
        assert(beat == sc_count && failed == sc_bad);
        assert({packed('address_')} == sc_metadata);
        assert(address_addr == sc_address && address_id == sc_id && address_len == sc_len && address_size == sc_size &&
          address_prot == sc_prot && address_cache == sc_cache && address_lock == sc_lock);
      end
      if (state == 4) assert(cacheable && sc_read_cacheable && sc_count <= sc_len);
      if (downstream_ar_valid) begin
        assert(sc_owned && !sc_bus && {packed('downstream_ar_bits_')} == sc_metadata);
      end
      if (downstream_ar_valid && downstream_ar_ready) sc_bus <= 1;
      if (upstream_r_valid) begin
        assert(sc_owned);
        if (sc_bus) begin
          assert(downstream_r_valid && {{upstream_r_bits_data, upstream_r_bits_id, upstream_r_bits_resp, upstream_r_bits_last}} ==
            {{downstream_r_bits_data, downstream_r_bits_id, downstream_r_bits_resp, downstream_r_bits_last}});
        end else begin
          assert(sc_read_cacheable && upstream_r_bits_id == sc_id && upstream_r_bits_resp == 0 && upstream_r_bits_last == (sc_count == sc_len));
        end
      end
      if (sc_reply) begin sc_bad <= sc_bad || sc_error; if (downstream_r_bits_last) sc_bus <= 0; end
      if (upstream_r_valid && upstream_r_ready) begin
        sc_count <= sc_count + 1;
        if (upstream_r_bits_last) sc_owned <= 0;
      end
      if (sc_accept) begin
        assert(!sc_owned && !sc_aw && !sc_wactive);
        sc_owned <= 1; sc_bad <= 0; sc_count <= 0;
        sc_metadata <= {packed('upstream_ar_bits_')}; sc_address <= upstream_ar_bits_addr;
        sc_id <= upstream_ar_bits_id; sc_len <= upstream_ar_bits_len; sc_size <= upstream_ar_bits_size;
        sc_prot <= upstream_ar_bits_prot; sc_cache <= upstream_ar_bits_cache; sc_lock <= upstream_ar_bits_lock;
      end
      assert((upstream_aw_valid && upstream_aw_ready) == (downstream_aw_valid && downstream_aw_ready));
      assert((upstream_w_valid && upstream_w_ready) == (downstream_w_valid && downstream_w_ready));
      if (downstream_aw_valid) assert({packed('downstream_aw_bits_')} == {packed('upstream_aw_bits_')});
      if (downstream_w_valid) assert({{downstream_w_bits_data, downstream_w_bits_strb, downstream_w_bits_last}} ==
        {{upstream_w_bits_data, upstream_w_bits_strb, upstream_w_bits_last}});
      if (upstream_aw_valid && upstream_aw_ready) begin assert(!sc_aw && !sc_owned); sc_aw <= 1; end
      if (upstream_w_valid && upstream_w_ready) begin assert(!sc_w && !sc_owned); sc_wactive <= 1; if (upstream_w_bits_last) sc_w <= 1; end
      if (upstream_b_valid) assert(sc_aw && sc_w && downstream_b_valid &&
        {{upstream_b_bits_id, upstream_b_bits_resp}} == {{downstream_b_bits_id, downstream_b_bits_resp}});
      if (upstream_b_valid && upstream_b_ready) begin sc_aw <= 0; sc_w <= 0; sc_wactive <= 0; end
      if (sc_tag_write) assert(sc_clean && sc_read_cacheable && sc_cache[2] && sc_size == {beat_bits});
      if ($past(!reset)) begin
        if (valid[sc_watch] && !$past(valid[sc_watch])) assert($past(sc_clean && sc_read_cacheable));
        if ($past(upstream_aw_valid && upstream_aw_ready && (!sc_aw_ok_burst || sc_aw_hits_watch))) assert(!valid[sc_watch]);
        if ($past(downstream_ar_valid && !downstream_ar_ready)) begin assert(downstream_ar_valid); assert($stable({packed('downstream_ar_bits_')})); end
        if ($past(upstream_r_valid && !upstream_r_ready)) begin assert(upstream_r_valid); assert($stable({{upstream_r_bits_id, upstream_r_bits_resp, upstream_r_bits_last}})); end
      end
      cover(upstream_r_valid && upstream_r_ready && !sc_bus);
      cover(sc_reply && downstream_r_bits_last && sc_bad);
      cover(sc_aw && !sc_w && upstream_w_valid && upstream_w_ready);
      cover(sc_w && !sc_aw && upstream_aw_valid && upstream_aw_ready);
    end
  end
"""
    return ('SharedCache', body, 'assign downstream_ar_bits_id =', "assign downstream_ar_bits_id = 1'h1 ^")


def instruction_cache_case(parameters, banks=1):
    index_bits = (parameters['iCacheBytes'] // 64 - 1).bit_length()
    if banks > 1:
        bits = banks.bit_length() - 1
        wide_size = bits + 2
        data_bits = 32 * banks
        burst = bool(parameters.get('enableBurstRefill'))
        enable_c = bool(parameters.get('enableC'))
        enable_user = bool(parameters.get('enableUserMode'))
        req_align = (
            f'(upstream_request_bits_size == 1 || upstream_request_bits_size == {wide_size})'
            ' ? !upstream_request_bits_address[0] : (upstream_request_bits_size == 2 && upstream_request_bits_address[1:0] == 0)'
            if enable_c else
            f'(upstream_request_bits_size == 2 || upstream_request_bits_size == {wide_size}) && upstream_request_bits_address[1:0] == 0'
        )
        down_size = (
            '(bypass ? (cache_half ? 1 : 2) : 6)' if burst and enable_c else
            '(bypass ? 2 : 6)' if burst else
            '(bypass && cache_half ? 1 : 2)' if enable_c else '2'
        )
        check_size_check = (
            f"assert(checkSize == (bypass ? ({'halfword ? 1 : 2' if enable_c else '2'}) : 6));"
            if burst else ''
        )
        c_regs = f'  reg cache_half, parcel_valid;\n  reg [{data_bits-1}:0] parcel_value;\n' if enable_c else ''
        c_funcs = f'''  wire [{data_bits-1}:0] formal_suffix = formal_block_raw >> {{121'h0, cache_address[{bits+1}:2], 5'h0}};
  wire [{data_bits-1}:0] formal_word_read = cache_full ? formal_suffix : {{{32*(banks-1)}'b0, formal_suffix[31:0]}};
  function [{data_bits-1}:0] formal_parcel_block(input [{data_bits-1}:0] value);
    formal_parcel_block = cache_address[1] ? {{16'b0, value[{data_bits-1}:16]}} : value;
  endfunction
  function [31:0] formal_parcel_word(input [31:0] value);
    formal_parcel_word = cache_half && cache_address[1] ? {{16'b0, value[31:16]}} : value;
  endfunction
''' if enable_c else ''
        c_owned_assert = (
            '      if (cache_owned) assert(halfword == cache_half && (cache_half ? !cache_address[0] : cache_address[1:0] == 0));\n'
            '      if (cache_owned && parcel_valid) assert(data == parcel_value);\n'
            '      if (cache_owned && cache_filled[cache_address[5:2]]) assert(parcel_valid);\n'
            if enable_c else
            '      if (cache_owned) assert(cache_address[1:0] == 0);\n'
        )
        user_regs = '  reg access_privileged, pend_privileged;\n  wire off_priv = pend_valid ? pend_privileged : upstream_request_bits_privileged;\n' if enable_user else ''
        user_owned_assert = '      if (cache_owned) assert(privileged == access_privileged);\n' if enable_user else ''
        user_down_rhs = 'access_privileged' if enable_user else "1'b1"
        user_down_assert = f'        assert(downstream_request_bits_privileged == {user_down_rhs});\n'
        if burst:
            refill_pair_expr = f"({data_bits - 64}'b0)"
            c_burst_capture = (
                f'''          if (!cache_abort && !cache_line_error && cache_word[3:1] == cache_address[5:3]) begin
            parcel_valid <= 1;
            parcel_value <= (cache_full && !cache_address[2])
              ? {{{data_bits-64}'b0, cache_address[1] ? {{16'b0, downstream_response_bits_data[63:16]}} : downstream_response_bits_data}}
              : {{{data_bits-32}'b0, formal_parcel_word(cache_address[2] ? downstream_response_bits_data[63:32] : downstream_response_bits_data[31:0])}};
          end
''' if enable_c else ''
            )
            c_bypass_capture = (
                f'''          if (!cache_abort && !cache_error) begin
            parcel_valid <= 1; parcel_value <= {{{data_bits-32}'b0, downstream_response_bits_data[31:0]}};
          end
''' if enable_c else ''
            )
            body = f'''
  reg cache_past = 0, cache_owned, cache_bus, cache_killed, cache_authorized, cache_sent, cache_fault, cache_full;
  reg [63:0] cache_address, cache_permission;
  reg [7:0] cache_tag;
  reg [15:0] cache_filled;
  reg [3:0] cache_word;
  reg [{bits}:0] cache_count;
  reg pend_valid, pend_full;
  reg [63:0] pend_address;
  reg [2:0] pend_size;
  reg [7:0] pend_tag;
{c_regs}{user_regs}  (* anyconst *) reg [{index_bits-1}:0] cache_watched;
  wire cache_cancel = cancel || invalidate;
  wire cache_abort = cache_killed || cache_cancel;
  wire cache_reply = downstream_response_valid && downstream_response_ready;
  wire cache_error = downstream_response_bits_fault || downstream_response_bits_tag != cache_tag;
  wire cache_completed = upstream_response_valid && upstream_response_ready;
  wire cache_accepted = upstream_request_valid && upstream_request_ready;
  wire cache_pend_promote = pend_valid && (!cache_owned || cache_completed);
  wire cache_direct_accept = cache_accepted && !pend_valid && (!cache_owned || cache_completed);
  wire cache_promote = (cache_pend_promote || cache_direct_accept) && !cache_cancel;
  wire cache_enqueue = cache_accepted && !cache_direct_accept;
  wire [63:0] off_address = pend_valid ? pend_address : upstream_request_bits_address;
  wire [2:0] off_size = pend_valid ? pend_size : upstream_request_bits_size;
  wire [7:0] off_tag = pend_valid ? pend_tag : upstream_request_bits_tag;
  wire off_full = pend_valid ? pend_full : (upstream_request_bits_size == {wide_size});
  wire cache_read_array = (pend_valid || probe) && (!cache_owned || state == 1 || state == 5);
  wire [{bits}:0] cache_suffix = cache_full ? {banks} - cache_address[{bits+1}:2] : 1;
  wire cache_line_error = cache_fault || cache_error || downstream_response_bits_last != (cache_word == 14);
  wire cache_write = !bypass && !cache_abort && cache_reply && !cache_line_error;
{c_funcs}  always @(posedge clock) begin
    cache_past <= 1;
    if (!cache_past) assume(reset); else assume(!reset);
    if (upstream_request_valid) assume({req_align});
    if (reset) begin
      cache_owned <= 0; cache_bus <= 0; cache_killed <= 0; cache_authorized <= 0;
      cache_filled <= 0; cache_sent <= 0; cache_fault <= 0; cache_word <= 0; cache_full <= 0; cache_count <= 1;
      pend_valid <= 0; pend_full <= 0;
    end else begin
      assume(!downstream_response_valid || cache_bus);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid);
        assume($stable({{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}}));
      end
      assert(state <= 5 && cache_owned == (state != 0) && cache_bus == downstream_response_ready);
      assert(upstream_request_ready == (!cache_cancel && (!pend_valid || cache_pend_promote)));
      assert(discardedPending == (pend_valid && cache_cancel));
      if (cache_bus) assert(cache_owned && state == 4);
      if (cache_owned) assert(address == cache_address && tag == cache_tag && killed == cache_killed &&
        word == cache_word && fault == cache_fault && wide == cache_full && count == cache_count &&
        cache_count >= 1 && cache_count <= {banks} - cache_address[{bits+1}:2]);
{c_owned_assert}{user_owned_assert}      assert(formal_cache_filling == cache_write);
      {check_size_check}
      if (!bypass && (state == 2 || state == 3)) assert(cache_word == 0 && cache_filled == 0);
      if (!bypass && !cache_fault && state == 4) assert(!cache_word[0]);
      if (!bypass && !cache_fault && !cache_killed && state >= 2 && state <= 4)
        assert(cache_filled == ((16'h1 << cache_word) - 1));
      if (cache_owned && cache_cancel) cache_killed <= 1;
      if (state == 2 && allowed && !cache_abort) begin cache_authorized <= 1; cache_permission <= checkAddress; end
      if (downstream_request_valid) begin
        assert(cache_owned && cache_authorized && !cache_bus);
        assert(downstream_request_bits_address == cache_permission &&
          downstream_request_bits_address == (bypass ? cache_address : {{cache_address[63:6], 6'b0}}) &&
          downstream_request_bits_tag == cache_tag);
        assert(downstream_request_bits_fetch && !downstream_request_bits_write && !downstream_request_bits_atomic &&
          !downstream_request_bits_atomicOperation && !downstream_request_bits_scEligible);
        assert(downstream_request_bits_size == {down_size} && downstream_request_bits_mask == 0 && downstream_request_bits_data == 0);
{user_down_assert}      end
      if (downstream_request_valid && downstream_request_ready) begin cache_bus <= 1; cache_sent <= 1; cache_authorized <= 0; end
      if (cache_reply) begin
        assert(cache_owned && cache_bus);
        if (downstream_response_bits_last || bypass) cache_bus <= 0;
        if (!bypass) begin
          cache_fault <= (downstream_response_bits_last && !cache_abort && cache_line_error) ? 1'b0 : cache_line_error;
          if (cache_word != 14) cache_word <= cache_word + 2;
          if (cache_write) begin cache_filled[cache_word] <= 1; cache_filled[cache_word + 1] <= 1; end
{c_burst_capture}          if (downstream_response_bits_last && cache_write && cache_full && !cache_address[2]) cache_count <= 2;
        end else begin
          if (!cache_abort && cache_error) cache_fault <= 1;
{c_bypass_capture}        end
      end
      if (state == 2 && !allowed && bypass && !cache_abort) cache_fault <= 1;
      if (state == 1 && hit_0 && !cache_abort) begin
        cache_count <= cache_suffix;
        {'parcel_valid <= 1; parcel_value <= formal_parcel_block(formal_word_read);' if enable_c else ''}
      end
      if (upstream_response_valid) begin
        assert(cache_owned && !cache_bus && !downstream_request_valid && upstream_response_bits_last);
        assert(upstream_response_bits_tag == cache_tag && upstream_response_bits_fault == cache_fault);
        assert(upstream_response_bits_count == ((state == 1 && hit_0 && !cache_abort) ? cache_suffix : cache_count));
        assert(upstream_response_bits_count >= 1 && upstream_response_bits_count <= {banks} - cache_address[{bits+1}:2]);
        {'if (!cache_abort && !cache_fault) begin if (state == 1) assert(upstream_response_bits_data == formal_parcel_block(formal_word_read)); else assert(parcel_valid && upstream_response_bits_data == parcel_value); end' if enable_c else ''}
        if (upstream_response_ready) cache_owned <= 0;
      end
      if (cache_promote) begin
        assert(!cache_bus);
        cache_owned <= 1; cache_address <= off_address; cache_tag <= off_tag;
        cache_full <= off_full; cache_count <= 1;
        {'cache_half <= (off_size == 1) || off_address[1]; parcel_valid <= 0;' if enable_c else ''}
        {'access_privileged <= off_priv;' if enable_user else ''}
        cache_killed <= 0; cache_authorized <= 0; cache_filled <= 0;
        cache_sent <= 0; cache_fault <= 0; cache_word <= 0;
      end
      if (cache_enqueue) begin
        pend_valid <= 1; pend_address <= upstream_request_bits_address;
        pend_size <= upstream_request_bits_size; pend_tag <= upstream_request_bits_tag;
        pend_full <= upstream_request_bits_size == {wide_size};
        {'pend_privileged <= upstream_request_bits_privileged;' if enable_user else ''}
      end else if (cache_pend_promote || cache_cancel) begin
        pend_valid <= 0;
      end
      if ($past(!reset)) begin
        if ($past(invalidate)) assert(valid == 0);
        if ($past(state == 1 && !cache_abort && !hit_0 && !bypass)) assert(!valid[$past(cache_address[{index_bits+5}:6])]);
        if (valid[cache_watched] && !$past(valid[cache_watched]))
          assert($past(cache_write && cache_word == 14 && cache_filled == 16'h3fff && cache_address[{index_bits+5}:6] == cache_watched));
        if ($past(downstream_request_valid && !downstream_request_ready)) begin
          assert(downstream_request_valid);
          assert($stable({{downstream_request_bits_address, downstream_request_bits_tag, downstream_request_bits_size, downstream_request_bits_privileged}}));
        end
        if ($past(upstream_response_valid && !upstream_response_ready)) begin
          assert(upstream_response_valid);
          assert($stable({{upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag, upstream_response_bits_last, upstream_response_bits_count}}));
        end
        if ($past(cache_reply && !bypass && downstream_response_bits_last && cache_line_error && !cache_abort))
          assert(bypass && state == 2 && checkAddress == cache_address && !upstream_response_valid);
        if ($past(state == 2 && !allowed && !bypass && !cache_abort))
          assert(bypass && state == 2 && checkAddress == cache_address && !downstream_request_valid);
      end
      cover(upstream_response_valid && !cache_fault && cache_filled == 16'hffff);
      cover(upstream_response_valid && !cache_fault && !cache_sent && !cache_killed);
      cover(downstream_request_valid && !downstream_request_ready && cancel);
      cover(cache_bus && cancel && !downstream_response_valid);
      cover(cache_reply && !bypass && cache_word == 14 && invalidate && !cache_line_error);
      cover(bypass && state == 2 && !allowed);
      cover(upstream_response_valid && cache_fault && cache_sent);
      cover(upstream_response_valid && cache_killed && !upstream_response_ready);
      cover(upstream_response_valid && upstream_response_bits_count == {banks});
      cover(upstream_response_valid && upstream_response_bits_count == 2 && cache_full && cache_sent);
      cover(upstream_response_valid && upstream_response_bits_count == 1 && cache_full && cache_sent);
      cover(cache_pend_promote && !cache_cancel);
      cover(discardedPending);
      {'cover(upstream_response_valid && !cache_fault && cache_half && cache_address[1]);' if enable_c else ''}
      {'cover(downstream_request_valid && bypass && cache_half && downstream_request_bits_size == 1);' if enable_c else ''}
    end
  end
'''
            return ('InstructionCache', body, '& downstream_response_bits_last & ~abort)', '& downstream_response_bits_last)')
        c_nonburst_capture = (
            f'''        if (!cache_abort && !cache_error && (bypass || word == cache_address[5:2])) begin
          parcel_valid <= 1;
          parcel_value <= {{{data_bits-32}'b0, bypass ? downstream_response_bits_data[31:0] : formal_parcel_word(downstream_response_bits_data[31:0])}};
        end
''' if enable_c else ''
        )
        demand_fault_cond = '(bypass || (!cache_half && word == cache_address[5:2]))' if enable_c else '(bypass || word == cache_address[5:2])'
        fallback_cond = '(!bypass && (cache_half || word != cache_address[5:2]))' if enable_c else '(!bypass && word != cache_address[5:2])'
        body = f'''
  reg cache_past = 0, cache_owned, cache_bus, cache_killed, cache_authorized, cache_sent, cache_fault, cache_full;
  reg [63:0] cache_address, cache_permission, cache_beat;
  reg [7:0] cache_tag;
  reg [15:0] cache_filled;
  reg [{bits}:0] cache_count;
  reg pend_valid, pend_full;
  reg [63:0] pend_address;
  reg [2:0] pend_size;
  reg [7:0] pend_tag;
{c_regs}{user_regs}  (* anyconst *) reg [{index_bits-1}:0] cache_watched;
  wire cache_cancel = cancel || invalidate;
  wire cache_abort = cache_killed || cache_cancel;
  wire cache_reply = downstream_response_valid && downstream_response_ready;
  wire cache_error = downstream_response_bits_fault || downstream_response_bits_tag != cache_tag;
  wire cache_completed = upstream_response_valid && upstream_response_ready;
  wire cache_accepted = upstream_request_valid && upstream_request_ready;
  wire cache_pend_promote = pend_valid && (!cache_owned || cache_completed);
  wire cache_direct_accept = cache_accepted && !pend_valid && (!cache_owned || cache_completed);
  wire cache_promote = (cache_pend_promote || cache_direct_accept) && !cache_cancel;
  wire cache_enqueue = cache_accepted && !cache_direct_accept;
  wire [63:0] off_address = pend_valid ? pend_address : upstream_request_bits_address;
  wire [2:0] off_size = pend_valid ? pend_size : upstream_request_bits_size;
  wire [7:0] off_tag = pend_valid ? pend_tag : upstream_request_bits_tag;
  wire off_full = pend_valid ? pend_full : (upstream_request_bits_size == {wide_size});
  wire cache_read_array = (pend_valid || probe) && (!cache_owned || state == 1 || state == 5);
  wire [{bits}:0] cache_suffix = cache_full ? {banks} - cache_address[{bits+1}:2] : 1;
  wire cache_write = cache_reply && !cache_error && !bypass && !cache_abort;
{c_funcs}  always @(posedge clock) begin
    cache_past <= 1;
    if (!cache_past) assume(reset); else assume(!reset);
    if (upstream_request_valid) assume({req_align});
    if (reset) begin
      cache_owned <= 0; cache_bus <= 0; cache_killed <= 0; cache_authorized <= 0;
      cache_filled <= 0; cache_sent <= 0; cache_fault <= 0; cache_full <= 0; cache_count <= 1;
      pend_valid <= 0; pend_full <= 0;
    end else begin
      assert(state <= 5 && cache_owned == (state != 0) && cache_bus == downstream_response_ready);
      assert(upstream_request_ready == (!cache_cancel && (!pend_valid || cache_pend_promote)));
      assert(discardedPending == (pend_valid && cache_cancel));
      if (cache_owned) assert(address == cache_address && tag == cache_tag && killed == cache_killed &&
        fault == cache_fault && wide == cache_full && count == cache_count &&
        cache_count >= 1 && cache_count <= {banks} - cache_address[{bits+1}:2]);
{c_owned_assert}{user_owned_assert}      if (cache_bus) assert(cache_beat == (bypass ? cache_address : {{cache_address[63:6], word, 2'b0}}));
      assert(formal_cache_filling == cache_write);
      if (cache_owned && cache_cancel) cache_killed <= 1;
      if (state == 2 && allowed && !cache_abort) begin
        cache_authorized <= 1; cache_permission <= checkAddress;
      end
      if (downstream_request_valid) begin
        assert(cache_owned && cache_authorized && !cache_bus);
        assert(downstream_request_bits_address == cache_permission && downstream_request_bits_tag == cache_tag);
        assert(downstream_request_bits_fetch && !downstream_request_bits_write && !downstream_request_bits_atomic &&
          !downstream_request_bits_atomicOperation && !downstream_request_bits_scEligible);
        assert(downstream_request_bits_size == {down_size} && downstream_request_bits_mask == 0 && downstream_request_bits_data == 0);
{user_down_assert}      end
      if (downstream_request_valid && downstream_request_ready) begin
        cache_bus <= 1; cache_sent <= 1; cache_authorized <= 0;
        cache_beat <= downstream_request_bits_address;
      end
      if (cache_reply) begin
        assert(cache_owned && cache_bus);
        cache_bus <= 0;
        if (cache_write) cache_filled[cache_beat[5:2]] <= 1;
        if (!cache_abort && cache_error && {demand_fault_cond}) cache_fault <= 1;
{c_nonburst_capture}      end
      if (state == 2 && !allowed && !cache_abort && {demand_fault_cond}) cache_fault <= 1;
      if (state >= 2 && state <= 4 && !bypass && !cache_killed)
        assert(cache_filled == ((16'h1 << word) - 1));
      if (state == 1 && hit_0 && !cache_abort) begin
        cache_count <= cache_suffix;
        {'parcel_valid <= 1; parcel_value <= formal_parcel_block(formal_word_read);' if enable_c else ''}
      end
      if (upstream_response_valid) begin
        assert(cache_owned && !cache_bus && !downstream_request_valid && upstream_response_bits_last);
        assert(upstream_response_bits_tag == cache_tag && upstream_response_bits_fault == cache_fault);
        assert(upstream_response_bits_count == ((state == 1 && hit_0 && !cache_abort) ? cache_suffix : cache_count));
        assert(upstream_response_bits_count >= 1 && upstream_response_bits_count <= {banks} - cache_address[{bits+1}:2]);
        {'if (!cache_abort && !cache_fault) begin if (state == 1) assert(upstream_response_bits_data == formal_parcel_block(formal_word_read)); else assert(parcel_valid && upstream_response_bits_data == parcel_value); end' if enable_c else ''}
        if (upstream_response_ready) cache_owned <= 0;
      end
      if (cache_promote) begin
        assert(!cache_bus);
        cache_owned <= 1; cache_address <= off_address; cache_tag <= off_tag;
        cache_full <= off_full; cache_count <= 1;
        {'cache_half <= (off_size == 1) || off_address[1]; parcel_valid <= 0;' if enable_c else ''}
        {'access_privileged <= off_priv;' if enable_user else ''}
        cache_killed <= 0; cache_authorized <= 0; cache_filled <= 0;
        cache_sent <= 0; cache_fault <= 0;
      end
      if (cache_enqueue) begin
        pend_valid <= 1; pend_address <= upstream_request_bits_address;
        pend_size <= upstream_request_bits_size; pend_tag <= upstream_request_bits_tag;
        pend_full <= upstream_request_bits_size == {wide_size};
        {'pend_privileged <= upstream_request_bits_privileged;' if enable_user else ''}
      end else if (cache_pend_promote || cache_cancel) begin
        pend_valid <= 0;
      end
      if (cache_past && $past(!reset)) begin
        if ($past(invalidate)) assert(valid == 0);
        if (valid[cache_watched] && !$past(valid[cache_watched]))
          assert($past(cache_write && cache_beat[{index_bits+5}:6] == cache_watched && cache_filled == 16'h7fff && word == 15));
        if ($past(downstream_request_valid && !downstream_request_ready)) begin
          assert(downstream_request_valid);
          assert($stable({{downstream_request_bits_address, downstream_request_bits_tag, downstream_request_bits_size,
            downstream_request_bits_data, downstream_request_bits_mask, downstream_request_bits_fetch,
            downstream_request_bits_write, downstream_request_bits_atomic,
            downstream_request_bits_atomicOperation, downstream_request_bits_scEligible}}));
        end
        if ($past(upstream_response_valid && !upstream_response_ready)) begin
          assert(upstream_response_valid);
          assert($stable({{upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag, upstream_response_bits_count}}));
        end
        if ($past(cache_reply && !cache_abort && cache_error && {fallback_cond}))
          assert(bypass && state == 2 && checkAddress == cache_address && !upstream_response_valid);
        if ($past(state == 2 && !cache_abort && !allowed && {fallback_cond}))
          assert(bypass && state == 2 && checkAddress == cache_address && !downstream_request_valid);
      end
      cover(upstream_response_valid && !cache_fault && cache_filled == 16'hffff);
      cover(upstream_response_valid && !cache_fault && !cache_sent && !cache_killed);
      cover(downstream_request_valid && !downstream_request_ready && cancel);
      cover(cache_bus && cancel && !downstream_response_valid);
      cover(cache_reply && word == 15 && invalidate && !cache_error);
      cover(bypass && state == 2 && !allowed);
      cover(upstream_response_valid && cache_fault && cache_sent);
      cover(upstream_response_valid && cache_killed && !upstream_response_ready);
      cover(upstream_response_valid && upstream_response_bits_count == {banks});
      cover(upstream_response_valid && upstream_response_bits_count == 1 && cache_full && cache_sent);
      cover(cache_pend_promote && !cache_cancel);
      cover(discardedPending);
      {'cover(upstream_response_valid && !cache_fault && cache_half && cache_address[1]);' if enable_c else ''}
      {'cover(downstream_request_valid && bypass && cache_half && downstream_request_bits_size == 1);' if enable_c else ''}
    end
  end
'''
        return ('InstructionCache', body, ': ~filling | abort | responseFault | bypass | ~complete',
                ': ~filling | responseFault | bypass | ~complete')
    if parameters.get('enableBurstRefill'):
        body = r'''
  reg cache_past = 0, cache_owned, cache_bus, cache_killed, cache_authorized, cache_sent, cache_fault;
  reg [63:0] cache_address, cache_permission;
  reg [7:0] cache_tag;
  reg [15:0] cache_filled;
  reg [3:0] cache_word;
  reg [31:0] cache_upper;
  reg cache_terminal;
  (* anyconst *) reg [INDEX-1:0] cache_watched;
  wire cache_reply = downstream_response_valid && downstream_response_ready;
  wire cache_error = downstream_response_bits_fault || downstream_response_bits_tag != cache_tag;
  wire cache_abort = cache_killed || cancel || invalidate;
  wire cache_line_error = cache_fault || cache_error || downstream_response_bits_last != (cache_word == 14);
  wire cache_write = !bypass && !cache_abort && ((state == 6 && !cache_fault) || (cache_reply && !cache_line_error));
  always @(posedge clock) begin
    cache_past <= 1;
    if (!cache_past) assume(reset); else assume(!reset);
    if (upstream_request_valid) assume(upstream_request_bits_address[1:0] == 0);
    if (reset) begin cache_owned <= 0; cache_bus <= 0; cache_killed <= 0; cache_authorized <= 0; cache_filled <= 0; cache_sent <= 0; cache_fault <= 0; cache_word <= 0; end
    else begin
      assume(!downstream_response_valid || cache_bus);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin assume(downstream_response_valid); assume($stable({downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last})); end
      assert(state <= 6 && cache_owned == (state != 0));
      assert(downstream_response_ready == (cache_bus && state == 4));
      if (cache_bus) assert(cache_owned && (state == 4 || state == 6));
      if (state == 6) assert(cache_bus == !cache_terminal);
      if (cache_owned) assert(address == cache_address && tag == cache_tag && killed == cache_killed && word == cache_word && fault == cache_fault);
      assert(filling_0 == cache_write);
      if (filling_0) assert(formal_cache_write_data == (state == 6 ? cache_upper : downstream_response_bits_data[31:0]));
      if (cache_owned && (cancel || invalidate)) cache_killed <= 1;
      if (state == 2 && allowed && !cache_abort) begin cache_authorized <= 1; cache_permission <= checkAddress; end
      assert(checkSize == (bypass ? 2 : 6));
      if (!bypass && (state == 2 || state == 3)) assert(cache_word == 0 && cache_filled == 0);
      if (!bypass && !cache_fault && (state == 4 || state == 6)) assert(cache_word[0] == (state == 6));
      if (downstream_request_valid) begin
        assert(cache_owned && cache_authorized && !cache_bus);
        assert(downstream_request_bits_address == cache_permission && downstream_request_bits_address == (bypass ? cache_address : {cache_address[63:6], 6'b0}) && downstream_request_bits_tag == cache_tag);
        assert(downstream_request_bits_fetch && !downstream_request_bits_write && !downstream_request_bits_atomic && !downstream_request_bits_atomicOperation && !downstream_request_bits_scEligible);
        assert(downstream_request_bits_size == (bypass ? 2 : 6) && downstream_request_bits_mask == 0 && downstream_request_bits_data == 0);
      end
      if (downstream_request_valid && downstream_request_ready) begin cache_bus <= 1; cache_sent <= 1; cache_authorized <= 0; end
      if (cache_reply) begin
        assert(cache_owned && cache_bus);
        if (downstream_response_bits_last || bypass) cache_bus <= 0;
        if (!bypass) begin cache_fault <= cache_line_error; cache_upper <= downstream_response_bits_data[63:32]; cache_terminal <= downstream_response_bits_last; if (cache_word != 15) cache_word <= cache_word + 1; end
        else if (!cache_abort && cache_error) cache_fault <= 1;
      end
      if (state == 6) begin
        if (cache_terminal && cache_fault && !cache_abort) cache_fault <= 0;
        assert(upperWord == cache_upper && terminal == cache_terminal);
        if (cache_word != 15) cache_word <= cache_word + 1;
      end
      if (!bypass && !cache_fault && !cache_killed && (state == 2 || state == 3 || state == 4 || state == 6)) assert(cache_filled == ((16'h1 << cache_word) - 1));
      if (cache_write) cache_filled[cache_word] <= 1;
      if (state == 2 && !allowed && bypass && !cache_abort) cache_fault <= 1;
      if (upstream_response_valid) begin
        assert(cache_owned && !cache_bus && !downstream_request_valid && upstream_response_bits_last);
        assert(upstream_response_bits_tag == cache_tag && upstream_response_bits_fault == cache_fault);
        if (upstream_response_ready) cache_owned <= 0;
      end
      if (upstream_request_valid && upstream_request_ready) begin
        assert(!cache_bus && (!cache_owned || (upstream_response_valid && upstream_response_ready)));
        cache_owned <= 1; cache_address <= upstream_request_bits_address; cache_tag <= upstream_request_bits_tag;
        cache_killed <= 0; cache_authorized <= 0; cache_filled <= 0; cache_sent <= 0; cache_fault <= 0; cache_word <= 0;
      end
      if ($past(!reset)) begin
        if ($past(invalidate)) assert(valid == 0);
        if ($past(state == 1 && !cache_abort && !hit_0)) assert(!valid[cache_address[INDEX+5:6]]);
        if (valid[cache_watched] && !$past(valid[cache_watched])) assert($past(state == 6 && cache_terminal && !fault && !cache_abort && !bypass && cache_filled == 16'h7fff && cache_word == 15 && cache_address[INDEX+5:6] == cache_watched));
        if ($past(downstream_request_valid && !downstream_request_ready)) begin assert(downstream_request_valid); assert($stable({downstream_request_bits_address, downstream_request_bits_tag, downstream_request_bits_size, downstream_request_bits_privileged})); end
        if ($past(upstream_response_valid && !upstream_response_ready)) begin assert(upstream_response_valid); assert($stable({upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag, upstream_response_bits_last})); end
        if ($past(state == 6 && cache_terminal && fault && !cache_abort)) assert(bypass && state == 2 && checkAddress == cache_address && !upstream_response_valid);
        if ($past(state == 2 && !allowed && !bypass && !cache_abort)) assert(bypass && state == 2 && checkAddress == cache_address && !downstream_request_valid);
      end
      cover(upstream_response_valid && !cache_fault && cache_filled == 16'hffff);
      cover(upstream_response_valid && !cache_fault && !cache_sent && !cache_killed);
      cover(downstream_request_valid && !downstream_request_ready && cancel);
      cover(cache_bus && cancel && !downstream_response_valid);
      cover(state == 6 && cache_terminal && invalidate && !fault);
      cover(bypass && state == 2 && !allowed);
      cover(upstream_response_valid && cache_fault && cache_sent);
      cover(upstream_response_valid && cache_killed && !upstream_response_ready);
    end
  end
'''.replace('INDEX', str(index_bits))
        return ('InstructionCache', body, '~(filling & terminal & ~abort)', '~(filling & terminal)')
    body = r'''
  reg cache_past = 0, cache_owned, cache_bus, cache_killed, cache_authorized, cache_sent, cache_fault;
  reg [63:0] cache_address, cache_permission, cache_beat;
  reg [7:0] cache_tag;
  reg [15:0] cache_filled;
  (* anyconst *) reg [INDEX-1:0] cache_watched;
  wire cache_reply = downstream_response_valid && downstream_response_ready;
  wire cache_error = downstream_response_bits_fault || downstream_response_bits_tag != cache_tag;
  wire cache_abort = cache_killed || cancel || invalidate;
  always @(posedge clock) begin
    cache_past <= 1;
    if (!cache_past) assume(reset); else assume(!reset);
    if (upstream_request_valid) assume(upstream_request_bits_address[1:0] == 0);
    if (reset) begin
      cache_owned <= 0; cache_bus <= 0; cache_killed <= 0; cache_authorized <= 0;
      cache_filled <= 0; cache_sent <= 0; cache_fault <= 0;
    end else begin
      assert(state <= 5 && cache_owned == (state != 0) && cache_bus == downstream_response_ready);
      if (cache_owned) assert(address == cache_address && tag == cache_tag && killed == cache_killed &&
        fault == cache_fault && cache_address[1:0] == 0);
      if (cache_bus) assert(cache_beat == (bypass ? cache_address : {cache_address[63:6], word, 2'b0}));
      assert(filling_0 == (cache_reply && !cache_error && !bypass && !cache_abort));
      if (cache_owned && (cancel || invalidate)) cache_killed <= 1;
      if (state == 2 && allowed && !cache_abort) begin
        cache_authorized <= 1; cache_permission <= checkAddress;
      end
      if (downstream_request_valid) begin
        assert(cache_owned && cache_authorized && !cache_bus);
        assert(downstream_request_bits_address == cache_permission && downstream_request_bits_tag == cache_tag);
        assert(downstream_request_bits_fetch && !downstream_request_bits_write && !downstream_request_bits_atomic &&
          !downstream_request_bits_atomicOperation && !downstream_request_bits_scEligible);
        assert(downstream_request_bits_size == 2 && downstream_request_bits_mask == 0 && downstream_request_bits_data == 0);
      end
      if (downstream_request_valid && downstream_request_ready) begin
        cache_bus <= 1; cache_sent <= 1; cache_authorized <= 0;
        cache_beat <= downstream_request_bits_address;
      end
      if (cache_reply) begin
        assert(cache_owned && cache_bus);
        cache_bus <= 0;
        if (!cache_abort && !cache_error && !bypass) cache_filled[cache_beat[5:2]] <= 1;
        if (!cache_abort && cache_error && cache_beat == cache_address) cache_fault <= 1;
      end
      if (state == 2 && !allowed && !cache_abort && checkAddress == cache_address) cache_fault <= 1;
      if (state >= 2 && state <= 4 && !bypass && !cache_killed)
        assert(cache_filled == ((16'h1 << word) - 1));
      if (upstream_response_valid) begin
        assert(cache_owned && !cache_bus && !downstream_request_valid && upstream_response_bits_last);
        assert(upstream_response_bits_tag == cache_tag && upstream_response_bits_fault == cache_fault);
        if (upstream_response_ready) cache_owned <= 0;
      end
      if (upstream_request_valid && upstream_request_ready) begin
        assert(!cache_bus && (!cache_owned || (upstream_response_valid && upstream_response_ready)));
        cache_owned <= 1; cache_address <= upstream_request_bits_address; cache_tag <= upstream_request_bits_tag;
        cache_killed <= 0; cache_authorized <= 0;
        cache_filled <= 0; cache_sent <= 0; cache_fault <= 0;
      end
      if (cache_past && $past(!reset)) begin
        if ($past(invalidate)) assert(valid == 0);
        if (valid[cache_watched] && !$past(valid[cache_watched]))
          assert($past(cache_reply && !cache_error && !cache_abort && !bypass &&
            cache_beat[INDEX+5:6] == cache_watched && cache_filled == 16'h7fff && word == 15));
        if ($past(downstream_request_valid && !downstream_request_ready)) begin
          assert(downstream_request_valid);
          assert($stable({downstream_request_bits_address, downstream_request_bits_tag, downstream_request_bits_size,
            downstream_request_bits_data, downstream_request_bits_mask, downstream_request_bits_fetch,
            downstream_request_bits_write, downstream_request_bits_atomic,
            downstream_request_bits_atomicOperation, downstream_request_bits_scEligible}));
        end
        if ($past(upstream_response_valid && !upstream_response_ready)) begin
          assert(upstream_response_valid);
          assert($stable({upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag}));
        end
        if ($past(cache_reply && !cache_abort && cache_error && cache_beat != cache_address))
          assert(bypass && state == 2 && checkAddress == cache_address && !upstream_response_valid);
        if ($past(state == 2 && !cache_abort && !allowed && checkAddress != cache_address))
          assert(bypass && state == 2 && checkAddress == cache_address && !downstream_request_valid);
      end
      cover(upstream_response_valid && !cache_fault && cache_filled == 16'hffff);
      cover(upstream_response_valid && !cache_fault && !cache_sent && !cache_killed);
      cover(downstream_request_valid && !downstream_request_ready && cancel);
      cover(cache_bus && cancel && !downstream_response_valid);
      cover(cache_reply && word == 15 && invalidate && !cache_error);
      cover(bypass && state == 2 && !allowed);
      cover(upstream_response_valid && cache_fault && cache_sent);
      cover(upstream_response_valid && cache_killed && !upstream_response_ready);
    end
  end
'''.replace('INDEX', str(index_bits))
    return ('InstructionCache', body, ': ~filling | abort | responseFault | bypass | ~complete',
            ': ~filling | responseFault | bypass | ~complete')


def associative_cache_case(parameters):
    sets = parameters['dCacheBytes'] // 128
    index = (sets - 1).bit_length()
    words = sets * 8
    wb = parameters.get('dCacheWriteback', False)
    dual = parameters.get('loadQueueEntries', 1) == 2
    waiting = '(state == 3 || state == 5)' if parameters.get('dCacheRefillBytes') == 64 else 'state == 3'
    fill_ok = '(ways_bus_write || commitDrain)' if wb else 'ways_bus_write'
    fill_way = '(commitDrain ? commitWay : ways_selected)' if wb else 'ways_selected'
    install_guard = '!storeUpdating && !commitDrain' if wb else '!storeUpdating'
    body = f'''
  reg ways_past = 0;
  reg [63:0] ways_victim, ways_parked_victim;
  wire ways_restore = {('upstream_response_valid && upstream_response_ready && parkedValid' if dual else '0')};
  wire ways_switch = {(f'({waiting} || (state == 2 && offered)) && downstream_response_valid && parkedValid && !offerBlocksResp && downstream_response_bits_tag == parked_request_tag && downstream_response_bits_tag != request_tag' if dual else '0')};
  wire ways_save = {(waiting + ' && upstream_request_valid && upstream_request_ready || ways_switch' if dual else '0')};
  wire ways_swap = ways_restore || ways_switch;
  wire [{index-1}:0] ways_set = request_address[{index+5}:6];
  wire [7:0] ways_valid0 = valid >> (ways_set * 8);
  wire [7:0] ways_valid1 = valid >> ({words} + ways_set * 8);
  wire ways_match0 = |ways_valid0 && FORMAL_TAG0_R0_data == request_address[{parameters['physicalAddressBits']-1}:{index+6}];
  wire ways_match1 = |ways_valid1 && FORMAL_TAG1_R0_data == request_address[{parameters['physicalAddressBits']-1}:{index+6}];
  wire ways_expected = ways_match0 ? 0 : ways_match1 ? 1 : !ways_valid0 ? 0 : !ways_valid1 ? 1 : lru[ways_set];
  wire ways_selected = WAYS_SELECTED;
  wire ways_fill = FORMAL_DATA0_W0_en || FORMAL_DATA1_W0_en;
  wire ways_install = FORMAL_TAG0_W0_en || FORMAL_TAG1_W0_en;
  wire ways_reply = downstream_response_valid && downstream_response_ready;
  wire ways_error = downstream_response_bits_fault || downstream_response_bits_tag != request_tag;
  wire [{index+2}:0] ways_row = request_address[{index+5}:3];
  wire ways_bus_write = state == 3 && ways_reply && !ways_error && !fault && !invalidated && !WAYS_COLLISION;
  always @(posedge clock) begin
    ways_past <= 1;
    if (!ways_past) assume(reset); else assume(!reset);
    if (!reset) begin
      assert(!(FORMAL_DATA0_W0_en && FORMAL_DATA1_W0_en));
      assert(!(FORMAL_TAG0_W0_en && FORMAL_TAG1_W0_en));
      if (state == 1) assert(ways_selected == ways_expected);
      if (state == 1) ways_victim <= {{(ways_expected ? FORMAL_TAG1_R0_data : FORMAL_TAG0_R0_data), ways_set, 6'b0}};
      if (ways_save) ways_parked_victim <= ways_victim;
      if (ways_swap) ways_victim <= ways_parked_victim;
      if (state != 1) assert(ways_selected == way);
      if (ways_fill) begin
        assert({fill_ok} && FORMAL_DATA1_W0_en == {fill_way});
        assert(FORMAL_DATA0_W0_addr == FORMAL_DATA1_W0_addr);
        assert(FORMAL_DATA0_W0_data == FORMAL_DATA1_W0_data);
        if ({install_guard} && {("(!line || (downstream_response_bits_last && beat == 7))" if parameters.get('dCacheRefillBytes') == 64 else "1")})
          assert(ways_install);
      end
      if (ways_install) begin
        assert(ways_fill && FORMAL_TAG1_W0_en == ways_selected);
        assert(FORMAL_TAG0_W0_addr == ways_set && FORMAL_TAG1_W0_addr == ways_set);
        assert(FORMAL_TAG0_W0_data == request_address[{parameters['physicalAddressBits']-1}:{index+6}]);
        assert(FORMAL_TAG1_W0_data == FORMAL_TAG0_W0_data);
      end
      if (ways_past && $past(!reset)) begin
        if ($past(state == 1 && !ways_swap)) assert(way == $past(ways_expected));
        {('if ($past(ways_save)) assert(parked_way == $past(way)); if ($past(ways_swap)) assert(way == $past(parked_way));' if dual else '')}
        if ({int(not dual)} && $past(downstream_request_valid && !downstream_request_ready)) begin
          assert(downstream_request_valid);
          assert($stable({{downstream_request_bits_address, downstream_request_bits_tag, downstream_request_bits_cacheOperation}}));
        end
      end
      cover(ways_fill && ways_selected);
      cover(state == 1 && ways_match0 && ways_valid1 != 0);
      cover(state == 1 && ways_match1 && ways_valid0 != 0);
    end
  end
  reg ways_probe_owned = 0;
  always @(posedge clock) if (reset) ways_probe_owned <= 0; else begin
    assert(ways_probe_owned == {('(probeState != 0)' if wb else 'probePending')});
    assert(!probe_response_valid || ways_probe_owned);
    {('assert(probeState == 0 || state != 1);' if wb else '')}
    if (probe_response_valid && probe_response_ready && probe_response_bits_last) ways_probe_owned <= 0;
    if (probe_request_valid && probe_request_ready) ways_probe_owned <= 1;
    if (ways_past && $past(!reset && probe_response_valid && !probe_response_ready))
      assert(probe_response_valid && $stable({{probe_response_bits_data, probe_response_bits_mask, probe_response_bits_word, probe_response_bits_last}}));
  end
'''
    if wb:
        body += f'''
  wire [{index-1}:0] ways_probe_set = probeRequest_address[{index+5}:6];
  wire [7:0] ways_probe_valid0 = valid >> (ways_probe_set * 8);
  wire [7:0] ways_probe_valid1 = valid >> ({words} + ways_probe_set * 8);
  wire ways_probe_match0 = |ways_probe_valid0 && FORMAL_TAG0_R0_data == (probeRequest_address >> {index+6});
  wire ways_probe_match1 = |ways_probe_valid1 && FORMAL_TAG1_R0_data == (probeRequest_address >> {index+6});
  wire ways_probe_expected = !ways_probe_match0 && ways_probe_match1;
  wire ways_probe_selected = WAYS_PROBE_SELECTED;
  always @(posedge clock) if (!reset) begin
    if (probeState == 1) assert(ways_probe_selected == ways_probe_expected);
    else assert(ways_probe_selected == probeWay);
    if (ways_past && $past(!reset && probeState == 1)) begin
      assert(probeWay == $past(ways_probe_expected));
      assert(probeMatch == $past(ways_probe_match0 || ways_probe_match1));
    end
    if (state >= 2 && releasing) assert(victim == ways_victim);
    {('if (parkedValid && parked_releasing) assert(parked_victim == ways_parked_victim);' if dual else '')}
    if (probe_response_valid && probe_response_ready && probe_response_bits_mask != 0) begin
      assert(ways_probe_selected ? FORMAL_DIRTY1_W0_en : FORMAL_DIRTY0_W0_en);
      assert((ways_probe_selected ? FORMAL_DIRTY1_W0_data : FORMAL_DIRTY0_W0_data) == 0);
    end
    cover(probe_response_valid && probeMatch && probeWay);
  end
'''
    if wb and dual and parameters.get('enableA', True):
        body += f'''
  always @(posedge clock) if (ways_past && !reset && $past(!reset)) begin
    if (parkedValid) assert(!request_atomic && !request_write && !parked_request_atomic && !parked_request_write);
    if (replayValid) assert(!replayReq_atomic);
    if (offered && !poisoned) assert(parkedValid ? (offerTag == parked_request_tag || ({waiting} && offerTag == request_tag)) : ({waiting} && offerTag == request_tag));
    if (state != 0 && request_atomic)
      assert(!expanded && {('!line && ' if parameters.get('dCacheRefillBytes') == 64 else '')}!releasing && !acquiring);
    if ((state == 1 || state == 2) && request_atomic) assert(!poisoned && !offered);
    if ($past((state == 0 || (upstream_response_valid && upstream_response_ready)) && !parkedValid && !poisoned && !replayValid && upstream_request_valid && upstream_request_bits_atomic && !upstream_request_ready))
      assert(state == 0 && !parkedValid && !poisoned);
    if ($past(state == 0 && !parkedValid && !poisoned && !replayValid && upstream_request_valid && upstream_request_bits_atomic && probe_response_valid && probe_response_ready && probe_response_bits_last) && !probe_request_valid)
      assert(upstream_request_ready);
    if ($past(upstream_request_valid && upstream_request_ready && upstream_request_bits_atomic))
      assert(state == 1 && request_atomic && !parkedValid && !poisoned);
    if ($past(state == 1 && request_atomic))
      assert(state == 2 && request_atomic && !expanded && {('!line && ' if parameters.get('dCacheRefillBytes') == 64 else '')}!releasing);
    if ($past(state == 2 && request_atomic))
      assert($past(downstream_request_valid && downstream_request_bits_atomic) ||
        (downstream_request_valid && downstream_request_bits_atomic));
    cover(state == 3 && request_atomic && ways_probe_owned && downstream_request_valid &&
      downstream_request_bits_atomic && !downstream_request_ready);
    cover($past(state == 0 && probe_response_valid && probe_response_ready && probe_response_bits_last) &&
      upstream_request_valid && upstream_request_ready && upstream_request_bits_atomic);
  end
'''
    if wb and parameters.get('enableA', True):
        we_cond = '((ways_bus_write && acquiring && !releasing) || state == 1) && !request_atomic'
        body += f'''
  reg ways_commit_pending = 0, ways_commit_way;
  reg [{index+2}:0] ways_commit_word;
  reg [63:0] ways_commit_data;
  reg [7:0] ways_commit_dirty;
  wire [63:0] ways_write_value = FORMAL_DATA0_W0_data;
  wire [63:0] ways_hit_word = (ways_match0 ? FORMAL_DATA0_R0_data : 64'h0) | (ways_match1 ? FORMAL_DATA1_R0_data : 64'h0);
  wire [63:0] ways_old_data = (state == 1 ? ways_hit_word : data);
  wire [7:0] ways_old_dirty = (state == 1 ? (ways_selected ? FORMAL_DIRTY1_R0_data : FORMAL_DIRTY0_R0_data) : storedDirty);
  wire [63:0] ways_store_mask = {{{{8{{writeEvent_mask[7]}}}}, {{8{{writeEvent_mask[6]}}}}, {{8{{writeEvent_mask[5]}}}}, {{8{{writeEvent_mask[4]}}}}, {{8{{writeEvent_mask[3]}}}}, {{8{{writeEvent_mask[2]}}}}, {{8{{writeEvent_mask[1]}}}}, {{8{{writeEvent_mask[0]}}}}}};
  wire [63:0] ways_shifted_data = request_data << {{request_address[2:0], 3'b0}};
  wire [63:0] ways_merged_data = (ways_shifted_data & ways_store_mask) | (ways_old_data & ~ways_store_mask);
  always @(posedge clock) if (reset) ways_commit_pending <= 0; else begin
    if ((state == 2 || state == 3 || state == 5) && request_write) assert(acquiring == storeHit && !expanded{(' && !line' if parameters.get('dCacheRefillBytes') == 64 else '')} && (!acquiring || (!request_atomic && !releasing)));
    assert(commitValid == ways_commit_pending);
    if (ways_commit_pending) assert(commitWay == ways_commit_way && commitWord == ways_commit_word && commitData == ways_commit_data && commitDirty == ways_commit_dirty);
    assert(writeEvent_valid == ((ways_fill && !commitDrain && request_write) || localStoreHit));
    if (writeEvent_valid) begin
      assert({we_cond});
      assert(writeEvent_address == (request_address & ~64'd7));
      assert(writeEvent_mask == (request_mask << request_address[2:0]));
      if (!localStoreHit) begin
        assert(FORMAL_DATA0_W0_addr == writeEvent_address[{index+5}:3]);
        assert(ways_write_value == ways_merged_data);
        assert(ways_selected ? FORMAL_DIRTY1_W0_en : FORMAL_DIRTY0_W0_en);
        assert((ways_selected ? FORMAL_DIRTY1_W0_addr : FORMAL_DIRTY0_W0_addr) == FORMAL_DATA0_W0_addr);
        assert((ways_selected ? FORMAL_DIRTY1_W0_data : FORMAL_DIRTY0_W0_data) == (ways_old_dirty | writeEvent_mask));
      end
    end
    if (commitDrain) begin
      assert(ways_commit_pending);
      assert(FORMAL_DATA0_W0_addr == ways_commit_word && ways_write_value == ways_commit_data);
      assert(ways_commit_way ? FORMAL_DIRTY1_W0_en : FORMAL_DIRTY0_W0_en);
      assert((ways_commit_way ? FORMAL_DIRTY1_W0_addr : FORMAL_DIRTY0_W0_addr) == ways_commit_word);
      assert((ways_commit_way ? FORMAL_DIRTY1_W0_data : FORMAL_DIRTY0_W0_data) == ways_commit_dirty);
    end
    if (commitDrain) ways_commit_pending <= 0;
    if (localStoreHit) begin
      ways_commit_pending <= 1;
      ways_commit_way <= ways_selected;
      ways_commit_word <= writeEvent_address[{index+5}:3];
      ways_commit_data <= ways_merged_data;
      ways_commit_dirty <= ways_old_dirty | writeEvent_mask;
    end
    cover(writeEvent_valid && writeEvent_mask != 0);
  end
'''
    return ('DataCacheAssociativity', body, 'assign upstream_response_valid =', "assign upstream_response_valid = 1'h1 |")


def writeback_cache_case(parameters):
    index = (parameters['dCacheBytes'] // 64 - 1).bit_length()
    lines = parameters['dCacheBytes'] // 64
    body = f'''
  reg wb_past = 0, wb_probe_owned, wb_lookup, wb_sampling, wb_matched, wb_was_dirty;
  reg wb_bus, wb_main_lookup;
  reg [1:0] wb_operation;
  reg [2:0] wb_size, wb_word;
  reg [7:0] wb_tag, wb_frame_mask, wb_old_mask, wb_store_mask;
  reg [63:0] wb_address, wb_frame_data, wb_store_address, wb_store_data, wb_old_data, wb_probe_address;
  reg wb_invalidate;
  wire wb_probe_accept = probe_request_valid && probe_request_ready;
  wire wb_frame_accept = probe_response_valid && probe_response_ready;
  wire wb_final = wb_frame_accept && probe_response_bits_last;
  wire [{index-1}:0] wb_index = wb_probe_address[{index+5}:6];
  wire [{index+2}:0] wb_sector = {{wb_index, wb_word}};
  wire wb_native_probe_read = wb_probe_owned && FORMAL_DATA_R0_en;
  wire wb_collision = wb_final && wb_matched && wb_invalidate && wb_index == wb_store_address[{index+5}:6];
  wire wb_reply = downstream_response_valid && downstream_response_ready;
  wire wb_error = downstream_response_bits_fault || downstream_response_bits_tag != wb_tag;
  wire wb_store_commit = wb_reply && wb_operation == 1 && !wb_error && !fault && !invalidated && !wb_collision;
  wire [{lines-1}:0] wb_clear_mask = (wb_final && wb_matched) ? ({lines}'d1 << wb_index) : 0;
  wire [{lines-1}:0] wb_set_mask = wb_store_commit ? ({lines}'d1 << wb_address[{index+5}:6]) : 0;
  wire [7:0] wb_access_mask = wb_store_mask << wb_store_address[2:0];
  wire [63:0] wb_store_value;
  for (genvar byte_index = 0; byte_index < 8; byte_index = byte_index + 1) begin
    assign wb_store_value[8 * byte_index +: 8] = byte_index >= wb_store_address[2:0] &&
      wb_store_mask[byte_index - wb_store_address[2:0]] ? wb_store_data[8 * (byte_index - wb_store_address[2:0]) +: 8] : wb_old_data[8 * byte_index +: 8];
  end
  always @(posedge clock) begin
    wb_past <= 1;
    if (!wb_past) assume(reset); else assume(!reset);
    if (reset) begin
      wb_probe_owned <= 0; wb_lookup <= 0; wb_sampling <= 0; wb_bus <= 0; wb_main_lookup <= 0;
    end else begin
      assume(!upstream_request_valid || (upstream_request_bits_cacheOperation == 0 && upstream_request_bits_size <= 3));
      assume(!downstream_response_valid || wb_bus);
      if (downstream_response_valid && (wb_operation == 1 || (wb_operation == 0 && wb_size <= 3))) assume(downstream_response_bits_last);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid);
        assume($stable({{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}}));
      end
      if ($past(!reset && probe_request_valid && !probe_request_ready)) begin
        assume(probe_request_valid && $stable({{probe_request_bits_address, probe_request_bits_invalidate}}));
      end
      assert(wb_probe_owned == (probeState != 0));
      assert(wb_lookup == (probeState == 1) && wb_sampling == (probeState == 3));
      if (wb_probe_owned && !wb_lookup) begin
        assert(probeWord == wb_word && dirtyLines[wb_index] == wb_was_dirty);
        if (probeState == 4) assert(probeData == wb_frame_data && probeMask == wb_frame_mask);
      end
      assert(probeState <= 4 && state <= 5);
      assert(wb_bus == (state == 3 || state == 5));
      assert(state != 5 || {int(parameters.get('dCacheRefillBytes', 8) == 64)});
      if (wb_bus) begin
        assert(wb_operation == downstream_request_bits_cacheOperation && wb_size == downstream_request_bits_size);
        assert(wb_address == downstream_request_bits_address && wb_tag == downstream_request_bits_tag);
      end
      assert(wb_main_lookup == (state == 1));
      if (state != 0) begin
        assert(request_cacheOperation == 0 && request_size <= 3);
        assert(request_address == wb_store_address && request_data == wb_store_data && request_mask == wb_store_mask);
      end
      if (state == 5) assert({"line && !acquiring && !releasing" if parameters.get('dCacheRefillBytes', 8) == 64 else "1'b0"});
      if (state == 2 || state == 3 || state == 5) begin
        assert(acquiring == storeHit);
        if (acquiring) begin
          assert(request_write && !expanded && !releasing && !{"line" if parameters.get('dCacheRefillBytes', 8) == 64 else "1'b0"});
          assert(data == wb_old_data && storedDirty == wb_old_mask);
        end
      end
      wb_lookup <= wb_probe_accept;
      wb_sampling <= wb_native_probe_read;
      wb_main_lookup <= upstream_request_valid && upstream_request_ready;
      if (upstream_request_valid && upstream_request_ready) begin
        wb_store_address <= upstream_request_bits_address; wb_store_data <= upstream_request_bits_data;
        wb_store_mask <= upstream_request_bits_mask;
        assert(!wb_probe_owned && !wb_probe_accept);
      end
      if (wb_main_lookup) begin wb_old_data <= FORMAL_DATA_R0_data; wb_old_mask <= FORMAL_DIRTY_R0_data; end
      if (downstream_request_valid && downstream_request_ready) begin
        assert(!wb_bus); wb_bus <= 1;
        wb_operation <= downstream_request_bits_cacheOperation; wb_size <= downstream_request_bits_size;
        wb_address <= downstream_request_bits_address; wb_tag <= downstream_request_bits_tag;
      end
      if (wb_reply && downstream_response_bits_last) wb_bus <= 0;
      if (wb_probe_accept) begin
        assert(!wb_probe_owned && !wb_reply);
        wb_probe_owned <= 1; wb_probe_address <= probe_request_bits_address;
        wb_invalidate <= probe_request_bits_invalidate; wb_word <= 0;
        assert(FORMAL_TAG_R0_en && FORMAL_TAG_R0_addr == probe_request_bits_address[{index+5}:6]);
      end
      if (wb_probe_owned) begin
        assert(probeRequest_address == wb_probe_address && probeRequest_invalidate == wb_invalidate);
        assert(!upstream_request_ready && !downstream_response_ready);
        assert(!FORMAL_DATA_W0_en && !FORMAL_TAG_W0_en);
      end
      if (wb_lookup) begin
        wb_matched <= FORMAL_TAG_R0_data == (wb_probe_address >> {index+6}) &&
          ((valid >> (wb_index * 8)) & 8'hff) != 0;
        wb_was_dirty <= dirtyLines[wb_index];
        wb_frame_data <= 0; wb_frame_mask <= 0;
      end
      if (wb_probe_owned && !wb_lookup) assert(probeMatch == wb_matched);
      if (wb_native_probe_read) begin
        assert(FORMAL_DATA_R0_addr == wb_sector && FORMAL_DIRTY_R0_en && FORMAL_DIRTY_R0_addr == wb_sector);
      end
      if (wb_sampling) begin
        wb_frame_data <= FORMAL_DATA_R0_data;
        wb_frame_mask <= valid[wb_sector] ? FORMAL_DIRTY_R0_data : 0;
      end
      if (probe_response_valid) begin
        assert(wb_probe_owned && !wb_lookup && !wb_sampling);
        assert(probe_response_bits_word == wb_word && probe_response_bits_data == wb_frame_data && probe_response_bits_mask == wb_frame_mask);
        assert(probe_response_bits_last == (!wb_matched || !wb_was_dirty || wb_word == 7));
      end
      if (wb_frame_accept) begin
        if (probe_response_bits_last) wb_probe_owned <= 0;
        else wb_word <= wb_word + 1;
        if (wb_frame_mask != 0) begin
          assert(FORMAL_DIRTY_W0_en && FORMAL_DIRTY_W0_addr == wb_sector && FORMAL_DIRTY_W0_data == 0);
        end
      end
      if (FORMAL_DIRTY_W0_en && !FORMAL_DATA_W0_en) begin
        assert(wb_frame_accept && wb_frame_mask != 0 && FORMAL_DIRTY_W0_addr == wb_sector && FORMAL_DIRTY_W0_data == 0);
      end
      if (wb_reply && wb_operation == 1) begin
        assert(FORMAL_DATA_W0_en == (!wb_error && !fault && !invalidated && !wb_collision));
        if (wb_error) assert(!FORMAL_DATA_W0_en && !FORMAL_DIRTY_W0_en);
        if (FORMAL_DATA_W0_en) begin
          assert(FORMAL_DATA_W0_addr == wb_store_address[{index+5}:3] && FORMAL_DATA_W0_data == wb_store_value);
          assert(FORMAL_DIRTY_W0_en && FORMAL_DIRTY_W0_addr == FORMAL_DATA_W0_addr && FORMAL_DIRTY_W0_data == (wb_old_mask | wb_access_mask));
        end
      end
      if (wb_past && $past(!reset)) begin
        assert(($past(dirtyLines) & ~dirtyLines & ~$past(wb_clear_mask)) == 0);
        assert((dirtyLines & ~$past(dirtyLines) & ~$past(wb_set_mask)) == 0);
        if ($past(probe_response_valid && !probe_response_ready))
          assert(probe_response_valid && $stable({{probe_response_bits_data, probe_response_bits_mask, probe_response_bits_word, probe_response_bits_last}}));
      end
      cover(probe_response_valid && probe_response_bits_mask != 0 && !probe_response_ready);
      cover(wb_final && wb_matched && wb_was_dirty && wb_invalidate && state == 3);
      cover(wb_reply && wb_operation == 1 && wb_error);
      cover(wb_reply && wb_operation == 2 && !wb_error);
    end
  end
'''
    return ('DataCacheWriteback', body, 'assign probe_response_valid =', "assign probe_response_valid = 1'h1 |")


def writeback_storage_case(parameters):
    sector = (parameters['dCacheBytes'] // 8 - 1).bit_length()
    tag_bits = parameters['physicalAddressBits'] - sector - 3
    ranges = ' || '.join(f"((upstream_request_bits_address & ~64'd7) >= 64'h{int(r['base']):x} && (upstream_request_bits_address & ~64'd7) <= 64'h{int(r['base'])+int(r['size'])-8:x})"
                         for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= 8) or '0'
    shapes = []
    for size in range(4):
        count = 1 << size
        writable = ' || '.join(f"(upstream_request_bits_address >= 64'h{int(r['base']):x} && upstream_request_bits_address <= 64'h{int(r['base'])+int(r['size'])-count:x})"
                              for r in parameters['memoryRegions'] if r['writable'] and int(r['size']) >= count) or '0'
        shapes.append(f"(upstream_request_bits_size == {size} && (upstream_request_bits_address & 64'd{count-1}) == 0 && (upstream_request_bits_mask & 8'h{255 ^ ((1 << count)-1):x}) == 0 && ({writable}))")
    legal = 'upstream_request_bits_cacheOperation == 0 && upstream_request_bits_write && !upstream_request_bits_fetch && !upstream_request_bits_atomic && upstream_request_bits_mask != 0 && (' + ranges + ') && (' + ' || '.join(shapes) + ')'
    line_invariants = ''
    if parameters.get('dCacheRefillBytes', 8) == 64:
        line_ranges = ' || '.join(f"((request_address & ~64'd63) >= 64'h{int(r['base']):x} && (request_address & ~64'd63) <= 64'h{int(r['base'])+int(r['size'])-64:x})"
                                 for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= 64) or '0'
        line_invariants = f'''
      if (line && state >= 2) begin
        AUTH_SHAPE(!request_write && !request_fetch && !request_atomic && request_refillSize == 6 && ({line_ranges}));
        if (releasing) AUTH_SHAPE(beat == 0);
        if (!releasing && !fault && request_address[{sector+2}:6] == auth_watched[{sector-1}:3] && beat > auth_watched[2:0])
          AUTH_BYTES(auth_native_dirty == 0);
      end
'''
    return f'''
  (* anyconst *) reg [{sector-1}:0] auth_watched;
  wire [7:0] auth_native_dirty;
  wire [{tag_bits-1}:0] auth_native_tag;
  wire [63:0] auth_native_address = {{auth_native_tag, auth_watched, 3'b0}};
  reg [7:0] auth_mask;
  reg [63:0] auth_address;
  reg auth_input;
  wire auth_input_legal = {legal};
  wire auth_request_legal = {legal.replace('upstream_request_bits_', 'request_')};
  wire auth_write = FORMAL_DATA_W0_en && FORMAL_DATA_W0_addr == auth_watched;
  wire [63:0] auth_frame_address = {{wb_probe_address[63:6], probe_response_bits_word, 3'b0}};
  always @(posedge clock) begin
    if (reset) begin auth_mask <= 0; auth_input <= 0; end
    else begin
      if (upstream_request_valid && upstream_request_ready) auth_input <= auth_input_legal;
      if (state != 0) AUTH_SHAPE(auth_input == auth_request_legal);
{line_invariants}
      if (state >= 2 && sameTag && wb_store_address[{sector+2}:6] == auth_watched[{sector-1}:3])
        AUTH_SHAPE(auth_native_tag == wb_store_address[{parameters['physicalAddressBits']-1}:{sector+3}]);
      if (state >= 2 && acquiring && wb_store_address[{sector+2}:3] == auth_watched) begin
        AUTH_SHAPE(auth_input && auth_native_address == {{wb_store_address[63:3], 3'b0}});
      end
      if (wb_probe_owned && !wb_lookup && wb_matched && wb_index == auth_watched[{sector-1}:3])
        AUTH_SHAPE(wb_probe_address[63:6] == auth_native_address[63:6]);
      if (commitValid) AUTH_SHAPE(!wb_probe_owned);
      if (commitValid && state == 1) AUTH_SHAPE(commitWord != wb_store_address[{sector+2}:3]);
      if (commitValid && commitWord == auth_watched) AUTH_SHAPE(valid[auth_watched]);
      if (state == 1 && !invalidated && wb_store_address[{sector+2}:3] == auth_watched)
        AUTH_SHAPE(readWordValid == valid[auth_watched]);
      if (localStoreHit && wb_store_address[{sector+2}:3] == auth_watched) begin
        AUTH_SHAPE(auth_input && auth_native_address == {{wb_store_address[63:3], 3'b0}});
        auth_mask <= (auth_address == {{wb_store_address[63:3], 3'b0}} ? auth_mask : 8'd0) | wb_access_mask;
        auth_address <= {{wb_store_address[63:3], 3'b0}};
      end else if (auth_write) begin
        if (wb_store_commit) begin
          AUTH_SHAPE(auth_input);
          auth_mask <= auth_mask | wb_access_mask;
          auth_address <= {{wb_store_address[63:3], 3'b0}};
        end else if (!commitDrain) auth_mask <= 0;
      end
      if (valid[auth_watched] && auth_native_dirty != 0) begin
        AUTH_BYTES((auth_native_dirty & ~auth_mask) == 0);
        AUTH_BYTES(auth_native_address == auth_address);
      end
      if (state >= 2 && acquiring && wb_store_address[{sector+2}:3] == auth_watched && storedDirty != 0) begin
        AUTH_BYTES((storedDirty & ~auth_mask) == 0);
        AUTH_BYTES({{wb_store_address[63:3], 3'b0}} == auth_address);
      end
      if (commitValid && commitWord == auth_watched && commitDirty != 0) begin
        AUTH_BYTES((commitDirty & ~auth_mask) == 0);
        AUTH_BYTES(auth_native_address == auth_address);
      end
      if (probe_response_valid && wb_sector == auth_watched && probe_response_bits_mask != 0) begin
        AUTH_FRAME((probe_response_bits_mask & ~auth_mask) == 0);
        AUTH_FRAME(auth_frame_address == auth_address);
      end
      cover(probe_response_valid && wb_sector == auth_watched && probe_response_bits_mask != 0 && auth_mask != 0);
    end
  end
'''


def watched_memory_model(source):
    address = int(re.search(r'input\s+\[(\d+):0\]\s+R0_addr', source)[1])
    width = int(re.search(r'output\s+\[(\d+):0\]\s+R0_data', source)[1])
    return header(source).replace(');', f', input [{address}:0] formal_watch, output [{width}:0] formal_value\n);', 1) + f'''
  reg [{width}:0] value;
  reg [{address}:0] read_address;
  reg read_enabled;
  (* anyseq *) reg [{width}:0] arbitrary_read;
  always @(posedge R0_clk) begin read_address <= R0_addr; read_enabled <= R0_en; end
  always @(posedge W0_clk) if (W0_en && W0_addr == formal_watch) value <= W0_data;
  assign formal_value = value;
  assign R0_data = read_enabled && read_address == formal_watch ? value : arbitrary_read;
endmodule
'''


def data_cache_case(parameters):
    index = (parameters['dCacheBytes'] // 64 - 1).bit_length()
    sector = index + 3
    data_line = parameters.get('dCacheRefillBytes', 8) == 64
    fields = ('address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'privileged', 'atomic', 'atomicOperation', 'scEligible', 'refillSize')
    payload = lambda prefix: '{' + ', '.join(prefix + '_' + field for field in fields) + '}'
    ranges = ' || '.join(f"((upstream_request_bits_address & ~64'd7) >= 64'h{int(r['base']):x} && (upstream_request_bits_address & ~64'd7) <= 64'h{int(r['base'])+int(r['size'])-8:x})"
                         for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= 8)
    line_ranges = ' || '.join(f"((upstream_request_bits_address & ~64'd63) >= 64'h{int(r['base']):x} && (upstream_request_bits_address & ~64'd63) <= 64'h{int(r['base'])+int(r['size'])-64:x})"
                         for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= 64)
    forwarded = '\n'.join(f"        assert(downstream_request_bits_{field} == " +
        ("(cache_line ? (cache_address & ~64'd63) : cache_expanded ? (cache_address & ~64'd7) : cache_address)" if field == 'address' else
         "(cache_line ? 3'd6 : cache_expanded ? 3'd3 : cache_size)" if field == 'size' else
         "(cache_retried ? 0 : cache_line ? 6 : cache_expanded ? 3 : request_refillSize)" if field == 'refillSize' else f"request_{field}") + ");"
        for field in fields)
    current_ranges = ranges.replace('upstream_request_bits_address', 'request_address')
    writable = ' || '.join(f"(upstream_request_bits_address >= 64'h{int(r['base']):x} && upstream_request_bits_address <= 64'h{int(r['base'])+int(r['size']):x} - (64'd1 << upstream_request_bits_size))"
                          for r in parameters['memoryRegions'] if r['writable'])
    body = f'''
  wire invalidate_valid = probe_request_valid && probe_request_ready && probe_request_bits_invalidate;
  wire invalidate_ready = probe_request_ready;
  wire [63:0] invalidate_bits = probe_request_bits_address;
  reg cache_probe_owned = 0;
  always @(posedge clock) if (reset) cache_probe_owned <= 0; else begin
    assert(probe_request_ready == (!cache_probe_owned || probe_response_ready));
    assert(probe_response_valid == cache_probe_owned);
    if (probe_response_valid) assert(probe_response_bits_data == 0 && probe_response_bits_mask == 0 && probe_response_bits_word == 0 && probe_response_bits_last);
    if (probe_response_valid && probe_response_ready) cache_probe_owned <= 0;
    if (probe_request_valid && probe_request_ready) cache_probe_owned <= 1;
    if ($past(!reset && probe_request_valid && !probe_request_ready)) begin
      assume(probe_request_valid && $stable({{probe_request_bits_address, probe_request_bits_invalidate}}));
    end
    if (upstream_request_valid) assume(upstream_request_bits_cacheOperation == 0);
  end
  reg cache_past = 0, cache_owned, cache_bus, cache_sent, cache_finished, cache_killed, cache_eligible;
  reg [159:0] cache_request;
  reg [63:0] cache_address, cache_result;
  reg [7:0] cache_tag;
  reg cache_fault, cache_same_tag, cache_expanded, cache_retried;
  reg cache_line, cache_stream_fault;
  reg cache_store, cache_store_hit;
  reg [63:0] cache_store_word;
  reg [3:0] cache_beats;
  reg [63:0] cache_line_result;
  reg [2:0] cache_size;
  (* anyconst *) reg [{sector-1}:0] cache_watched;
  wire cache_accept = upstream_request_valid && upstream_request_ready;
  wire cache_reply = downstream_response_valid && downstream_response_ready;
  wire cache_sample = state == 1 && cache_eligible && valid[cache_address[{index+5}:3]] &&
    _dataTags_ext_R0_data == cache_address[{parameters["physicalAddressBits"]-1}:{index+6}] && !cache_killed && !cache_collision;
  wire cache_invalidate = invalidate_valid && invalidate_ready;
  wire cache_collision = cache_invalidate && invalidate_bits[{index+5}:6] == cache_address[{index+5}:6];
  wire cache_error = downstream_response_bits_fault || downstream_response_bits_tag != cache_tag;
  wire cache_line_error = cache_error || downstream_response_bits_last != (cache_beats == 7) || cache_beats >= 8;
  wire cache_word_write = cache_reply && !cache_line && cache_eligible && (cache_size == 3 || cache_expanded) &&
    !cache_retried && !cache_killed && !cache_collision && !cache_error;
  wire cache_line_write = cache_reply && cache_line && cache_beats < 8 && !cache_stream_fault &&
    !cache_killed && !cache_collision && !cache_line_error;
  wire cache_publish = cache_line_write && cache_beats == 7 && downstream_response_bits_last;
  wire cache_store_write = cache_reply && cache_store_hit && !cache_error && !cache_killed && !cache_collision;
  wire cache_store_failed = cache_reply && request_write && cache_error;
  wire [63:0] cache_store_mask;
  for (genvar byte_index = 0; byte_index < 8; byte_index = byte_index + 1) begin
    assign cache_store_mask[8 * byte_index +: 8] = byte_index >= cache_address[2:0] &&
      request_mask[byte_index - cache_address[2:0]] ? 8'hff : 8'h00;
  end
  wire [63:0] cache_store_data = (cache_store_word & ~cache_store_mask) |
    ((request_data << (8 * cache_address[2:0])) & cache_store_mask);
  wire cache_start_line = state == 1 && !cache_sample && cache_line;
  wire [63:0] cache_mask = cache_size == 0 ? 64'hff : cache_size == 1 ? 64'hffff : cache_size == 2 ? 64'hffffffff : 64'hffffffffffffffff;
  wire [63:0] cache_hit_data = (CACHE_READ >> (8 * cache_address[2:0])) & cache_mask;
  wire [63:0] cache_fill_data = (downstream_response_bits_data >> (8 * cache_address[2:0])) & cache_mask;
  wire cache_clear_watched = (cache_invalidate && invalidate_bits[{index+5}:6] == cache_watched[{sector-1}:3]) ||
    (cache_store_failed && cache_address[{index+5}:6] == cache_watched[{sector-1}:3]);
  wire cache_expected_valid = !cache_clear_watched &&
    ((cache_publish && cache_address[{index+5}:6] == cache_watched[{sector-1}:3]) ||
     (cache_word_write && cache_address[{index+5}:3] == cache_watched) ||
      (valid[cache_watched] && !((cache_start_line || (cache_word_write && !cache_same_tag)) && cache_address[{index+5}:6] == cache_watched[{sector-1}:3])));
  wire cache_input_eligible = !upstream_request_bits_write && !upstream_request_bits_fetch && !upstream_request_bits_atomic &&
    upstream_request_bits_size <= 3 && (upstream_request_bits_address & ((64'd1 << upstream_request_bits_size)-1)) == 0 && ({ranges or '0'});
  wire cache_input_store = upstream_request_bits_write && !upstream_request_bits_fetch && !upstream_request_bits_atomic &&
    upstream_request_bits_size <= 3 && (upstream_request_bits_address & ((64'd1 << upstream_request_bits_size)-1)) == 0 &&
    upstream_request_bits_mask != 0 && (upstream_request_bits_mask >> (1 << upstream_request_bits_size)) == 0 &&
    ({ranges or '0'}) && ({writable or '0'});
  wire cache_input_line = {int(data_line)} && cache_input_eligible && upstream_request_bits_refillSize == 6 && ({line_ranges or '0'});
  wire cache_request_line = {int(data_line)} && cache_eligible && request_refillSize == 6 && ({line_ranges.replace('upstream_request_bits_address', 'request_address') or '0'});
  always @(posedge clock) begin
    cache_past <= 1;
    if (!cache_past) assume(reset); else assume(!reset);
    if (reset) begin
      cache_owned <= 0; cache_bus <= 0; cache_sent <= 0; cache_finished <= 0; cache_killed <= 0;
      cache_line <= 0; cache_beats <= 0; cache_stream_fault <= 0;
    end else begin
      assume(!downstream_response_valid || cache_bus);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid);
        assume($stable({{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}}));
      end
      assert(state <= {5 if data_line else 4} && cache_owned == (state != 0) && cache_bus == (state == 3 || state == 5));
      assert(cache_finished == (state == 4));
      assert(upstream_response_valid == (cache_finished || cache_sample || cache_publish));
      if (cache_owned && cache_retried) assert(cache_eligible && !cache_store);
      if (cache_owned) begin
        assert(request_cacheOperation == 0);
        assert({payload('request')} == cache_request);
        assert(request_address == cache_address && request_tag == cache_tag && request_size == cache_size);
        assert(cache_store == (request_write && !request_fetch && !request_atomic && request_size <= 3 &&
          (request_address & ((64'd1 << request_size)-1)) == 0 && request_mask != 0 && (request_mask >> (1 << request_size)) == 0 &&
          ({current_ranges or '0'}) && ({writable.replace('upstream_request_bits_', 'request_') or '0'})));
        assert(cache_eligible == (!request_write && !request_fetch && !request_atomic && request_size <= 3 &&
          (request_address & ((64'd1 << request_size)-1)) == 0 && ({current_ranges or '0'})));
        if (cache_expanded) assert(cache_eligible && (request_refillSize == 3 || request_refillSize == 6) && cache_size < 3 && !cache_retried);
        if (state != 4) assert(cache_sent == (state == 3 || state == 5));
        assert(invalidated == cache_killed && CACHE_ELIGIBLE == cache_eligible);
        if (cache_collision) cache_killed <= 1;
      end
      if (state == 1) cache_same_tag <= _dataTags_ext_R0_data == cache_address[{parameters['physicalAddressBits']-1}:{index+6}];
      if (state == 1) begin
        cache_store_hit <= cache_store && valid[cache_address[{index+5}:3]] &&
          _dataTags_ext_R0_data == cache_address[{parameters['physicalAddressBits']-1}:{index+6}] && !cache_killed && !cache_collision;
        cache_store_word <= CACHE_READ;
        assert(!fault && !expanded && !cache_retried && cache_line == cache_request_line);
        assert(cache_expanded == (cache_eligible && !cache_line && cache_size < 3 && (request_refillSize == 3 || request_refillSize == 6)));
      end
      if (state >= 2) begin
        assert(sameTag == cache_same_tag && expanded == cache_expanded);
        assert(storeHit == cache_store_hit);
        if (cache_store_hit) assert(cache_store && request_write && !cache_eligible && !cache_line && !cache_expanded);
        if (cache_store_hit && state != 4) assert(data == cache_store_word);
      end
      if (!cache_line && (state == 2 || state == 3)) assert(fault == cache_retried);
      if (downstream_request_valid) begin
        assert(cache_owned && !cache_bus && !cache_sent);
{forwarded}
        if (cache_expanded) assert(cache_eligible && (request_refillSize == 3 || request_refillSize == 6) && cache_size < 3 && !cache_retried);
      end
      if (downstream_request_valid && downstream_request_ready) begin cache_bus <= 1; cache_sent <= 1; end
      if (cache_reply) begin
        assert(cache_owned && cache_bus);
        if (cache_line) begin
          if (cache_beats < 8) cache_beats <= cache_beats + 1;
          cache_stream_fault <= cache_stream_fault || cache_line_error || cache_killed || cache_collision;
          if (cache_beats < 8 && cache_beats == cache_address[5:3]) cache_line_result <= cache_fill_data;
          if (downstream_response_bits_last) begin
            cache_bus <= 0; cache_line <= 0;
            if (cache_stream_fault || cache_line_error || cache_killed || cache_collision) begin
              cache_expanded <= 0; cache_sent <= 0; cache_retried <= 1;
            end else begin
              cache_finished <= 1; cache_fault <= 0;
              cache_result <= cache_beats == cache_address[5:3] ? cache_fill_data : cache_line_result;
            end
          end
        end else begin
          cache_bus <= 0;
          if (cache_expanded && cache_error) begin
            cache_expanded <= 0; cache_sent <= 0; cache_retried <= 1;
          end else begin
            cache_finished <= 1;
            cache_result <= (request_write && !request_atomic) ? 64'h0 : (cache_expanded ? cache_fill_data : downstream_response_bits_data);
            cache_fault <= cache_error;
          end
        end
      end
      if (cache_sample) begin
        assert(cache_owned && cache_eligible && !cache_bus && !cache_sent && !cache_killed && !cache_collision);
        assert(valid[cache_address[{index+5}:3]] && _dataTags_ext_R0_data == cache_address[{parameters['physicalAddressBits']-1}:{index+6}]);
        cache_finished <= 1; cache_result <= cache_hit_data; cache_fault <= 0; cache_expanded <= 0; cache_line <= 0;
      end
      assert(filling_0 == (cache_word_write || cache_line_write || cache_store_write));
      assert(CACHE_TAG_WRITE == (cache_word_write || cache_publish));
      if (filling_0) begin
        assert(CACHE_WRITE_ADDRESS == (cache_line ? {{cache_address[{index+5}:6], cache_beats[2:0]}} : cache_address[{index+5}:3]));
        assert(CACHE_WRITE_DATA == (cache_store_write ? cache_store_data : downstream_response_bits_data));
      end
      if (upstream_response_valid) begin
        assert(cache_owned && (cache_finished || cache_sample || cache_publish) && (!cache_bus || cache_publish) && !downstream_request_valid);
        assert(upstream_response_bits_last);
        assert(upstream_response_bits_tag == cache_tag && upstream_response_bits_fault == ((cache_sample || cache_publish) ? 0 : cache_fault));
        if (cache_sample || cache_publish || !cache_fault)
          assert(upstream_response_bits_data == (cache_sample ? cache_hit_data : cache_publish ? (cache_beats == cache_address[5:3] ? cache_fill_data : cache_line_result) : cache_result));
        if (upstream_response_ready) begin cache_owned <= 0; cache_finished <= 0; end
      end
      if (cache_accept) begin
        assert(!cache_owned || (upstream_response_valid && upstream_response_ready));
        cache_owned <= 1; cache_request <= {payload('upstream_request_bits')};
        cache_address <= upstream_request_bits_address; cache_tag <= upstream_request_bits_tag;
        cache_size <= upstream_request_bits_size; cache_eligible <= cache_input_eligible;
        cache_store <= cache_input_store;
        cache_expanded <= cache_input_eligible && !cache_input_line && upstream_request_bits_size < 3 && (upstream_request_bits_refillSize == 3 || upstream_request_bits_refillSize == 6);
        cache_line <= cache_input_line; cache_beats <= 0; cache_stream_fault <= 0;
        cache_bus <= 0; cache_sent <= 0; cache_finished <= 0; cache_retried <= 0;
        cache_killed <= cache_invalidate && invalidate_bits[{index+5}:6] == upstream_request_bits_address[{index+5}:6];
      end
      if ($past(!reset)) begin
        assert(valid[cache_watched] == $past(cache_expected_valid));
        if ($past(cache_invalidate && invalidate_bits[{index+5}:6] == cache_watched[{sector-1}:3])) assert(!valid[cache_watched]);
        if (valid[cache_watched] && !$past(valid[cache_watched]))
          assert($past((cache_word_write && cache_address[{index+5}:3] == cache_watched) ||
            (cache_publish && cache_address[{index+5}:6] == cache_watched[{sector-1}:3])));
        if ($past(downstream_request_valid && !downstream_request_ready)) begin
          assert(downstream_request_valid); assert($stable({payload('downstream_request_bits')}));
        end
        if ($past(upstream_response_valid && !upstream_response_ready)) begin
          assert(upstream_response_valid);
          assert($stable({{upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag}}));
        end
      end
      cover(cache_sample);
      cover(cache_sample && cache_size < 3);
      cover(cache_sample && $past(!reset && cache_sample && upstream_response_ready));
      cover(cache_reply && cache_expanded && !cache_error);
      cover(upstream_response_valid && cache_retried && !upstream_response_bits_fault);
      cover(cache_accept && upstream_response_valid && upstream_response_ready);
      cover(cache_reply && cache_collision && !cache_error);
      cover(cache_bus && cache_invalidate && !downstream_response_valid);
      cover(downstream_request_valid && !downstream_request_ready && cache_invalidate);
      cover(upstream_response_valid && !upstream_response_ready && cache_invalidate);
      cover(upstream_response_valid && cache_fault);
      cover(cache_reply && !cache_eligible && request_atomic);
      cover(cache_store_write && cache_size < 3);
      cover(cache_reply && cache_store_hit && cache_killed && !cache_error);
      cover(cache_store_failed && cache_store_hit);
    end
  end
'''
    if data_line:
        body += f'''
  always @(posedge clock) if (!reset) begin
    if (state >= 2) assert(line == cache_line);
    if (state == 5) assert(cache_line);
    if (state == 1) assert(!line && beat == 0);
    if (cache_line) begin
      assert(cache_eligible && request_refillSize == 6 && !cache_retried && !cache_expanded && cache_beats <= 8);
      if (state == 1 || state == 2) assert(cache_beats == 0 && !cache_stream_fault);
      if (state >= 2) begin
        assert(fault == cache_stream_fault);
        assert(beat == (cache_beats < 8 ? cache_beats[2:0] : 3'd7));
      end
      if (state == 3) assert(cache_beats < 8);
      if (state == 5) assert(cache_beats == 8 && cache_stream_fault);
      if (cache_beats > cache_address[5:3]) assert(data == cache_line_result);
    end
    cover(cache_publish && cache_address[5:3] == 7);
    cover(cache_publish && cache_address[5:3] == 0);
    cover(cache_reply && cache_line && cache_collision && cache_beats == 7);
    cover(state == 5 && cache_reply && downstream_response_bits_last);
  end
'''
    else:
        body += '  always @(posedge clock) if (!reset) assert(!cache_line);\n'
    return ('DataCache', body, 'assign probe_request_ready =', "assign probe_request_ready = 1'h0 &")


def coherence_case(parameters):
    count = parameters['hartCount']
    fields = ('cacheOperation', 'address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'privileged', 'atomic', 'atomicOperation', 'scEligible', 'refillSize')
    payload = lambda prefix: '{' + ', '.join(prefix + '_bits_' + field for field in fields) + '}'
    vector = lambda values: '{' + ', '.join(reversed(values)) + '}'
    ranges = ' || '.join(f"(upstream_request_bits_address >= 64'h{int(r['base']):x} && upstream_request_bits_address < 64'h{int(r['base'])+int(r['size']):x})"
                         for r in parameters['memoryRegions'] if r.get('dataCacheable'))
    release_ranges = ' || '.join(f"(upstream_request_bits_address[63:6] >= 58'd{int(r['base'])//64} && upstream_request_bits_address[63:6] <= 58'd{(int(r['base'])+int(r['size'])-1)//64})"
                                for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'])
    wb = int(bool(parameters.get('dCacheWriteback')))
    completion_witness = 'cc_synthetic && !cc_fault && cc_retried' if wb else f'cc_coherent && !cc_synthetic && cc_owner == {count-1} && !cc_needed[{count-1}] && !upstream_response_bits_fault'
    targets = vector([f'(upstream_request_bits_cacheOperation == 2 && {wb} ? hartId == {h} : upstream_request_bits_cacheOperation == 1 && {wb} ? hartId != {h} : ({wb} && (upstream_request_bits_fetch || upstream_request_bits_write || upstream_request_bits_atomic)) || upstream_request_bits_atomic || hartId != {h})' for h in range(count)])
    sent = vector([f'(probe_{h}_request_valid && probe_{h}_request_ready)' for h in range(count)])
    done = vector([f'(probe_{h}_response_valid && probe_{h}_response_ready && probe_{h}_response_bits_last)' for h in range(count)])
    dirty = vector([f'(cc_needed[{h}] && cc_issued[{h}] && !cc_done[{h}] && probe_{h}_response_valid && probe_{h}_response_bits_mask != 0)' for h in range(count)])
    choice = ''.join(f'cc_dirty[{h}] ? 4\'d{h} : ' for h in range(count)) + "4'd0"
    saved_suffixes = tuple('' if i == 0 else f'_{i-1}' for i in range(8))
    saved_choice = ''.join(f'cc_saved_mask[{i}] != 0 ? 3\'d{i} : ' for i in range(7)) + "3'd7"
    saved_any = ' || '.join(f'cc_saved_mask[{i}] != 0' for i in range(8))
    body = memory_case(parameters)[1].split('  always @(posedge clock) begin', 1)[0] + f'''
  reg cc_past = 0, cc_owned, cc_accepted, cc_coherent, cc_synthetic, cc_fault;
  reg cc_bus, cc_bus_writeback, cc_writeback, cc_retried, cc_poisoned;
  reg cc_ready_fwd, cc_aborted, cc_abort, cc_recovering;
  reg [1:0] cc_retries;
  reg [57:0] cc_saved_base;
  reg [63:0] cc_saved_data [0:7];
  reg [7:0] cc_saved_mask [0:7];
  reg [2:0] cc_saved_word;
  reg [{count-1}:0] cc_needed, cc_issued, cc_done;
  reg [161:0] cc_request;
  reg [63:0] cc_address;
  reg [7:0] cc_tag;
  reg [3:0] cc_owner, cc_writeback_owner;
  reg cc_invalidate;
  wire cc_saved_any = {saved_any};
  wire [2:0] cc_saved_choice = {saved_choice};
  wire cc_authorized = {wb} && upstream_request_bits_cacheOperation == 2 ? ({release_ranges or '0'}) : ({ranges or '0'}) && m_allowed;
  wire cc_invalid = upstream_request_bits_cacheOperation != 0 &&
    (!{wb} || upstream_request_bits_cacheOperation == 3 || upstream_request_bits_atomic || upstream_request_bits_fetch ||
     (upstream_request_bits_cacheOperation == 1 && !upstream_request_bits_write) ||
     (upstream_request_bits_cacheOperation == 2 && (upstream_request_bits_write || upstream_request_bits_size != 3 || upstream_request_bits_address[5:0] != 0)) || !cc_authorized);
  wire cc_input_coherent = cc_authorized && ({wb} || upstream_request_bits_write);
  wire cc_start = !cc_owned && upstream_request_valid && cc_input_coherent && !cc_invalid;
  wire cc_accept = upstream_request_valid && upstream_request_ready;
  wire cc_reply = downstream_response_valid && downstream_response_ready;
  wire cc_end = upstream_response_valid && upstream_response_ready && upstream_response_bits_last;
  wire cc_error = cc_poisoned || downstream_response_bits_fault || downstream_response_bits_tag != cc_tag || !downstream_response_bits_last;
  wire cc_exhausted = cc_retries == 2'd2;
  wire [{count-1}:0] cc_sent_now = {sent};
  wire [{count-1}:0] cc_done_now = {done};
  wire [{count-1}:0] cc_dirty = {dirty};
  wire [3:0] cc_choice = {choice};
'''
    for field, width in (('data', 64), ('mask', 8), ('word', 3), ('last', 1)):
        select = ''.join(f'cc_writeback_owner == {h} ? probe_{h}_response_bits_{field} : ' for h in range(count - 1)) + f'probe_{count-1}_response_bits_{field}'
        body += f'  wire [{width-1}:0] cc_frame_{field} = {select};\n'
    saved_reset = ' '.join(f'cc_saved_mask[{i}] <= 0;' for i in range(8))
    saved_checks = '\n      '.join(
        f'assert(savedMask{suf} == cc_saved_mask[{i}]); if (cc_saved_mask[{i}] != 0) assert(savedData{suf} == cc_saved_data[{i}]);'
        for i, suf in enumerate(saved_suffixes)
    )
    body += f'''
  always @(posedge clock) begin
    cc_past <= 1;
    if (!cc_past) assume(reset); else assume(!reset);
    if (reset) begin
      cc_owned <= 0; cc_accepted <= 0; cc_bus <= 0; cc_writeback <= 0;
      cc_ready_fwd <= 0; cc_aborted <= 0; cc_abort <= 0; cc_recovering <= 0;
      cc_retries <= 0;
      cc_needed <= 0; cc_issued <= 0; cc_done <= 0; cc_retried <= 0;
      cc_poisoned <= 0;
      {saved_reset}
    end
    else begin
      if ($past(!reset && upstream_request_valid && !upstream_request_ready)) begin
        assume(upstream_request_valid); assume($stable({{{payload('upstream_request')}, hartId}}));
      end
      assume(!downstream_response_valid || cc_bus);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid); assume($stable({{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}}));
      end
      assert(state <= 7 && cc_owned == (state != 0) && cc_accepted == (state == 5 || state == 6));
      assert(cc_ready_fwd == (state == 4) && cc_aborted == (state == 7));
      assert(cc_bus == (state == 3 || state == 6));
      assert(cc_writeback == (state == 2 || state == 3));
      assert(retries == cc_retries && cc_retries <= 2'd2 && abort == cc_abort && recovering == cc_recovering);
      {saved_checks}
      if (cc_saved_any) assert(savedBase == cc_saved_base);
      if (!cc_owned) begin
        cc_retries <= 0; cc_abort <= 0; cc_recovering <= 0;
      end
      if (cc_owned && !cc_accepted) begin
        assert(upstream_request_valid && {payload('upstream_request')} == cc_request && hartId == cc_owner);
        assert(cc_coherent && cc_input_coherent && !cc_invalid && cc_synthetic == (upstream_request_bits_cacheOperation != 0));
        assert(cc_address == upstream_request_bits_address && cc_tag == upstream_request_bits_tag);
        assert(cc_needed == (cc_recovering ? 0 : {targets}));
        assert(cc_invalidate == (upstream_request_bits_write || upstream_request_bits_atomic || upstream_request_bits_cacheOperation == 2));
      end
      if (cc_owned && cc_coherent) begin
        assert(pending == (cc_needed & ~cc_done) && sent == cc_issued);
        assert((cc_issued & ~cc_needed) == 0 && (cc_done & ~cc_issued) == 0);
        assert(tag == cc_tag);
        if (!cc_accepted) assert(!cc_fault && fault == cc_poisoned);
        if (!cc_writeback && !cc_accepted && !cc_abort && !cc_aborted) assert(!fault);
        if (cc_accepted || cc_ready_fwd || cc_aborted) assert(cc_needed == cc_done);
        cc_issued <= cc_issued | cc_sent_now;
        cc_done <= cc_done | cc_done_now;
        if (cc_needed != cc_done) assert(!upstream_request_ready && !upstream_response_valid);
      end
      if (cc_owned && !cc_accepted && !cc_writeback && !cc_ready_fwd && !cc_aborted) begin
        if (cc_recovering) begin
          if (cc_saved_any) begin
            cc_writeback <= 1; cc_saved_word <= cc_saved_choice;
          end else begin
            cc_owned <= 0; cc_coherent <= 0;
          end
        end else if (cc_needed == cc_done) begin
          if (cc_abort) cc_aborted <= 1;
          else cc_ready_fwd <= 1;
        end else if (|cc_dirty) begin
          cc_writeback <= 1; cc_writeback_owner <= cc_choice;
        end
      end
      if (cc_writeback) begin
        assert(cc_owned && cc_coherent && !cc_accepted && !cc_ready_fwd && !cc_aborted);
        assert(fault == cc_poisoned);
        if (cc_recovering) begin
          assert(savedWord == cc_saved_word && cc_saved_mask[cc_saved_word] != 0);
        end else begin
          assert(selected == ({count}'d1 << cc_writeback_owner));
          assert(cc_writeback_owner < {count} && cc_dirty[cc_writeback_owner] && cc_frame_mask != 0);
        end
      end
      if (cc_bus) assert(cc_bus_writeback == cc_writeback);
      if (downstream_request_valid) begin
        assert(upstream_request_valid && !cc_bus && downstream_request_bits_cacheOperation == 0);
        if (cc_writeback) begin
          assert(downstream_request_bits_write && downstream_request_bits_privileged && !downstream_request_bits_fetch && !downstream_request_bits_atomic);
          assert(downstream_request_bits_size == 3 && downstream_request_bits_refillSize == 0);
          if (cc_recovering) begin
            assert(downstream_request_bits_address == {{cc_saved_base, cc_saved_word, 3'd0}});
            assert(downstream_request_bits_data == cc_saved_data[cc_saved_word] && downstream_request_bits_mask == cc_saved_mask[cc_saved_word] && downstream_request_bits_tag == cc_tag);
          end else begin
            assert(downstream_request_bits_address == ((cc_address & ~64'd63) | (64'd8 * cc_frame_word)));
            assert(downstream_request_bits_data == cc_frame_data && downstream_request_bits_mask == cc_frame_mask && downstream_request_bits_tag == cc_tag);
          end
          assert(!upstream_request_ready);
        end else begin
          assert(!cc_owned || (cc_ready_fwd && !cc_synthetic && cc_needed == cc_done));
          assert({payload('downstream_request')} == {payload('upstream_request')});
        end
      end
      if (downstream_request_valid && downstream_request_ready) begin
        cc_bus <= 1; cc_bus_writeback <= cc_writeback;
        if (cc_writeback) cc_poisoned <= 0;
        if (!cc_writeback) assert(cc_accept);
      end
      assert(downstream_response_ready == (cc_bus && (cc_bus_writeback || upstream_response_ready)));
      if (cc_reply) begin
        cc_bus <= !downstream_response_bits_last;
        if (cc_bus_writeback) begin
          cc_poisoned <= cc_error;
          if (downstream_response_bits_last) begin
            if (cc_error && !cc_exhausted) begin
              cc_retried <= 1; cc_retries <= cc_retries + 2'd1;
            end else begin
              cc_retries <= 0; cc_writeback <= 0;
              if (cc_recovering) begin
                if (cc_error) cc_aborted <= 1;
                else cc_saved_mask[cc_saved_word] <= 0;
              end else if (cc_error) begin
                cc_abort <= 1;
                cc_saved_base <= cc_address[63:6];
                cc_saved_data[cc_frame_word] <= cc_frame_data;
                cc_saved_mask[cc_frame_word] <= cc_frame_mask;
              end
            end
          end
        end
      end
      assert(upstream_response_valid == (cc_accepted && (cc_synthetic || downstream_response_valid)));
      if (upstream_response_valid) begin
        assert(cc_owned && !cc_writeback);
        if (cc_synthetic) begin
          assert(upstream_response_bits_tag == cc_tag && upstream_response_bits_fault == cc_fault);
          assert(upstream_response_bits_data == 0 && upstream_response_bits_last);
        end else assert({{upstream_response_bits_data, upstream_response_bits_fault, upstream_response_bits_tag, upstream_response_bits_last}} ==
          {{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}});
      end
      if (cc_start || (!cc_owned && cc_accept)) begin
        cc_owned <= 1; cc_coherent <= cc_start; cc_accepted <= 0; cc_ready_fwd <= 0; cc_aborted <= 0;
        cc_request <= {payload('upstream_request')}; cc_owner <= hartId;
        cc_address <= upstream_request_bits_address; cc_tag <= upstream_request_bits_tag;
        cc_synthetic <= cc_invalid || upstream_request_bits_cacheOperation != 0;
        cc_fault <= cc_invalid;
        cc_invalidate <= upstream_request_bits_write || upstream_request_bits_atomic || upstream_request_bits_cacheOperation == 2;
        cc_needed <= (cc_start && !cc_saved_any) ? {targets} : 0; cc_issued <= 0; cc_done <= 0; cc_retried <= 0; cc_poisoned <= 0;
        cc_recovering <= cc_start && cc_saved_any;
      end
      if (cc_accept) begin
        assert(!cc_accepted && (!cc_owned || ((cc_ready_fwd || cc_aborted) && cc_needed == cc_done)));
        cc_accepted <= 1; cc_ready_fwd <= 0;
        if (cc_aborted) begin cc_aborted <= 0; cc_synthetic <= 1; cc_fault <= 1; end
      end
      if (cc_end) begin cc_owned <= 0; cc_accepted <= 0; end
      if ($past(!reset && downstream_request_valid && !downstream_request_ready)) begin
        assert(downstream_request_valid && $stable({payload('downstream_request')}));
      end
      cover(cc_owned && |cc_issued && cc_done == 0 && !cc_accepted);
      cover(cc_writeback && !cc_bus && !downstream_request_ready);
      cover(cc_reply && cc_bus_writeback && cc_error);
      cover(upstream_response_valid && {completion_witness});
      cover(upstream_response_valid && !upstream_response_ready);
'''
    for hart in range(count):
        body += f'''      assume(!probe_{hart}_response_valid || (cc_owned && cc_coherent && cc_issued[{hart}] && !cc_done[{hart}]));
      if ($past(!reset && probe_{hart}_response_valid && !probe_{hart}_response_ready)) begin
        assume(probe_{hart}_response_valid && $stable({{probe_{hart}_response_bits_data, probe_{hart}_response_bits_mask, probe_{hart}_response_bits_word, probe_{hart}_response_bits_last}}));
      end
      assert(probe_{hart}_request_valid == (cc_owned && cc_coherent && !cc_accepted && !cc_ready_fwd && !cc_aborted && cc_needed[{hart}] && !cc_issued[{hart}]));
      if (probe_{hart}_request_valid) begin
        assert(probe_{hart}_request_bits_address == (cc_address & ~64'd63) && probe_{hart}_request_bits_invalidate == cc_invalidate);
      end
      if (probe_{hart}_response_valid) assert(probe_{hart}_response_ready == (cc_owned && cc_coherent && cc_issued[{hart}] && !cc_done[{hart}] &&
        ((!cc_writeback && !cc_ready_fwd && !cc_aborted && probe_{hart}_response_bits_mask == 0) ||
         (cc_bus && cc_bus_writeback && !cc_recovering && cc_writeback_owner == {hart} && downstream_response_valid && downstream_response_bits_last && (!cc_error || cc_exhausted)))));
      if ($past(!reset && probe_{hart}_request_valid && !probe_{hart}_request_ready)) begin
        assert(probe_{hart}_request_valid && $stable({{probe_{hart}_request_bits_address, probe_{hart}_request_bits_invalidate}}));
      end
'''
    body += '    end\n  end\n'
    return ('Coherence', body, 'assign downstream_request_valid =', "assign downstream_request_valid = upstream_request_valid |")


def synchronization_witness(parameters, mode):
    body = r'''
  (* anyconst *) reg [2:0] sync_scenario;
  reg [1:0] sync_packet = 0;
  reg sync_stalled = 0, sync_waited = 0, pending = 0;
  always @(posedge clock) if (!reset) begin
    if (instruction_valid && instruction_ready && sync_packet != 3) sync_packet <= sync_packet + 1;
    if (data_request_valid && !data_request_ready) sync_stalled <= 1;
    if (data_request_valid && data_request_ready) pending <= 1;
    if (data_response_valid && data_response_ready) pending <= 0;
    sync_waited <= pending;
  end
'''
    body += '  always @* assume(sync_scenario < 4);\n'
    values = dict(instruction_valid=1, instruction_bits_count=1,
                  instruction_bits_packets_0_length=4,
                  instruction_bits_packets_0_pc=f"64'h{int(parameters['resetVector']):x}",
                  instruction_bits_packets_0_cause=1,
                  instruction_bits_packets_0_fault='sync_scenario == 2 && sync_packet == 0',
                  instruction_bits_packets_0_instruction="sync_packet == 0 ? (sync_scenario >= 2 ? 32'h0000100f : 32'h00003023) : sync_packet == 1 ? (sync_scenario == 0 ? 32'h0000000f : 32'h0000100f) : 32'h00003023",
                  data_request_ready='sync_scenario != 0 || sync_stalled',
                  data_response_valid='pending && (sync_scenario != 0 || sync_waited)',
                  data_response_bits_last=1)
    scenario = {'mutation': 3, 'mutation-serialization': 0, 'mutation-flag': 3,
                'mutation-fault': 2, 'mutation-order': 0}.get(mode)
    if scenario is not None:
        body += f'  always @* assume(sync_scenario == {scenario});\n'
    return body, values


def interrupt_witness(parameters, mode):
    body = r'''
  (* anyconst *) reg [2:0] irq_scenario;
  (* anyconst *) reg irq_delay;
  reg [6:0] age = 0;
  reg [1:0] irq_packet = 0;
  reg irq_stalled = 0, irq_latched = 0, irq_redirected = 0;
  wire irq_initializing = age < 24;
  wire [1:0] irq_limit = irq_scenario == 3 || irq_scenario == 4 ? 2 : 1;
  always @(posedge clock) if (reset) age <= 0; else if (age != 127) age <= age + 1;
  always @(posedge clock) if (!reset) begin
    if (instruction_valid && instruction_ready && !irq_initializing && irq_packet != 3) irq_packet <= irq_packet + 1;
    if (data_request_valid && !data_request_ready) irq_stalled <= 1;
    if (formal_events[2]) irq_latched <= 1;
    if (formal_events[3]) begin irq_latched <= 0; irq_redirected <= 1; end
  end
  always @* assume(irq_scenario <= 5);
'''
    values = dict(instruction_valid='age == 0 || age == 8 || age == 16 || (!irq_initializing && (irq_packet < irq_limit || irq_redirected))',
                  instruction_bits_count=1, instruction_bits_packets_0_length=4,
                  instruction_bits_packets_0_pc=f"64'h{int(parameters['resetVector']):x}",
                  instruction_bits_packets_0_instruction="""irq_initializing ?
      (age < 8 ? 32'h00800093 : age < 16 ? 32'h30409073 : 32'h30009073) :
      irq_redirected ? 32'h13 : irq_packet == 0 ?
      (irq_scenario == 1 ? 32'h0010302f : irq_scenario == 2 ? 32'h0210c133 : irq_scenario == 5 ? 32'h0000100f : 32'h00103023) :
      irq_scenario == 3 ? 32'h0210c133 : 32'h0000100f""",
                  data_request_ready='irq_stalled || (irq_scenario != 0 && irq_scenario != 4)',
                  data_response_valid='data_response_ready && (irq_scenario != 3 || formal_events[1])',
                  data_response_bits_last=1,
                  interrupts_software='formal_events[2] || irq_latched || (formal_events[0] && (!irq_delay || formal_events[1])) || (irq_scenario == 5 && formal_events[4])')
    if mode.startswith('mutation'):
        body += f"  always @* assume(irq_scenario == {0 if mode == 'mutation' else 2});\n"
    if mode == 'cover-fragments': body += '  always @* assume(irq_scenario == 0);\n'
    if parameters.get('enableMisaligned'):
        values['instruction_bits_packets_0_instruction'] = values['instruction_bits_packets_0_instruction'].replace("32'h00103023", f"32'h{sd(1, 0, 1):08x}")
    if parameters.get('loadQueueEntries', 1) == 2:
        body = body.replace('irq_scenario <= 5', 'irq_scenario <= 6').replace('irq_scenario == 3 || irq_scenario == 4 ? 2 : 1', 'irq_scenario == 6 ? 3 : irq_scenario == 3 || irq_scenario == 4 ? 2 : 1')
        if mode == 'mutation-admission': body = body.replace('irq_scenario == 2', 'irq_scenario == 6')
        body += '''  reg [2:0] irq_reply_phase = 0;
  always @(posedge clock) if (reset) irq_reply_phase <= 0;
    else if (irq_reply_phase == 0 && formal_events[5]) irq_reply_phase <= 1;
    else if (irq_reply_phase > 0 && irq_reply_phase < 7 && ((irq_reply_phase != 1 && irq_reply_phase != 6) || (data_response_valid && data_response_ready))) irq_reply_phase <= irq_reply_phase + 1;
'''
        values['instruction_bits_packets_0_instruction'] = '(!irq_initializing && !irq_redirected && irq_scenario == 6) ? (irq_packet == 0 ? 32\'h00003103 : irq_packet == 1 ? 32\'h00803183 : 32\'h01003203) : (' + values['instruction_bits_packets_0_instruction'] + ')'
        values['data_request_ready'] = 'irq_scenario == 6 || (' + values['data_request_ready'] + ')'
        values['data_response_valid'] = 'irq_scenario == 6 ? (data_response_ready && (irq_reply_phase == 1 || irq_reply_phase == 6)) : (' + values['data_response_valid'] + ')'
        values['data_response_bits_tag'] = 'irq_scenario == 6 && irq_reply_phase == 6 ? 1 : 0'
        values['interrupts_software'] = 'irq_scenario == 6 ? irq_reply_phase != 0 : (' + values['interrupts_software'] + ')'
    return body, values


def arbiter_case(parameters):
    count = 2 * parameters['hartCount']
    bits = (count - 1).bit_length()
    fields = dict(cacheOperation=2, address=64, data=64, size=3, mask=8, tag=8, write=1, fetch=1, privileged=1, atomic=1, atomicOperation=5, scEligible=1, refillSize=3)
    payload = lambda prefix: '{' + ', '.join(prefix + '_bits_' + field for field in fields) + '}'
    vector = lambda suffix: '{' + ', '.join(f'ports_{i}_{suffix}' for i in reversed(range(count))) + '}'
    body = f'''
  reg past_valid = 0;
  reg pending, sent, wrapped;
  reg [{bits-1}:0] expected_owner;
  reg [{sum(fields.values())-1}:0] captured;
  (* anyconst *) reg [{bits-1}:0] watched;
  reg [{bits}:0] bypassed;
  wire [{count-1}:0] requests = {vector('request_valid')};
  wire [{count-1}:0] ready = {vector('request_ready')};
  wire [{count-1}:0] responses = {vector('response_valid')};
  wire [{count-1}:0] consumers = {vector('response_ready')};
  wire [{count-1}:0] accepted = requests & ready;
  wire completed = downstream_response_valid && downstream_response_ready && downstream_response_bits_last;
  wire [{bits}:0] distance = watched >= next ? watched - next : {count} + watched - next;
  always @(posedge clock) begin
    past_valid <= 1;
    assume(watched < {count});
    if (!past_valid) assume(reset);
    else assume(!reset);
    if (reset) begin pending <= 0; sent <= 0; bypassed <= 0; wrapped <= 0; end
    else begin
      assume(!downstream_response_valid || sent);
      if ($past(!reset && downstream_response_valid && !downstream_response_ready)) begin
        assume(downstream_response_valid);
        assume($stable({{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}}));
      end
      assert($onehot0(accepted) && $onehot0(responses));
      assert(pending == (state != 0) && sent == (state == 2));
      assert(next < {count});
      if (!pending && |requests) assert(|accepted);
      if (pending) begin
        assert(ready == 0 && expected_owner == owner);
        assert(hartId == (expected_owner >> 1));
        assert(downstream_request_valid == !sent);
      end
      if (downstream_request_valid) assert(pending && !sent && {payload('downstream_request')} == captured);
      if (downstream_request_valid && downstream_request_ready) sent <= 1;
      assert(downstream_response_ready == (sent && consumers[expected_owner]));
      assert(responses == ((sent && downstream_response_valid) ? ({count}'d1 << expected_owner) : 0));
      if (completed) begin
        assert(pending && sent);
        pending <= 0; sent <= 0;
        if (expected_owner == {count-1}) wrapped <= 1;
      end
      if (!requests[watched] || accepted[watched]) bypassed <= 0;
      else if (completed && expected_owner != watched) bypassed <= bypassed + 1;
      assert(bypassed < {count});
      if (requests[watched]) assert({{1'b0, bypassed}} + {{1'b0, distance}} < {count});
      cover(&requests && |accepted);
      cover(downstream_request_valid && !downstream_request_ready);
      cover(downstream_response_valid && !downstream_response_ready);
      cover(completed && expected_owner == {count-1});
      cover(wrapped && accepted[0]);
      cover(bypassed == {count-1} && accepted[watched]);
'''
    for i in range(count):
        prefix = f'ports_{i}_request'
        body += f'''
      if ($past(!reset && {prefix}_valid && !{prefix}_ready)) begin
        assume({prefix}_valid);
      end
      if (accepted[{i}]) begin
        assert(!pending); pending <= 1; expected_owner <= {i}; captured <= {payload(prefix)};
      end
      if (ports_{i}_response_valid) assert({{ports_{i}_response_bits_data, ports_{i}_response_bits_fault, ports_{i}_response_bits_tag, ports_{i}_response_bits_last}} ==
        {{downstream_response_bits_data, downstream_response_bits_fault, downstream_response_bits_tag, downstream_response_bits_last}});
'''
    body += '    end\n  end\n'
    return ('MemoryArbiter', body, 'assign ports_0_response_valid =',
            "assign ports_0_response_valid = downstream_response_valid |")


def translation_arbiter_case(sources):
    fields = ('cacheOperation', 'address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'privileged', 'atomic', 'atomicOperation', 'scEligible', 'refillSize')
    children = (('DitDahA1Backend', 'data_'), ('DitDahA1Translation', 'memory_'))
    pins = [instance_ports(sources['DitDahA1Core.sv'], child)[0][1] for child, _ in children]
    if 'data_request_bits_debug' in pins[0]: fields += ('debug',)
    def request(n, field):
        pin = children[n][1] + 'request_bits_' + field
        value = pins[n][pin]
        if 'unused' in value:
            fixed = re.findall(r'assign ' + pin + r"\s*=\s*(\d+'h[0-9a-fA-F]+);", sources[children[n][0]+'.sv'])
            assert len(fixed) == 1, ('Unknown folded request field', pin)
            value = fixed[0]
        return '(' + value + ')'
    payload = [', '.join(request(n, field) for field in fields) for n in range(2)]
    valid = [pins[n][prefix+'request_valid'] for n, (_, prefix) in enumerate(children)]
    reply_ready = [pins[n][prefix+'response_ready'] for n, (_, prefix) in enumerate(children)]
    output = ', '.join('data_request_bits_' + field for field in fields)
    lr = ' && '.join(request(0, field) + ' == ' + str(value) for field, value in dict(atomic=1, atomicOperation=2, size=3, write=0, mask=0, scEligible=0, refillSize=0).items())
    lr += f' && ({request(0, "address")} & 7) == 0'
    body = f'''
  wire [75:0] translation_consumer_0, translation_consumer_1;
  reg [2:0] translation_past = 0;
  reg [1:0] translation_bypassed = 0;
  wire [1:0] translation_requests = {{{valid[1]}, {valid[0]}}};
  wire [1:0] translation_accept = translation_requests & {{translation_consumer_1[75], translation_consumer_0[75]}};
  always @(posedge clock) begin
    translation_past <= {{translation_past[1:0], 1'b1}};
    if (!translation_past[0]) assume(reset); else assume(!reset);
    if (reset) translation_bypassed <= 0;
    else begin
      if (held) assert(translation_requests[owner]);
      assert($onehot0(translation_accept));
      assert(data_request_valid == |translation_requests);
      assert((data_request_valid && data_request_ready) == |translation_accept);
      assert(data_response_ready == (data_response_bits_tag == 2 ? ({reply_ready[1]}) : ({reply_ready[0]})));
      if ($past(!reset && data_request_valid && !data_request_ready))
        assert(data_request_valid && $stable({{{output}}}));
      cover(&translation_requests && |translation_accept);
      cover(held && data_request_valid && !data_request_ready);
      cover(translation_past[2] && $past(!reset && translation_accept[1] && data_request_bits_address[2:0] == 0, 3) && $past(!translation_requests[1], 2) &&
        $past(held && !owner && !translation_requests[1] && translation_requests[0] && !translation_consumer_0[75] && {lr} && translation_consumer_1[74] && translation_consumer_1[0] && !translation_consumer_1[9] && ({reply_ready[1]})) && translation_accept[0] && {lr});
'''
    has_next = bool(re.search(r'\breg\s+next\s*;', sources['DitDahA1Core.sv']))
    if not has_next:
        body += '      if ($past(!reset && translation_accept[1])) assume(!translation_requests[1]);\n'
    for n, (_, prefix) in enumerate(children):
        expected_tag = "8'h0" if n else 'data_response_bits_tag'
        fair_check = f'next == {n} && (!held || owner == {n})' if has_next else f'!held || owner == {n}'
        body += f'''
      if ($past(!reset && translation_requests[{n}] && !translation_consumer_{n}[75]))
        assume(translation_requests[{n}] && $stable({{{payload[n]}}}));
      assert(translation_consumer_{n}[74] == (data_response_valid && (data_response_bits_tag {'==' if n else '!='} 2)));
      if (translation_consumer_{n}[74]) assert(translation_consumer_{n}[73:0] == {{data_response_bits_data, data_response_bits_fault, {expected_tag}, data_response_bits_last}});
      if (!translation_requests[{n}] || translation_accept[{n}]) translation_bypassed[{n}] <= 0;
      else if (translation_accept[{1-n}]) begin assert(!translation_bypassed[{n}]); translation_bypassed[{n}] <= 1; end
      if (translation_bypassed[{n}] && translation_requests[{n}]) assert({fair_check});
'''
        for field in fields:
            expected = "8'h2" if n and field == 'tag' else request(n, field)
            body += f'      if (translation_accept[{n}]) assert(data_request_bits_{field} == {expected});\n'
    body += '    end\n  end\n'
    held_match = re.search(r'wire\s+(?:selected|translating)\s*=\s*held \? owner : [^;]+;', sources['DitDahA1Core.sv'])
    assert held_match is not None, 'Missing held arbiter select in DitDahA1Core.sv'
    held = held_match.group()
    return ('TranslationCore', body, held, held.replace('? owner', '? ~owner'))


def fabric_case(parameters):
    count = 2 * parameters['hartCount']
    depth = parameters.get('fabricReadSlots') or 2
    owner_bits = (count - 1).bit_length()
    vector = lambda suffix: '{' + ', '.join(f'{"instruction" if i % 2 == 0 else "data"}_{i//2}_{suffix}' for i in reversed(range(count))) + '}'
    body = f'''
  reg fabric_past = 0, fabric_writer_bypassed;
  (* anyconst *) reg [5:0] fabric_bit;
  reg [{depth-1}:0] fabric_live, fabric_kind;
  reg [{owner_bits-1}:0] fabric_owner [0:{depth-1}];
  reg [7:0] fabric_tags [0:{depth-1}];
  wire [{count-1}:0] fabric_owned = {' | '.join(f"(fabric_live[{n}] ? ({count}'d1 << fabric_owner[{n}]) : 0)" for n in range(depth))};
  wire [{count-1}:0] fabric_exclusive = {' | '.join(f"((fabric_live[{n}] && fabric_kind[{n}]) ? ({count}'d1 << fabric_owner[{n}]) : 0)" for n in range(depth))};
  wire [{count-1}:0] fabric_accepted = {vector('request_valid')} & {vector('request_ready')};
  wire [{count-1}:0] fabric_replied = {vector('response_valid')};
  wire [{8*count-1}:0] fabric_reply_tags = {vector('response_bits_tag')};
  wire [{count-1}:0] fabric_completed = fabric_replied & {vector('response_ready')} & {vector('response_bits_last')};
  wire fabric_single = |fabric_exclusive;
  always @(posedge clock) begin
    fabric_past <= 1;
    if (!fabric_past) assume(reset); else assume(!reset);
    if (!reset) begin
      assert($onehot0(fabric_accepted));
      if (|fabric_accepted) assert(!(&fabric_live));
      {''.join(f'if (fabric_live[{n}] && fabric_live[{m}]) assert(fabric_owner[{n}] != fabric_owner[{m}] || ({int(parameters.get("loadQueueEntries", 1) == 2)} && fabric_owner[{n}][0] && fabric_tags[{n}] != fabric_tags[{m}]));' for n in range(depth) for m in range(n))}
      assert($countones(fabric_owned) <= {depth});
      assert((fabric_owned & ~fabric_exclusive) == formal_queue_live);
      assert(fabric_exclusive == formal_single_live);
      assert(active == fabric_single);
      assert(!fabric_writer_bypassed || (!preferRead && !active));
      assert(!fabric_single || $onehot(fabric_live));
      assert(!active || _readers_empty);
      assert(axi_ar_valid == (active ? _axi_axi_ar_valid : _readers_ar_valid));
      assert(axi_r_ready == (active ? _axi_axi_r_ready : _readers_r_ready));
      if (axi_aw_valid || axi_w_valid) assert(fabric_single);
      if (axi_ar_valid) assert(|fabric_owned);
      if (active) assert(!_readers_ar_valid);
      if (!active) assert(!_axi_axi_ar_valid && !axi_aw_valid && !axi_w_valid);
      cover($countones(fabric_owned) == {depth});
      cover(fabric_single && axi_w_valid && !axi_w_ready);
      cover(fabric_single && |fabric_replied && !(|({vector('response_ready')} & fabric_replied)));
    end
  end
'''
    for i in range(count):
        port = f'{"instruction" if i % 2 == 0 else "data"}_{i//2}'
        req, resp = port + '_request', port + '_response'
        device = ' || '.join(f"({req}_bits_address >= 64'h{int(r['base']):x} && {req}_bits_address < 64'h{int(r['base'])+int(r['size']):x})"
                            for r in parameters['memoryRegions'] if r['device']) or "1'b0"
        coherent = ' || '.join(f"({req}_bits_address >= 64'h{int(r['base']):x} && {req}_bits_address < 64'h{int(r['base'])+int(r['size']):x})"
                               for r in parameters['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device']) if (parameters.get('dCacheWriteback') and (parameters['hartCount'] > 1 or i % 2 == 0)) else "1'b0"
        body += f'''
  wire [{depth-1}:0] fabric_port_{i} = {{ {', '.join(f'(fabric_live[{n}] && fabric_owner[{n}] == {i})' for n in reversed(range(depth)))} }};
  wire [{depth-1}:0] fabric_match_{i} = {{ {', '.join(f'(fabric_live[{n}] && fabric_owner[{n}] == {i} && fabric_tags[{n}] == {resp}_bits_tag)' for n in reversed(range(depth)))} }};
  wire fabric_special_{i} = {req}_bits_cacheOperation != 0 || {req}_bits_write || {req}_bits_atomic || ({coherent or "1'b0"}) ||
    ({req}_bits_size > 3 && !({req}_bits_size == 6 &&
      ({req}_bits_fetch ? {int(bool(parameters.get('enableBurstRefill')))} : {int(parameters.get('dCacheRefillBytes') == 64)}))) || ({device});
  always @(posedge clock) if (!reset) begin
    assert($countones(fabric_port_{i}) <= {2 if parameters.get("loadQueueEntries", 1) == 2 and i % 2 else 1});
    if ({resp}_valid) begin
      assert(fabric_owned[{i}]);
      assert($onehot(fabric_match_{i}));
    end
    if (fabric_accepted[{i}]) begin
      assert(!fabric_single && $countones(fabric_port_{i}) < {2 if parameters.get("loadQueueEntries", 1) == 2 and i % 2 else 1});
      assert({" && ".join(f"(!fabric_live[{n}] || fabric_owner[{n}] != {i} || fabric_tags[{n}] != {req}_bits_tag)" for n in range(depth))});
      if (fabric_special_{i}) assert(fabric_owned == 0);
    end
    if ($past(!reset && {resp}_valid && !{resp}_ready)) begin
      assert({resp}_valid);
      assert($stable({resp}_bits_data[fabric_bit])); assert($stable({resp}_bits_tag));
      assert($stable({{{resp}_bits_fault, {resp}_bits_last}}));
    end
  end
'''
    if parameters.get('loadQueueEntries', 1) == 2 and depth > 1:
        body += '  always @(posedge clock) if (!reset) cover($past(!reset && $countones(fabric_port_1) == 2 && data_0_response_valid && data_0_response_ready && data_0_response_bits_last && !data_0_response_bits_fault && !fabric_accepted[1]) && $countones(fabric_port_1) == 1);\n'
    for slot in range(depth):
        free = ' && '.join([f'!fabric_live[{slot}]', *(f'fabric_live[{n}]' for n in range(slot))])
        body += f'''  always @(posedge clock) if (reset) fabric_live[{slot}] <= 0; else begin
    if (fabric_live[{slot}]) assert(fabric_owner[{slot}] < {count});
    if (fabric_live[{slot}] && fabric_completed[fabric_owner[{slot}]] &&
        fabric_reply_tags[8*fabric_owner[{slot}]+:8] == fabric_tags[{slot}]) fabric_live[{slot}] <= 0;
'''
        for i in range(count):
            port = f'{"instruction" if i % 2 == 0 else "data"}_{i//2}'
            body += f'''    if (fabric_accepted[{i}] && ({free})) begin
      fabric_live[{slot}] <= 1; fabric_owner[{slot}] <= {i};
      fabric_kind[{slot}] <= fabric_special_{i}; fabric_tags[{slot}] <= {port}_request_bits_tag;
    end
'''
        body += '  end\n'
    special = '{' + ', '.join(f'fabric_special_{i}' for i in reversed(range(count))) + '}'
    body += f'''
  wire [{count-1}:0] fabric_special = {special};
  wire fabric_writer_waiting = |(fabric_special & {vector('request_valid')});
  always @(posedge clock) begin
    if (reset || !fabric_writer_waiting || |(fabric_accepted & fabric_special)) fabric_writer_bypassed <= 0;
    else if (|(fabric_accepted & ~fabric_special)) begin
      assert(!fabric_writer_bypassed); fabric_writer_bypassed <= 1;
    end
    if (!reset) cover(fabric_writer_waiting && $countones(fabric_owned) == {depth});
  end
'''
    body += '''
  always @(posedge clock) if (!reset) begin
    if ($past(!reset && axi_r_valid && !axi_r_ready)) begin
      assume(axi_r_valid); assume($stable({axi_r_bits_data, axi_r_bits_id, axi_r_bits_resp, axi_r_bits_last}));
    end
    if ($past(!reset && axi_b_valid && !axi_b_ready)) begin
      assume(axi_b_valid); assume($stable({axi_b_bits_id, axi_b_bits_resp}));
    end
  end
'''
    return ('MemoryFabric', body, 'assign axi_ar_valid = active ?', "assign axi_ar_valid = 1'h0 ?")


def management_ranges(parameters, address, ordinary=False):
    spans = []
    for region in sorted(parameters['memoryRegions'], key=lambda r: int(r['base'])):
        lo, hi = int(region['base']), int(region['base']) + int(region['size'])
        attributes = {k: v for k, v in region.items() if k not in ('base', 'size')}
        if spans and spans[-1][1] == lo and spans[-1][2] == attributes:
            spans[-1][1] = hi
        else:
            spans.append([lo, hi, attributes])
    # CMO PMAs granting writes must also grant reads.
    return ' || '.join(f"({address} >= 64'h{lo:x} && {address} <= 64'h{hi-64:x})"
                      for lo, hi, attributes in spans if attributes['readable'] and hi-lo >= 64 and
                      (not ordinary or not attributes['device']))


def memory_case(parameters):
    fields = ('address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'privileged', 'atomic', 'atomicOperation', 'scEligible', 'refillSize', 'cacheOperation')
    payload = lambda prefix: '{' + ', '.join(prefix + '_bits_' + field for field in fields) + '}'
    body = r'''
  reg memory_past = 0, memory_owned, memory_denied;
  reg [7:0] memory_tag;
  wire m_atomic = upstream_request_bits_atomic, m_write = upstream_request_bits_write;
  wire m_fetch = upstream_request_bits_fetch;
  wire [4:0] m_operation = upstream_request_bits_atomicOperation;
  wire [63:0] m_address = upstream_request_bits_address;
  wire [7:0] m_mask = upstream_request_bits_mask;
  wire m_shape = !m_atomic || (A_ENABLED && !m_fetch && (upstream_request_bits_size == 2 || upstream_request_bits_size == 3) &&
    (m_operation == 2 ? !m_write : (m_operation == 0 || m_operation == 1 || m_operation == 3 || m_operation == 4 || m_operation == 8 ||
      m_operation == 12 || m_operation == 16 || m_operation == 20 || m_operation == 24 || m_operation == 28) &&
      m_write && m_mask == (upstream_request_bits_size == 2 ? 15 : 255)));
  reg m_allowed;
  always @* begin
    m_allowed = 0;
    case (upstream_request_bits_size)
'''
    data_line = parameters.get('dCacheRefillBytes', 8) == 64
    for size in (*range(4), *((6,) if parameters.get('enableBurstRefill') or data_line else ())):
        count = 1 << size
        line_shape = f"!m_write && !m_atomic && (m_fetch ? {int(bool(parameters.get('enableBurstRefill')))} : {int(data_line)}) && " if size == 6 else ''
        body += f"      {size}: if ({line_shape}m_shape && (m_address & 64'd{count-1}) == 0 && (!m_write || (m_mask != 0 && (m_mask & 8'h{(255 ^ ((1 << count) - 1)) if size != 6 else 0:x}) == 0))) begin\n"
        for region in parameters['memoryRegions']:
            rights = {key: int(region[key]) for key in ('readable', 'writable', 'executable', 'device', 'atomic')}
            if int(region['size']) >= count:
                if size == 6:
                    body += f"        if (!m_write && !m_atomic && m_address >= 64'h{int(region['base']):x} && m_address <= 64'h{int(region['base'])+int(region['size'])-count:x} && (m_fetch ? {int(bool(rights['executable'] and not rights['device']))} : {int(bool(rights['readable'] and region.get('dataCacheable') and not rights['device']))})) m_allowed = 1;\n"
                    continue
                body += f"        if (m_address >= 64'h{int(region['base']):x} && m_address <= 64'h{int(region['base'])+int(region['size'])-count:x} &&\n"
                body += f"          (m_fetch ? {int(rights['executable'] and not rights['device'])} && !m_write && !m_atomic : m_atomic ? {int(rights['atomic'] and not rights['device'])} &&\n"
                body += f"          (m_operation == 2 ? {rights['readable']} : m_operation == 3 ? {rights['writable']} : {rights['readable'] and rights['writable']}) : m_write ? {rights['writable']} : {rights['readable']})) m_allowed = 1;\n"
        body += '      end\n'
    body += r'''    endcase
  end
  always @(posedge clock) begin
    memory_past <= 1;
    if (!memory_past) assume(reset); else assume(!reset);
    if (reset) begin memory_owned <= 0; memory_denied <= 0; end
    else begin
      assert(pending == memory_owned);
      if (memory_owned) assert(localFault == memory_denied && tag == memory_tag);
      assert(upstream_request_ready == (!memory_owned && (!m_service_allowed || downstream_request_ready)));
      assert(downstream_request_valid == (upstream_request_valid && !memory_owned && m_service_allowed));
      if (downstream_request_valid) assert(DOWNSTREAM_PAYLOAD == UPSTREAM_PAYLOAD);
      assert(upstream_response_valid == (memory_owned && (memory_denied || downstream_response_valid)));
      assert(downstream_response_ready == (memory_owned && !memory_denied && upstream_response_ready));
      if (upstream_request_valid && upstream_request_ready) begin
        memory_owned <= 1; memory_denied <= !m_service_allowed; memory_tag <= upstream_request_bits_tag;
      end
      if (upstream_response_valid) begin
        assert(upstream_response_bits_data == (memory_denied ? 0 : downstream_response_bits_data));
        assert(upstream_response_bits_tag == (memory_denied ? memory_tag : downstream_response_bits_tag));
        assert(upstream_response_bits_fault == (memory_denied || downstream_response_bits_fault));
        assert(upstream_response_bits_last == (memory_denied || downstream_response_bits_last));
        if (upstream_response_ready && upstream_response_bits_last) memory_owned <= 0;
      end
      cover(memory_owned && memory_denied && !upstream_response_ready);
      cover(upstream_request_valid && m_atomic && !m_shape && upstream_request_ready);
      cover(upstream_request_valid && m_atomic && m_operation == 3 && !upstream_request_bits_scEligible && !m_allowed && upstream_request_ready);
    end
  end
'''.replace('DOWNSTREAM_PAYLOAD', payload('downstream_request')).replace('UPSTREAM_PAYLOAD', payload('upstream_request'))
    if parameters.get('enableA', True) and any(region['atomic'] for region in parameters['memoryRegions']):
        body += '''  always @(posedge clock) if (!reset) begin
    cover(downstream_request_valid && m_atomic && m_operation == 2 && m_mask != 0);
    cover(downstream_request_valid && m_atomic && m_operation == 3 && !upstream_request_bits_scEligible);
  end
'''
    if data_line:
        body += '''  always @(posedge clock) if (!reset) begin
    cover(downstream_request_valid && !m_fetch && upstream_request_bits_size == 6);
    cover(upstream_request_valid && upstream_request_ready && !m_fetch && upstream_request_bits_size == 6 && !m_allowed);
  end
'''
    management = management_ranges(parameters, 'm_address')
    body += f'''  wire m_service_allowed = upstream_request_bits_cacheOperation != 3 ? m_allowed :
    {int(bool(parameters.get('enableZicbom')))} && !m_write && !m_fetch && !m_atomic && upstream_request_bits_size == 3 &&
    m_mask == 0 && m_address[5:0] == 0 && ({management or "1'b0"});
  always @(posedge clock) if (!reset && upstream_request_valid && upstream_request_ready && upstream_request_bits_cacheOperation == 3)
    cover(!m_service_allowed);
'''
    if parameters.get('enableZicbom') and management:
        body += '  always @(posedge clock) if (!reset && upstream_request_valid && upstream_request_ready && upstream_request_bits_cacheOperation == 3) cover(m_service_allowed);\n'
    body = body.replace('A_ENABLED', str(int(parameters.get('enableA', True))))
    return ('Memory', body, 'assign downstream_request_valid =', "assign downstream_request_valid = 1'h1 |")


def axi_output_modes():
    return [f'prove-payload-output-{operation}-{word}' for operation in (0, 1, 4, 8, 12, 16, 20, 24, 28) for word in (0, 1)] + ['prove-payload-output-other']


def axi_case(parameters):
    width = parameters['axiDataBits']
    lane_bits = (width // 8 - 1).bit_length()
    body = r'''
  reg checked_past = 0;
  reg held, can_read, can_write, read_owned, address_sent, data_sent;
  reg complete, expected_fault, is_atomic, retried;
  reg [63:0] accepted_address, addend, old_value;
  reg [2:0] accepted_size;
  reg [7:0] accepted_mask, accepted_tag;
  reg [4:0] accepted_operation;
  reg [ID-1:0] accepted_id;
  reg accepted_eligible, accepted_write;
  reg [2:0] accepted_protection;
  wire is_lr = is_atomic && accepted_operation == 2;
  wire is_sc = is_atomic && accepted_operation == 3;
  wire is_rmw = is_atomic && !is_lr && !is_sc;
  wire input_sc = memory_request_bits_atomic && memory_request_bits_atomicOperation == 3;
  wire input_write = memory_request_bits_write && (!memory_request_bits_atomic || input_sc);
  wire input_rejected = input_sc && !memory_request_bits_scEligible;
  wire read_fire = axi_ar_valid && axi_ar_ready;
  wire write_address_fire = axi_aw_valid && axi_aw_ready;
  wire write_data_fire = axi_w_valid && axi_w_ready;
  wire read_reply = axi_r_valid && axi_r_ready;
  wire write_reply = axi_b_valid && axi_b_ready;
  wire [63:0] shifted_value = axi_r_bits_data >> (accepted_address[LANE:0] * 8);
  wire [63:0] loaded_value = accepted_size == 0 ? {56'd0, shifted_value[7:0]} :
    accepted_size == 1 ? {48'd0, shifted_value[15:0]} :
    accepted_size == 2 ? {32'd0, shifted_value[31:0]} : accepted_size == 3 ? shifted_value : 0;
  wire read_bad = expected_fault || axi_r_bits_id != accepted_id || !axi_r_bits_last ||
    axi_r_bits_resp != (is_atomic ? 1 : 0);
  wire [63:0] left = accepted_size == 2 ? {{32{old_value[31]}}, old_value[31:0]} : old_value;
  wire [63:0] right = accepted_size == 2 ? {{32{addend[31]}}, addend[31:0]} : addend;
  wire valid_rmw = accepted_operation == 0 || accepted_operation == 1 || accepted_operation == 4 || accepted_operation == 8 ||
    accepted_operation == 12 || accepted_operation == 16 || accepted_operation == 20 || accepted_operation == 24 || accepted_operation == 28;
  reg [63:0] update_value;
  always @* case (accepted_operation)
    0: update_value = left + right;
    1: update_value = right;
    4: update_value = left ^ right;
    8: update_value = left | right;
    12: update_value = left & right;
    16: update_value = $signed(left) < $signed(right) ? left : right;
    20: update_value = $signed(left) > $signed(right) ? left : right;
    24: update_value = left < right ? left : right;
    28: update_value = left > right ? left : right;
    default: update_value = 0;
  endcase
  wire [63:0] stored_value = is_rmw ? (accepted_size == 2 ? {32'd0, update_value[31:0]} : update_value) : addend;
  wire [WIDTH-1:0] stored_lanes = {{PAD{1'b0}}, stored_value};
  wire [BYTES-1:0] stored_mask = {{MASKPAD{1'b0}}, accepted_mask};
  always @(posedge clock) begin
    checked_past <= 1;
    if (!checked_past) assume(reset); else assume(!reset);
    if (reset) begin
      held <= 0; can_read <= 0; can_write <= 0; read_owned <= 0;
      address_sent <= 0; data_sent <= 0; complete <= 0; expected_fault <= 0; retried <= 0;
    end else begin
      assume(!axi_r_valid || read_owned);
      assume(!axi_b_valid || (address_sent && data_sent));
      if ($past(!reset && axi_r_valid && !axi_r_ready)) begin
        assume(axi_r_valid);
        assume($stable({axi_r_bits_data, axi_r_bits_resp, axi_r_bits_id, axi_r_bits_last}));
      end
      if ($past(!reset && axi_b_valid && !axi_b_ready)) begin
        assume(axi_b_valid);
        assume($stable({axi_b_bits_resp, axi_b_bits_id}));
      end
      if (memory_request_valid && memory_request_ready) begin
        assert(!held);
        held <= 1; complete <= input_rejected; expected_fault <= 0; old_value <= input_rejected ? 1 : 0; retried <= 0;
        is_atomic <= memory_request_bits_atomic; accepted_address <= memory_request_bits_address;
        accepted_operation <= memory_request_bits_atomicOperation; accepted_eligible <= memory_request_bits_scEligible;
        accepted_write <= memory_request_bits_write;
        accepted_protection <= {memory_request_bits_fetch, 1'b0, PRIVILEGED};
        accepted_id <= hartId[ID-1:0];
        addend <= memory_request_bits_data; accepted_size <= memory_request_bits_size;
        accepted_mask <= memory_request_bits_mask; accepted_tag <= memory_request_bits_tag;
        can_read <= !input_rejected && !input_write;
        can_write <= !input_rejected && input_write;
      end
      assert(memory_request_ready == !held && memory_response_valid == complete);
      assert(held == (can_read || can_write || complete));
      assert(!(can_read && can_write) && (!read_owned || can_read));
      assert(!(address_sent || data_sent) || can_write);
      if (held) begin
        assert(request_data == addend);
        assert(request_address == accepted_address && request_size == accepted_size &&
          request_mask == accepted_mask && request_tag == accepted_tag && request_atomic == is_atomic);
        assert({request_fetch, 1'b0, STORED_PRIVILEGED} == accepted_protection);
        assert(request_atomicOperation == accepted_operation);
        assert(hartId_0 == accepted_id);
        assert(data == old_value); assert(fault == expected_fault);
      end
      if (held && !complete)
        assert(awDone == address_sent && wDone == data_sent && request_write == can_write);
      assert(axi_ar_valid == (can_read && !read_owned));
      assert(axi_aw_valid == (can_write && !address_sent));
      assert(axi_w_valid == (can_write && !data_sent));
      assert(axi_r_ready == read_owned && axi_b_ready == (address_sent && data_sent));
      if (held && is_lr) assert(!axi_aw_valid && !axi_w_valid && !can_write);
      if (held && is_sc && accepted_write) assert(!axi_ar_valid && !can_read && !retried);
      if (held && is_sc && !accepted_eligible) begin assert(complete && !expected_fault); assert(old_value == 1); end
      if (axi_ar_valid) begin
        assert(held && !complete && !can_write);
        assert(axi_ar_bits_prot == accepted_protection);
        assert(axi_ar_bits_addr == accepted_address[PHYSICAL:0] && axi_ar_bits_id == accepted_id &&
          axi_ar_bits_len == 0 && axi_ar_bits_size == accepted_size && axi_ar_bits_lock == is_atomic);
      end
      if (axi_aw_valid) begin
        assert(held && !complete && !can_read);
        assert(axi_aw_bits_prot == accepted_protection);
        assert(axi_aw_bits_addr == accepted_address[PHYSICAL:0] && axi_aw_bits_id == accepted_id &&
          axi_aw_bits_len == 0 && axi_aw_bits_size == accepted_size && axi_aw_bits_lock == is_atomic);
      end
      if (axi_w_valid) begin
        assert(axi_w_bits_last);
        if (!is_rmw || valid_rmw) assert(axi_w_bits_data == (stored_lanes << (accepted_address[LANE:0] * 8)));
        assert(axi_w_bits_strb == (stored_mask << accepted_address[LANE:0]));
      end
      if (read_fire) begin assert(!read_owned); read_owned <= 1; end
      if (write_address_fire) begin assert(!address_sent); address_sent <= 1; end
      if (write_data_fire) begin assert(!data_sent); data_sent <= 1; end
      if (read_reply) begin
        assert(held && read_owned && !can_write);
        old_value <= loaded_value; expected_fault <= read_bad;
        if (axi_r_bits_last) begin
          read_owned <= 0; can_read <= 0;
          if (is_rmw && !read_bad) can_write <= 1;
          else complete <= 1;
        end
      end
      if (write_reply) begin
        assert(held && can_write && address_sent && data_sent);
        can_write <= 0; address_sent <= 0; data_sent <= 0;
        if (is_rmw && axi_b_bits_resp == 0 && axi_b_bits_id == accepted_id) begin
          can_read <= 1; retried <= 1;
        end else begin
          complete <= 1;
          expected_fault <= axi_b_bits_id != accepted_id || (is_sc ? axi_b_bits_resp[1] : axi_b_bits_resp != (is_atomic ? 1 : 0));
          if (is_sc) old_value <= axi_b_bits_resp == 0 ? 1 : 0;
        end
      end
      if (memory_response_valid) begin
        assert(held && complete && !can_read && !can_write && !read_owned && !address_sent && !data_sent);
        assert(memory_response_bits_tag == accepted_tag); assert(memory_response_bits_data == old_value);
        assert(memory_response_bits_fault == expected_fault && memory_response_bits_last);
        if (memory_response_ready) begin held <= 0; complete <= 0; end
      end
      if ($past(!reset && memory_response_valid && !memory_response_ready)) begin
        assert(memory_response_valid);
        assert($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));
      end
      cover(is_atomic && complete && !expected_fault && retried);
      cover(is_atomic && read_reply && axi_r_bits_resp == 0 && axi_r_bits_last);
      cover(is_atomic && read_reply && !axi_r_bits_last);
      cover(is_atomic && write_reply && axi_b_bits_resp[1]);
      cover(is_atomic && retried && read_reply && loaded_value != old_value);
      cover(is_atomic && complete && expected_fault && !can_write);
      cover(is_atomic && address_sent && !data_sent);
      cover(is_atomic && data_sent && !address_sent);
      cover(is_atomic && complete && !memory_response_ready && retried);
      cover(is_lr && complete && !expected_fault);
      cover(is_sc && complete && !accepted_eligible && old_value == 1 && !expected_fault);
      cover(is_sc && complete && accepted_eligible && old_value == 1 && !expected_fault);
      cover(is_sc && complete && accepted_eligible && old_value == 0 && !expected_fault);
      cover(is_rmw && accepted_operation == 8 && write_data_fire);
      cover(is_rmw && accepted_operation == 1 && write_data_fire);
      cover(held && accepted_id != 0 && axi_ar_valid && !axi_ar_ready);
    end
  end
'''
    if parameters.get('enableA', True):
        body += r'''
  always @(posedge clock) if (checked_past && !reset) begin
    assert(writeEvent_valid == (write_reply && can_write && axi_b_bits_id == accepted_id &&
      axi_b_bits_resp == (is_atomic ? 1 : 0) && accepted_mask != 0));
    if (writeEvent_valid) begin
      assert(held && writeEvent_address == (accepted_address & ~64'd7));
      assert(writeEvent_mask == (accepted_mask << accepted_address[2:0]));
    end
    cover(writeEvent_valid && !is_atomic);
    cover(writeEvent_valid && is_sc);
    cover(writeEvent_valid && is_rmw);
    cover(write_reply && is_sc && axi_b_bits_resp == 0 && !writeEvent_valid);
    cover(write_reply && is_rmw && axi_b_bits_resp == 0 && !writeEvent_valid);
    cover(write_reply && axi_b_bits_id != accepted_id && !writeEvent_valid);
  end
'''
    if parameters.get('enableBurstRefill') or parameters.get('dCacheRefillBytes', 8) == 64:
        body = body.replace('reg checked_past = 0;', '''
  wire input_line = (memory_request_bits_fetch ? INSTRUCTION_LINE : DATA_LINE) && !memory_request_bits_write && !memory_request_bits_atomic && memory_request_bits_size == 6;
  reg line_owned = 0;
  reg line_address_sent, line_buffered, line_draining, line_done, line_fault, line_terminal, line_last_seen;
  reg [2:0] line_beat, line_slice;
  reg [WIDTH-1:0] line_block;
  wire [63:0] line_value = line_block >> (line_slice * 64);
  reg [63:0] line_address;
  reg [7:0] line_tag;
  reg [ID-1:0] line_id;
  reg [2:0] line_protection;
  reg checked_past = 0;''')
        body = body.replace('INSTRUCTION_LINE', str(int(bool(parameters.get('enableBurstRefill'))))).replace('DATA_LINE', str(int(parameters.get('dCacheRefillBytes', 8) == 64)))
        body = body.replace('    end else begin\n      assume(!axi_r_valid', '    end else if (!line_owned) begin\n      assert(state <= 4); if (held) assert(!line);\n      assume(!axi_r_valid', 1)
        body = body.replace('if (memory_request_valid && memory_request_ready) begin', 'if (memory_request_valid && memory_request_ready && !input_line) begin', 1)
        body += r'''
  always @(posedge clock) begin
    if (!reset) begin assert(!(held && line_owned)); assert((held || line_owned) == (state != 0)); end
    if (reset) begin line_owned <= 0; line_buffered <= 0; line_address_sent <= 0; line_draining <= 0; line_done <= 0; line_fault <= 0; line_last_seen <= 0; end
    else begin
      if (memory_request_valid && memory_request_ready && input_line) begin
        assert(!held && !line_owned);
        line_owned <= 1; line_address_sent <= 0; line_buffered <= 0; line_draining <= 0; line_done <= 0; line_fault <= 0; line_last_seen <= 0;
        line_address <= memory_request_bits_address; line_tag <= memory_request_bits_tag; line_id <= hartId;
        line_protection <= {memory_request_bits_fetch, 1'b0, PRIVILEGED}; line_beat <= 0; line_slice <= 0;
      end
      if (line_owned) begin
        assume(!axi_r_valid || (line_address_sent && !line_last_seen)); assume(!axi_b_valid);
        if ($past(!reset && axi_r_valid && !axi_r_ready)) begin assume(axi_r_valid); assume($stable({axi_r_bits_data, axi_r_bits_resp, axi_r_bits_id, axi_r_bits_last})); end
        assert(state == (!line_address_sent ? 1 : line_done ? 4 : line_buffered ? 5 : line_draining ? 6 : 2));
        assert(line && !(can_read || can_write || complete || read_owned || address_sent || data_sent));
        assert(line_slice < SLICES);
        if (!line_address_sent) assert(!line_buffered && !line_draining && !line_done && !line_last_seen && line_beat == 0);
        if (line_buffered) assert(line_address_sent && terminal == line_terminal);
        if (line_draining) assert(line_address_sent && !line_buffered && line_beat == BEATS-1);
        if (line_done) assert(line_draining && line_last_seen);
        assert(line_last_seen == (line_done || (line_buffered && line_terminal)));
        if (!line_draining && !line_done) assert(beat == line_beat);
        assert(!memory_request_ready && !axi_aw_valid && !axi_w_valid && !axi_b_ready);
        assert(request_address == line_address && request_tag == line_tag && hartId_0 == line_id);
        assert(axi_ar_valid == !line_address_sent && axi_r_ready == (line_address_sent && !line_buffered && !line_done));
        assert(memory_response_valid == (line_buffered || line_done));
        assert(fault == line_fault);
        if (axi_ar_valid) assert(axi_ar_bits_addr == line_address[PHYSICAL:0] && axi_ar_bits_id == line_id && axi_ar_bits_len == BEATS-1 && axi_ar_bits_size == BUSSIZE && axi_ar_bits_burst == 1 && !axi_ar_bits_lock && axi_ar_bits_prot == line_protection);
        if (read_fire) line_address_sent <= 1;
        if (read_reply) begin
          if (axi_r_bits_last) line_last_seen <= 1;
          if (line_draining) begin line_fault <= 1; if (axi_r_bits_last) line_done <= 1; end
          else begin
            line_block <= axi_r_bits_data; line_buffered <= 1; line_slice <= 0; line_terminal <= axi_r_bits_last;
            line_fault <= line_fault || axi_r_bits_resp != 0 || axi_r_bits_id != line_id || axi_r_bits_last != (line_beat == BEATS-1);
          end
        end
        if (memory_response_valid) begin
          assert(memory_response_bits_tag == line_tag && memory_response_bits_fault == line_fault);
          assert(memory_response_bits_last == (line_done || (line_terminal && line_slice == SLICES-1)));
          assert(memory_response_bits_data == (line_done ? 0 : line_value));
          if (memory_response_ready) begin
            if (memory_response_bits_last) line_owned <= 0;
            else if (line_slice == SLICES-1) begin
              line_buffered <= 0;
              if (line_beat == BEATS-1) line_draining <= 1;
              else line_beat <= line_beat + 1;
            end else line_slice <= line_slice + 1;
          end
        end
        if ($past(!reset && memory_response_valid && !memory_response_ready)) begin assert(memory_response_valid); assert($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last})); end
        cover(memory_response_valid && memory_response_ready && memory_response_bits_last && !line_fault && line_beat == BEATS-1);
        cover(line_buffered && !memory_response_ready);
        cover(line_draining && line_done && memory_response_valid && memory_response_bits_fault);
        if (BEATS > 1) cover(line_terminal && line_beat != BEATS-1 && memory_response_valid && memory_response_bits_last && memory_response_bits_fault);
      end
    end
  end
'''
        if width > 64:
            body += '  always @(posedge clock) if (!reset && line_owned && line_buffered) begin assert(slice == line_slice); assert(block == line_block); end\n'
        if parameters.get('dCacheRefillBytes', 8) == 64:
            body += '  always @(posedge clock) if (!reset) cover(line_owned && !line_protection[2] && memory_response_valid && memory_response_ready && memory_response_bits_last && !line_fault);\n'
        for token, value in (('BEATS', 512 // width), ('SLICES', width // 64), ('BUSSIZE', lane_bits)):
            body = body.replace(token, str(value))
    if parameters.get('enableBurstRefill') or parameters.get('dCacheRefillBytes') == 64:
        body = re.sub(r'\bline\b', 'axi_request_line', body)
        body = f'''  wire axi_request_line = !request_write && !request_atomic && request_size == 6 &&
    (request_fetch ? {int(bool(parameters.get('enableBurstRefill')))} : {int(parameters.get('dCacheRefillBytes') == 64)});
''' + body
    if parameters.get('enableZicbom'):
        body = '''  wire input_management = memory_request_bits_cacheOperation == 3;
  reg formal_management;
  always @(posedge clock) if (memory_request_valid && memory_request_ready) formal_management <= input_management;
''' + body
        body = body.replace('wire input_rejected = input_sc', 'wire input_rejected = input_management || input_sc')
        body = body.replace('complete <= input_rejected; expected_fault <= 0;', 'complete <= input_rejected; expected_fault <= input_management;')
        body = body.replace('old_value <= input_rejected ? 1 : 0;', 'old_value <= input_sc && !memory_request_bits_scEligible ? 1 : 0;')
        body = body.replace('wire input_line =', 'wire input_line = !input_management &&')
        body = body.replace('if (held) assert(!axi_request_line);', 'if (held && !formal_management) assert(!axi_request_line);')
        body += '  always @(posedge clock) if (!reset && held && formal_management) assert(complete && expected_fault);\n'
        body = body.replace('held && is_sc && !accepted_eligible)', 'held && is_sc && !accepted_eligible && !formal_management)')
    for channel, fields in (('ar', ('addr', 'id', 'len', 'size', 'burst', 'lock', 'cache', 'prot', 'qos')),
                            ('aw', ('addr', 'id', 'len', 'size', 'burst', 'lock', 'cache', 'prot', 'qos')),
                            ('w', ('data', 'strb', 'last'))):
        payload = ', '.join(f'axi_{channel}_bits_{field}' for field in fields)
        body += f'''  always @(posedge clock) if (checked_past && $past(!reset && axi_{channel}_valid && !axi_{channel}_ready)) begin
    assert(axi_{channel}_valid); assert($stable({{{payload}}}));
  end
'''
    for token, value in (('LANE', lane_bits - 1), ('PHYSICAL', parameters['physicalAddressBits'] - 1),
                         ('WIDTH', width), ('BYTES', width // 8), ('MASKPAD', width // 8 - 8), ('PAD', width - 64),
                         ('ID', max(1, (parameters['hartCount'] - 1).bit_length()))):
        body = body.replace(token, str(value))
    body = body.replace('STORED_PRIVILEGED', 'request_privileged' if parameters.get('enableUserMode') else "1'b1")
    body = body.replace('PRIVILEGED', 'memory_request_bits_privileged' if parameters.get('enableUserMode') else "1'b1")
    body = body.replace('assert($stable({memory_response_bits_data, memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));',
                        'assert($stable(memory_response_bits_data)); assert($stable({memory_response_bits_fault, memory_response_bits_tag, memory_response_bits_last}));')
    body = body.replace('assert($stable({axi_w_bits_data, axi_w_bits_strb, axi_w_bits_last}));',
                        'assert($stable({request_data, data, request_size, request_address, request_atomic, request_atomicOperation})); assert($stable(axi_w_bits_data)); assert($stable({axi_w_bits_strb, axi_w_bits_last}));')
    if parameters.get('enableSvpbmt'):
        body += axi_cache_attributes(parameters).replace('pbmt = 0', 'pbmt') + '''  reg [1:0] formal_type;
  always @(posedge clock) begin
    if (memory_request_valid && memory_request_ready) formal_type <= memory_request_bits_pbmt;
    if (!reset && checked_past && state != 0) assert(request_pbmt == formal_type);
    if (!reset && axi_ar_valid) assert(axi_ar_bits_cache == expected_cache(request_address,
      1 << request_size, request_fetch, 0, request_atomic, formal_type));
    if (!reset && axi_aw_valid) assert(axi_aw_bits_cache == expected_cache(request_address,
      1 << request_size, request_fetch, 1, request_atomic, formal_type));
    cover(!reset && axi_ar_valid && formal_type == 1);
    cover(!reset && axi_aw_valid && formal_type == 2);
  end
'''
    return ('Axi', body, 'request_atomic <= memory_request_bits_atomic;', 'request_atomic <= 0;')


def read_schedule_case(depth):
    suffixes = tuple('' if n == 0 else f'_{n-1}' for n in range(depth))
    states = ' '.join(f'assign schedule_state[{n}] = state{suffix};' for n, suffix in enumerate(suffixes))
    return f'''
  reg schedule_past = 0;
  (* anyconst *) reg [{(depth-1).bit_length()-1}:0] watched_slot;
  reg [{depth.bit_length()-1}:0] bypassed = 0;
  wire [2:0] schedule_state [0:{depth-1}];
  {states}
  wire waiting_slot = schedule_state[watched_slot] == 1 || schedule_state[watched_slot] == 2;
  wire own_grant = schedule_state[watched_slot] == 2 && ar_valid && ar_ready;
  wire [{depth-1}:0] schedule_allowed = {{{', '.join(f'rq_dut_permission_{n}' for n in reversed(range(depth)))}}};
  wire [{(depth-1).bit_length()-1}:0] schedule_next = addressSlot == {depth-1} ? 0 : addressSlot + 1;
  wire [{depth.bit_length()}:0] distance = watched_slot >= schedule_next ? watched_slot - schedule_next : {depth} + watched_slot - schedule_next;
  integer selected_slot, selected_distance, active_slot;
  wire [{depth.bit_length()}:0] following = active_slot == {depth-1} ? 0 : active_slot + 1;
  wire [{depth.bit_length()}:0] remaining = watched_slot >= following ? watched_slot - following : {depth} + watched_slot - following;
  always @* begin
    selected_slot = 0; selected_distance = {depth}; active_slot = 0;
    for (integer n = 0; n < {depth}; n++) begin
      if (schedule_state[n] == 2) active_slot = n;
      if (schedule_state[n] == 1 && ((n >= schedule_next ? n - schedule_next : {depth} + n - schedule_next) < selected_distance)) begin
        selected_slot = n; selected_distance = n >= schedule_next ? n - schedule_next : {depth} + n - schedule_next;
      end
    end
  end
  always @(posedge clock) begin
    schedule_past <= 1;
    assume(watched_slot < {depth});
    if (!schedule_past) assume(reset); else assume(!reset);
    if (reset || !waiting_slot || own_grant) bypassed <= 0;
    else if (ar_valid && ar_ready) bypassed <= bypassed + 1;
    if (!reset) begin
      assert(addressSlot < {depth} && schedule_next < {depth});
      assert($onehot0({{{', '.join(f'state{suffix} == 2' for suffix in suffixes)}}}));
      if (ar_valid) assert(schedule_state[addressSlot] == 2);
      if (schedule_past && !poisoned && $past(!reset && !poisoned && !ar_valid && selected_distance < {depth} && schedule_allowed[selected_slot]))
        assert(schedule_state[$past(selected_slot)] == 2);
      assert(bypassed < {depth});
      if (schedule_state[watched_slot] == 1) assert(bypassed + distance < {depth});
      if (schedule_state[watched_slot] == 1 && ar_valid) assert(bypassed + remaining < {depth-1});
      cover(own_grant && watched_slot == {depth-1} && bypassed == {depth-1});
    end
  end
'''


def read_queue_case(parameters):
    harts, width = parameters['hartCount'], parameters['axiDataBits']
    dual = parameters.get('loadQueueEntries', 1) == 2
    depth = parameters.get('fabricReadSlots') or 2
    suffixes = tuple('' if n == 0 else f'_{n-1}' for n in range(depth))
    states = tuple('state' + suffix for suffix in suffixes)
    lane_bits, owner_bits = (width // 8 - 1).bit_length(), (2 * harts - 1).bit_length()
    slices, beats = width // 64, 512 // width
    burst = parameters.get('enableBurstRefill') or parameters.get('dCacheRefillBytes') == 64
    instruction_line, data_line = int(bool(parameters.get('enableBurstRefill'))), int(parameters.get('dCacheRefillBytes') == 64)
    body = f'''
  (* anyconst *) reg [5:0] rq_bit;
  reg rq_past = 0, rq_poison = 0, rq_reordered = 0, rq_interleaved = 0, rq_previous = 0;
  reg [{depth-1}:0] rq_owned = 0, rq_checked = 0, rq_sent = 0, rq_terminal = 0;
  reg [{depth-1}:0] rq_allowed, rq_fault, rq_fetch, rq_privileged, rq_write, rq_atomic, rq_line;
  reg [{owner_bits-1}:0] rq_owner [0:{depth-1}];
  reg rq_address [0:{depth-1}];
  reg [{lane_bits-1}:0] rq_offset [0:{depth-1}];
  reg [2:0] rq_size [0:{depth-1}];
  reg [7:0] rq_tag [0:{depth-1}];
  reg [{slices-1}:0] rq_data [0:{depth-1}];
  reg [3:0] rq_count [0:{depth-1}], rq_beats [0:{depth-1}];
  reg [{max(1, (max(harts, depth) - 1).bit_length())-1}:0] rq_first_id, rq_previous_id;
  wire [{depth-1}:0] rq_waiting = rq_owned & rq_sent & ~rq_terminal;
  wire [{depth-1}:0] rq_matches = {{{', '.join(f'rq_waiting[{n}] && r_bits_id == {n}' for n in reversed(range(depth)))}}};
  wire rq_known = |rq_matches;
  wire [{depth.bit_length()-1}:0] rq_wait_count = $countones(rq_waiting);
'''
    def permission(suffix):
        field = lambda name: 'request_' + name + suffix
        address, size = field('address'), field('size')
        ranges = []
        for amount in (*range(4), *((6,) if burst else ())):
            terms = []
            for region in parameters['memoryRegions']:
                if (region['device'] and not parameters.get('enableSvpbmt')) or int(region['size']) < 1 << amount:
                    continue
                execute = region['executable'] and not region['device'] and (amount != 6 or parameters.get('enableBurstRefill'))
                read = region['readable'] and (amount != 6 or parameters.get('dCacheRefillBytes') == 64 and region.get('dataCacheable'))
                attribute = f" && {field('pbmt')} == 1" if region['device'] else ''
                terms.append(f"({address} >= 64'h{int(region['base']):x} && {address} <= 64'h{int(region['base'])+int(region['size'])-(1<<amount):x}{attribute} && ({field('fetch')} ? 1'b{int(bool(execute))} : 1'b{int(bool(read))}))")
            ranges.append(f"({size} == 3'd{amount} && ({address} & 64'd{(1<<amount)-1}) == 0 && ({' || '.join(terms) or '0'}))")
        allowed = f"!{field('write')} && !{field('atomic')} && (" + ' || '.join(ranges) + ')'
        management = "1'b0"
        if parameters.get('enableZicbom'):
            scope = management_ranges(parameters, address, ordinary=not parameters.get('enableSvpbmt')) or "1'b0"
            management = f"!{field('write')} && !{field('fetch')} && !{field('atomic')} && {size} == 3 && {field('mask')} == 0 && {address}[5:0] == 0 && ({scope})"
        result = f"({field('cacheOperation')} == 3 ? ({management}) : ({allowed}))"
        if parameters.get('enableSvpbmt'):
            devices = ' || '.join(f"({address} >= 64'd{int(r['base'])} && {address} < 64'd{int(r['base'])+int(r['size'])})" for r in parameters['memoryRegions'] if r['device']) or "1'b0"
            result = f"({result} && {field('pbmt')} < 2 && ({field('pbmt')} != 0 || !({devices})) && ({field('pbmt')} == 0 || {size} <= 3))"
        return result
    for slot, suffix in enumerate(suffixes):
        ready = ' || '.join(f'(rq_owner[{slot}] == {port} && ports_{port}_response_ready' +
                            (f' && ports_{port}_response_valid && ports_{port}_response_bits_tag == rq_tag[{slot}]' if dual else '') + ')'
                            for port in range(2 * harts))
        body += f'''  wire rq_permission_{slot} = {permission(suffix)};
  wire [63:0] rq_word_{slot} = READ_QUEUE_DATA_{slot};
  wire rq_take_{slot} = rq_owned[{slot}] && rq_count[{slot}] != 0 && ({ready});
  wire rq_is_allowed_{slot} = rq_checked[{slot}] ? rq_allowed[{slot}] : rq_permission_{slot};
'''
    for port in range(2 * harts):
        body += f'  wire rq_accept_{port} = ports_{port}_request_valid && ports_{port}_request_ready;\n'
    body += f'''  wire [{2*harts-1}:0] rq_accepted = {{{', '.join(f'rq_accept_{port}' for port in reversed(range(2*harts)))}}};
  always @(posedge clock) begin
    rq_past <= 1;
    if (!rq_past) assume(reset); else assume(!reset);
    if (reset) begin
      rq_owned <= 0; rq_checked <= 0; rq_sent <= 0; rq_terminal <= 0;
      rq_poison <= 0; rq_reordered <= 0; rq_interleaved <= 0; rq_previous <= 0;
    end else begin
      assume(!r_valid || |rq_waiting);
      assert((rq_accepted & (rq_accepted - {2*harts}'d1)) == 0);
      assert(empty == (!(|rq_owned) && !rq_poison));
      assert(poisoned == rq_poison);
      assert({' && '.join(f'{state} <= {6 if burst else 4}' for state in states)});
      assert($onehot0({{{', '.join(state + ' == 2' for state in states)}}}));
      {''.join(f'if (rq_owned[{n}] && rq_owned[{m}] && rq_owner[{n}] == rq_owner[{m}]) assert(' +
               (f'rq_owner[{n}][0] && rq_tag[{n}] != rq_tag[{m}]' if dual else "1'b0") + ');' for n in range(depth) for m in range(n))}
      if (rq_poison) assert(rq_accepted == 0);
      if (ar_valid) begin
        assert({' || '.join(f'(rq_owned[{n}] && ar_bits_id == {n})' for n in range(depth))});
        assert(ar_bits_burst == 1 && !ar_bits_lock && ar_bits_cache == 0 && ar_bits_qos == 0);
        if (ar_ready && rq_wait_count == 0) rq_first_id <= ar_bits_id;
      end
      if (r_valid && r_ready) begin
        if (!rq_known) rq_poison <= 1;
        else begin
          if (rq_wait_count > 1 && r_bits_last && r_bits_id != rq_first_id) rq_reordered <= 1;
          if (rq_previous && rq_wait_count > 1 && r_bits_id != rq_previous_id) rq_interleaved <= 1;
          rq_previous <= 1; rq_previous_id <= r_bits_id;
        end
      end
      if ($past(!reset && ar_valid && !ar_ready)) begin
        assert(ar_valid);
        assert($stable({{ar_bits_id, ar_bits_len, ar_bits_size, ar_bits_burst, ar_bits_lock, ar_bits_cache, ar_bits_prot, ar_bits_qos}}));
        if (rq_bit < {parameters['physicalAddressBits']}) assert($stable(ar_bits_addr[rq_bit]));
      end
      if ($past(!reset && rq_poison && !ar_valid)) assert(!ar_valid);
      if ($past(!reset && r_valid && !r_ready)) begin
        assume(r_valid); assume($stable({{r_bits_data, r_bits_id, r_bits_resp, r_bits_last}}));
      end
      cover(&rq_waiting);
      {'cover(rq_reordered && !(|rq_owned));' if depth > 1 else ''}
      cover(ar_valid && !ar_ready && &rq_owned);
      cover(rq_poison && !(|rq_owned));
'''
    if burst:
        body += '      cover(&(rq_waiting & rq_line));\n'
        if depth > 1:
            body += '      cover(rq_interleaved && !(|rq_owned));\n'
        if width > 64:
            body += '      assert($onehot0({' + ', '.join(state + ' == 5' for state in states) + '}));\n'
    for n, suffix in enumerate(suffixes):
        body += f'''
      if (rq_owned[{n}] && !rq_checked[{n}]) begin
        rq_checked[{n}] <= 1; rq_allowed[{n}] <= rq_permission_{n};
        if (!rq_permission_{n}) begin rq_count[{n}] <= 1; rq_terminal[{n}] <= 1; rq_fault[{n}] <= 1; rq_data[{n}] <= 0; end
      end
      if (ar_valid && ar_bits_id == {n} && rq_owned[{n}]) begin
        assert(state{suffix} == 2 && rq_is_allowed_{n} && !rq_sent[{n}] && !rq_terminal[{n}]);
        assert(ar_bits_len == (rq_line[{n}] ? {beats-1} : 0));
        assert(ar_bits_size == (rq_line[{n}] ? {lane_bits} : rq_size[{n}]));
        assert(ar_bits_prot == {{rq_fetch[{n}], 1'b0, rq_privileged[{n}]}});
        if (rq_bit < {parameters['physicalAddressBits']}) assert(ar_bits_addr[rq_bit] == rq_address[{n}]);
        if (ar_ready) rq_sent[{n}] <= 1;
      end
      if (rq_take_{n}) begin
        rq_count[{n}] <= rq_count[{n}] - 1; rq_data[{n}] <= rq_data[{n}] >> 1;
        if (rq_terminal[{n}] && rq_count[{n}] == 1) rq_owned[{n}] <= 0;
      end
      if (r_valid && r_ready && rq_matches[{n}]) begin
        assert(rq_count[{n}] == 0 || (rq_line[{n}] && !rq_terminal[{n}] && rq_beats[{n}] < {beats} && rq_count[{n}] == 1 && rq_take_{n}));
        rq_terminal[{n}] <= r_bits_last;
        rq_fault[{n}] <= rq_fault[{n}] || rq_poison || r_bits_resp != 0 ||
          (rq_line[{n}] ? r_bits_last != (rq_beats[{n}] == {beats-1}) : !r_bits_last);
        if (rq_line[{n}] && rq_beats[{n}] < {beats}) begin
          rq_count[{n}] <= {slices}; rq_beats[{n}] <= rq_beats[{n}] + 1;
          for (integer part = 0; part < {slices}; part++) rq_data[{n}][part] <= r_bits_data[64 * part + rq_bit];
        end else if (r_bits_last) begin
          rq_count[{n}] <= 1;
          rq_data[{n}] <= !rq_line[{n}] && rq_size[{n}] <= 3 && rq_bit < (7'd8 << rq_size[{n}]) && rq_offset[{n}] * 8 + rq_bit < {width} && r_bits_data[rq_offset[{n}] * 8 + rq_bit];
        end
      end
'''
        for port in range(2 * harts):
            req = f'ports_{port}_request_bits_'
            privilege = req + 'privileged' if parameters.get('enableUserMode') else "1'b1"
            select = ' && '.join([f'!rq_owned[{n}]', *(f'rq_owned[{m}]' for m in range(n))])
            body += f'''      if (rq_accept_{port} && ({select})) begin
        rq_owned[{n}] <= 1; rq_checked[{n}] <= 0; rq_sent[{n}] <= 0; rq_terminal[{n}] <= 0;
        rq_owner[{n}] <= {port}; rq_count[{n}] <= 0; rq_beats[{n}] <= 0; rq_fault[{n}] <= 0;
        rq_size[{n}] <= {req}size; rq_address[{n}] <= {req}address[rq_bit]; rq_offset[{n}] <= {req}address[{lane_bits-1}:0]; rq_tag[{n}] <= {req}tag;
        rq_fetch[{n}] <= {req}fetch; rq_privileged[{n}] <= {privilege}; rq_write[{n}] <= {req}write; rq_atomic[{n}] <= {req}atomic;
        rq_line[{n}] <= !{req}write && !{req}atomic && {req}size == 6 && ({req}fetch ? {instruction_line} : {data_line});
      end
'''
        state, owner = 'state' + suffix, 'owner' + suffix
        body += f'''      assert(rq_owned[{n}] == ({state} != 0));
      if (rq_owned[{n}]) begin
        if ({state} != 1 && {state} != 2) assert(rq_checked[{n}]);
        assert(rq_sent[{n}] == ({state} >= 3 && ({state} != 4 || rq_is_allowed_{n})));
        assert(rq_owner[{n}] < {2*harts} && {owner} == rq_owner[{n}]);
        {f'assert(request_tag{suffix} == rq_tag[{n}]);' if dual else ''}
        assert(request_size{suffix} == rq_size[{n}] && request_fetch{suffix} == rq_fetch[{n}] && request_write{suffix} == rq_write[{n}] && request_atomic{suffix} == rq_atomic[{n}]);
        assert(request_address{suffix}[rq_bit] == rq_address[{n}] && request_address{suffix}[{lane_bits-1}:0] == rq_offset[{n}] && request_tag{suffix} == rq_tag[{n}]);
        assert(rq_line[{n}] == (!rq_write[{n}] && !rq_atomic[{n}] && rq_size[{n}] == 6 && (rq_fetch[{n}] ? {instruction_line} : {data_line})));
        if (rq_checked[{n}]) assert(rq_permission_{n} == rq_allowed[{n}]);
        if ({state} >= 2 && {state} != 4) assert(rq_is_allowed_{n});
        assert(fault{suffix} == rq_fault[{n}]);
        if ({state} == 1 || {state} == 2 || {state} == 3 || {state} == 6) assert(rq_count[{n}] == 0);
        if ({state} == 3 || {state} == 6) assert(rq_waiting[{n}]);
        if ({state} == 1 || {state} == 2) assert(!rq_sent[{n}] && !rq_terminal[{n}]);
        if ({state} == 4) begin
          assert(rq_count[{n}] == 1 && rq_terminal[{n}]);
          assert(data{suffix}[rq_bit] == rq_data[{n}][0]);
        end
'''
        if burst:
            body += f'''        if ({state} == 5) begin
          assert(rq_line[{n}] && rq_sent[{n}] && rq_count[{n}] >= 1 && rq_count[{n}] <= {slices});
          assert(terminal{suffix} == rq_terminal[{n}] && beat{suffix} + 1 == rq_beats[{n}] && beat{suffix} < {beats});
          if ((beat{suffix} == {beats-1}) != rq_terminal[{n}]) assert(rq_fault[{n}]);
'''
            if width > 64:
                body += f'''          assert(slice == {slices} - rq_count[{n}]);
          for (integer part = 0; part < {slices}; part++)
            if (part < rq_count[{n}]) assert(block[(slice + part) * 64 + rq_bit] == rq_data[{n}][part]);
'''
            else:
                body += f'          assert(data{suffix}[rq_bit] == rq_data[{n}][0]);\n'
            body += f'''        end
        if ({state} == 1 || {state} == 2) assert(beat{suffix} == 0 && rq_beats[{n}] == 0);
        if ({state} == 3) assert(beat{suffix} == rq_beats[{n}] && beat{suffix} < {beats});
        if ({state} == 6) assert(rq_line[{n}] && beat{suffix} == {beats-1} && rq_beats[{n}] == {beats} && rq_fault[{n}]);
'''
        body += f'        assert(request_privileged{suffix} == rq_privileged[{n}]);\n' if parameters.get('enableUserMode') else f'        assert(rq_privileged[{n}]);\n'
        body += '      end\n'
    for port in range(2 * harts):
        prefix = f'ports_{port}'
        owned = [f'(rq_owned[{n}] && rq_owner[{n}] == {port})' for n in range(depth)]
        if dual:
            body += f"      assert($countones({{{', '.join(owned)}}}) <= {2 if port % 2 else 1});\n"
            if port % 2 and depth > 1:
                suffix = '' if port == 1 else f'_{port // 2 - 1}'
                held_cond = f'(rq_count[saved{suffix}] != 0 || (rq_line[saved{suffix}] && !rq_terminal[saved{suffix}]))' if burst else f'rq_count[saved{suffix}] != 0'
                body += f'      if (held{suffix}) assert(saved{suffix} < {depth} && rq_owned[saved{suffix}] && rq_owner[saved{suffix}] == {port} && {held_cond});\n'
        availability = (f"$countones({{{', '.join(owned)}}}) < 2 && " + ' && '.join(
            f'(!{owned[n]} || rq_tag[{n}] != {prefix}_request_bits_tag)' for n in range(depth))) if dual and port % 2 else ' && '.join(
            f'!{term}' for term in owned)
        resp_any = ' || '.join(f'(rq_owned[{n}] && rq_owner[{n}] == {port} && rq_count[{n}] != 0)' for n in range(depth))
        if dual and port % 2 and depth > 1:
            suffix = '' if port == 1 else f'_{port // 2 - 1}'
            resp_cond = f'(held{suffix} ? (rq_owned[saved{suffix}] && rq_owner[saved{suffix}] == {port} && rq_count[saved{suffix}] != 0) : ({resp_any}))'
        else:
            resp_cond = f'({resp_any})'
        body += f'''      if (rq_accept_{port}) begin
        assert(!(&rq_owned));
        assert({availability});
      end
      assert({prefix}_response_valid == {resp_cond});
'''
        if dual:
            body += f"      if ({prefix}_response_valid) assert(" + ' || '.join(
                f'(rq_owned[{n}] && rq_owner[{n}] == {port} && rq_count[{n}] != 0 && {prefix}_response_bits_tag == rq_tag[{n}])'
                for n in range(depth)) + ');\n'
        for n in range(depth):
            selection = f' && rq_count[{n}] != 0 && {prefix}_response_bits_tag == rq_tag[{n}]' if dual else ''
            body += f'''      if ({prefix}_response_valid && rq_owner[{n}] == {port} && rq_owned[{n}]{selection}) begin
        assert({prefix}_response_bits_fault == rq_fault[{n}] && {prefix}_response_bits_last == (rq_terminal[{n}] && rq_count[{n}] == 1));
        assert({prefix}_response_bits_tag == rq_tag[{n}] && {prefix}_response_bits_data[rq_bit] == rq_data[{n}][0]);
      end
'''
        body += f'''      if ($past(!reset && {prefix}_response_valid && !{prefix}_response_ready)) begin
        assert({prefix}_response_valid); assert($stable({{{prefix}_response_bits_fault, {prefix}_response_bits_last}}));
        assert($stable({{{prefix}_response_bits_data[rq_bit], {prefix}_response_bits_tag}}));
        {f'assert($stable({prefix}_response_bits_tag));' if dual else ''}
      end
'''
    body += '    end\n  end\n'
    if parameters.get('enableSvpbmt') or parameters.get('l2CacheBytes'):
        body = body.replace(' && ar_bits_cache == 0', '')
        body += axi_cache_attributes(parameters).replace('pbmt = 0', 'pbmt')
        body += f'  reg [3:0] rq_cache [0:{depth-1}];\n  reg [1:0] rq_type [0:{depth-1}];\n'
        for n, suffix in enumerate(suffixes):
            current_type = 'request_pbmt' + suffix if parameters.get('enableSvpbmt') else "2'd0"
            body += f'''  always @(posedge clock) if (!reset) begin
    if (rq_owned[{n}]) begin
      assert(rq_type[{n}] == {current_type});
      assert(rq_cache[{n}] == expected_cache(request_address{suffix}, 1 << request_size{suffix}, request_fetch{suffix}, 0, 0, {current_type}));
    end
    if (ar_valid && ar_bits_id == {n}) assert(ar_bits_cache == rq_cache[{n}]);
'''
            for port in range(2 * harts):
                select = ' && '.join([f'!rq_owned[{n}]', *(f'rq_owned[{m}]' for m in range(n))])
                req = f'ports_{port}_request_bits_'
                incoming_type = req + 'pbmt' if parameters.get('enableSvpbmt') else "2'd0"
                body += f'''    if (rq_accept_{port} && ({select})) begin
      rq_type[{n}] <= {incoming_type};
      rq_cache[{n}] <= expected_cache({req}address, 1 << {req}size, {req}fetch, 0, 0, {incoming_type});
    end
'''
            body += '  end\n'
    if dual and depth > 1:
        pairs = ' || '.join(f'(rq_owner[{n}] == rq_owner[{m}] && rq_owner[{n}][0] && rq_waiting[{n}] && rq_waiting[{m}])'
                            for n in range(depth) for m in range(n))
        body += f'  always @(posedge clock) if (!reset) cover({pairs});\n'
    for hart in range(harts):
        for kind, condition in (
            ('denied', 'rq_checked[N] && !rq_allowed[N] && rq_count[N] == 1'),
            ('short', 'rq_sent[N] && rq_count[N] == 1 && !rq_fault[N] && rq_size[N] < 3'),
            ('fault', 'rq_sent[N] && rq_count[N] == 1 && rq_fault[N] && !rq_poison'),
            ('terminal', f'rq_terminal[N] && rq_count[N] != 0 && rq_wait_count == {int(depth > 1)}')):
            expression = ' || '.join(f'(rq_owned[{n}] && (rq_owner[{n}] >> 1) == {hart} && {condition.replace("N", str(n))})' for n in range(depth))
            body += f'  wire rq_hart_{hart}_{kind} = {expression};\n  always @(posedge clock) if (!reset) begin\n    cover(rq_hart_{hart}_{kind});\n  end\n'
    return ('ReadQueue', body, 'assign ar_bits_len =', "assign ar_bits_len = 8'h80 |")


def partition_covers(text, selected, count):
    pattern = r'\bcover\([^;]+;'
    assert len(re.findall(pattern, text)) == count, 'Unknown cover inventory'
    positions = iter(range(count))
    selected = {selected} if isinstance(selected, int) else set(selected)
    return re.sub(pattern, lambda match: match[0] if next(positions) in selected else 'begin end', text)


def partition_engine(name, mode, engine, bitwuzla, *, refill_bytes=8):
    if not (bitwuzla and engine.startswith('smtbmc ') and engine.endswith(' z3')):
        return engine
    proves = {
        ('HypervisorBackend', 'prove-memory'),
        ('HypervisorCsr', 'prove'),
        ('DataCache', 'prove'),
        ('DataCacheAssociativity', 'prove'),
        ('DataCacheAssociativity', 'prove-response'),
        ('DataCacheAssociativity', 'prove-victims'),
        ('DataCacheAssociativity', 'prove-last'),
        ('DataCacheWriteback', 'prove'),
        ('Coherence', 'prove'),
        ('BitManipExecute', 'prove'),
        ('MulDiv', 'prove'),
        ('MulDiv', 'cover-long'),
        ('MulDiv', 'cover-short'),
        ('PipelineBackend', 'prove'),
        ('PipelineBackend', 'prove-forward'),
        ('PipelineBackend', 'cover-recovery'),
        ('PipelineBackend', 'mutation-recovery-owner'),
        ('PipelineBackend', 'cover-atomic-retirement'),
        ('FloatingBackend', 'prove'),
        ('FloatingBackend', 'cover-0'),
        ('InterruptBackend', 'cover'),
        ('InterruptBackend', 'cover-fragments'),
        ('SharedCache', 'prove'),
        ('SharedCache', 'cover'),
        ('SynchronizationBackend', 'prove'),
        ('SynchronizationBackend', 'cover'),
        ('WfiBackend', 'prove'),
    }
    prove_prefixes = {
        'HypervisorTranslation': (
            'prove-state', 'prove-control', 'prove-tlb',
            'prove-instructionTlb', 'prove-dataTlb', 'prove-atomicTlb',
        ),
        'Translation': ('prove-tlb', 'prove-instructionTlb', 'prove-dataTlb', 'prove-atomicTlb'),
        'ReadQueue': ('prove-control', 'prove-read-data', 'prove-response-', 'prove-storage', 'prove-payload'),
    }
    single_covers = {'DataCacheAssociativity', 'HypervisorBackend', 'CounterCsr'}
    mutations = {
        'CounterCsr', 'FloatingBackend', 'HypervisorBackend', 'HypervisorCsr', 'HypervisorTranslation', 'Translation',
        'DataCache', 'DataCacheAssociativity', 'ReadQueue', 'MemoryFabric', 'MulDiv',
    }
    selected = (
        (name, mode) in proves
        or (name == 'DataCacheWriteback' and mode.startswith('cover-')
            and (mode != 'cover-storage' or refill_bytes == 64))
        or mode.startswith(prove_prefixes.get(name, ()))
        or (name in single_covers and mode.startswith('cover-'))
        or (name in mutations and mode.startswith('mutation')
            and not (name == 'DataCache' and mode.startswith('mutation-store-')))
    )
    if not selected:
        return engine
    tokens = [token for token in engine.split() if token != '--syn']
    tokens[-1] = 'bitwuzla'
    return ' '.join(tokens)


def reachable_sources(files, top):
    defined = {}
    for filename, text in files.items():
        for module_name in re.findall(r'^\s*module\s+(\w+)\b', text, re.M):
            defined[module_name] = filename
    if top not in defined:
        return dict(files)
    needed = set()
    pending = [defined[top]]
    known = tuple(defined.items())
    while pending:
        current = pending.pop()
        if current in needed:
            continue
        needed.add(current)
        if '`include' in files[current]:
            return dict(files)
        tokens = set(re.findall(r'\b[A-Za-z_]\w*\b', files[current]))
        for module_name, filename in known:
            if filename not in needed and module_name in tokens:
                pending.append(filename)
    return {filename: text for filename, text in files.items() if filename in needed}


def formal_timeout(default):
    """Allow extra wall time for model preparation, solving and witness output."""
    minimum = int(os.environ.get('DITDAH_FORMAL_MIN_TIMEOUT', '0'))
    if minimum < 0:
        raise ValueError('Negative formal timeout')
    return max(default, minimum)


def formal_workers(jobs):
    slots = os.environ.get('DITDAH_PARALLEL_SLOTS')
    if jobs is None:
        requested = int(slots) if slots else min(os.cpu_count() or 1, 8)
    elif jobs == 1 and slots and int(slots) > 1:
        requested = int(slots)
    else:
        requested = jobs
    return worker_limit(requested, 2)


def sby_phase_timing(log_text):
    events = []
    for hour, minute, second, message in re.findall(
        r'^SBY\s+(\d+):(\d+):(\d+)\s+\[proof\]\s+(.*)$', log_text, re.M
    ):
        events.append((int(hour) * 3600 + int(minute) * 60 + int(second), message))
    if not events:
        return dict(base=0, prep=0, model=0, solve=0)
    origin = events[0][0]
    offset = lambda t: t - origin if t >= origin else t + 86400 - origin
    starts, ends = {}, {}
    solve_start = solve_end = None
    for stamp, message in events:
        mark = offset(stamp)
        started = re.match(r'^(base|prep|smt2|smt2_syn|aig|btor): starting process', message)
        if started:
            starts[started[1]] = mark
        finished = re.match(r'^(base|prep|smt2|smt2_syn|aig|btor): finished', message)
        if finished:
            ends[finished[1]] = mark
        if re.match(r'^engine_0(?:\.\w+)?: starting process', message) and solve_start is None:
            solve_start = mark
        if re.match(r'^engine_0(?:\.\w+)?: (?:finished|terminating)', message):
            solve_end = mark
    span = lambda phase: max(0, ends[phase] - starts[phase]) if phase in starts and phase in ends else 0
    return dict(
        base=span('base'),
        prep=span('prep'),
        model=sum(span(phase) for phase in ('smt2', 'smt2_syn', 'aig', 'btor')),
        solve=max(0, solve_end - solve_start) if solve_start is not None and solve_end is not None else 0,
    )


def critical_path_estimates(tasks):
    children = {name: [] for name in tasks}
    for name, task in tasks.items():
        for parent in task.parents:
            if parent in children:
                children[parent].append(name)
    memo = {}
    visiting = set()

    def weight(name):
        if name in memo:
            return memo[name]
        if name in visiting:
            return tasks[name].estimate
        visiting.add(name)
        total = tasks[name].estimate + max((weight(child) for child in children[name]), default=0)
        visiting.remove(name)
        memo[name] = total
        return total

    return {name: Task(task.run, task.parents, weight(name)) for name, task in tasks.items()}


def verify(rtl, directory, modules=None, mutations=None, jobs=None, rvfi_dir=None, smt_solver="auto"):
    assert jobs is None or jobs >= 1
    assert mutations is None or modules and all(mode.startswith('mutation') for mode in mutations), 'Select modules and negative controls'
    directory.mkdir(parents=True, exist_ok=True)
    summary = directory / 'summary.json'
    try:
        estimates = {(r['propertyGroup'], r['mode'], r['engine']): float(r.get('uncachedSeconds', r['seconds']))
                     for r in json.loads(summary.read_text())['reports']}
    except (OSError, KeyError, ValueError, TypeError):
        estimates = {}
    summary.unlink(missing_ok=True)
    wall_start = monotonic()
    manifest = json.loads((rtl / 'ditdah_a1_config.json').read_text())
    translation_witnesses = (('mutation-pbmt', 'mutation-dirty', 'mutation-alias',
                              'mutation-tlb-refill', 'mutation-tlb-permission', 'mutation-tlb-asid')
                             if manifest['parameters'].get('enableSvnapot') else ())
    read_slots = manifest['parameters'].get('fabricReadSlots') or 2
    read_bit_step = 4 if read_slots > 2 and manifest['parameters']['hartCount'] == 16 else 8
    read_suffixes = tuple('' if n == 0 else f'_{n-1}' for n in range(read_slots))
    assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in manifest['sourceHashes'].items())
    sources = {p.name: p.read_text() for p in rtl.glob('*.sv') if 'DV' not in p.name and not p.name.startswith('ref_')}
    rvfi_models, rvfi_sources = [], {}
    if not modules or 'RvfiExecute' in modules:
        rvfi_dir = rvfi_dir or os.environ.get('RISCV_FORMAL_DIR')
        assert rvfi_dir, 'Set RISCV_FORMAL_DIR or --instruction-model-dir'
        rvfi_models = ['add', 'sub'] + (['andn'] if manifest['parameters'].get('enableZbb') else [])
        rvfi_sources = {f'rvfi_insn_{name}.sv': (Path(rvfi_dir) / 'insns' / f'insn_{name}.v').read_text() for name in rvfi_models}
    backend_dv = rtl / 'dv' / 'DitDahA1Backend_DV.sv'
    if not backend_dv.exists():
        backend_dv = rtl / 'DitDahA1Backend_DV.sv'
    observation_sources = {backend_dv.name: backend_dv.read_text()} if backend_dv.exists() else {}
    license = '\n'.join(line.replace('#', '//', 1) for line in Path(__file__).read_text().splitlines()[:2]) + '\n'
    tasks = {}
    scheduler_hash = hashlib.sha256(Path(scheduler_file).read_bytes()).hexdigest()
    checker_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    helper_hash = hashlib.sha256(Path(binding_helper_file).read_bytes()).hexdigest()
    model_hash = hashlib.sha256(Path(model_file).read_bytes()).hexdigest() if manifest['parameters'].get('enableJtag') else None
    atomic_offer = (manifest['parameters'].get('dCacheWriteback', False) and manifest['parameters'].get('loadQueueEntries', 1) == 2
                    and manifest['parameters'].get('enableA', True))
    cache_write_events = manifest['parameters'].get('dCacheWriteback', False) and manifest['parameters'].get('enableA', True)
    regions = manifest['parameters']['memoryRegions']
    cache_routing_base = next((int(r['base']) & ~63 for r in regions if r.get('dataCacheable') and r['readable'] and not r['device'] and
        int(r['base']) % 64 and not any((p['device'] or p.get('dataCacheable') and p['readable']) and
        int(p['base']) <= (int(r['base']) & ~63) < int(p['base']) + int(p['size']) for p in regions)), None)
    tools = {name: subprocess.check_output(command, text=True).strip() for name, command in (
        ('yosys', ['yosys', '-V']), ('sby', ['sby', '--version']), ('z3', ['z3', '--version']))}
    available = shutil.which('bitwuzla')
    if available:
        tools['bitwuzla'] = subprocess.check_output([available, '--version'], text=True).strip()
    tool_fingerprints = {
        'yosys': cache_tool('yosys', '-V'),
        'sby': cache_tool('sby', '--version'),
        'z3': cache_tool('z3', '--version'),
        **({'bitwuzla': cache_tool('bitwuzla', '--version')} if available else {}),
        **({'yosys-abc': cache_tool('yosys-abc')} if shutil.which('yosys-abc') else {}),
    }
    bitwuzla = available and smt_solver == 'auto'
    # Readline must echo the entire ABC source command for the Yosys prompt handshake.
    proof_env = dict(os.environ, COLUMNS=str(len(os.environ.get('TMPDIR', '')) + 256), PYTHONPATH=str(Path(click.__file__).parent.parent)
                     + os.pathsep + os.environ.get('PYTHONPATH', ''))

    def run_check(work, timeout, name, mode, module, engine, depth, assertions, covers, task_files):
        mutating = mode.startswith('mutation')
        start = monotonic()
        sby_text = (work / 'check.sby').read_text()
        key = cache_key(
            'formal',
            name=name,
            mode=mode,
            module=module,
            engine=engine,
            depth=depth,
            assertions=assertions,
            covers=covers,
            sby=sby_text,
            files=[[filename, file_digest(work / filename)] for filename in sorted(task_files)],
            tools=tool_fingerprints,
        )
        cached_report = {}

        def build(payload):
            run_start = monotonic()
            with (work / 'run.log').open('w') as log:
                result = subprocess.run(['sby', '--link', '-f', '-d', 'proof', 'check.sby'], cwd=work, env=proof_env, stdout=log, stderr=subprocess.STDOUT, timeout=timeout + 30)
            log_text = (work / 'run.log').read_text()
            assert 'multiple conflicting drivers' not in log_text, 'Conflicting proof drivers'
            assert 'is implicitly declared' not in log_text, 'Undeclared proof signal'
            status_file = work / 'proof/status'
            assert status_file.exists(), log_text[-3000:]
            status = status_file.read_text().split()[0]
            if (status, result.returncode) != (('FAIL', 2) if mutating else ('PASS', 0)):
                raise AssertionError((name, mode, status, work))
            traces = sorted(
                p for pat in ('trace*.yw', 'trace*.aiw', 'trace*.vcd')
                for p in (work / 'proof/engine_0').glob(pat)
            ) if mutating else []
            if mutating:
                assert traces, 'Missing mutation counterexample'
            phases = sby_phase_timing(log_text)
            shutil.copy2(work / 'run.log', payload / 'run.log')
            shutil.copy2(status_file, payload / 'status')
            if traces:
                shutil.copy2(traces[0], payload / 'trace.yw')
            (payload / 'report.json').write_text(json.dumps(dict(
                status=status, phases=phases, uncachedSeconds=monotonic() - run_start,
            )) + '\n')

        def names(payload):
            expected = ['report.json', 'run.log', 'status']
            if mutating:
                expected.append('trace.yw')
            return expected

        def install(payload, receipt):
            shutil.copy2(payload / 'run.log', work / 'run.log')
            (work / 'proof').mkdir(parents=True, exist_ok=True)
            shutil.copy2(payload / 'status', work / 'proof/status')
            if mutating:
                (work / 'proof/engine_0').mkdir(parents=True, exist_ok=True)
                shutil.copy2(payload / 'trace.yw', work / 'proof/engine_0/trace.yw')
            cached_report.update(json.loads((payload / 'report.json').read_text()))

        state = artifact('formal', key, build, names, install)
        status = (work / 'proof/status').read_text().split()[0]
        if status != ('FAIL' if mutating else 'PASS'):
            raise AssertionError((name, mode, status, work))
        if mutating:
            assert list((work / 'proof/engine_0').glob('trace*.yw')), 'Missing mutation counterexample'
        elapsed = monotonic() - start
        phases = cached_report['phases']
        cache_tag = f' [{state["cache"]}]' if state['cache'] == 'hit' else ''
        print(f'  {module} [{name}] {mode}: {status} ({elapsed:.2f}s{cache_tag})', flush=True)
        return dict(
            module=module, propertyGroup=name, mode=mode, status=status, engine=engine,
            solver=engine.split()[-1] if engine.startswith('smtbmc ') else engine,
            depth=depth, seconds=elapsed, uncachedSeconds=cached_report['uncachedSeconds'],
            phases=phases, cache=state['cache'], assertions=assertions, covers=covers,
        )
    enabled = manifest['parameters']['pmpEntries'] != 0
    cases = protection_cases(manifest['parameters']) if enabled else (
            ('Fetch', FETCH, '& ~discard', '& ~cancel'),
            ('MulDiv', MULDIV, '~busy & ~valid', '~valid'),
            ('Backend', BACKEND, '(~issuedValid | executed) & ~executePending & ~redirect_0', '(~issuedValid | executed) & ~redirect_0'))
    cases = [*cases, gpr_case(manifest['parameters']), *word_cases(manifest['parameters']), *integer_cases(manifest['parameters']), *bitmanip_cases(manifest['parameters']), *wfi_cases(manifest['parameters']), synchronization_case(manifest['parameters']),
             arbiter_case(manifest['parameters']), memory_case(manifest['parameters']), axi_case(manifest['parameters'])]
    if rvfi_models:
        cases.append(rvfi_execute_case(sources))
    if not modules or 'ZktControl' in modules:
        cases.append(zkt_control_case(sources, manifest['parameters']))
    if manifest['parameters'].get('floatingPointBits'):
        cases += [floating_csr_case(manifest['parameters']), floating_fpu_case(manifest['parameters'])]
        if 'DitDahA1Backend.sv' in sources and manifest['parameters'].get('enableM', True):
            cases.append(floating_backend_case(manifest['parameters'], sources['DitDahA1Backend.sv']))
    if manifest['parameters'].get('enableJtag'):
        cases.append(debug_csr_case(manifest['parameters']))
    if manifest['parameters'].get('enableCounters'):
        cases.append(counter_csr_case(manifest['parameters'], sources['DitDahA1Csr.sv']))
        if 'DitDahA1Backend.sv' in sources:
            cases.append(counter_backend_case(manifest['parameters'], sources['DitDahA1Backend.sv']))
    if 'DitDahA1Backend.sv' in sources and (not modules or 'CsrBackend' in modules):
        ref_backend = rtl / 'dv' / 'ref_DitDahA1Backend.sv'
        if not ref_backend.exists():
            ref_backend = rtl / 'ref_DitDahA1Backend.sv'
        trace = dict(re.findall(r'`define ref_DitDahA1Backend_(\w+) (\S+)', ref_backend.read_text())) if observation_sources else None
        cases.append(csr_backend_case(manifest['parameters'], sources['DitDahA1Backend.sv'], trace))
    if manifest['parameters'].get('enableHypervisorMode') and 'DitDahA1Backend.sv' in sources and (not modules or 'HypervisorBackend' in modules):
        cases.append(hypervisor_backend_case(manifest['parameters'], sources))
    if manifest['parameters'].get('enableHypervisorMode') and 'DitDahA1Lsu.sv' in sources and (not modules or 'LsuContext' in modules):
        cases.append(lsu_context_case(manifest['parameters'], sources['DitDahA1Lsu.sv']))
    if 'DitDahA1DebugModule.sv' in sources:
        cases.append(debug_module_case(manifest['parameters']))
    if 'DitDahA1DmiBridge.sv' in sources:
        cases.append(('DmiBridge', DMI_BRIDGE, 'assign downstream_request_bits_data =', "assign downstream_request_bits_data = 32'h1 ^"))
    if 'DitDahA1PlatformMemory.sv' in sources:
        cases.append(platform_memory_case())
    if manifest['parameters'].get('loadQueueEntries', 1) == 2 and not enabled and manifest['parameters'].get('virtualAddressBits') == 0:
        cases.append(lsu_reads_case(manifest['parameters']))
    if manifest['parameters'].get('enableMisaligned') and manifest['parameters'].get('virtualAddressBits') == 0 and not manifest['parameters'].get('dCacheBytes') and (not enabled or manifest['parameters']['pmpEntries'] == 16 and manifest['parameters'].get('loadQueueEntries') == 2 and manifest['parameters'].get('enableUserMode') and manifest['parameters'].get('enableA', True) and not manifest['parameters'].get('floatingPointBits') and not manifest['parameters'].get('enableJtag')):
        cases.append(lsu_fragments_case(manifest['parameters']))
    if 'DitDahA1ReadQueue.sv' in sources:
        cases.append(read_queue_case(manifest['parameters']))
    if 'DitDahA1Backend.sv' in sources and not manifest['parameters'].get('floatingPointBits') and (
            manifest['parameters'].get('loadQueueEntries', 1) == 1 or manifest['parameters']['issueWidth'] == 1):
        cases.append(pipeline_case(sources['DitDahA1Backend.sv'], manifest['parameters']))
    if 'DitDahA1ReadQueue.sv' in sources and 'DitDahA1MemoryFabric.sv' in sources:
        cases.append(fabric_case(manifest['parameters']))
    if 'DitDahA1SharedCache.sv' in sources and manifest['implementation'].get('l2CacheBytes'):
        cases.append(shared_cache_case(manifest['parameters']))
    if manifest['parameters'].get('localInterruptBase') is not None:
        cases.append(local_interrupt_case(manifest['parameters']))
    if manifest['parameters'].get('iCacheBytes'):
        cases.append(instruction_cache_case(manifest['parameters'], manifest['implementation']['fetchWords']))
    if manifest['parameters'].get('dCacheBytes'):
        cases += [associative_cache_case(manifest['parameters']) if manifest['parameters'].get('dCacheWays', 1) == 2 else
                  writeback_cache_case(manifest['parameters']) if manifest['parameters'].get('dCacheWriteback') else data_cache_case(manifest['parameters']),
                  coherence_case(manifest['parameters'])]
    if manifest['parameters'].get('enableInterrupts'):
        cases = [*cases, *(case for case in interrupt_cases(manifest['parameters'])
                          if case[0] != 'InterruptCsr' or not manifest['parameters'].get('enableSupervisorMode'))]
    if manifest['parameters'].get('enableSupervisorMode'):
        cases += [case for case in supervisor_cases(manifest['parameters']) if (case[0] != 'SupervisorFetch' or enabled) and (case[0] != 'SupervisorCsr' or not manifest['parameters'].get('enableHypervisorMode'))]
        if manifest['parameters'].get('enableHypervisorMode') and (not modules or 'HypervisorCsr' in modules):
            cases.append(hypervisor_csr_case(manifest['parameters'], sources['DitDahA1Csr.sv']))
    elif manifest['parameters'].get('enableUserMode'):
        cases += user_cases()
    if manifest['parameters'].get('virtualAddressBits') in (39, 48):
        if manifest['parameters'].get('enableHypervisorMode'):
            if not modules or 'HypervisorTranslation' in modules:
                cases.append(hypervisor_translation_case(manifest['parameters']))
        else:
            cases.append(translation_case(manifest['parameters']))
        if manifest['parameters'].get('loadQueueEntries', 1) == 2 and manifest['parameters'].get('enableA', True) and 'DitDahA1Core.sv' in sources: cases.append(translation_arbiter_case(sources))
    if manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] > 1:
        cases = [wide_fetch_case(manifest['parameters']) if case[0] == 'Fetch' else case for case in cases]
    if 'DitDahA1Fetch.sv' in sources and manifest['parameters'].get('enableC') and not manifest['parameters']['iCacheBytes'] and not enabled and not manifest['parameters'].get('enableUserMode') and manifest['parameters'].get('virtualAddressBits') not in (39, 48):
        cases.append(compressed_fetch_case(sources['DitDahA1Fetch.sv'], manifest['parameters']))
    assert not modules or set(modules) <= {case[0] for case in cases}, 'Unsupported proof selection'
    for name, body, before, after in cases:
        if name == 'MemoryArbiter' and not modules and (enabled or manifest['parameters']['enableInterrupts']):
            continue
        if modules and name not in modules and not (name.startswith('Pmp') and 'Pmp' in modules):
            continue
        unit = name.removeprefix('Debug').removeprefix('Floating').removeprefix('BitManip').removeprefix('Compressed').removeprefix('Interrupt').removeprefix('Synchronization').removeprefix('Pipeline').removeprefix('Word').removeprefix('Integer').removeprefix('Wfi').removeprefix('User').removeprefix('Supervisor').removeprefix('Wide')
        if name in ('RvfiExecute', 'ZktControl'):
            unit = 'Execute'
        if name in ('DataCacheWriteback', 'DataCacheAssociativity'):
            unit = 'DataCache'
        if name == 'TranslationCore': unit = 'Core'
        if name == 'HypervisorTranslation': unit = 'Translation'
        if name == 'DebugModule':
            unit = 'DebugModule'
        if name in ('LsuReads', 'LsuFragments', 'LsuContext'):
            unit = 'Lsu'
        if name in ('CsrBackend', 'CounterBackend', 'HypervisorBackend'):
            unit = 'Backend'
        if name in ('CounterCsr', 'HypervisorCsr'):
            unit = 'Csr'
        origin_contract = manifest['parameters'].get('enableJtag') and manifest['parameters'].get('debugBase') is not None and unit in ('Fetch', 'Lsu', 'MemoryArbiter')
        if origin_contract:
            output = 'downstream_request' if unit == 'MemoryArbiter' else 'memory_request'
            captures = [(f'ports_{n}_request', f'ports_{n}_request_bits_debug')
                        for n in range(2 * manifest['parameters']['hartCount'])] if unit == 'MemoryArbiter' else [
                            ('request' if unit == 'Fetch' else 'input', 'debugMode')]
            capture = '\n'.join(f'      if ({port}_valid && {port}_ready) begin q_origin <= {value}; q_origin_owned <= 1; end'
                                for port, value in captures)
            body += f'''
  reg q_origin_past = 0, q_origin_owned = 0, q_origin;
  always @(posedge clock) begin
    q_origin_past <= 1;
    if (!q_origin_past) assume(reset); else assume(!reset);
    if (reset) q_origin_owned <= 0;
    else begin
{capture}
      if ({output}_valid) begin
        assert(q_origin_owned);
        assert({output}_bits_debug == q_origin);
        cover(q_origin);
        cover(!q_origin);
      end
    end
  end
'''
        machine = 'privilege != 0' if manifest['parameters'].get('enableUserMode') else "1'b1"
        if name in ('Pmp', 'PmpDecode'):
            pmp_sv = sources['DitDahA1Pmp.sv']
            sb = re.findall(r'^\s*wire\s+(startBelow(?:_\d+)?)\s*=', pmp_sv, re.M)
            lb = re.findall(r'^\s*wire\s+(torFull|lastBelow(?:_\d+)?)\s*=', pmp_sv, re.M)
            si = re.findall(r'^\s*wire\s+(startInside(?:_\d+)?)\s*=', pmp_sv, re.M)
            li = re.findall(r'^\s*wire\s+(lastInside(?:_\d+)?)\s*=', pmp_sv, re.M)
            assert len(sb) == 16 and len(lb) == 16 and len(si) == 16 and len(li) == 16, (len(sb), len(lb), len(si), len(li))
            body = (body.replace('PMP_SB_SIGNALS', ', '.join(reversed(sb)))
                        .replace('PMP_LB_SIGNALS', ', '.join(reversed(lb)))
                        .replace('PMP_SI_SIGNALS', ', '.join(reversed(si)))
                        .replace('PMP_LI_SIGNALS', ', '.join(reversed(li))))
        if unit == 'Fetch' and name != 'WideFetch':
            body = body.replace('PRIVILEGED', machine)
            if manifest['parameters'].get('iCacheBytes'):
                body = re.sub(r'\bcancel\b', '(cancel || invalidate)', body)
                body = re.sub(r'\bkilled\b', 'observed_killed', body)
                if name == 'Fetch':
                    original = sources['DitDahA1Fetch.sv']
                    body = body.replace('assert(response_seen ||', 'assert(memory_response_valid || response_seen ||')
                    body = body.replace('output_bits_fault && response_seen', 'output_bits_fault && (response_seen || memory_response_valid)')
                    ordinary = ' || '.join(f"(request_bits_pc >= 64'h{int(region['base']):x} && request_bits_pc <= 64'h{int(region['base']) + int(region['size']) - 4:x})" for region in manifest['parameters']['memoryRegions'] if region['executable'] and not region['device'] and int(region['size']) >= 4) or "1'b0"
                    if manifest['parameters'].get('virtualAddressBits') not in (39, 48):
                        body = body.replace('memory_request_bits_privileged == accepted_privileged', 'memory_request_bits_privileged == (' + machine + ')')
                        body = body.replace('have_request && local_denied)', 'have_request && local_denied && !observed_killed)')
                        permission = '_pmp_allowed' if enabled else "1'b1"
                        body += f'\n  always @(posedge clock) if (!reset && memory_request_valid) assert({permission} && ({ordinary}));\n'
                    if enabled:
                        body = body.replace('local_denied <= !_pmp_allowed;', f'local_denied <= !(_pmp_allowed && ({ordinary}));')
                    else:
                        body = body.replace('reg outstanding;', 'reg outstanding; reg local_denied;')
                        body = body.replace('accepted_pc <= request_bits_pc;', f'local_denied <= !({ordinary}); accepted_pc <= request_bits_pc;')
                        body = body.replace('response_seen || accepted_pc[1:0] != 0', 'response_seen || accepted_pc[1:0] != 0 || local_denied')
                    body = body.replace('assume(!memory_response_valid || outstanding);', 'assert(!memory_response_valid || outstanding);')
                    body = body.replace('assume(memory_response_valid);', 'assert(memory_response_valid);').replace('assume($stable({memory_response_', 'assert($stable({memory_response_')
                    body = re.sub(r'      cover\(past_valid && \$past\(!reset && memory_request_valid && !memory_request_ready\)\n\s+&&[^;]+;', '', body)
                    body = re.sub(r'      cover\(observed_killed && outstanding && memory_response_valid && memory_response_ready && memory_response_bits_fault\);', '', body)
                    bindings = {}
                    for token in set(re.findall(r'\bmemory_(?:request|response)(?:_bits_\w+|_valid|_ready)\b', body)):
                        port = token.replace('memory_', 'upstream_', 1)
                        connection = re.findall(rf'\.{port}\s*\(([^()]*)\)', original)
                        assert len(connection) == 1, (port, connection)
                        bindings[token] = "1'b1" if 'unused' in connection[0] else connection[0]
                    body = re.sub(r'\bmemory_(?:request|response)(?:_bits_\w+|_valid|_ready)\b', lambda match: '(' + bindings[match[0]] + ')', body)
                    body += FETCH_PHYSICAL
        if unit == 'SharedCache':
            ports = instance_ports(sources['DitDahA1SharedCache.sv'], r'sharedTags_\d+x\d+')
            assert len(ports) == 1
            body += '\n  wire sc_tag_write = ' + ports[0][1]['W0_en'] + ';\n'
        if unit == 'InstructionCache':
            arrays, ports = zip(*instance_ports(sources['DitDahA1InstructionCache.sv']))
            banks = manifest['implementation']['fetchWords']
            assert len(arrays) == banks
            address_bits = (manifest['parameters']['iCacheBytes'] // (4 * banks) - 1).bit_length()
            for bank, port in enumerate(ports):
                for pin, width in (('R0_en', 1), ('W0_en', 1), ('R0_addr', address_bits), ('W0_addr', address_bits), ('W0_data', 32)):
                    alias = f'formal_cache_pin_{bank}_{pin}'
                    body += f'\n  wire [{width-1}:0] {alias} = FORMAL_CACHE_PIN_{bank}_{pin};\n'
                    port[pin] = alias
            if banks == 1 and manifest['parameters'].get('enableC'):
                body = body.replace('upstream_request_bits_address[1:0] == 0', '(upstream_request_bits_size == 1 ? !upstream_request_bits_address[0] : upstream_request_bits_size == 2 && upstream_request_bits_address[1:0] == 0)')
                body = body.replace('cache_address[1:0] == 0', '(cache_half ? !cache_address[0] : cache_address[1:0] == 0)')
                body = body.replace('(bypass ? 2 : 6)', '(bypass ? (cache_half ? 1 : 2) : 6)')
                body = body.replace('assert(checkSize == (bypass ? (cache_half ? 1 : 2) : 6))', 'assert(checkSize == (bypass ? (halfword ? 1 : 2) : 6))')
                body = body.replace('downstream_request_bits_size == 2', 'downstream_request_bits_size == (bypass && cache_half ? 1 : 2)')
                body = body.replace('cache_error && cache_beat == cache_address', 'cache_error && (bypass || !cache_half && cache_beat == cache_address)')
                body = body.replace('!allowed && !cache_abort && checkAddress == cache_address', '!allowed && !cache_abort && (bypass || !cache_half && checkAddress == cache_address)')
                body = body.replace('cache_error && cache_beat != cache_address', 'cache_error && !bypass && (cache_half || cache_beat != cache_address)')
                body = body.replace('!allowed && checkAddress != cache_address', '!allowed && !bypass && (cache_half || checkAddress != cache_address)')
                body += f'\n  wire [31:0] formal_parcel_word = {ports[0]["R0_data"]};\n'
                body += r'''
  reg cache_half, parcel_valid;
  reg [31:0] parcel_value;
  function [31:0] halfword_value(input [31:0] value);
    halfword_value = cache_half && cache_address[1] ? {16'b0,value[31:16]} : value;
  endfunction
  always @(posedge clock) if (!reset) begin
    if (cache_owned) assert(halfword == cache_half);
    if (cache_owned && parcel_valid) assert(data == parcel_value);
    if (cache_owned && cache_filled[cache_address[5:2]]) assert(parcel_valid);
    if (state==1 && hit_0 && !cache_abort) begin parcel_valid<=1; parcel_value<=halfword_value(formal_parcel_word); end
    if (cache_reply && !cache_abort && !cache_error && PARCEL_VALID_BEAT && (bypass || word==cache_address[5:2])) begin
      parcel_valid<=1; parcel_value<=bypass ? downstream_response_bits_data[31:0] : halfword_value(downstream_response_bits_data[31:0]);
    end
    if (upstream_response_valid && !cache_abort && !cache_fault) begin
      if (state==1) assert(upstream_response_bits_data==halfword_value(formal_parcel_word));
      else assert(parcel_valid && upstream_response_bits_data==parcel_value);
    end
    PARCEL_UPPER
    if (upstream_request_valid && upstream_request_ready) begin cache_half<=upstream_request_bits_size==1; parcel_valid<=0; end
    cover(upstream_response_valid && !cache_fault && cache_half && cache_address[1]);
    cover(downstream_request_valid && bypass && cache_half && downstream_request_bits_size==1);
  end
'''
                upper = 'if (state==6 && !cache_abort && !fault && word==cache_address[5:2]) begin parcel_valid<=1; parcel_value<=halfword_value(cache_upper); end' if manifest['parameters'].get('enableBurstRefill') else ''
                body = body.replace('PARCEL_UPPER', upper).replace('PARCEL_VALID_BEAT', '(bypass || !cache_line_error)' if manifest['parameters'].get('enableBurstRefill') else "1'b1")
            body = body.replace('filling_0', 'formal_cache_filling')
            body += '\n  wire formal_cache_filling = ' + ' | '.join(f"({port['W0_en']})" for port in ports) + ';\n'
            if banks > 1:
                bits = banks.bit_length() - 1
                index_bits = (manifest['parameters']['iCacheBytes'] // 64 - 1).bit_length()
                burst = bool(manifest['parameters'].get('enableBurstRefill'))
                if manifest['parameters'].get('enableC'):
                    raw_concat = ', '.join(port['R0_data'] for port in reversed(ports))
                    body += f'\n  wire [{32*banks-1}:0] formal_block_raw = {{{raw_concat}}};\n'
                tag_ports = instance_ports(sources['DitDahA1InstructionCache.sv'], r'\w+_\d+x\d+', 'tags_ext')[0][1]
                ic_sv = sources['DitDahA1InstructionCache.sv']
                pend_valid_rtl = re.search(r'wire\s+\[63:0\]\s+selected\s*=\s*(\w+)\s*\?\s*pending_address\s*:', ic_sv)[1]
                pend_full_rtl = re.search(rf'wire\s+\w+\s*=\s*{re.escape(pend_valid_rtl)}\s*\?\s*(\w+)\s*:\s*\w+;\s*\n\s*wire\s+\[63:0\]\s+candidate', ic_sv)[1]
                has_pend_size = bool(re.search(r'\breg\s+\[2:0\]\s+pending_size\b', ic_sv))
                pend_align = (
                    f'(pend_size == 1 || pend_size == {bits+2}) ? !pend_address[0] : (pend_size == 2 && pend_address[1:0] == 0)'
                    if manifest['parameters'].get('enableC') else
                    f'(pend_size == 2 || pend_size == {bits+2}) && pend_address[1:0] == 0'
                )
                pend_checks = [
                    'pending_address == pend_address',
                    'pending_tag == pend_tag',
                    f'{pend_full_rtl} == pend_full',
                    f'pend_full == (pend_size == {bits+2})',
                    f'({pend_align})',
                ]
                if has_pend_size:
                    pend_checks.append('pending_size == pend_size')
                if manifest['parameters'].get('enableUserMode'):
                    pend_checks.append('pending_privileged == pend_privileged')
                body += f'''  always @* if (!reset) begin
    assert(pend_valid == {pend_valid_rtl});
    if (pend_valid) assert(cache_owned && {' && '.join(pend_checks)});
    // Speculative probes read the selected banks without accepting a request.
    assert(({tag_ports['R0_en']}) == cache_read_array);
    assert(({tag_ports['R0_addr']}) == off_address[{index_bits+5}:6]);
    assert(({tag_ports['W0_en']}) == (formal_cache_filling && complete));
  end
  always @(posedge clock) if (cache_past && !reset &&
      $past(!reset && state == 0 && probe && !upstream_request_valid && !pend_valid))
    assert(state == 0 && !{pend_valid_rtl});
'''
                for bank, port in enumerate(ports):
                    w_cond = (f'word[{bits-1}:1] == {bank // 2}' if banks > 2 else "1'b1") if burst else f'word[{bits-1}:0] == {bank}'
                    w_data = ('downstream_response_bits_data[63:32]' if bank % 2 == 1 else 'downstream_response_bits_data[31:0]') if burst else 'downstream_response_bits_data[31:0]'
                    body += f'''  always @* if (!reset) begin
    assert(({port['R0_en']}) == (cache_read_array && (off_full || off_address[{bits+1}:2] == {bank})));
    assert(({port['R0_addr']}) == off_address[{index_bits+5}:{bits+2}]);
    assert(({port['W0_en']}) == (formal_cache_filling && {w_cond}));
    if ({port['W0_en']}) assert(({port['W0_addr']}) == {{cache_address[{index_bits+5}:6], word[3:{bits}]}});
    if ({port['W0_en']}) assert({port['W0_data']} == {w_data});
  end
'''
        if unit == 'InstructionCache' and manifest['parameters'].get('enableBurstRefill') and banks == 1:
            write = ports[0]['W0_data']
            body += f'\n  wire [31:0] formal_cache_write_data = {write};\n'
        if unit == 'InstructionCache' and not re.search(r'\bwire\s+hit_0\b', sources['DitDahA1InstructionCache.sv']):
            assert re.search(r'\bwire\s+hit\b', sources['DitDahA1InstructionCache.sv'])
            body = re.sub(r'\bhit_0\b', 'hit', body)
        if unit in ('Lsu', 'InstructionCache') and name not in ('LsuReads', 'LsuContext') and not (unit == 'InstructionCache' and banks > 1):
            request = 'input' if unit == 'Lsu' else 'upstream_request'
            output = 'memory_request' if unit == 'Lsu' else 'downstream_request'
            if manifest['parameters'].get('enableUserMode'):
                expected = machine if unit == 'Lsu' else 'upstream_request_bits_privileged'
                body += f'''\n  reg access_privileged;
  always @(posedge clock) if (!reset) begin
    if ({request}_valid && {request}_ready) access_privileged <= {expected};
    if ({output}_valid) assert({output}_bits_privileged == access_privileged);
  end
'''
                if unit == 'InstructionCache':
                    body += '  always @(posedge clock) if (!reset && state != 0) assert(privileged == access_privileged);\n'
            else:
                body += f'  always @(posedge clock) if (!reset && {output}_valid) assert({output}_bits_privileged);\n'
        if name == 'DataCacheAssociativity':
            capacity = manifest['parameters']['dCacheBytes'] // 2
            tag_bits = manifest['parameters']['physicalAddressBits'] - (capacity - 1).bit_length()
            original = sources['DitDahA1DataCache.sv']
            cache_memories = tuple((rf'\w+_{capacity//divisor}x{width}', stem + ('_0' if way else ''), prefix + str(way))
                for divisor, width, stem, prefix in ((8, 64, 'data_ext', 'DATA'), (64, tag_bits, 'dataTags_ext', 'TAG'),
                    *(((8, 8, 'dataDirty_ext', 'DIRTY'),) if manifest['parameters'].get('dCacheWriteback') else ()))
                for way in (0, 1))
            way_ports = [instance_ports(original, memory, instance)[0][1] for memory, instance, _ in cache_memories]
            selected = (re.search(r'&\s*(\w+)\s*$', way_ports[1]['W0_en']) or re.search(r'&\s*(\w+)\s*$', way_ports[3]['W0_en']))[1]
            collision_match = re.search(r'wire\s+(\w+)\s*=\s*(?:mshrInvalidating|invalidating)\s*&', original)
            if collision_match:
                collision = collision_match[1]
            else:
                inv_wire = 'mshrInvalidating' if re.search(r'\bwire\s+mshrInvalidating\b', original) else 'invalidating'
                assert re.search(r'\bwire\s+' + inv_wire + r'\b', original) and re.search(r'\bwire\s+collision\b', original)
                collision = f'({inv_wire} & collision)'
            body = body.replace('WAYS_SELECTED', selected).replace('WAYS_COLLISION', collision)
            if manifest['parameters'].get('dCacheWriteback'):
                probe_w0 = way_ports[-1]['W0_en']
                probe_match = re.search(r'(?:clearingDirty|clearing)\s*&\s*(\w+)\s*$', probe_w0)
                if not probe_match:
                    probe_def = re.search(r'wire\s+' + re.escape(probe_w0) + r'\s*=([^;]+);', original).group(1)
                    probe_match = re.search(r'(?:clearingDirty|clearing)\s*&\s*(\w+)\s*$', probe_def)
                body = body.replace('WAYS_PROBE_SELECTED', probe_match[1])
        if unit == 'DataCache' and name != 'DataCacheAssociativity':
            capacity = manifest['parameters']['dCacheBytes']
            tag_bits = manifest['parameters']['physicalAddressBits'] - (capacity - 1).bit_length()
            cache_memories = ((rf'\w+_{capacity//8}x64', 'data_ext', 'DATA'),
                              (rf'\w+_{capacity//64}x{tag_bits}', 'dataTags_ext', 'TAG'))
            data_ports, tag_ports = [instance_ports(sources['DitDahA1DataCache.sv'], memory, instance) for memory, instance, _ in cache_memories]
            if manifest['parameters'].get('dCacheWriteback'):
                cache_memories += ((rf'\w+_{capacity//8}x8', 'dataDirty_ext', 'DIRTY'),)
                watched_types = {re.search(r'(\w+)\s+' + instance + r'\s*\(', sources['DitDahA1DataCache.sv'])[1] + '.sv'
                                 for _, instance, _ in cache_memories[1:]}
            assert len(data_ports) == len(tag_ports) == 1
            body = body.replace('CACHE_READ', 'FORMAL_DATA_R0_data').replace('filling_0', 'formal_data_write')
            body += '\n  wire formal_data_write = FORMAL_DATA_W0_en;\n'
            body = body.replace('CACHE_WRITE_ADDRESS', 'FORMAL_DATA_W0_addr').replace('CACHE_WRITE_DATA', 'FORMAL_DATA_W0_data')
            body = body.replace('CACHE_TAG_WRITE', 'FORMAL_TAG_W0_en')
            body = body.replace('CACHE_ELIGIBLE', (re.search(r'wire\s+(eligible)\s*=', sources['DitDahA1DataCache.sv']) or re.search(r'wire\s+(eligible_layerCapture)\s*=', sources['DitDahA1DataCache.sv'])).group(1))
        if unit == 'Gpr':
            registers = dict(re.findall(r"if \(we_0 & waddr_0 == 5'h([0-9A-Fa-f]+)\)\s+(\w+) <= wdata_0;", sources['DitDahA1Gpr.sv']))
            registers['1f'] = re.search(r'if \(we_0 & \(&waddr_0\)\)\s+(\w+) <= wdata_0;', sources['DitDahA1Gpr.sv']).group(1)
            assert {int(address, 16) for address in registers} == set(range(1, 32))
            bindings = {int(address, 16): value for address, value in registers.items()}
            body = re.sub(r'FORMAL_GPR_REGISTER_(\d+)', lambda match: bindings[int(match[1])], body)
        if unit == 'Csr':
            machine = 'privilege == 3 && ' if manifest['parameters'].get('enableUserMode') else ''
            body += f"\n  always @* if ({machine}readAddress == 12'hf14) assert(legal && readData == {{60'd0, hartId}});\n"
            for address in (0x306, 0x30a, 0xf15):
                legal = 'privilege == 3' if manifest['parameters'].get('enableUserMode') else str(int(address == 0xf15))
                zero = not (address == 0x306 and manifest['parameters'].get('enableCounters') or address == 0x30a and any(manifest['parameters'].get(key) for key in ('enableSstc', 'virtualAddressBits', 'enableZicbom', 'enableZicboz')))
                body += f"  always @* if (!reset && readAddress == 12'h{address:x}) assert(legal == ({legal}){' && readData == 0' if zero else ''});\n"
            if manifest['parameters'].get('enableUserMode') and not manifest['parameters'].get('enableSupervisorMode'):
                body += '\n  always @* begin assume(!mret || privilege == 3); assume(!write || privilege == 3); end\n'
            if not manifest['parameters'].get('enableSupervisorMode'):
                body += '\n  always @* assume(!sret);\n'
        if manifest['parameters'].get('enableC') and name not in ('RvfiExecute', 'ZktControl'):
            if unit == 'Decode':
                body += '\n  always @* assume(input_bits_length==4);\n'
            if unit in ('Execute', 'MulDiv'):
                metadata = '{input_bits_decoded_instruction_instruction[30],input_bits_decoded_instruction_instruction[14:12]}'
                body += f'\n  always @* assume(input_bits_decoded_instruction_length==4 && input_bits_decoded_functionCode=={metadata});\n'
                if unit == 'MulDiv':
                    body += "  always @* assume(input_bits_decoded_operation==14 && input_bits_decoded_instruction_instruction[31:25]==1 && (input_bits_decoded_instruction_instruction[6:0]==7'h33 || (input_bits_decoded_instruction_instruction[6:0]==7'h3b && (input_bits_decoded_instruction_instruction[14:12]==0 || input_bits_decoded_instruction_instruction[14:12]>=4))));\n"
        module = 'DitDahA1' + ('Pmp' if name == 'PmpDecode' else unit)
        if unit == 'Fetch' and any(p == 'idlePc' for _, _, p in module_ports(sources[module + '.sv'])):
            body += '\n  always @* assume(idlePc == request_bits_pc);\n'
        if name == 'PmpInterval':
            module = 'formal_interval'
            files = {module + '.sv': license + 'module formal_interval(input [64:0] low, high, input [63:0] address, input [2:0] size);\nendmodule\n'}
        elif name == 'PmpSubset':
            module = 'formal_subset'
            files = {module + '.sv': license + 'module formal_subset(input [64:0] low, high, input [7:0] config, input [63:0] address, input [1:0] privilege, input prior_whole, prior_subset);\nendmodule\n'}
        else:
            files = dict(sources) if unit in ('Backend', 'Frontend', 'InstructionCache', 'DataCache', 'SharedCache', 'MemoryFabric') or unit == 'Fetch' and manifest['parameters'].get('iCacheBytes') else {module + '.sv': sources[module + '.sv']}
        if name == 'TranslationCore':
            for child, prefix in (('Frontend', None), ('Backend', 'data_'), ('Translation', 'memory_')):
                child = 'DitDahA1' + child
                declaration = header(sources[child+'.sv'])
                arbitrary = ''.join(f'  (* anyseq *) reg {width} {port};\n' for direction, width, port in module_ports(sources[child+'.sv']) if direction == 'output')
                if prefix:
                    n = int(prefix == 'memory_')
                    declaration = declaration.replace(');', ', output [75:0] formal_memory_inputs);')
                    arbitrary += '  assign formal_memory_inputs = {' + ', '.join(prefix+pin for pin in ('request_ready', 'response_valid', 'response_bits_data', 'response_bits_fault', 'response_bits_tag', 'response_bits_last')) + '};\n'
                    files[module+'.sv'], count = re.subn('('+child+r'\s+\w+\s*\()', rf'\1.formal_memory_inputs(translation_consumer_{n}),', files[module+'.sv'])
                    assert count == 1
                files[child+'.sv'] = license + declaration + '\n' + arbitrary + 'endmodule\n'
        if name == 'CounterBackend':
            connection = '.retiredCount\n      ('+instance_ports(sources[module+'.sv'], 'DitDahA1Csr')[0][1]['retiredCount']+')'
            assert files[module+'.sv'].count(connection)==1, 'Unknown successful retirement connection'
            files[module+'.sv'] = files[module+'.sv'].replace(connection,'.retiredCount(counted_input)')
        if name == 'HypervisorBackend':
            original, pins = instance_ports(files[module+'.sv'], 'DitDahA1Lsu')[0]
            connected, bindings = original, ''
            for pin, size in (('privilege', 2), ('virtualMode', 1), *([('pointerMask', 1), ('virtualPointers', 1)] if manifest['parameters'].get('enableSsnpm') else [])):
                connected, count = re.subn(r'\.'+pin+r'\s*\('+re.escape(pins[pin])+r'\)', f'.{pin}(hb_lsu_{pin})', connected)
                assert count==1, 'Missing effective memory context consumer'
                bindings += f'  wire [{size-1}:0] hb_lsu_{pin}={pins[pin]};\n'
            files[module+'.sv'] = files[module+'.sv'].replace(original, connected, 1)
            files[module+'.sv'], count = re.subn(r'(?=  DitDahA1Lsu\s+\w+\s*\()', lambda _: bindings, files[module+'.sv'])
            assert count==1
        if unit == 'PlatformMemory':
            source = files[module + '.sv']
            expression = 'axi_r_bits_data <= ram[(read_address-RAM_BASE)>>3];'
            assert source.count(expression) == 1
            files[module + '.sv'] = source.replace(expression, 'axi_r_bits_data <= q_ram_read;')
            body += '\n  (* anyseq *) reg [63:0] q_ram_read;\n'
            marker = '  end else begin: no_exclusives'
            assert source.count(marker) == 1
            reservation = r"""
    (* anyconst *) reg [ID_BITS-1:0] q_owner;
    reg q_reserved = 0, q_lock, q_legal, q_last, q_check_b = 0;
    reg [31:0] q_base, q_address;
    reg [2:0] q_size, q_amount;
    reg [7:0] q_mask;
    reg [1:0] q_expected_b;
    wire q_new = q_ar && axi_ar_bits_lock && axi_ar_bits_id == q_owner;
    wire [31:0] q_active_base = q_new ? axi_ar_bits_addr : q_base;
    wire [2:0] q_active_size = q_new ? axi_ar_bits_size : q_size;
    wire q_lr_legal = axi_ar_bits_len == 0 && axi_ar_bits_size <= 3 && axi_ar_bits_burst == 1 &&
        (axi_ar_bits_addr & ((32'd1 << axi_ar_bits_size)-1)) == 0 &&
        {1'b0,axi_ar_bits_addr} >= {1'b0,RAM_BASE} && {1'b0,axi_ar_bits_addr} + (33'd1 << axi_ar_bits_size) <= {1'b0,RAM_BASE} + RAM_BYTES;
    wire q_match = q_reserved && q_base == q_address && q_size == q_amount;
    wire [7:0] q_bytes = 8'(((32'd1 << (1 << q_amount))-1) << q_address[2:0]);
    reg q_overlap;
    always @* begin
      q_overlap = 0;
      for (integer lane = 0; lane < 8; lane = lane + 1)
        if (q_mask[lane] && {1'b0,q_address[31:3],3'b0} + lane >= {1'b0,q_active_base} &&
            {1'b0,q_address[31:3],3'b0} + lane < {1'b0,q_active_base} + (33'd1 << q_active_size)) q_overlap = 1;
    end
    always @(posedge clock) begin
      if (reset) begin q_reserved <= 0; q_check_b <= 0; end
      else begin
        if (aw_held) assert(q_lock == write_exclusive && q_amount == write_size && q_legal == (!write_error && write_ram) && (!q_legal || q_address == write_address && write_left == 0));
        if (w_held) assert(q_mask == write_strobe && q_last == write_last);
        assert(valid[q_owner] == q_reserved);
        if (q_reserved) assert(address[q_owner] == q_base && size[q_owner] == q_size && q_size <= 3 && (q_base & ((32'd1 << q_size)-1)) == 0);
        q_reserved <= (q_new ? q_lr_legal : q_reserved) &&
            !(write_fire && q_lock && q_write_id == q_owner && !q_new) && !(write_effect && write_ram && q_overlap);
        if (q_new) begin q_base <= axi_ar_bits_addr; q_size <= axi_ar_bits_size; end
        if (q_aw) begin
          q_address <= axi_aw_bits_addr; q_amount <= axi_aw_bits_size; q_lock <= axi_aw_bits_lock; q_check_b <= 0;
          q_legal <= axi_aw_bits_len == 0 && axi_aw_bits_size <= 3 && axi_aw_bits_burst == 1 &&
              (axi_aw_bits_addr & ((32'd1 << axi_aw_bits_size)-1)) == 0 && {1'b0,axi_aw_bits_addr} >= {1'b0,RAM_BASE} &&
              {1'b0,axi_aw_bits_addr} + (33'd1 << axi_aw_bits_size) <= {1'b0,RAM_BASE} + RAM_BYTES;
        end
        if (q_w) begin q_mask <= axi_w_bits_strb; q_last <= axi_w_bits_last; end
        if (write_fire) begin
          assert(q_write && q_data_beats > 0);
          if (q_legal) assert({write_address,write_size,write_exclusive,write_strobe,write_last} == {q_address,q_amount,q_lock,q_mask,q_last});
          if (!q_legal || !q_last || (q_mask & ~q_bytes) != 0) assert(!(write_effect && write_ram));
          else if (!q_lock || q_write_id == q_owner) assert((write_effect && write_ram) == (!q_lock || q_match));
          if (q_legal && q_write_id == q_owner) assert(write_match == q_match);
          q_check_b <= q_legal && q_last && (q_mask & ~q_bytes) == 0 && (!q_lock || q_write_id == q_owner);
          q_expected_b <= {1'b0,q_lock && q_match};
        end
        if (axi_b_valid && q_check_b) assert(axi_b_bits_resp == q_expected_b);
        cover(q_reserved && q_size == 2 && q_base[5:0] == 60 && !q_new && !q_lock && q_amount == 3 && q_mask != 0 && q_mask != q_bytes && q_address[31:3] == q_base[31:3] && write_effect && write_ram && !q_overlap);
        cover(q_reserved && q_size == 3 && q_base[5:0] == 0 && write_fire && q_legal && q_lock && q_write_id == q_owner && q_match && q_mask == q_bytes && write_effect && write_ram);
        cover(q_reserved && q_size >= 2 && q_new && q_lr_legal && q_active_size >= 2 && q_amount >= 2 && !q_lock && q_mask == q_bytes && q_address == q_base && write_effect && write_ram && !q_overlap);
        cover(q_reserved && q_size >= 2 && q_new && q_lr_legal && q_active_size >= 2 && q_amount >= 2 && !q_lock && q_mask == q_bytes && q_address == q_active_base && q_base != q_active_base && write_effect && write_ram && q_overlap);
      end
    end
"""
            files[module + '.sv'] = files[module + '.sv'].replace(marker, reservation + marker) if json.loads((rtl / 'manifest.json').read_text())['parameters']['ENABLE_A'] else files[module + '.sv']
        if unit == 'Fpu':
            body = body.replace('FORMAT_CHECKS', floating_format_checks(files, sources, manifest['parameters']))
        if unit == 'MemoryFabric':
            count = 2 * manifest['parameters']['hartCount']
            slot_bits = (count - 1).bit_length() + 1
            observed = [
                ('ReadQueue', 'formal_queue_live', count, ' | '.join(f"((state{suffix} != 0) ? ({count}'d1 << owner{suffix}) : 0)" for suffix in read_suffixes)),
                ('ReadQueue', 'formal_queue_slots', read_slots * slot_bits, '{' + ', '.join('{(state' + suffix + ' != 0), owner' + suffix + '}' for suffix in reversed(read_suffixes)) + '}'),
                ('ReadQueue', 'formal_queue_slot_tags', 8 * read_slots, '{' + ', '.join('request_tag' + suffix for suffix in reversed(read_suffixes)) + '}'),
                ('MemoryArbiter', 'formal_single_live', count, f"(state != 0) ? ({count}'d1 << owner) : 0"),
                ('MemoryArbiter', 'formal_single_sent', 1, 'state == 2'),
                ('MemoryArbiter', 'formal_arbiter_tag', 8, 'request_tag'),
                ('Axi', 'formal_axi_live', 1, 'state != 0'), ('Memory', 'formal_memory_live', 1, 'pending'),
                ('Memory', 'formal_memory_fault', 1, 'pending && localFault'),
                ('Axi', 'formal_axi_tag', 8, 'request_tag'), ('Memory', 'formal_memory_tag', 8, 'tag')]
            if manifest['parameters'].get('dCacheBytes'):
                observed.append(('Coherence', 'formal_coherence_live', 1, 'state != 0'))
                observed.append(('Coherence', 'formal_coherence_tag', 8, 'tag'))
                observed.append(('Coherence', 'formal_coherence_tag_valid', 1, 'state != 0 && state != 6'))
                observed.append(('Coherence', 'formal_coherence_bus', 1, 'state == 3 || state == 6' if manifest['parameters'].get('dCacheWriteback') else 'state == 6'))
                observed.append(('Coherence', 'formal_coherence_sent', 1, 'state == 5 || state == 6'))
            if manifest['parameters'].get('localInterruptBase') is not None:
                observed.append(('LocalInterrupts', 'formal_local_live', 1, 'pending'))
                observed.append(('LocalInterrupts', 'formal_local_tag', 8, 'response_tag'))
            if manifest['parameters'].get('dCacheWriteback'):
                probe_harts = manifest['parameters']['hartCount']
                owned = '{' + ', '.join(f'probe_owned_{h}' for h in reversed(range(probe_harts))) + '}'
                observed.append(('Coherence', 'formal_probe_owned', probe_harts, owned))
            for child, signal, bits, expression in observed:
                child_file = 'DitDahA1' + child + '.sv'
                files[child_file] = files[child_file].replace(');', f', output [{bits-1}:0] {signal});', 1)
                files[child_file] = files[child_file].replace('endmodule', f'assign {signal} = {expression};\nendmodule', 1)
                files[module + '.sv'], connected = re.subn(rf'(DitDahA1{child}\s+\w+\s*\()', rf'\1\n.{signal}({signal}),', files[module + '.sv'])
                assert connected == 1
                body += f'\n  wire [{bits-1}:0] {signal};\n'
                if bits == 1:
                    body += f'  always @(posedge clock) if (!reset) assert(!{signal} || active);\n'
            if manifest['parameters'].get('dCacheBytes'):
                coherence_idle = 'state == 0 || state >= 4' + (' || recovering' if re.search(r'\breg\s+recovering\s*;', files['DitDahA1Coherence.sv']) else '')
                files['DitDahA1Coherence.sv'] = files['DitDahA1Coherence.sv'].replace('endmodule', f'always @(posedge clock) if (!reset) begin assert(state <= 7); if ({coherence_idle}) assert(pending == 0); end\nendmodule', 1)
                if not manifest['parameters'].get('dCacheWriteback'):
                    saved = re.findall(r'\breg\s+\[7:0\]\s+(savedMask\w*)\s*;', files['DitDahA1Coherence.sv'])
                    extra = ''.join(f' && !(|{s})' for s in saved)
                    if re.search(r'\breg\s+abort\s*;', files['DitDahA1Coherence.sv']):
                        extra += ' && !abort'
                    if re.search(r'\breg\s+recovering\s*;', files['DitDahA1Coherence.sv']):
                        extra += ' && !recovering'
                    files['DitDahA1Coherence.sv'] = files['DitDahA1Coherence.sv'].replace('endmodule', f'always @(posedge clock) if (!reset) assert(state != 2 && state != 3 && state != 7{extra});\nendmodule', 1)
                for hart in range(manifest['parameters']['hartCount']):
                    probe = f'probe_{hart}'
                    environment = f'''
  reg probe_owned_{hart} = 0;
  always @(posedge clock) if (reset) probe_owned_{hart} <= 0; else begin
    assert(probe_owned_{hart} == (pending[{hart}] && sent[{hart}]));
    assume(!{probe}_response_valid || probe_owned_{hart});
    if ({probe}_response_valid && {probe}_response_ready && {probe}_response_bits_last) probe_owned_{hart} <= 0;
    if ({probe}_request_valid && {probe}_request_ready) begin
      assert(!probe_owned_{hart} || ({probe}_response_valid && {probe}_response_ready && {probe}_response_bits_last));
      probe_owned_{hart} <= 1;
    end
    if ($past(!reset && {probe}_response_valid && !{probe}_response_ready)) begin
      assume({probe}_response_valid);
      assume($stable({{{probe}_response_bits_data, {probe}_response_bits_mask, {probe}_response_bits_word, {probe}_response_bits_last}}));
    end
  end
'''
                    if not manifest['parameters'].get('dCacheWriteback'):
                        environment += f'  always @* if ({probe}_response_valid) assume({probe}_response_bits_data == 0 && {probe}_response_bits_mask == 0 && {probe}_response_bits_word == 0 && {probe}_response_bits_last);\n'
                    files['DitDahA1Coherence.sv'] = files['DitDahA1Coherence.sv'].replace('endmodule', environment + '\nendmodule', 1)
            if manifest['parameters'].get('dCacheWriteback'):
                body += '  always @(posedge clock) if (!reset) begin assert(formal_memory_live == formal_coherence_bus); assert(formal_single_sent == formal_coherence_sent); end\n'
                for hart in range(manifest['parameters']['hartCount']):
                    body += f'''
  always @(posedge clock) if (!reset) begin
    assert(!(probe_{hart}_request_valid || formal_probe_owned[{hart}]) || !data_{hart}_response_valid);
    cover(formal_probe_owned[{hart}] && !probe_{hart}_response_valid);
  end
'''
            elif manifest['parameters'].get('dCacheBytes'):
                body += '  always @(posedge clock) if (!reset) begin assert(formal_single_sent == formal_memory_live); assert(formal_coherence_sent == (formal_memory_live && !formal_memory_fault)); assert(formal_axi_live == formal_coherence_bus); assert(!formal_coherence_live || !formal_memory_fault); end\n'
            if manifest['parameters'].get('dCacheBytes'):
                body += '  always @(posedge clock) if (!reset && formal_coherence_tag_valid) assert(formal_coherence_tag == fabric_single_tag);\n'
            for n in range(read_slots):
                body += f'''  always @(posedge clock) if (!reset) begin
    assert(formal_queue_slots[{n*slot_bits+slot_bits-1}] == (fabric_live[{n}] && !fabric_kind[{n}]));
    if (fabric_live[{n}] && !fabric_kind[{n}]) assert(formal_queue_slots[{n*slot_bits}+:{slot_bits-1}] == fabric_owner[{n}]);
    if (fabric_live[{n}] && !fabric_kind[{n}]) assert(formal_queue_slot_tags[{8*n}+:8] == fabric_tags[{n}]);
  end
'''
            body += '  wire [7:0] fabric_single_tag = ' + ' | '.join(
                f'(fabric_live[{n}] && fabric_kind[{n}] ? fabric_tags[{n}] : 0)' for n in range(read_slots)) + ';\n'
            body += f'''  always @(posedge clock) if (!reset) begin
    assert(!formal_memory_live || {"active" if manifest['parameters'].get('dCacheWriteback') else "formal_single_sent"});
    assert(!formal_axi_live || (formal_memory_live && !formal_memory_fault));
  end
  always @(posedge clock) if (!reset) begin
    if (active) assert(formal_arbiter_tag == fabric_single_tag);
    if (formal_memory_live) assert(formal_memory_tag == fabric_single_tag);
    if (formal_axi_live) assert(formal_axi_tag == fabric_single_tag);
  end
'''
            if manifest['parameters'].get('localInterruptBase') is not None:
                body += '''  always @(posedge clock) if (!reset) begin
    assert(!formal_local_live || (formal_memory_live && !formal_memory_fault));
    assert(!(formal_local_live && formal_axi_live));
    if (formal_local_live) assert(formal_local_tag == fabric_single_tag);
  end
'''
            queue_invariants = ''.join(f'assert(!(state{a} != 0 && state{b} != 0) || owner{a} != owner{b} || ({int(manifest["parameters"].get("loadQueueEntries", 1) == 2)} && owner{a}[0] && request_tag{a} != request_tag{b}));\n' for n, a in enumerate(read_suffixes) for b in read_suffixes[:n])
            queue_invariants += 'assert($onehot0({' + ', '.join('state' + suffix + ' == 2' for suffix in read_suffixes) + '}));\n'
            queue_invariants += ''.join(f'if (state{suffix} == 2) assert(addressSlot == {n});\n' for n, suffix in enumerate(read_suffixes))
            if manifest['parameters']['axiDataBits'] > 64 and (manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes') == 64):
                queue_invariants += 'assert($onehot0({' + ', '.join('state' + suffix + ' == 5' for suffix in read_suffixes) + '}));\n'
            files['DitDahA1ReadQueue.sv'] = files['DitDahA1ReadQueue.sv'].replace('endmodule',
                'always @(posedge clock) if (!reset) begin\n' + queue_invariants + 'end\nendmodule')
        if unit == 'Backend':
            body = backend_names(body, sources[module + '.sv'])
            if name == 'InterruptBackend':
                retirement = instance_ports(sources[module + '.sv'], 'DitDahA1Commit')[0][1]
                next_pc = retirement['output_bits_nextPc']
                for lane in range(1, manifest['parameters']['issueWidth']):
                    next_pc = f"(!({retirement['output_bits_instruction_fault']}) && commitCount == {lane+1} ? commitPackets_{lane}_nextPc : {next_pc})"
                body = body.replace('$past(commit_output_bits_nextPc_layerCapture)', '$past(' + next_pc + ')')
            if name in ('PipelineBackend', 'CsrBackend') and observation_sources:
                observation = observation_sources[backend_dv.name].split('();', 1)[1].rsplit('endmodule', 1)[0]
                observation = observation.replace('DitDahA1Backend.', '')
                observation = re.sub(r'\b_GEN(?:_(\d+))?\b', lambda m: '_DV_GEN' + (f'_{m[1]}' if m[1] else ''), observation)
                files[module + '.sv'] = files[module + '.sv'].replace('endmodule', observation + '\nendmodule', 1)
        if name == 'WfiFrontend':
            fetch_pins = instance_ports(sources[module + '.sv'], 'DitDahA1Fetch')[0][1]
            body = body.replace('FORMAL_FRONT_REQUEST_PC', '(' + fetch_pins['request_bits_pc'] + ')')
            if manifest['parameters'].get('branchPredictorEntries'):
                words = (4 if manifest['parameters']['issueWidth'] >= 2 else 1) if manifest['parameters'].get('iCacheBytes') and not manifest['parameters'].get('enableC') else 1
                queries = frontend_queries(sources[module + '.sv'], words)
                query_body = ''
                if all(t == 'finalTarget' for _, _, t in queries):
                    for lane, (_, taken, _) in enumerate(queries):
                        query_body += f'''  wire query_direction_{lane} = !({lane} < _fetch_output_bits_count) || ({taken} && !_fetch_output_bits_fault) == front_predict_{lane};
  wire query_guard_{lane} = ({lane} < _fetch_output_bits_count) || !{taken};
  always @* begin assert(query_direction_{lane}); assert(query_guard_{lane}); end
'''
                    query_body += f'''  wire query_target = !front_prediction || finalTarget == front_target;
  wire query_count = returnedCount == front_count;
  wire query_selected = retTaken == front_prediction;
  wire query_pc = ({fetch_pins['request_bits_pc']}) == front_request_pc;
  always @* begin assert(query_target); assert(query_count); assert(query_selected); assert(query_pc); end
'''
                else:
                    for lane, (_, taken, target) in enumerate(queries):
                        query_body += f'''  wire query_direction_{lane} = ({taken} && !_fetch_output_bits_fault) == front_predict_{lane};
  wire query_target_{lane} = !front_predict_{lane} || {target} == front_prediction_pc_{lane};
  always @* begin assert(query_direction_{lane}); assert(query_target_{lane}); end
'''
                    query_body += f'''  wire query_count = returnedCount == front_count;
  wire query_selected = ({' || '.join(q[0] for q in queries)}) == front_prediction;
  wire query_pc = ({fetch_pins['request_bits_pc']}) == front_request_pc;
  always @* begin assert(query_count); assert(query_selected); assert(query_pc); end
'''
                body += query_body
            files['DitDahA1Fetch.sv'] = license + frontend_fetch_model(sources['DitDahA1Fetch.sv'], manifest['parameters'])
            files[module + '.sv'], count = re.subn(r'(DitDahA1Fetch\s+\w+\s*\()', r'\1\n.formal_pending(formal_fetch_pending), .formal_pending_count(formal_fetch_pending_count), .formal_count(formal_fetch_count), .formal_pc(formal_fetch_pc),', files[module + '.sv'])
            assert count == 1
        if name == 'WideFetch':
            cache = files['DitDahA1InstructionCache.sv'].replace(');', ', output formal_owned, formal_cancelled, formal_physical_owned, formal_physical_line, output [63:0] formal_address, output [2:0] formal_count\n);', 1)
            bus_owned = 'state == 4 || (state == 6 && !terminal)' if manifest['parameters'].get('enableBurstRefill') else 'state == 4'
            bus_line = '!bypass' if manifest['parameters'].get('enableBurstRefill') else "1'b0"
            files['DitDahA1InstructionCache.sv'] = cache.replace('endmodule', f'assign formal_address = address;\nassign formal_count = count;\nassign formal_owned = state != 0;\nassign formal_cancelled = killed;\nassign formal_physical_owned = {bus_owned};\nassign formal_physical_line = {bus_line};\nendmodule', 1)
            observed, count = re.subn(r'(DitDahA1InstructionCache\s+\w+\s*\()',
                r'\1\n.formal_address(formal_fetch_cache_address), .formal_count(formal_fetch_cache_count), .formal_owned(formal_fetch_cache_owned), .formal_cancelled(formal_fetch_cache_cancelled), .formal_physical_owned(formal_fetch_physical_owned), .formal_physical_line(formal_fetch_physical_line),', files[module + '.sv'])
            assert count == 1
            files[module + '.sv'] = observed
        if unit in ('InstructionCache', 'Frontend', 'DataCache', 'SharedCache') or unit == 'Fetch' and manifest['parameters'].get('iCacheBytes'):
            for filename in files:
                match = re.fullmatch(r'(?:instructions|tags|data|dataTags|dataDirty|sharedData|sharedTags|mem)_\d+x(\d+)\.sv', filename)
                if match:
                    files[filename] = license + header(sources[filename]) + f'\n(* anyseq *) reg [{int(match[1])-1}:0] arbitrary_read;\nassign R0_data = arbitrary_read;\nendmodule\n'
        pmp_instances = instance_ports(sources[module + '.sv'], 'DitDahA1Pmp') if enabled and module + '.sv' in sources else []
        pmp_allowed = pmp_instances[0][1]['allowed'] if len(pmp_instances) == 1 else '_pmp_allowed'
        if pmp_allowed != '_pmp_allowed':
            body = body.replace('_pmp_allowed', pmp_allowed)
        if enabled and unit in ('Fetch', 'Lsu', 'Backend', 'Frontend'):
            files['DitDahA1Pmp.sv'] = license + header(sources['DitDahA1Pmp.sv']) + '\n(* anyseq *) reg permit;\nassign allowed = permit;\nendmodule\n'
            if name == 'SupervisorFetch':
                pattern = r'\.privilege\s*\(([^()]*)\)'
                connections = re.findall(pattern, files[module + '.sv'])
                assert len(connections) == 1, connections
                files[module + '.sv'] = re.sub(pattern, '.privilege(formal_fetch_mode)', files[module + '.sv'])
                body += f'\n  wire [1:0] formal_fetch_mode = ({connections[0]});\n'
                if manifest['parameters'].get('iCacheBytes'):
                    connections = [re.findall(rf'\.{port}\s*\(([^()]*)\)', files[module + '.sv']) for port in
                                   ('upstream_request_valid', 'upstream_request_bits_privileged')]
                    assert all(len(port) == 1 for port in connections), connections
                    request_valid, request_privileged = (port[0] for port in connections)
                else:
                    request_valid, request_privileged = 'memory_request_valid', 'memory_request_bits_privileged'
                body += f'  wire formal_fetch_request_valid = {request_valid};\n  wire formal_fetch_privileged = {request_privileged};\n'
            if name == 'LsuContext':
                if manifest['parameters'].get('enableZicbom'):
                    files['DitDahA1Pmp.sv'] = files['DitDahA1Pmp.sv'].replace('endmodule', '(* anyseq *) reg [2:0] grants;\nassign permissions = grants;\nendmodule')
                for port, width in (('privilege', 2), ('executeRead', 1)):
                    observed = files[module + '.sv']
                    connection = instance_ports(observed, 'DitDahA1Pmp')[0][1][port]
                    files[module + '.sv'], count = re.subn(rf'\.{port}\s*\(' + re.escape(connection) + r'\)', f'.{port}(formal_context_pmp_{port})', observed)
                    assert count == 1
                    files[module + '.sv'], count = re.subn(r'(?=  DitDahA1Pmp\s+\w+\s*\()', f'  wire [{width-1}:0] formal_context_pmp_{port} = {connection};\n', files[module + '.sv'])
                    assert count == 1
            elif unit == 'Lsu':
                for port, width, expected in (('address', 64, 'input_bits_address'), ('size', 3, 'input_bits_memorySize'),
                                              ('write', 1, 'input_bits_store'), ('fetch', 1, "1'b0"),
                                              ('atomic', 1, 'input_bits_atomic && input_bits_load && input_bits_store'), ('privilege', 2, 'privilege'),
                                              *((('state_config', 8 * manifest['parameters']['pmpEntries'], 'pmp_config'), ('state_address', (manifest['parameters']['physicalAddressBits'] - 2) * manifest['parameters']['pmpEntries'], 'pmp_address')) if name == 'LsuFragments' else ())):
                    observed = files[module + '.sv']
                    instances = instance_ports(observed, 'DitDahA1Pmp')
                    assert len(instances) == 1, (port, instances)
                    connection = instances[0][1][port]
                    pattern = rf'\.{port}\s*\(' + re.escape(connection) + r'\)'
                    files[module + '.sv'] = re.sub(pattern, f'.{port}(formal_pmp_{port})', observed)
                    checking = 'input_valid && input_ready'
                    if manifest['parameters'].get('virtualAddressBits') in (39, 48):
                        checking = 'translation_response_valid && translation_response_ready'
                        expected = {'address': 'translation_response_bits_address', 'size': 'word_size', 'write': 'word_store', 'fetch': "1'b0", 'atomic': 'word_atomic && word_load && word_store', 'privilege': 'word_privilege'}[port]
                    if manifest['parameters'].get('dCacheBytes') and manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
                        expected = {'address': 'word_probe_address', 'size': 'word_probe_size'}.get(port, expected)
                    if name == 'LsuFragments':
                        checking = 'f_check'
                        expected = {'address': 'f_current', 'size': 'f_child', 'write': 'f_store', 'fetch': "1'b0", 'atomic': "1'b0", 'privilege': 'f_mode', 'state_config': 'pmp_config', 'state_address': 'pmp_address'}[port]
                    body += f'\n  wire [{width-1}:0] formal_pmp_{port} = {connection};\n  always @* if (!reset && {checking}) assert(formal_pmp_{port} == ({expected}));\n'
        if enabled and unit == 'Translation':
            files['DitDahA1Pmp.sv'] = license + header(sources['DitDahA1Pmp.sv']) + '\n(* anyseq *) reg permit;\nassign allowed = permit;\nendmodule\n'
            for port, width, expected in (('address', 64, 'walk_address'), ('size', 3, "3'd3"), ('write', 1, "1'b0"),
                                          ('fetch', 1, "1'b0"), ('atomic', 1, "1'b0"), ('privilege', 2, "2'd1"),
                                          *([('executeRead', 1, "1'b0")] + ([('management', 1, "1'b0")] if manifest['parameters'].get('enableZicbom') else []) if name == 'HypervisorTranslation' else [])):
                pattern = rf'\.{port}\s*\(([^()]*)\)'
                connections = re.findall(pattern, files[module + '.sv'])
                assert len(connections) == 1, (port, connections)
                files[module + '.sv'] = re.sub(pattern, f'.{port}(formal_pmp_{port})', files[module + '.sv'])
                declaration = f'\n  wire [{width-1}:0] formal_pmp_{port} = {connections[0]};\n'
                if name == 'HypervisorTranslation':
                    files[module + '.sv'] = files[module + '.sv'].replace('  DitDahA1Pmp ', declaration + '  DitDahA1Pmp ', 1)
                else:
                    body += declaration
                body += f'  always @(posedge clock) if (!reset && memory_request_valid && !offered) assert($past(formal_pmp_{port} == ({expected})));\n'
        if unit == 'ReadQueue':
            for slot, suffix in enumerate(read_suffixes):
                update = re.search(r'\bdata' + suffix + r' <=\s*([^;]+);', files[module + '.sv'])
                assert update and 'shifted' in update[1]
                body = body.replace(f'READ_QUEUE_DATA_{slot}', update[1])
                files[module + '.sv'] = files[module + '.sv'].replace(update[0], f'data{suffix} <= rq_word_{slot};', 1)
                candidates = [name for name, expression in re.findall(r'wire\s+(\w+)\s*=\s*([^;]+);', sources[module + '.sv'])
                              if re.match(rf'~request_write{suffix}\s*&\s*~request_atomic{suffix}\s*&', expression)
                              and f'request_address{suffix} ' in expression]
                assert len(candidates) == 1, 'Ambiguous read authorization driver'
                body += f'\n  wire rq_dut_permission_{slot} = {candidates[0]};\n'
        if unit in ('Core', 'PlatformMemory', 'DebugModule', 'Backend', 'Frontend', 'Gpr', 'MulDiv', 'Fpu', 'Csr', 'MemoryArbiter', 'ReadQueue', 'MemoryFabric', 'Memory', 'Axi', 'InstructionCache', 'DataCache', 'Coherence', 'SharedCache', 'Lsu', 'LocalInterrupts', 'Translation') or (enabled and unit not in ('Decode', 'Execute')) or unit == 'Fetch' and manifest['parameters'].get('iCacheBytes'):
            if unit == 'Backend':
                dual = manifest['parameters'].get('loadQueueEntries', 1) == 2
                if name == 'InterruptBackend' and dual:
                    ownership = pipeline_case(sources[module + '.sv'], manifest['parameters'])[1]
                    body += '\n'.join(line for line in ownership.splitlines() if line.startswith('  always @(posedge clock) if (!reset && backend_memory_owned != 0) assert(')) + '\n'
                    body += ''.join(re.findall(r'  always @\(posedge clock\) if \(!reset && (?:backend_memory_owned != 0|(?:result|memory|extra|commit)Count != 0 && \([^\n]+_store\))\) begin\n.*?\n  end\n', ownership, re.S))
                owned = '{1\'b0, contexts != 0} + {1\'b0, contexts_0 != 0}' if dual else 'state != 0'
                files['DitDahA1Lsu.sv'] = files['DitDahA1Lsu.sv'].replace(');', ', output [1:0] formal_owned);' if dual else ', output formal_owned);', 1).replace('endmodule', f'assign formal_owned = {owned};\nendmodule', 1)
                if dual:
                    fields = dict(instruction_pc=64, instruction_tag=8, instruction_instruction=32,
                                  instruction_length=3, nextPc=64,
                                  load=1, store=1, atomic=1, csrWrite=1, mret=1, sret=1,
                                  wfi=1, fenceI=1, sfenceVma=1, instruction_predictedTaken=1)
                    metadata = lambda prefix: '{' + ', '.join(prefix + field for field in fields) + '}'
                    metadata_bits = sum(fields.values())
                    files['DitDahA1Lsu.sv'] = files['DitDahA1Lsu.sv'].replace(');', f', output [{metadata_bits-1}:0] formal_second);', 1).replace(
                        'endmodule', f'assign formal_second = head ? {metadata("packet_")} : {metadata("packets_")};\nendmodule', 1)
                    files[module + '.sv'], connected = re.subn(r'(DitDahA1Lsu\s+\w+\s*\()', r'\1\n.formal_second(backend_lsu_second),', files[module + '.sv'])
                    assert connected == 1
                    metadata_lane = lambda lane: '{' + ', '.join((f'extraPackets_{lane}_{field}' if re.search(rf'\bextraPackets_{lane}_{field}\b', files[module + '.sv']) else f"{bits}'h0") for field, bits in fields.items()) + '}'
                    extra_meta = metadata_lane(0)
                    if re.search(r'\bextraLane1Mem\b', files[module + '.sv']):
                        extra_meta = f'(extraLane1Mem ? {metadata_lane(1)} : {extra_meta})'
                    if re.search(r'\bextraLane2Mem\b', files[module + '.sv']):
                        extra_meta = f'(extraLane2Mem ? {metadata_lane(2)} : {extra_meta})'
                    body += f'''  wire [{metadata_bits-1}:0] backend_lsu_second;
  always @(posedge clock) if (!reset && memoryPending && extraPending)
    assert(backend_lsu_second == {extra_meta});
'''
                    has_m1_queue = bool(re.search(r'\breg\s+m1Queued\s*;', files['DitDahA1Lsu.sv']))
                    lsu_ctx_checks = ('''
    if (m1Queued) assert(!splitting && (qSlot ? contexts_0 : contexts) == 1 && (state == 0 || qSlot != owner));
    if (contexts == 1 || contexts_0 == 1) assert(state != 0 || m1Queued);
    if (!m1Queued) assert(!(contexts == 1 && contexts_0 == 1));''' if has_m1_queue else '''
    if (contexts == 1 || contexts_0 == 1) assert(state != 0);
    assert(!(contexts == 1 && contexts_0 == 1));''')
                    files['DitDahA1Lsu.sv'] = files['DitDahA1Lsu.sv'].replace('endmodule', f'''
  always @(posedge clock) if (!reset) begin
    if (state != 0) assert(owner ? contexts_0 == 1 : contexts == 1);{lsu_ctx_checks}
    if (head != tail) assert(head ? contexts_0 != 0 && contexts == 0 : contexts != 0 && contexts_0 == 0);
    else assert((contexts == 0) == (contexts_0 == 0));
    if (contexts != 0 || contexts_0 != 0) assert(head ? contexts_0 != 0 : contexts != 0);
  end
endmodule''', 1)
                    if manifest['parameters'].get('enableMisaligned'):
                        files['DitDahA1Lsu.sv'] = files['DitDahA1Lsu.sv'].replace('if (state != 0) assert(owner ? contexts_0 == 1 : contexts == 1);', '''if (state != 0) begin
      if (splitting && state == 2) assert((owner ? contexts_0 : contexts) == 2);
      else if (splitting && state == 3) assert((owner ? contexts_0 : contexts) == 1 || (owner ? contexts_0 : contexts) == 3);
      else assert((owner ? contexts_0 : contexts) == 1);
    end
    if (!splitting) assert(offset == 0);
    if (splitting) assert(owner == head && ((owner ? contexts : contexts_0) == 0));
    if (splitting) assert(((owner ? contexts_0 : contexts) == 2) == (state == 2));''')
                    lsu_out_ready = 'lsu_output_ready' if re.search(r'\bwire\s+lsu_output_ready\b', files[module + '.sv']) else '(' + instance_ports(files[module + '.sv'], 'DitDahA1Lsu')[0][1]['output_ready'] + ')'
                    mem_w = manifest['parameters'].get('issueWidth', 1)
                    mem_store_ok = ' || '.join(f'(memoryCount > {lane} && memoryPackets_{lane}_store && !memoryPackets_{lane}_instruction_fault)' for lane in range(mem_w)) if mem_w > 1 else 'memoryPackets_0_store && !memoryPackets_0_instruction_fault'
                    extra_store_ok = ' || '.join(f'(extraCount > {lane} && extraPackets_{lane}_store && !extraPackets_{lane}_instruction_fault)' for lane in range(mem_w)) if mem_w > 1 else 'extraPackets_0_store && !extraPackets_0_instruction_fault'
                    atomic_owner = name == 'PipelineBackend' and manifest['parameters'].get('enableA', True)
                    if manifest['parameters'].get('enableMisaligned') or atomic_owner:
                        ord_terms = ['input_bits_store', '!input_bits_instruction_fault']
                        if re.search(r'\binput_bits_atomic\b', files['DitDahA1Lsu.sv']): ord_terms.append('!input_bits_atomic')
                        if re.search(r'\binputBlock\b', files['DitDahA1Lsu.sv']): ord_terms.append('!inputBlock')
                        split_m = re.search(r'~input_bits_instruction_fault\s*&\s*misaligned\s*&\s*~(\w+)', files['DitDahA1Lsu.sv'])
                        split_wire = split_m[1] if split_m else ('inputSplit' if re.search(r'\binputSplit\b', files['DitDahA1Lsu.sv']) else None)
                        if split_wire: ord_terms.append(f'!{split_wire}')
                        has_atomic_in = bool(re.search(r'\binput_bits_atomic\b', files['DitDahA1Lsu.sv']))
                        atomic_in_expr = 'input_bits_atomic && !input_bits_instruction_fault' if has_atomic_in else "1'b0"
                        store_in_expr = '(input_bits_store || input_bits_atomic) && !input_bits_instruction_fault' if atomic_owner and has_atomic_in else 'input_bits_store && !input_bits_instruction_fault'
                        mem_ok_expr = f'(({mem_store_ok}) || (memoryPackets_0_atomic && !memoryPackets_0_instruction_fault))' if atomic_owner else f'({mem_store_ok})'
                        extra_ok_expr = f'(({extra_store_ok}) || (extraPackets_0_atomic && !extraPackets_0_instruction_fault))' if atomic_owner else f'({extra_store_ok})'
                        files['DitDahA1Lsu.sv'] = files['DitDahA1Lsu.sv'].replace(');', ', output formal_cancel_seen, formal_store, formal_store_ord, formal_atomic);', 1).replace('endmodule', f'assign formal_cancel_seen = cancel;\nassign formal_store = {store_in_expr};\nassign formal_store_ord = {" && ".join(ord_terms)};\nassign formal_atomic = {atomic_in_expr};\nendmodule', 1)
                        files[module + '.sv'] = re.sub(r'(DitDahA1Lsu\s+\w+\s*\()', r'\1\n.formal_cancel_seen(backend_cancel_seen), .formal_store(backend_store_input), .formal_store_ord(backend_store_ord), .formal_atomic(backend_atomic_input),', files[module + '.sv'])
                        body += f'''  wire backend_cancel_seen, backend_store_input, backend_store_ord, backend_atomic_input;
  reg backend_store_owned = 0, backend_store_second = 0, backend_atomic_owned = 0;
  always @(posedge clock) if (reset) begin
    backend_store_owned <= 0;
    backend_store_second <= 0;
    backend_atomic_owned <= 0;
  end else begin
    if (backend_store_owned) begin
      assert((memoryPending && {mem_ok_expr}) || (!memoryPending && extraPending && {extra_ok_expr}));
      if (memoryPending && !_lsu_output_valid) assert(!backend_cancel_seen);
    end
    if (backend_store_second) begin
      assert(memoryPending && extraPending && {extra_ok_expr});
      assert(backend_memory_owned == 2);
    end
    {("if (memoryPending && memoryPackets_0_atomic && !memoryPackets_0_instruction_fault) assert(backend_atomic_owned);" if atomic_owner else "")}
    if (backend_atomic_owned) begin
      assert(memoryPending && memoryPackets_0_atomic && !memoryPackets_0_instruction_fault);
      assert(backend_memory_owned == 1 && !(lsu_input_valid && _lsu_input_ready));
      if (!_lsu_output_valid) assert(!backend_cancel_seen);
    end
    case ({{lsu_input_valid && _lsu_input_ready, _lsu_output_valid && {lsu_out_ready}}})
      2'b01: begin
        backend_store_owned <= backend_store_second;
        backend_store_second <= 0;
        backend_atomic_owned <= 0;
      end
      2'b10: begin
        if (backend_atomic_input) assert(backend_memory_owned == 0);
        else if (backend_store_input && !backend_store_ord) assert(backend_memory_owned == 0);
        if (backend_memory_owned == 0) begin
          backend_store_owned <= backend_store_input;
          backend_atomic_owned <= backend_atomic_input;
        end else begin
          backend_store_second <= backend_store_input;
        end
      end
      2'b11: begin
        if (backend_atomic_input) assert(backend_memory_owned == 0);
        else if (backend_store_input && !backend_store_ord) assert(backend_memory_owned == 0);
        if (backend_memory_owned == 1) begin
          backend_store_owned <= backend_store_input;
          backend_store_second <= 0;
          backend_atomic_owned <= backend_atomic_input;
        end else begin
          backend_store_owned <= backend_store_second;
          backend_store_second <= backend_store_input;
          backend_atomic_owned <= 0;
        end
      end
    endcase
  end
'''
                else:
                    lsu_out_ready = 'lsu_output_ready' if re.search(r'\bwire\s+lsu_output_ready\b', files[module + '.sv']) else '(' + instance_ports(files[module + '.sv'], 'DitDahA1Lsu')[0][1]['output_ready'] + ')'
                files[module + '.sv'], connected = re.subn(r'(DitDahA1Lsu\s+\w+\s*\()', r'\1\n.formal_owned(backend_lsu_owned),', files[module + '.sv'])
                assert connected == 1
                body += (f'''
  wire [1:0] backend_lsu_owned;
  reg [1:0] backend_memory_owned = 0;
  always @(posedge clock) begin
    if (reset) backend_memory_owned <= 0;
    else begin
      case ({{lsu_input_valid && _lsu_input_ready, _lsu_output_valid && {lsu_out_ready}}})
        2'b10: backend_memory_owned <= backend_memory_owned + 1;
        2'b01: backend_memory_owned <= backend_memory_owned - 1;
      endcase
      assert(backend_memory_owned <= 2 && backend_lsu_owned == backend_memory_owned);
      assert(backend_memory_owned == {{1'b0, memoryPending}} + {{1'b0, extraPending}});
      if (data_request_valid) assert(backend_memory_owned != 0 || (lsu_input_valid && _lsu_input_ready));
      if (data_response_ready || _lsu_output_valid) assert(backend_memory_owned != 0);
    end
  end
''' if dual else f'''
  wire backend_lsu_owned;
  reg backend_memory_owned = 0;
  always @(posedge clock) begin
    if (reset) backend_memory_owned <= 0;
    else begin
      if (lsu_input_valid && _lsu_input_ready) begin assert(!backend_memory_owned); backend_memory_owned <= 1; end
      if (_lsu_output_valid && {lsu_out_ready}) begin assert(backend_memory_owned); backend_memory_owned <= 0; end
      assert(memoryPending == backend_memory_owned && backend_lsu_owned == backend_memory_owned);
      if (data_request_valid || data_response_ready || _lsu_output_valid) assert(backend_memory_owned);
    end
  end
''')
                if manifest['parameters'].get('enableM', True):
                    is_div_expr = 'input_bits_decoded_functionCode[2]' if manifest['parameters'].get('enableC') else 'input_bits_decoded_instruction_instruction[14]'
                    md_resource = f'''
  reg pending, valid;
  reg [63:0] data;
  (* anyseq *) reg finish;
  (* anyseq *) reg [63:0] result;
  assign input_ready = !pending || (output_valid && output_ready);
  assign output_valid = valid;
  assign output_bits = data;
  always @(posedge clock) begin
    if (reset) begin pending <= 0; valid <= 0; end
    else begin
      if (output_valid && output_ready) begin pending <= 0; valid <= 0; end
      if (pending && !valid && finish) begin valid <= 1; data <= result; end
      if (input_valid && input_ready) begin
        pending <= 1;
        valid <= !({is_div_expr});
        if (!({is_div_expr})) data <= result;
      end
    end
  end
'''
                    files['DitDahA1MulDiv.sv'] = license + header(sources['DitDahA1MulDiv.sv']) + md_resource + 'endmodule\n'
                if manifest['parameters'].get('floatingPointBits'):
                    resource = RESOURCE.replace('[63:0]', '[68:0]').replace('assign output_bits = data;', 'assign output_bits_value=data[63:0]; assign output_bits_flags=data[68:64];')
                    resource = resource.replace('if (input_valid && input_ready) pending <= 1;', 'if(input_valid && input_ready)begin pending<=1;if(finish)begin valid<=1;data<=result;end end')
                    files['DitDahA1Fpu.sv'] = license + header('module DitDahA1Fpu'+sources['DitDahA1Fpu.sv'].split('module DitDahA1Fpu', 1)[1]) + resource + 'endmodule\n'
                    for width in (16, 32, 64):
                        files.pop(f'DitDahA1Float{width}.sv', None)
            if name == 'InterruptBackend':
                observed = files[module + '.sv']
                writes = [f'we_{lane}' for lane in range(manifest['parameters']['issueWidth'])]
                for port in ('trapPc', 'trapCause', 'trapValue', 'write', *writes):
                    pattern = rf'\.{port}\s*\((.*?)\)(?=\s*,|\s*\n\s*\);)'
                    connections = re.findall(pattern, observed, re.S)
                    assert len(connections) == 1, (port, connections)
                    observed = re.sub(pattern, f'.{port}(formal_{port})', observed, flags=re.S)
                    body += f'\n  wire {"[63:0] " if port.startswith("trap") else ""}formal_{port} = {connections[0]};\n'
                body += '  wire formal_we = ' + ' | '.join('formal_' + name for name in writes) + ';\n'
                files[module + '.sv'] = observed
            if unit == 'Fpu':
                prefix, suffix = files[module + '.sv'].rsplit('endmodule', 1)
                files[module + '.sv'] = prefix + body + '\nendmodule' + suffix
            else:
                files[module + '.sv'] = files[module + '.sv'].replace('endmodule', body + '\nendmodule', 1)
            top = module
        elif name in ('RvfiExecute', 'ZktControl'):
            top = 'formal_rvfi_execute' if name == 'RvfiExecute' else 'formal_zkt_control'
            files.update({n: sources[n] for n in ('DitDahA1Decode.sv', 'DitDahA1Issue.sv')})
            if name == 'RvfiExecute':
                files.update(rvfi_sources)
            files['wrapper.sv'] = license + body
        else:
            top = 'formal_top'
            extra = ''
            dut_bind = '.*'
            if name == 'BitManipExecute' and 'input_bits_decoded_exCtrl' in files[module + '.sv'] and 'DitDahA1Decode.sv' in sources:
                files['DitDahA1Decode.sv'] = sources['DitDahA1Decode.sv']
                dec_hdr = header(sources['DitDahA1Decode.sv'])
                dec_conns = []
                for m_p in re.finditer(r'(input|output)\s+(?:\[[^\]]+\]\s+)?(\w+)', dec_hdr):
                    d, p = m_p.group(1), m_p.group(2)
                    if d == 'input':
                        val = ("1'b1" if p in ('input_valid', 'output_ready') else
                               "{input_bits_decoded_instruction_instruction[31:2], 2'b11}" if p == 'input_bits_instruction' else
                               "3'd4" if p == 'input_bits_length' else "'0")
                        dec_conns.append(f'.{p}({val})')
                    elif p == 'output_bits_exCtrl':
                        dec_conns.append('.output_bits_exCtrl(bm_dec_exCtrl)')
                extra = f'  wire [28:0] bm_dec_exCtrl;\n  DitDahA1Decode bm_dec ({", ".join(dec_conns)});\n'
                dut_bind = '.input_bits_decoded_exCtrl(bm_dec_exCtrl), .*'
            files['wrapper.sv'] = license + header(files[module + '.sv']).replace(module, top, 1) + f'\n  {module} dut ({dut_bind});\n' + extra + body + 'endmodule\n'
        if unit == 'Gpr':
            before = re.search(r'assign rdata1_0\s*=[^;]+;', sources[module + '.sv']).group()
            after = "assign rdata1_0 = 64'h0;"
        if name == 'Backend' and enabled:
            before = re.search(r"_commit_output_bits_csrWrite\s*&\s*\([^()]*12'h3F0\)", sources[module + '.sv']).group()
            after = "1'h0"
        elif name == 'Backend':
            before = re.search(r'wire\s+(?:available|_\$\d+)\s*=\s*\(~(?:issuedValid|issuedCount)[^;]*& ~executePending[^;]*;', sources[module + '.sv']).group()
            after = before.replace(' & ~executePending', '')
            assert before != after
        if name == 'PmpDecode':
            m = re.search(r"wire\s+(\w+)\s*=\s*(?:state_config\[3\]\s*&\s*)?\(&?\(state_address\[\d+:0\]\)\)|wire\s+(\w+)\s*=\s*&\(state_address\[\d+:0\]\);", sources[module + '.sv'])
            if m is not None:
                wire = m.group(1) or m.group(2)
                before = m.group()
                after = f"wire {wire} = 1'h0;"
            else:
                m2 = re.search(r"wire\s+startInside\s*=\s*[^;]+;", sources[module + '.sv'])
                assert m2 is not None, 'Missing entry-0 startInside expression in DitDahA1Pmp.sv'
                before = m2.group()
                after = "wire startInside = 1'h0;"
        if name in ('Fetch', 'WideFetch') and manifest['parameters'].get('iCacheBytes'):
            assignments = re.findall(r'(?:assign|wire)\s+output_valid(?:_\d+)?\s*=\s*[^;]+;', sources[module + '.sv'])
            matches = [assignment for assignment in assignments if '~flush' in assignment or '~cancel' in assignment or '~discard' in assignment]
            assert len(matches) == 1, matches
            before = matches[0]
            after = before.replace('~flush', "1'h1").replace('~cancel', "1'h1").replace('~discard', "1'h1")
            assert before != after, before
        if unit == 'InstructionCache' and not manifest['parameters'].get('enableBurstRefill'):
            before = re.search(r': ~\w+ \| abort \| responseFault \| bypass \| ~complete', sources[module + '.sv']).group()
            after = before.replace(' | abort', '')
        checks = [('prove', before, after), ('cover', before, after), ('mutation', before, after)]
        if name == 'TranslationCore':
            turn_m = re.search(r'next <= ~selected;', sources[module+'.sv'])
            ports, _ = instance_ports(sources[module+'.sv'], 'DitDahA1Translation')[0]
            reply = re.search(r'\.memory_response_valid\s*\([^()]+\)', ports).group()
            assert '& translated' in reply, 'Ineffective translation reply mutation'
            if turn_m is not None:
                turn = turn_m.group()
                checks.append(('mutation-turn', turn, turn.replace('~selected', 'selected')))
            else:
                pri = re.search(r'wire\s+(?:selected|translating)\s*=\s*held \? owner : [^;]+;', sources[module+'.sv']).group()
                checks.append(('mutation-turn', pri, pri.split(':', 1)[0] + ": 1'h0;"))
            checks.append(('mutation-reply', reply, reply.replace('& translated', '& ~translated')))
        if unit == 'PlatformMemory' and json.loads((rtl / 'manifest.json').read_text())['parameters']['ENABLE_A']:
            old = "              !(axi_ar_valid && axi_ar_ready && axi_ar_bits_lock &&\n                axi_ar_bits_id == ID_BITS'(id)) &&\n"
            checks += [('mutation-reservation', old, ''),
                       ('mutation-byte-mask', "(write_strobe & 8'(((32'd1 << (1 << size[id]))-1) << address[id][2:0])) != 0", "1'b1"),
                       ('mutation-peer', 'if (axi_ar_valid && axi_ar_ready && axi_ar_bits_lock) begin', "if (axi_ar_valid && axi_ar_ready && axi_ar_bits_lock) begin valid <= '0;"),
                       ('mutation-invalidation', 'if (write_effect && write_ram && axi_ar_valid && axi_ar_ready && axi_ar_bits_lock &&', "if (1'b0 && write_effect && write_ram && axi_ar_valid && axi_ar_ready && axi_ar_bits_lock &&"),
                       ('mutation-resurrection', 'if (write_fire && write_exclusive &&\n', 'if (axi_r_valid && axi_r_ready && read_exclusive) valid[read_id] <= 1;\n        if (write_fire && write_exclusive &&\n')]
        if name == 'LsuFragments':
            original = sources[module + '.sv']
            tval = re.search(r'packet_instruction_tval <= splitting \?[^;]+;', original).group()
            data = re.search(r'assign memory_request_bits_data\s*=[^;]+;', original).group()
            mask = re.search(r'assign memory_request_bits_mask\s*=[^;]+;', original).group()
            out_valid = re.search(r'assign output_valid\s*=\s*([^;]+);', original)
            assert out_valid is not None
            checks += [('mutation-offset', 'offset <= nextOffset[2:0];', 'offset <= offset;'),
                       ('mutation-mask', mask, "assign memory_request_bits_mask = 8'hff;"),
                       ('mutation-shift', data, 'assign memory_request_bits_data = packet_storeData;'),
                       ('mutation-assembly', 'packet_value | value[63:0]', 'value[63:0]'),
                       ('mutation-tval', tval, 'packet_instruction_tval <= packet_address;'),
                       ('mutation-parent', out_valid.group(0), f'assign output_valid = ({out_valid.group(1)}) | (splitting && state == 2);')]
            if not manifest['parameters'].get('enableA', True):
                checks.append(('mutation-sc-disabled', "assign memory_request_bits_scEligible = 1'h0;", "assign memory_request_bits_scEligible = 1'h1;"))
            if manifest['parameters'].get('loadQueueEntries', 1) == 2:
                cancellation = re.search(r'wire\s+cancelled\s*=[^;]+;', original).group()
                checks.append(('mutation-cancel', cancellation, cancellation.replace('=', "= 1'h0 &", 1)))
                killed = re.search(r'killed <=[^;]+cancel[^;]+;', original).group()
                checks.append(('mutation-killed', killed, "killed <= 1'h0;"))
            if enabled:
                denial = next(d for d in re.findall(r'wire\s+\w+\s*=[^;]+;', original) if f'~{pmp_allowed}' in d)
                checks.append(('mutation-permission', denial, denial.replace(f'~{pmp_allowed}', "1'h0")))
                for port, wrong in (('address', 'output_bits_address'), ('size', 'output_bits_memorySize'), ('privilege', 'privilege'), ('write', "1'b0"), ('state_config', '0'), ('state_address', '0')):
                    assignment = re.search(r'wire\s+\[[^]]+\]\s+formal_pmp_' + port + r'\s*=[^;]+;', files[module + '.sv']).group()
                    checks.append(('mutation-pmp-' + port, assignment, assignment.split('=')[0] + '= ' + wrong + ';'))
        if name == 'RvfiExecute':
            checks = [(mode + '-' + insn, before, after) if mode != 'mutation-decode' else
                      (mode + '-' + insn, 'assign output_bits_operation =', "assign output_bits_operation = 5'h0 &", 'DitDahA1Decode.sv')
                      for insn in rvfi_models for mode in ('prove', 'cover', 'mutation-value', 'mutation-decode')]
        if name == 'CsrBackend':
            avail_m = re.search(r'wire\s+available\s*=[^;]+;', sources[module + '.sv'])
            if avail_m:
                available = avail_m.group()
                released, count = re.subn(r'&\s*~\(issued(?:Valid|Count)[^;]*\|\s*commitCsr\)', '', available)
                assert count == 1, 'Missing CSR issue exclusion driver'
            else:
                available = re.search(r'wire\s+csrBlocked\s*=[^;]+;', sources[module + '.sv']).group()
                released = "wire csrBlocked = 1'h0;"
            prepared = re.search(r'assign output_bits_csrData\s*=[^;]+;', sources['DitDahA1Execute.sv']).group()
            returned = re.search(r'assign output_bits_value\s*=[^;]+;', sources['DitDahA1Commit.sv']).group()
            flipped = lambda driver: driver.replace('=', "= 64'h1 ^ (", 1)[:-1] + ');'
            checks = [(mode, prepared, flipped(prepared), 'DitDahA1Execute.sv') for mode in ('prove', *(f'cover-{n}' for n in range(body.count('cover('))), 'mutation')]
            checks += [('mutation-value', returned, flipped(returned), 'DitDahA1Commit.sv'),
                       ('mutation-hold', available, released)]
        if name == 'CounterCsr':
            checks = [('prove', before, after), *((f'cover-{n}', before, after) for n in range(body.count('cover('))), ('mutation', before, after)]
            if manifest['parameters']['hpmCounters']:
                pending = re.search(r'overflowPending <=\s*\([^;]+;', sources[module+'.sv']).group()
                checks.append(('mutation-pending', pending, pending.replace('| overflowRequest', "| 1'h0")))
            if manifest['parameters'].get('enableSstc'):
                if 'timeValue >= stimecmp' in sources[module + '.sv']:
                    checks.append(('mutation-timer', 'timeValue >= stimecmp', '$signed(timeValue) >= $signed(stimecmp)'))
                else:
                    tm = re.search(r'stce \? ~_\w+ : softwarePending\[1\]', sources[module + '.sv']).group()
                    checks.append(('mutation-timer', tm, 'stce ? ($signed(timeValue) >= $signed(stimecmp)) : softwarePending[1]'))
            if manifest['parameters'].get('enableHypervisorMode'):
                checks.append(('mutation-time-delta', 'wire [63:0] guestTime = timeValue + htimedelta;', 'wire [63:0] guestTime = timeValue;'))
                perm_match = re.search(r'wire\s+(hypervisorAllowed(?:_\d+)?)\s*=\s*~virtual\w*\s*\|[^;]+;', sources[module+'.sv'])
                assert perm_match is not None, 'Missing hypervisorAllowed expression in DitDahA1Csr.sv'
                checks.append(('mutation-counter-access', perm_match.group(), f"wire {perm_match.group(1)} = 1'b1;"))
                if manifest['parameters']['hpmCounters']:
                    filtering = re.findall(r'\breg\s+\[4:0\]\s+(filters(?:_\d+)?)\s*;', sources[module+'.sv'])[0]
                    selected = re.findall(r'\(\w+\s*\?\s*' + filtering + r'\[1\]\s*:\s*' + filtering + r'\[0\]\)', sources[module+'.sv'])
                    assert len(selected) == 1
                    checks.append(('mutation-filter-vs', selected[0], selected[0].replace('[1]', '[3]', 1)))
                if manifest['parameters'].get('enableSstc'):
                    if 'guestTime >= vstimecmp' in sources[module + '.sv']:
                        checks.append(('mutation-virtual-timer', 'guestTime >= vstimecmp', 'timeValue >= vstimecmp'))
                    else:
                        vt_match = re.search(r'wire\s+virtualTimer\s*=\s*[^;]+;', sources[module + '.sv'])
                        assert vt_match is not None, 'Missing virtualTimer expression in DitDahA1Csr.sv'
                        checks.append(('mutation-virtual-timer', vt_match.group(), 'wire virtualTimer = guestTimerEnabled & (timeValue >= vstimecmp);'))
        if name == 'CounterBackend':
            checks = [('prove', before, after), *((f'cover-{n}', before, after) for n in range(body.count('cover('))), ('mutation', before, after)]
        if name == 'HypervisorBackend':
            checks = [*((mode, before, after) for mode in hypervisor_backend_modes(manifest['parameters'])), *((f'cover-{n}', before, after) for n in range(body.count('cover('))), ('mutation', before, after)]
            driver = re.search(r'assign invalidateTranslation\s*=[^;]+;', files[module+'.sv']).group()
            fence = instance_ports(sources[module+'.sv'], 'DitDahA1Commit')[0][1]['output_bits_sfenceVma']
            changed, count = re.subn(r'\|\s*'+re.escape(fence)+r'\b', "| 1'h0", driver)
            assert count==1
            checks.append(('mutation-fence', driver, changed))
            csr = instance_ports(sources[module+'.sv'], 'DitDahA1Csr')[0][1]
            for pin, value in [('privilege', csr['dataPrivilege']), ('virtualMode', csr['dataVirtualMode']), *([('pointerMask', csr['pointerMask'])] if manifest['parameters'].get('enableSsnpm') else [])]:
                driver = re.search(r'wire\s+\[[^]]+\]\s+hb_lsu_'+pin+r'=[^;]+;', files[module+'.sv']).group()
                checks.append(('mutation-guest-'+pin, driver, driver.split('=')[0]+'='+value+';'))
        if name == 'HypervisorCsr':
            checks = [('prove', before, after), *((f'cover-{n}', before, after) for n in range(body.count('cover('))), ('mutation', before, after)]
            original = sources[module+'.sv']
            returned = re.search(r'assign returnPc = [^;]+;', original).group()
            cause = re.search(r'vscause <= trapCause\[63\] \?[^;]+;', original).group()
            checks += [('mutation-return', returned, 'assign returnPc = mepc;'),
                       ('mutation-guest-cause', cause, 'vscause <= trapCause;'),
                       ('mutation-guest-bank', 'vstval <= trapValue;', "vstval <= 64'h0;"),
                       ('mutation-guest-address', 'htval <= guestPageFault ? trapGuestValue : 62\'h0;', "htval <= 62'h0;"),
                       ('mutation-implicit', 'htinst <= guestPageFault & trapImplicitRead;', "htinst <= 1'h0;"),
                       ('mutation-data-virtual', re.search(r'assign dataVirtualMode\s*=\s*[^;]+;', original).group(), 'assign dataVirtualMode = virtualMode;')]

        if origin_contract:
            output = 'downstream_request' if unit == 'MemoryArbiter' else 'memory_request'
            driver = re.search(rf'assign {output}_bits_debug\s*=\s*[^;]+;', sources[module + '.sv']).group()
            mutated = driver.replace('debugOrigin', 'debugMode') if unit in ('Fetch', 'Lsu') else driver.replace('=', "= 1'h1 ^", 1)
            assert mutated != driver
            checks.append(('mutation-origin', driver, mutated))
        if name == 'LsuContext':
            checks[:2] = [('prove', before, after), *((f'cover-{n}', before, after) for n in range(body.count('cover(')))]
            original = files[module + '.sv']
            capture = re.search(r'\b\w+ <= privilege;', original).group()
            checks += [('mutation-privilege', capture, capture.split('<=')[0] + "<= 2'h3;"),
                       ('mutation-execute', 'assign translation_request_bits_executeRead =', "assign translation_request_bits_executeRead = 1'h0 &")]
            if enabled:
                driver = re.search(r'wire\s+\[0:0\]\s+formal_context_pmp_executeRead\s*=[^;]+;', original).group()
                checks.append(('mutation-pmp-execute', driver, "wire [0:0] formal_context_pmp_executeRead = 1'h0;"))
        if name == 'DebugCsr':
            entry_pc = re.search(r'dpc <= \{debug_pc\[[^;]+;', sources[module + '.sv']).group()
            checks.append(('mutation-pc', entry_pc, "dpc <= 64'h0;"))
            if manifest['parameters'].get('debugBase') is not None:
                checks.append(('mutation-scratch', 'dscratch1 <= writeData;', "dscratch1 <= 64'h0;"))
            misa = Model(manifest['parameters'], {}, {}).csrs[0x301]
            literal = re.search(rf"\?\s*64'h{misa:x}\b", sources[module + '.sv'], re.I).group()
            checks.append(('mutation-isa', literal, re.sub(r"64'h[0-9a-f]+", "64'h0", literal, flags=re.I)))
            if manifest['parameters'].get('enableHypervisorMode'):
                checks[:2] = [('prove', before, after), *((f'cover-{n}', before, after) for n in range(body.count('cover(')))]
                original = sources[module + '.sv']
                entry = re.search(r'if \(debug_enter\) begin\s+(dcsr <=[^;]+;)', original)[1]
                restored = re.search(r'debug_dret \? dcsr\[1:0\] != 2.h3 & dcsr\[5\]', original).group()
                ebreak = re.search(r'assign debug_ebreak\s*=[^;]+;', original).group()
                checks += [('mutation-virtual-entry', entry, entry[:-1] + " & 18'h3ffdf;"),
                           ('mutation-virtual-return', restored, restored.replace('dcsr[5]', "1'h0")),
                           ('mutation-guest-ebreak', ebreak, ebreak.replace('dcsr[17]', 'dcsr[13]').replace('dcsr[16]', 'dcsr[12]'))]
        if name == 'DebugModule':
            authorization = re.search(r'wire\s+authorized\s*=\s*memory_request_bits_debug', sources[module + '.sv']).group()
            checks.append(('mutation-authorization', authorization, authorization.replace('memory_request_bits_debug', "1'h1")))
            checks.append(('mutation-reset', 'assign dmi_response_valid = replyValid;', 'assign dmi_response_valid = replyValid & active;'))
            autoexec = re.search(r'autoexec <=\s*[^;]*dmi_request_bits_data\[0\][^;]*;', sources[module + '.sv']).group()
            checks.append(('mutation-autoexec', autoexec, "autoexec <= 1'h0;"))
            checks.append(('mutation-postincrement', "command[15:0] + 16'h1", "command[15:0] + 16'h2"))
        if name == 'DmiBridge':
            completion = re.search(r'if \([^()]+\) begin\s+ack <= requestSync;', sources[module + '.sv']).group()
            checks.append(('mutation-early', completion, completion.replace('if (', 'if (accepted | ', 1)))
            admission = re.search(r'assign upstream_request_ready\s*=[^;]+;', sources[module + '.sv']).group()
            checks.append(('mutation-reset', admission, 'assign upstream_request_ready = ~busy;'))
        if name == 'FloatingBackend':
            checks[1:2] = [(f'cover-{n}', before, after) for n in range(3)]
        if unit == 'SharedCache':
            original = sources[module + '.sv']
            invalidation = re.search(r'valid <=\s*writeAccepted[^;]+;', original).group()
            checks.append(('mutation-invalidate', invalidation, invalidation.replace('writeAccepted', "1'h0", 1)))
            cacheable = re.search(r'wire\s+cacheable\s*=[^;]+;', original).group()
            checks.append(('mutation-memory-type', cacheable, cacheable.replace('=', "= 1'h1 |", 1)))
            if manifest['parameters']['axiDataBits'] < 512:
                publication = re.search(r'wire\s+publish\s*=[^;]+;', original).group()
                assert '~failed' in publication
                checks.append(('mutation-error-history', publication, publication.replace('~failed', "1'h1")))
        if name == 'DataCacheAssociativity':
            ways_cover_count, ways_assert_count = body.count('cover('), body.count('assert(')
            route = re.search(r'\.W0_en\s*\([^\n]+\)', instance_ports(original, *cache_memories[0][:2])[0][0]).group()
            if '~' + selected in route:
                checks[-1] = ('mutation', route, route.replace('~' + selected, "1'h1"))
            else:
                route_def = re.search(r'wire\s+' + re.escape(way_ports[0]['W0_en']) + r'\s*=[^;]+;', original).group()
                assert '~' + selected in route_def, route_def
                checks[-1] = ('mutation', route_def, route_def.replace('~' + selected, "1'h1"))
            tag_write = re.search(r'\.W0_en\s*\([^\n]+\)', instance_ports(original, *cache_memories[3][:2])[0][0]).group()
            checks.append(('mutation-way-tag', tag_write, ".W0_en (1'h0)"))
            tag_enable = '(' + way_ports[2]['W0_en'] + ') | (' + way_ports[3]['W0_en'] + ')'
            checks.append(('mutation-way-duplicate', tag_write, '.W0_en (' + tag_enable + ')'))
            if atomic_offer:
                offer = re.search(r'assign\s+downstream_request_valid\s*=[^;]+;', original).group()
                checks.append(('mutation-atomic-offer', offer, offer.replace('=', '= (probeState == 0) & (', 1).replace(';', ');')))
                ready = re.search(r'assign\s+upstream_request_ready\s*=[^;]+;', original).group()
                checks.append(('mutation-atomic-admission', ready, ready.replace('=', '= ~upstream_request_bits_atomic & (', 1).replace(';', ');')))
            if manifest['parameters']['dCacheBytes'] > 8192 or atomic_offer or cache_write_events:
                checks[1:2] = [(f'cover-{i}', before, after) for i in range(ways_cover_count)]
            if manifest['parameters'].get('dCacheWriteback'):
                partition_victims = manifest['parameters'].get('loadQueueEntries', 1) == 2 and manifest['parameters']['dCacheBytes'] > 8192
                checks[:1] = [(mode, before, after) for mode in ('prove', 'prove-response', 'prove-last', *(['prove-victims'] if partition_victims else []))]
                victim_update = re.search(r'\bvictim <= \{[^;]+;', original).group()
                checks.append(('mutation-way-victim', victim_update, "victim <= 0;"))
                if manifest['parameters'].get('enableA', True):
                    for pin, value in (('valid', "1'h0"), ('address', "64'h0"), ('mask', "8'h0"), ('early', "state == 2 & acquiring")):
                        assignment = re.search(r'assign writeEvent_' + ('valid' if pin == 'early' else pin) + r'\s*=[^;]+;', original).group()
                        checks.append(('mutation-write-event-'+pin, assignment, 'assign writeEvent_'+('valid' if pin == 'early' else pin)+' = '+value+';'))
        if name == 'LsuReads':
            checks += [('mutation-value', 'assign output_bits_value =', "assign output_bits_value = 64'h1 ^"),
                       ('mutation-cancel', 'assign memory_request_valid =', 'assign memory_request_valid = ~cancel &')]
            if manifest['parameters'].get('floatingPointBits') and manifest['parameters'].get('enableZfhmin'):
                boxing = re.findall(r"packet_memorySize == 3'h1\s*\?\s*\{\{48\{packet_fpWrite\s*\|", sources[module + '.sv'])
                assert len(boxing) == 1, 'Unknown half load boxing expression'
                checks.append(('mutation-boxing', boxing[0], boxing[0].replace('packet_fpWrite', "1'h0", 1)))
        if unit == 'MemoryFabric':
            original = sources[module + '.sv']
            tag_modes = [f'prove-tags-{bit}' for bit in range(8)] if read_slots > 2 else ['prove-tags']
            port_modes = [f'prove-ports-{port}' for port in range(0, 32, 8)] if read_slots > 2 and manifest['parameters']['hartCount'] == 16 else []
            checks[:1] = [(mode, before, after) for mode in ('prove-control', *port_modes, *tag_modes, *(f'prove-stability-{i}' for i in range(2 * manifest['parameters']['hartCount'])))]
            if port_modes:
                checks.insert(next(i for i, check in enumerate(checks) if check[0] == 'cover') + 1, ('cover-response', before, after))
            payload = re.search(r'assign\s+instruction_0_response_bits_data\s*=[^;]+;', original).group()
            checks += [('mutation-data', payload, payload.replace('=', '= axi_r_bits_data[63:0] ^ (', 1).replace(';', ');'))]
            if manifest['parameters'].get('dCacheWriteback') and cache_routing_base is not None:
                guard = re.search(r"data_0_request_bits_cacheOperation == 2'h0", original).group()
                checks.append(('mutation-cache-routing', guard, "1'h1"))
            if manifest['parameters'].get('dCacheWriteback'):
                reply = re.search(r'assign\s+data_0_response_valid\s*=[^;]+;', original).group()
                checks.append(('mutation-probe-reply', reply, reply.replace('=', '= probe_0_request_valid |', 1)))
            tag_reply = re.search(r'assign\s+data_0_response_bits_tag\s*=[^;]+;', original).group()
            checks.append(('mutation-response-tag', tag_reply, tag_reply.replace('=', "= 8'h80 ^ (", 1).replace(';', ');')))
            drain, = re.findall(r'\bwire\s+\w+\s*=\s*_readers_empty\s*&[^;]*\bpreferRead\b[^;]*;', original)
            isolate = re.search(r'wire\s+allowRead\s*=[^;]+;', original).group()
            checks += [('mutation-drain', drain, drain.replace('_readers_empty', "1'h1")),
                       ('mutation-isolation', isolate, isolate.replace('~active', "1'h1")),
                       ('mutation-fairness', isolate, re.sub(r'=\s*~active\s*&.*;', '= ~active;', isolate, flags=re.S))]
        if unit == 'Gpr':
            lane = manifest['parameters']['issueWidth'] - 1
            write = re.search(rf"if \(we_{lane} & waddr_{lane} == 5'h1\)", sources[module + '.sv']).group()
            checks += [('mutation-write', write, "if (1'h0)")]
        if name == 'PipelineBackend':
            if manifest['parameters'].get('enableA', True):
                checks += [('cover-atomic-retirement', before, after),
                           ('mutation-atomic-retirement', 'assign output_valid = input_valid;', "assign output_valid = input_valid & (input_bits_instruction_instruction[6:0] != 7'h2f);", 'DitDahA1Commit.sv')]
            issue_instances = instance_ports(sources[module + '.sv'], 'DitDahA1Issue')
            assert len(issue_instances) == manifest['parameters']['issueWidth'], issue_instances
            last_rdata1 = re.search(r'\.rdata1\s*\(' + re.escape(issue_instances[-1][1]['rdata1']) + r'\)', sources[module + '.sv']).group()
            checks += [('mutation-forward', last_rdata1, f'.rdata1(_gpr_rdata1_{len(issue_instances)-1})')]
            if manifest['parameters'].get('loadQueueEntries', 1) == 2:
                advance = re.search(r'wire\s+memoryAdvance\s*=[^;]+;', sources[module + '.sv']).group()
                assert '~memoryFault | ~extraPending' in advance
                checks += [('mutation-dual-owner', 'memoryPackets_0_instruction_pc <= extraPackets_0_instruction_pc;',
                            "memoryPackets_0_instruction_pc <= 64'h0;"),
                           ('mutation-dual-drain', advance, advance.replace('~memoryFault | ~extraPending', "1'h1"))]
            if manifest['parameters'].get('enableA', True) and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                append = re.search(r'wire\s+append\s*=[^;]+;', sources[module + '.sv']).group()
                assert append.count('~memoryPackets_0_atomic') == 1, 'Unknown atomic append guard'
                checks.append(('mutation-atomic-append', append, append.replace('~memoryPackets_0_atomic', "1'h1")))
            if manifest['parameters'].get('enableA', True) and manifest['parameters'].get('virtualAddressBits') in (39, 48):
                checks += [('mutation-atomic-translation', 'assign translation_request_bits_atomic =', "assign translation_request_bits_atomic = 1'h0 &", 'DitDahA1Lsu.sv'),
                           ('mutation-atomic-address', 'assign translation_request_bits_address =', "assign translation_request_bits_address = 64'h8 ^", 'DitDahA1Lsu.sv')]
            if manifest['parameters']['issueWidth'] > 1:
                conflict = re.search(r'wire\s+(?:conflictWith|prefix_1)\s*=[^;]+;', sources[module + '.sv']).group()
                writes_rd = 'issue_input_bits_writesRd' if 'issue_input_bits_writesRd' in conflict else 'decodedPackets_0_writesRd'
                assert writes_rd in conflict
                mut_conflict = conflict.replace(f'~({writes_rd}', "~(1'h0") if 'prefix_1' in conflict else conflict.replace(writes_rd, "1'h0")
                checks += [('mutation-dependency', conflict, mut_conflict)]
        if name == 'PipelineBackend':
            checks[2:2] = [(mode, before, after) for mode in ('cover-memory', 'cover-recovery') +
                          (('cover-dual', 'cover-drain') if manifest['parameters'].get('loadQueueEntries', 1) == 2 else ()) +
                          (('cover-dependency',) if manifest['parameters']['issueWidth'] > 1 else ())]
            original = sources[module + '.sv']
            early = re.search(r'wire\s+(?:earlyRedirect|lane0Mispred)\s*=[^;]+;', original).group()
            if manifest['parameters'].get('enableMisaligned') and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                cancellation = re.search(r'\.cancel\s*\([^()]+\)', original).group()
                checks.append(('mutation-store-cancel', cancellation, cancellation[:-1] + ' | backend_bad_cancel)'))
            younger = re.search(r'resultCount <=\s*~redirect_0[^;]+;' if manifest['parameters']['issueWidth'] == 1
                                else r'if \(redirect_0\) begin\s+(?:issuedCount[^;]+;\s+)?resultCount', original).group()
            red_def = re.search(r'(?:wire|assign)\s+redirect_0\s*=[^;]+;', original).group()
            checks += [('mutation-recovery-missing', early, early.split('=')[0] + '= 0;'),
                       ('mutation-recovery-owner', younger, younger.replace('redirect_0', 'flushYounger')),
                       ('mutation-recovery-retirement', red_def, red_def[:-1] + " | (_commit_output_valid & ~commit_output_bits_instruction_fault_layerCapture & commitPackets_0_instruction_instruction[6:0] == 7'h6f);")]
            if manifest['parameters'].get('enableBranchPrediction'):
                metadata = re.search(r'issuedPackets_0_decoded_instruction_predictedTaken <=\s*([^;]+);', original).group()
                insn0 = '_issue_output_bits_decoded_instruction_instruction' if '_issue_output_bits_decoded_instruction_instruction' in original else 'decodedPackets_0_instruction_instruction'
                checks += [('mutation-recovery-metadata', metadata, metadata.replace('<=', f"<= ({insn0}[6:0] == 7'h6f) ^"))]
            if manifest['parameters']['issueWidth'] > 1:
                count = re.search(r'wire\s+\[[^]]+\]\s+retireCount_layerCapture\s*=[^;]+;', original).group()
                checks += [('mutation-memory-fault', count, count.split('=')[0] + '= _commit_output_valid ? commitCount : 0;')]
        if name == 'WfiFrontend':
            original = sources[module + '.sv']
            two_owners = bool(manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] > 1 and not manifest['parameters'].get('enableC'))
            output = re.search(r'assign output_valid\s*=\s*([^;]+);', original)
            if two_owners:
                credit = re.search(r'wire\s+queueCanReceive\s*=[^;]+;', original).group()
                no_credit = 'wire queueCanReceive = 1\'h1;'
            else:
                credit = re.search(r'wire\s+fetch_request_valid\s*=[^;]+;', original).group()
                no_credit, count = re.subn(r'&\s*\{[^;]*<[^;]*;', ';', credit)
                assert count == 1
            checks += [('mutation-buffer-stage', output[0], 'assign output_valid = (queued != 0) & (' + output[1] + ');'),
                       ('mutation-credit', credit, no_credit),
                       ('mutation-order', 'buffer_0_instruction <=', "buffer_0_instruction <= 32'h0 &")]
            if manifest['parameters'].get('iCacheBytes'):
                checks += [('mutation-restart', 'pc <= buffer_0_pc;', 'pc <= _fetch_output_bits_pc;' if two_owners else 'pc <= pendingPc;')]
            if manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] > 1:
                repair = re.search(r'pc <= _fetch_output_bits_pc[^;]+;', original).group()
                checks += [('mutation-short-return', repair, 'pc <= pc;')]
        if name == 'WfiFrontend' and manifest['parameters'].get('enableBranchPrediction'):
            original = sources[module + '.sv']
            two_owners = bool(manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] > 1 and not manifest['parameters'].get('enableC'))
            fetch_pc = re.search(r'\.request_bits_pc\s*\([^()]*\)', original).group()
            metadata = re.search(r'assign output_bits_packets_0_predictedTaken\s*=[^;]+;', original).group()
            if two_owners:
                ret_pc = re.search(r'if\s*\(retTaken\)\s+pc\s*<=[^;]+;', original, re.S)
                if ret_pc:
                    checks += [('mutation-prediction-target', ret_pc.group(0), 'if (retTaken) pc <= pc;'),
                               ('mutation-prediction-metadata', metadata, 'assign output_bits_packets_0_predictedTaken = 0;')]
                else:
                    pred_pc = re.search(r'if\s*\(predicted\)\s*begin(.*?)end', original, re.S).group(0)
                    checks += [('mutation-prediction-target', pred_pc, 'if (predicted) pc <= pc;'),
                               ('mutation-prediction-metadata', metadata, 'assign output_bits_packets_0_predictedTaken = 0;')]
            else:
                checks += [('mutation-prediction-target', fetch_pc, '.request_bits_pc(pc)'),
                           ('mutation-prediction-metadata', metadata, 'assign output_bits_packets_0_predictedTaken = 0;')]
            if manifest['parameters']['issueWidth'] > 1 and manifest['parameters'].get('iCacheBytes'):
                count = re.search(r'wire\s+\[[^]]+\]\s+returnedCount\s*=[^;]+;', original).group()
                ret_sig = 'fetchPop' if 'fetchPop' in count else 'returned'
                checks += [('mutation-prediction-count', count, count.split('=')[0] + f'= {ret_sig} ? _fetch_output_bits_count : 0;')]
        if name in ('Fetch', 'WideFetch') and manifest['parameters'].get('iCacheBytes'):
            checks += [('mutation-invalidate', before, before.replace('~flush', '~cancel').replace('~discard', '~(cancel | killed)'))]
            if manifest['parameters'].get('virtualAddressBits') not in (39, 48):
                permission = 'demandPermitted' if '& demandPermitted' in sources[module + '.sv'] else 'ordinaryDemand'
                checks += [('mutation-permission', '& ' + permission, '')]
        if name == 'WideFetch':
            original = sources[module + '.sv']
            if manifest['parameters'].get('virtualAddressBits') not in (39, 48):
                barrier = re.search(r'& ~\(output_valid\w* & [^;]+\);', original).group()
                checks += [('mutation-short-return', barrier, ';')]
            fallback = re.search(r'wire\s+\w+ = rechecking & ~\w+;', original).group()
            checks += [('mutation-fallback-permission', fallback, re.sub(r'~\w+', "1'h0", fallback))]
            if enabled:
                pmp_ports = instance_ports(original, 'DitDahA1Pmp')[0][0]
                size = re.search(r'\.size\s*\(.*?\)(?=\s*,)', pmp_ports, re.S).group()
                checks += [('mutation-fetch-size', size, ".size (3'h2)")]
        if name == 'WfiBackend' and not manifest['parameters'].get('enableInterrupts'):
            checks[2] = ('mutation', before, "assign status_sleep = 1'h1 |")
        if name == 'WordDecode':
            assignment = re.search(r'assign output_bits_usesRs2\s*=\s*[^;]+;', sources[module + '.sv']).group()
            checks[2] = ('mutation', assignment, 'assign output_bits_usesRs2 = 0;')
        if name in ('IntegerDecode', 'IntegerExecute'):
            field = 'usesRs1' if unit == 'Decode' else 'csrData'
            assignment = re.search(rf'assign output_bits_{field}\s*=\s*[^;]+;', sources[module + '.sv']).group(0)
            checks[2] = ('mutation', assignment, f'assign output_bits_{field} = 0;')
            checks += [('mutation-wfi', "input_bits_instruction == 32'h10500073", "input_bits_instruction[31:20] == 12'h105")] if unit == 'Decode' else [
                ('mutation-wfi', re.search(r'assign output_bits_wfi\s*=\s*[^;]+;', sources[module + '.sv']).group(), 'assign output_bits_wfi = 0;')]
            if unit == 'Decode':
                if manifest['parameters'].get('enableA', True):
                    shape = re.search(r"(?:input_bits_instruction|insn)\[6:0\] == 7'h2F & \([^)]*\)", sources[module + '.sv']).group()
                    lr_source = re.search(r"(?:input_bits_instruction|insn)\[31:27\] == 5'h2\s*&\s*(?:(?:input_bits_instruction|insn)\[24:20\] == 5'h0|\w+)", sources[module + '.sv']).group()
                    checks += [('mutation-atomic-width', shape, "input_bits_instruction[6:0] == 7'h2F"),
                               ('mutation-lr-source', lr_source, lr_source.split('&')[0].strip()),
                               ('mutation-atomic-operation', re.search(r"(?:input_bits_instruction|insn)\[31:27\] == 5'h8\s*\|\s*(?:input_bits_instruction|insn)\[31:27\] == 5'hC", sources[module + '.sv']).group(), "1'h1")]
                else:
                    checks += [('mutation-atomic-disabled', 'assign output_bits_operation =', "assign output_bits_operation = input_bits_instruction[6:0] == 7'h2F ? 5'h1E :")]
            else:
                atomic_assignment = re.search(r'assign output_bits_atomic\s*=\s*[^;]+;', sources[module + '.sv']).group()
                checks += [('mutation-atomic', atomic_assignment, 'assign output_bits_atomic = 0;')]
        if name == 'IntegerDecode' and manifest['parameters'].get('enableC'):
            assert re.search(r'wire\s+\[31:0\]\s+insn\s*=', sources[module + '.sv'])
            checks = [(mode, before.replace('input_bits_instruction', 'insn'), after.replace('input_bits_instruction', 'insn'), *target)
                      for mode, before, after, *target in checks]
        if name == 'IntegerExecute':
            value = re.search(r'assign output_bits_value\s*=\s*[^;]+;', sources[module + '.sv']).group(0)
            branch = re.search(r'assign output_bits_nextPc\s*=\s*[^;]+;', sources[module + '.sv']).group(0)
            checks += [('mutation-word', value, 'assign output_bits_value = (' + value.split('=', 1)[1].strip()[:-1] + ") & 64'hffffffff;"),
                       ('mutation-shift', value, 'assign output_bits_value = input_bits_operand1 << input_bits_decoded_immediate[4:0];'),
                       ('mutation-branch', branch, 'assign output_bits_nextPc = input_bits_decoded_instruction_pc + input_bits_decoded_instruction_length;')]
        if name == 'UserCsr':
            checks += [('mutation-data', 'assign dataPrivilege =', 'assign dataPrivilege = 3 |')]
        if name == 'SupervisorCsr':
            checks += [('mutation-data', 'assign dataPrivilege =', 'assign dataPrivilege = 3 |'),
                       ('mutation-return', 'assign returnPc = sret ? sepc : mepc;', 'assign returnPc = mepc;'),
                       ('mutation-supervisor-bank', 'scause <= trapCause;', "scause <= 64'h0;")]
            if manifest['parameters'].get('enableSsnpm'):
                pointer = re.search(r'assign pointerMask\s*=\s*[^;]+;', sources[module + '.sv']).group()
                assert pointer.count('~(status[19])') == 1
                checks += [('mutation-pmm', "userPointerMask <= writeData[33:32] == 2'h2;", 'userPointerMask <= writeData[32];'),
                           ('mutation-pointer-mxr', pointer, pointer.replace('~(status[19])', "1'h1"))]
            if manifest['parameters'].get('enableSvpbmt'):
                checks += [('mutation-pbmte', 'pbmte <= writeData[62];', "pbmte <= 1'h1;")]
            if manifest['parameters'].get('virtualAddressBits') in (39, 48):
                checks += [('mutation-satp', 'assign translationState_satp = satp;', "assign translationState_satp = 64'h0;"),
                           ('mutation-sum', 'assign translationState_sum = status[18];', 'assign translationState_sum = status[19];'),
                           ('mutation-tvm', 'assign sfenceLegal =', "assign sfenceLegal = 1'h1 |"),
                           ('mutation-satp-mode', "writeData[63:61] == 3'h4" if manifest['parameters']['virtualAddressBits'] == 48 else "writeData[63:60] == 4'h8", "writeData[63:60] != 4'h0"),
                           ('mutation-satp-asid', re.search(r"satp <= \{[^;]+;", sources[module + '.sv']).group(), "satp <= {4'h8, writeData[59:0]};")]
                if manifest['parameters']['physicalAddressBits'] != 56:
                    asid = manifest['parameters'].get('asidBits', 0)
                    asid_expr = f"{16 - asid}'h0, writeData[{43 + asid}:44]" if asid else "16'h0"
                    satp_assign = re.search(r"satp <= \{[^;]+;", sources[module + '.sv']).group()
                    checks += [('mutation-satp-root', satp_assign, f"satp <= {{writeData[63:60], {asid_expr}, writeData[43:0]}};")]
        def napot_mutation(va):
            if manifest['parameters']['virtualAddressBits'] == 48:
                select = re.search(rf'\? {va}\[15:12\]\s*:\s*memory_response_bits_data\[13:10\]', original).group()
                return select, select.replace(f'{va}[15:12]', f'((|level) ? {va}[15:12] : memory_response_bits_data[13:10])')
            return (f'{{memory_response_bits_data[53:14], {va}[15:0]}}',
                    f'{{memory_response_bits_data[53:10], {va}[11:0]}}')
        if name == 'HypervisorTranslation':
            original = sources[module + '.sv']
            checks += [('mutation-guest-root', 'guestRoot <= state_hgatp;', 'guestRoot <= state_vsatp;'),
                       ('mutation-guest-return', 'level <= vsLevel;', "level <= 2'h2;")]
            implicit = re.search(r'assign ports_0_response_bits_implicitRead\s*=[^;]+;', sources[module + '.sv']).group()
            checks.append(('mutation-guest-metadata', implicit, 'assign ports_0_response_bits_implicitRead = 0;'))
            if enabled:
                original = sources[module + '.sv']
                checks += [('mutation-guest-permit', re.search(rf'&\s+{re.escape(pmp_allowed)}', original).group(), "& 1'h1"),
                           ('mutation-guest-privilege', "wire [1:0] formal_pmp_privilege = 2'h1;", "wire [1:0] formal_pmp_privilege = 2'h3;")]
            if translation_banks(manifest['parameters']):
                original = sources[module + '.sv']
                bank, valid, _, _, owner = translation_banks(manifest['parameters'])[0]
                row, port = bank + '_0', owner or 0
                guest = f'{row}_guest == ports_{port}_request_bits_virtualMode'
                identity = next(wire for wire in re.findall(r'wire\s+\w+\s*=[^;]+;', original) if guest in wire)
                granule_m = re.search(rf'& \(~{row}_gPaged \|[^;]+?\)(?=\s*& \({row}_asid|\s*;)', original)
                if granule_m:
                    granule_pair = ('mutation-cache-granule', granule_m.group(), '')
                else:
                    ign_m = re.search(rf'{row}_ignore <=\s*[^;]+;', original)
                    granule_pair = ('mutation-cache-granule', ign_m.group(), f"{row}_ignore <= 4'hf;")
                refill = re.search(r'refillAllowed <=\s*~\(invalidate \| maintenance_valid\) & [^;]+;', original).group()
                stored = re.search(rf'{row}_pte <=\s*[^;]+;', original).group()
                cleared = re.search(rf'if \(invalidate\)(?: begin)?\s+{valid} <=|{valid} <=\s*~invalidate\b', original).group()
                checks += [('mutation-cache-guest', identity, identity.replace(guest, "1'h1")), granule_pair,
                           ('mutation-cache-refill', refill, refill.replace('~(invalidate | maintenance_valid)', "1'h1")),
                           ('mutation-cache-flush', cleared, cleared.replace('invalidate', "1'h0")),
                           ('mutation-cache-global', stored, stored[:-1] + " | (memory_response_bits_data & 64'h20);")]
                if manifest['parameters'].get('asidBits'):
                    sample = re.search(r'walkAsid <= root_0\[[^\]]+\];', original).group()
                    checks += [('mutation-cache-asid', sample, sample.replace('root_0', 'state_satp'))]
                if atomic_translation_entries(manifest['parameters']):
                    checks += [('mutation-cache-atomic', 'request_atomic <= ports_1_request_bits_atomic;', "request_atomic <= 1'h0;")]
                translation_sizes = {prefix: size for prefix, _, _, size, _ in translation_banks(manifest['parameters'])}
                if hypervisor_translation_partitioned(manifest['parameters']):
                    checks[:1] = [(mode, before, after) for mode in (*(('prove-shape',) if hypervisor_translation_shaped(manifest['parameters']) else ()), *(('prove-state',) if hypervisor_translation_state_split(manifest['parameters']) else ()), 'prove-control', *('prove-' + bank for bank in translation_sizes))]
            if any(owner is not None for _, _, _, _, owner in translation_banks(manifest['parameters'])) or any(manifest['parameters'].get(k) for k in ('enableSvpbmt','enableSvnapot','enableZicbom')):
                checks = [entry for check in checks for entry in ([(f'cover-{n}', before, after) for n in range(body.count('cover('))] if check[0]=='cover' else [check])]
            if manifest['parameters'].get('enableSvpbmt'):
                priority = re.search(r'else if \([^;\n]*pbmt == 2.h0\)\s+pbmt <= memory_response_bits_data\[62:61\];', original).group()
                checks += [('mutation-type-enable', 'guestPbmte <= state_pbmte;', 'guestPbmte <= state_vsPbmte;'),
                           ('mutation-type-priority', priority, re.sub(r'pbmt == 2.h0', "1'h1", priority)),
                           ('mutation-table-type', 'assign memory_request_bits_pbmt = pageTablePbmt;', "assign memory_request_bits_pbmt = 2'h0;")]
            if manifest['parameters'].get('enableSvnapot'):
                checks.append(('mutation-guest-napot', *napot_mutation('guestAddress')))
            if manifest['parameters'].get('enableZicbom'):
                dirty = re.search(r'access_write\s*&\s*~access_management', original).group()
                checks.append(('mutation-management-dirty', dirty, 'access_write'))
                if enabled: checks.append(('mutation-management-pmp', "wire [0:0] formal_pmp_management = 1'h0;", "wire [0:0] formal_pmp_management = 1'h1;"))
        if unit == 'Translation' and name != 'HypervisorTranslation':
            original = sources[module + '.sv']
            if manifest['parameters'].get('enableSvpbmt'):
                checks += [('mutation-pbmte', 'pbmte <= state_pbmte;', "pbmte <= 1'h1;"),
                           ('mutation-pbmt', 'pbmt <= memory_response_bits_data[62:61];', "pbmt <= 2'h0;")]
            if manifest['parameters'].get('enableSvnapot'):
                checks += [('mutation-napot-map', *napot_mutation('request_address'))]
            translation_sizes = {prefix: size for prefix, _, _, size, _ in translation_banks(manifest['parameters'])}
            if atomic_translation_entries(manifest['parameters']) or any(manifest['parameters'].get(key) for key in ('iTlbEntries', 'dTlbEntries')):
                checks[:1] = [(mode, before, after) for mode in ('prove-control', *('prove-' + bank for bank in translation_sizes))]
            alias = ('memory_response_bits_data[36:28]', "{7'h0, memory_response_bits_data[29:28]}") if manifest['parameters']['virtualAddressBits'] == 48 else (
                '{memory_response_bits_data[53:10], request_address[11:0]}', "{24'h0, memory_response_bits_data[29:10], request_address[11:0]}")
            dirty = re.search(r'\|\s+request_write\s*&\s*(?:~request_management\s*&\s*)?~\(memory_response_bits_data\[7\]\)', original).group()
            checks += [('mutation-tag', '|{memory_response_bits_fault, memory_response_bits_tag}', 'memory_response_bits_fault'),
                       ('mutation-cancel', 'killed | cancelInstruction & ~owner', 'killed'),
                       ('mutation-dirty', dirty, ''),
                       ('mutation-alias', *alias),
                       ('mutation-hold', 'assign memory_request_valid = memory_request_valid_0;',
                        'assign memory_request_valid = memory_request_valid_0 & ~cancelInstruction;'),
                       ('mutation-priority', 'next <= ~owner;', "next <= 1'h0;")]
            if enabled:
                checks += [('mutation-permission', re.search(rf'&\s+{re.escape(pmp_allowed)}', original).group(), "& 1'h1"),
                           ('mutation-privilege', "wire [1:0] formal_pmp_privilege = 2'h1;", "wire [1:0] formal_pmp_privilege = 2'h3;")]
            if atomic_translation_entries(manifest['parameters']):
                maintenance, = [update for update in re.findall(r'atomicValid <=[^;]+;', original) if 'maintenance_valid' in update]
                allocation = re.search(r'wire\s+\w+\s*=\s*owner & request_atomic;', original).group()
                checks += [('mutation-atomic-sample', 'request_atomic <= ports_1_request_bits_atomic;', "request_atomic <= 1'h0;"),
                           ('mutation-atomic-allocation', allocation, allocation.replace(' & request_atomic', '')),
                           ('mutation-atomic-maintenance', maintenance, maintenance.replace('maintenance_valid', "1'h0"))]
                if not manifest['parameters'].get('tlbEntries'):
                    checks += [('mutation-atomic-stale', 'refillAllowed & ~maintaining', "1'h1")]
            if manifest['parameters'].get('tlbEntries'):
                invalidate = re.search(r'(if \(invalidate\)(?: begin)?\s+)tlbValid <= [^;]+;', original)
                fault_output = re.search(r'assign ports_0_response_bits_fault\s*=\s*([^;]+);', original)[1]
                denied_name = re.search(r':\s*(\w+)\s*$', fault_output)[1]
                denied = re.search(rf'wire\s+{denied_name}\s*=\s*(\w+)\s*\|[^;]+;', original)
                checks += [('mutation-tlb-flush', invalidate.group(), invalidate[1] + 'tlbValid <= tlbValid;'),
                           ('mutation-tlb-refill', 'refillAllowed & ~' + ('maintaining' if atomic_translation_entries(manifest['parameters']) or any(manifest['parameters'].get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries')) else 'invalidate'), "1'h1"),
                           ('mutation-tlb-permission', denied.group(), f"wire {denied_name} = {denied[1]};"),
                           ('mutation-tlb-ppn', re.search(r"tlb_0_pte <= [^;]+;", original).group(), "tlb_0_pte <= memory_response_bits_data & 64'hffffffff;"),
                           ('mutation-tlb-page', 'tlb_0_level <= level;', "tlb_0_level <= 2'h0;")]
                if manifest['parameters'].get('dTlbEntries'):
                    bank = re.search(r'if \((\w+)\) begin\s+if \((\w+)\)\s+dataValid <=', original)
                    assert bank, 'Missing private data bank update'
                    gate = re.search(rf'wire\s+{bank[1]}\s*=\s*([^;]+);', original)
                    promotion = re.search(rf'wire\s+{bank[2]}\s*=\s*([^;]+);', original)
                    assert gate and promotion and gate[1].count(' & owner') == 1
                    checks += [('mutation-tlb-isolation', bank[0], bank[0].replace(f'if ({bank[1]})', f"if ({gate[1].replace(' & owner', '')})", 1)),
                               ('mutation-tlb-promotion', promotion[0], f'wire {bank[2]} = ({promotion[1]}) & !(memory_response_valid && memory_response_ready);')]
                if manifest['parameters'].get('asidBits'):
                    asid_pattern = r"\btlb_0_asid == state_satp\[\d+:44\]"
                    comparisons = list(re.finditer(r'\bwire\s+\w+\s*=[^;]*' + asid_pattern + r'[^;]*;', original))
                    assert comparisons, 'Missing shared ASID lookup comparison'
                    comparison = original[comparisons[0].start():comparisons[-1].end()]
                    scope = re.search(r'if \(maintenance_valid\) begin\s+(tlbValid <=[^;]+;)', original)[1]
                    inherited = re.search(r'wire\s+\[63:0\]\s+(\w+)\s*=\s*memory_response_bits_data\s*\|[^;]+;', original)
                    assert inherited and 'globalMapping' in inherited[0] and f'tlb_0_pte <= {inherited[1]};' in original
                    checks += [('mutation-tlb-asid', comparison, re.sub(asid_pattern, "1'h1", comparison)),
                               ('mutation-tlb-global', inherited[0], f'wire [63:0] {inherited[1]} = memory_response_bits_data;'),
                               ('mutation-tlb-asid-select', scope, scope.replace('~maintenance_asidValid', "1'h1")),
                               ('mutation-tlb-address-select', scope, scope.replace('~maintenance_addressValid', "1'h1"))]
        if unit == 'MulDiv':
            assert body.count('cover(') == 8
            checks[1:2] = [('cover-short', before, after), ('cover-long', before, after)]
            # Match the selected result, including FIRRTL's numeric suffix.
            source = sources[module + '.sv']
            (extension, value), = re.findall(
                r'assign output_bits\s*=\s*wordOperation\s*\?\s*'
                r'(\{\{32\{(\w+)\[31\]\}\}, \2\[31:0\]\})\s*:\s*\2;',
                source)
            mode = re.search(r'functionCode <= [^;]+;', source).group()
            checks += [('mutation-mode', mode, "functionCode <= 3'h0;"),
                       ('mutation-word', extension,
                        "{32'h0, " + value + "[31:0]}")]
            completion = re.search(r'\bwire\s+mulStage2\s*=\s*busy\s*&\s*~\(functionCode\[2\]\);', sources[module + '.sv']).group()
            checks += [(mode, completion, completion.replace(';', " & (factor != 128'h1);")) for mode in
                       ('prove-latency', 'cover-latency', 'mutation-latency', 'mutation-latency-word')]
            if all(manifest['parameters'].get(key) for key in ('enableC', 'enableZcb', 'enableM')):
                checks.append(('mutation-latency-compressed', completion, completion.replace(';', " & (factor != 128'h1);")))
        if name == 'UserExecute':
            checks += [('mutation-return', 'assign output_bits_instruction_fault =', 'assign output_bits_instruction_fault = 0 &')]
        if name in ('UserExecute', 'SupervisorExecute'):
            comparison = re.search(r"wire\s+breakpoint\s*=\s*input_bits_decoded_instruction_instruction == 32'h100073;", sources[module + '.sv']).group()
            checks += [('mutation-breakpoint', comparison, "wire breakpoint = 1'h0;"),
                       ('mutation-breakpoint-value', "breakpoint ? input_bits_decoded_instruction_pc : 64'h0", "64'h0")]
        if name == 'SupervisorExecute':
            checks += [('mutation-return', 'assign output_bits_instruction_fault =', 'assign output_bits_instruction_fault = 0 &')]
        if name == 'InterruptBackend':
            irq_sig = 'takeInterrupt_layerCapture' if re.search(r'\btakeInterrupt_layerCapture\b', sources[module + '.sv']) else 'takeInterrupt'
            barrier = re.search(r'wire\s+(?:takeInterrupt_layerCapture|takeAnyInterrupt_layerCapture)\s*=[^;]+;', sources[module + '.sv']).group()
            checks[2] = ('mutation', barrier, barrier.split('=', 1)[0] + '= _csr_interruptPending;')
            checks += [('mutation-pc', '? resumePc', "? 64'h0"),
                       ('mutation-write', 'formal_write =', f'formal_write = {irq_sig} |')]
            if manifest['parameters'].get('loadQueueEntries', 1) == 2:
                if manifest['parameters'].get('enableMisaligned'): checks.insert(2, ('cover-fragments', before, after))
                admission = re.search(r'(?:wire|assign)\s+(?:lsu_input_valid|resultLsuValid)\s*=[^;]*&\s*~_csr_interruptPending[^;]*;', sources[module + '.sv']).group()
                checks.append(('mutation-admission', admission, re.sub(r'\s*&\s*~_csr_interruptPending', '', admission)))
        if name == 'InterruptCsr':
            pending = re.search(r'assign interruptPending\s*=\s*[^;]+;', sources[module + '.sv']).group()
            checks[2] = ('mutation', pending, 'assign interruptPending = wakeup;')
            checks += [('mutation-wakeup', 'assign wakeup =', 'assign wakeup = status[3] &')]
        if name == 'WfiBackend':
            redirect = '| enterWfi;' if manifest['parameters'].get('enableInterrupts') else re.search(
                r'\|\s*_commit_output_valid\s*&\s*_commit_output_bits_wfi\s*&\s*~commit_output_bits_instruction_fault_layerCapture;',
                sources[module + '.sv']).group()
            checks += [('mutation-fault', '~input_bits_instruction_fault & input_bits_wfi', 'input_bits_wfi', 'DitDahA1Commit.sv'),
                       ('mutation-redirect', redirect, ';')]
            if manifest['parameters'].get('enableInterrupts'):
                checks += [('mutation-priority', 'sleep <= (sleep | enterWfi) & ~_csr_wakeup & ~status_trap_0;',
                            'sleep <= (sleep & ~_csr_wakeup | enterWfi) & ~status_trap_0;')]
        if unit == 'MemoryArbiter':
            advance = re.findall(r'next <= [^;]+;', sources[module + '.sv'])[-1]
            ready = re.search(r'assign downstream_response_ready = (\w+);', sources[module + '.sv']).group(1)
            checks += [('mutation-release', 'downstream_response_valid & ' + ready, 'downstream_response_valid'),
                       ('mutation-terminal', ' & downstream_response_bits_last', ''),
                       ('mutation-priority', advance, "next <= '0;")]
            if manifest['parameters']['hartCount'] > 1:
                checks += [('mutation-identity', 'assign hartId =', "assign hartId = 4'h0 &")]
        if unit == 'Memory' and manifest['parameters'].get('enableA', True) and any(region['atomic'] for region in manifest['parameters']['memoryRegions']):
            shape = re.search(r'wire\s+atomicShape\w*\s*=\s*[^;]*upstream_request_bits_atomicOperation[^;]+;', sources[module + '.sv'])
            if shape:
                checks += [('mutation-shape', shape.group(), shape.group().split('=', 1)[0] + "= 1'h1;")]
            else:
                inlined = re.search(
                    r'\(~upstream_request_bits_atomic\s*\|\s*~upstream_request_bits_fetch[\s\S]*?upstream_request_bits_atomicOperation[\s\S]*?upstream_request_bits_mask\s*==\s*\([^)]+\)\)\)',
                    sources[module + '.sv']).group()
                checks += [('mutation-shape', inlined, "1'h1")]
        if unit == 'Memory':
            original = sources[module + '.sv']
            terminal = re.search(r'& upstream_response_bits_last\w*', original).group()
            checks += [('mutation-terminal', terminal, '')]
        if name == 'PmpDecode' and (manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes', 8) == 64):
            checks += [('mutation-line-range', "size == 3'h6", "size == 3'h3")]
        if name == 'PmpDecode' and manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] == 3 and not manifest['parameters'].get('enableC', False):
            checks += [('mutation-fetch-range', "size == 3'h4", "size == 3'h3")]
        if unit == 'Axi':
            original = sources[module + '.sv']
            retry_state = re.findall(r"state <= \w+ \? 3'h1 : 3'h4;", original)[0]
            read_fault = re.search(r'amo & ~\w+', original).group()
            response_data = re.search(r'assign memory_response_bits_data\s*=\s*([^;]+);', original).group()
            checks[2] = ('mutation', 'request_atomic <= memory_request_bits_atomic;', 'request_atomic <= 0;')
            checks[:1] = [(mode, before, after) for mode in ('prove-control', 'prove-payload-state', *axi_output_modes())]
            read_update = re.search(r'if \((\w+)\)\n\s+data <=', original).group(0)
            checks += [('mutation-retry', retry_state, "state <= 3'h4;"),
                       ('mutation-stale', read_update, read_update.replace(')', ' && !retried)', 1)),
                       ('mutation-read-error', read_fault, 'amo'),
                       ('mutation-write-error', "axi_b_bits_resp == 2'h0", "axi_b_bits_resp != 2'h1"),
                       ('mutation-old-value', response_data, response_data.replace('=', '= request_atomic ? data + request_data :', 1)),
                       ('mutation-or', "request_atomicOperation == 5'h8", "1'h0"),
                       ('mutation-swap', "request_atomicOperation == 5'h1", "1'h0"),
                       ('mutation-lr-write', read_fault, read_fault.replace('amo', 'request_atomic', 1)),
                       ('mutation-sc-empty', 'inputSc & ~memory_request_bits_scEligible', "1'h0")]
            comparison = re.search(r'\$signed\((\w+)\) < \$signed\((\w+)\)', original)
            checks += [('mutation-minmax', comparison.group(), f'{comparison[1]} < {comparison[2]}'),
                       ('mutation-word-sign', '{{32{data[31]}}, data[31:0]}', "{32'd0, data[31:0]}")]

            if manifest['parameters'].get('enableA', True):
                event = re.search(r'assign writeEvent_valid\s*=[^;]+;', original).group()
                checks += [('mutation-event-failed', event, 'assign writeEvent_valid = axi_b_valid & axi_b_ready;'),
                           ('mutation-event-id', event, "assign writeEvent_valid = axi_b_valid & axi_b_ready & (axi_b_bits_resp == 2'h1);"),
                           ('mutation-event-mask', re.search(r'assign writeEvent_mask\s*=[^;]+;', original).group(), "assign writeEvent_mask = 8'h0;"),
                           ('mutation-event-address', re.search(r'assign writeEvent_address\s*=[^;]+;', original).group(), "assign writeEvent_address = 64'h0;")]
            if manifest['parameters'].get('enableUserMode'):
                checks += [('mutation-privilege', 'assign axi_ar_bits_prot =', "assign axi_ar_bits_prot = 3'h1 |")]
            retry_name = re.search(r"state <= (\w+) \? 3'h1 : 3'h4;", retry_state)[1]
            retry = re.search(r'wire\s+' + re.escape(retry_name) + r'\s*=[^;]+;', original).group()
            aliases = dict(re.findall(r'wire\s+(\w+)\s*=\s*([^;]+);', original))
            cone = retry
            for _ in range(2): cone = re.sub(r'\b\w+\b', lambda m: '('+aliases[m[0]]+')' if m[0] in aliases else m[0], cone)
            assert 'amo' in retry and 'axi_b_bits_id' in cone and 'axi_b_bits_resp' in cone
            status = re.search(r'else\s+data <= \{63\x27h0, (\w+)\};', original).group()
            checks += [('mutation-sc-retry', retry, retry.replace('amo', '(amo | sc)', 1)),
                       ('mutation-sc-status', status, status.replace("{63'h0, ", "{63'h0, ~"))]
            if manifest['parameters']['hartCount'] > 1:
                checks += [('mutation-read-identity', re.search(r'assign axi_ar_bits_id\s*=\s*[^;]+;', original).group(),
                            f"assign axi_ar_bits_id = hartId[{max(1, (manifest['parameters']['hartCount'] - 1).bit_length())-1}:0];"),
                           ('mutation-write-identity', 'assign axi_aw_bits_id =', "assign axi_aw_bits_id = 1'h0 &")]
        if unit == 'Axi' and (manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes', 8) == 64):
            last = re.search(r'assign memory_response_bits_last\s*=\s*[^;]+;', original).group()
            checks += [('mutation-line-last', last, 'assign memory_response_bits_last = 1;'),
                       ('mutation-line-data', response_data, response_data.replace('=', '= axi_request_line ? 0 :', 1))]
            if manifest['parameters']['axiDataBits'] > 64:
                step = re.search(r"slice <= slice \+ \d+'h1;", original).group()
                checks += [('mutation-line-order', step, step.replace("'h1", "'h0"))]
        if name == 'Pmp':
            checks += [('mutation-atomic-read', 'state_config[0] & state_config[1]', 'state_config[1]'),
                       ('mutation-atomic-write', 'state_config[0] & state_config[1]', 'state_config[0]')]
            if manifest['parameters'].get('enableZicbom'):
                checks += [('mutation-management', 'state_config[0] | state_config[1]', 'state_config[1]')]
        if name == 'Lsu':
            mask_assignment = re.search(r'assign memory_request_bits_mask\s*=\s*[^;]+;', sources[module + '.sv']).group(0)
            checks += [('mutation-mask', mask_assignment,
                        "assign memory_request_bits_mask = 8'hff;"),
                       ('mutation-extension', 'assign output_bits_value = packet_value;',
                        "assign output_bits_value = {32'd0, packet_value[31:0]};")]
            refill_assignment = re.search(r'assign memory_request_bits_refillSize\s*=\s*[^;]+;', sources[module + '.sv']).group()
            checks += [('mutation-refill-certificate', refill_assignment, "assign memory_request_bits_refillSize = 3'd6;")]
            if enabled:
                denial = next(declaration for declaration in re.findall(r'wire\s+\w+\s*=[^;]+;', sources[module + '.sv']) if f'~{pmp_allowed}' in declaration)
                checks += [('mutation-permission', denial, denial.replace(f'~{pmp_allowed}', "1'h0"))]
                checks += [('mutation-pmp-direction', 'wire [0:0] formal_pmp_atomic =', "wire [0:0] formal_pmp_atomic = 1'h0 &")]
            original = sources[module + '.sv']
            updates = re.findall(r'\breserved <=\s*(?=[^;]*reservation_invalidate)[^;]+;', original)
            assert len(updates) == 1, 'Unknown reservation update'
            update = updates[0]
            aliases = dict(re.findall(r'wire\s+(\w+)\s*=\s*([^;]+);', original))
            consume = [n for n, expression in aliases.items() if 'input_bits_atomic' in expression and re.search(r'\b'+n+r'\b', update)]
            assert len(consume) == 1 and 'input_valid' in aliases.get(aliases[consume[0]].split(' & ')[0], ''), 'Unknown atomic consumption'
            consumed = re.sub(r'\b'+consume[0]+r'\b', "1'h0", update)
            pair = re.search(r'scEligible <=[^;]+;', original).group()
            begin_gate = re.search(r'wire\s+\w+\s*=\s*reservation_begin\s*&\s*(\w+)\s*&[^;]+;', original)
            assert begin_gate and 'packet_atomic' in aliases[begin_gate[1]]
            tail = aliases[begin_gate[1]].split('&')[-1].strip()
            assert "packet_instruction_instruction[31:27] == 5'h2" in aliases.get(tail, tail)
            checks.append(('mutation-begin-class', begin_gate[0], re.sub(r'\b'+begin_gate[1]+r'\b', "1'h1", begin_gate[0])))
            checks += [('mutation-consume', update, consumed),
                       ('mutation-pair', pair, "scEligible <= 1'h0;"),
                       ('mutation-alias', pair, f"scEligible <= input_bits_atomic & input_bits_instruction_instruction[31:27] == 3 & reserved & input_bits_address[{manifest['parameters']['physicalAddressBits']-1}:2] == reservedWord & input_bits_memorySize == (reservedDoubleword ? 3 : 2) & ~reservation_invalidate;"),
                       ('mutation-lr-fault', update, update.replace('memory_response_bits_fault', "1'h0")),
                       ('mutation-reservation-capture', pair, pair.replace('reservation_invalidate', "1'h0")),
                       ('mutation-reservation-loss', update, update.replace('~reservation_invalidate', "1'h1")),
                       ('mutation-reservation-reply', update, update[:-1]+" | (memory_response_valid & memory_response_ready & packet_atomic & packet_instruction_instruction[31:27] == 2 & ~memory_response_bits_fault & memory_response_bits_last & memory_response_bits_tag == packet_instruction_tag & ~reservation_invalidate);")]
            if manifest['parameters'].get('virtualAddressBits') in (39, 48):
                comparison = re.search(r'translation_response_bits_address == \w+', pair).group()
                checks = [(mode, site, pair.replace(comparison, f"translation_response_bits_address[{manifest['parameters']['physicalAddressBits']-1}:2] == reservedWord")) if mode == 'mutation-alias' else (mode, site, change) for mode, site, change in checks]
                assignment = re.search(r'assign memory_request_bits_address\s*=[^;]+;', original).group()
                checks.append(('mutation-translated-address', assignment, 'assign memory_request_bits_address = packet_address;'))
                if enabled:
                    assignment = re.search(r'wire \[1:0\] formal_pmp_privilege =[^;]+;', body).group()
                    checks.append(('mutation-translated-privilege', assignment, 'wire [1:0] formal_pmp_privilege = privilege;'))
        if name == 'WordExecute':
            checks += [('mutation-size', 'assign output_bits_memorySize =',
                        "assign output_bits_memorySize = 3'h3 |")]
        if unit == 'LocalInterrupts':
            time_write = re.search(r'if \(write & \w+\)(?=\s+time_0 <=)', sources[module + '.sv']).group()
            checks += [('mutation-tag', 'assign memory_response_bits_tag = response_tag;',
                        "assign memory_response_bits_tag = 8'h0;"),
                       ('mutation-software', 'assign interrupts_0_software =',
                        "assign interrupts_0_software = 1'h0 &"),
                       ('mutation-compare', 'assign interrupts_0_timer = time_0 >= compare;',
                        'assign interrupts_0_timer = time_0[31:0] >= compare[31:0];'),
                       ('mutation-tick', "time_0 <= time_0 + 64'h1;", 'time_0 <= time_0;'),
                       ('mutation-priority', time_write, time_write[:-1] + ' & ~timeTick)'),
                       ('mutation-warl', 'software <= memory_request_bits_data[0];',
                        'software <= memory_request_bits_data[1];'),
                       ('mutation-accept', 'accepted & permitted & memory_request_bits_write',
                        'permitted & memory_request_bits_write')]
            if manifest['parameters']['hartCount'] > 1:
                checks += [('mutation-isolation', 'if (write & softwareAccess_0)',
                            'if (write & softwareAccess)')]
        if name == 'SynchronizationBackend':
            advance = re.search(r'wire\s+memoryAdvance\w*\s*=[^;]*~memoryCompletion[^;]+;', sources[module + '.sv']).group()
            checks += [('mutation-serialization', 'assign output_bits_serializing =',
                        "assign output_bits_serializing = 1'h0 &", 'DitDahA1Decode.sv'),
                       ('mutation-flag', 'assign output_bits_fenceI =',
                        "assign output_bits_fenceI = 1'h0 &", 'DitDahA1Execute.sv'),
                       ('mutation-fault', '~input_bits_instruction_fault & input_bits_fenceI',
                        'input_bits_fenceI', 'DitDahA1Commit.sv'),
                       ('mutation-order', advance, advance.replace('~memoryCompletion', "1'h1"))]
        if unit == 'InstructionCache' and not manifest['parameters'].get('enableBurstRefill'):
            checks += [('mutation-hold', 'assign downstream_request_valid = downstream_request_valid_0;',
                        'assign downstream_request_valid = downstream_request_valid_0 & ~cancel;'),
                       ('mutation-word', "word <= word + 4'h1;", "word <= word + 4'h2;"),
                       ('mutation-invalidate', 'invalidate\n          ?', "1'h0\n          ?"),
                       ('mutation-denied', 'else if (allowed)', 'else if (1)')]
        if unit == 'InstructionCache' and manifest['parameters'].get('enableBurstRefill'):
            original = sources[module + '.sv']
            if banks > 1:
                checks += [('mutation-hold', 'assign downstream_request_valid = downstream_request_valid_0;', 'assign downstream_request_valid = downstream_request_valid_0 & ~cancel;'),
                           ('mutation-word', "word <= word + 4'h2;", "word <= word + 4'h4;"),
                           ('mutation-invalidate', 'invalidate\n          ?', "1'h0\n          ?"),
                           ('mutation-denied', 'else if (allowed)', 'else if (1)'),
                           ('mutation-line-fault', 'wire         lineFault =', "wire         lineFault = 1'h0; wire _formal_orig_lineFault =")]
            else:
                step = re.search(r"if \(filling & ~\w+\)\n\s+word <= word \+ 4'h1;", original).group()
                checks += [('mutation-hold', 'assign downstream_request_valid = downstream_request_valid_0;', 'assign downstream_request_valid = downstream_request_valid_0 & ~cancel;'),
                           ('mutation-word', step, step.replace("4'h1", "4'h2")),
                           ('mutation-invalidate', 'invalidate\n          ?', "1'h0\n          ?"),
                           ('mutation-denied', 'else if (allowed)', 'else if (1)'),
                           ('mutation-line-fault', '? lineFault', "? 1'h0")]
        if unit == 'InstructionCache' and banks > 1:
            read = re.findall(r'\.R0_en\s*\(.*?\)(?=\s*,)', arrays[-1], re.S)[0]
            count = re.search(r'assign upstream_response_bits_count =[^;]+;', sources[module + '.sv']).group()
            checks += [('mutation-bank-read', read, read.replace('(', "(1'h0 & (", 1) + ')'),
                       ('mutation-count', count, 'assign upstream_response_bits_count = 1;')]
        if name == 'DataCacheWriteback':
            original = sources[module + '.sv']
            if manifest['parameters'].get('dCacheRefillBytes') == 64:
                checks[1:2] = [(f'cover-{i}', before, after) for i in range(4)]
            store_update = re.search(r'wire\s+storeUpdating\s*=[^;]+;', original).group()
            checks += [('mutation-store-missing', store_update, store_update.replace('storeHit', "1'h0"))]
            dirty_ports = instance_ports(original, *cache_memories[-1][:2])[0][0]
            dirty_data = re.search(r'\.W0_data\s*\(.*?\)(?=\s*,|\s*$)', dirty_ports, re.S).group()
            word_output = re.search(r'assign probe_response_bits_word =[^;]+;', original).group()
            checks += [('prove-storage-shape', before, after), ('prove-storage-bytes', before, after),
                       ('prove-storage', before, after), ('cover-storage', before, after),
                       ('mutation-storage-mask', dirty_data, '.W0_data (8\'hff)'),
                       ('mutation-storage-word', word_output, word_output.replace('probeWord', "(probeWord ^ 3'h1)"))]
        if name == 'DataCache':
            original = sources[module + '.sv']
            store_update = re.search(r'wire\s+storeUpdating\s*=[^;]+;', original).group()
            store_data = re.search(r'\bdata & ~\(storeMask\[63:0\]\)[^\n]+', original).group()
            store_failure = re.search(r'storeComplete\s*&\s*responseFault', original).group()
            checks += [('mutation-store-update', store_update, store_update.replace('storeHit', "1'h0")),
                       ('mutation-store-mask', store_data, store_data.replace('storeMask[63:0]', "64'hffffffffffffffff")),
                       ('mutation-store-invalidate', store_update, store_update.replace('~invalidated', "1'h1")),
                       ('mutation-store-error', store_failure, store_failure.replace('responseFault', "1'h0"))]
            retry = re.search(r'wire\s+\w+\s*=\s*expanded & responseFault;', sources[module + '.sv']).group()
            expanded_update, = [update for update in re.findall(r'expanded <=[^;]+;', sources[module + '.sv']) if 'request_refillSize' in update]
            checks += [('mutation-refill-permission', expanded_update, re.sub(r'\(request_refillSize == 3\x27h3 \| (?:\w+|request_refillSize == 3\x27h6)\)', "1'h1", expanded_update)),
                       ('mutation-refill-retry', retry, retry.replace('expanded & responseFault', "1'h0")),
                       ('mutation-read-offset', "{58'h0, request_address[2:0], 3'h0}", "64'h0")]
            write_enable = re.search(r'\.W0_en\s*\([^\n]+\)', data_ports[0][0]).group()
            checks += [('mutation-hold', 'assign downstream_request_valid =',
                        'assign downstream_request_valid = ~invalidate_valid &'),
                       ('mutation-allocation', data_ports[0][0], data_ports[0][0].replace(write_enable, '.W0_en (1\'h1)')),
                       ('mutation-authorization', (re.search(r'wire\s+eligible\s*=', sources[module + '.sv']) or re.search(r'wire\s+eligible_layerCapture\s*=', sources[module + '.sv'])).group(),
                        (re.search(r'wire\s+eligible\s*=', sources[module + '.sv']) or re.search(r'wire\s+eligible_layerCapture\s*=', sources[module + '.sv'])).group() + " 1'h1 |"),
                       ('mutation-tag-lifetime', '{' + str(manifest['parameters']['dCacheBytes'] // 8) + '{sameTag}}',
                        '{' + str(manifest['parameters']['dCacheBytes'] // 8) + '{' + (re.search(r'\bsameTag\s*<=\s*(\w+);', original)[1] if re.search(r'\bsameTag\s*<=\s*(\w+);', original) else 'hit_0') + '}}'),
                       ('mutation-valid-hit', re.search(r'readWordValid\s*&\s*\w+', original).group(), re.sub(r'^readWordValid', "1'h1", re.search(r'readWordValid\s*&\s*\w+', original).group()))
                       if re.search(r'readWordValid\s*&\s*\w+', original) else
                       ('mutation-valid-hit', 'hit[0] & hit_0', "1'h1 & hit_0")]
            if manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
                checks.insert(2, ('cover-line', before, after))
                original = sources[module + '.sv']
                publish = re.search(r'wire\s+publish\s*=[^;]+;', original).group()
                line_fill = re.search(r'wire\s+lineFilling\s*=[^;]+;', original).group()
                line_grant = re.search(r'wire\s+(\w+)\s*=\s*request_refillSize == 3\x27h6;', original).group(1)
                line_candidate = (re.search(r'wire\s+lineCandidate\s*=[^;]+;', original) or
                                  re.search(rf'wire\s+\w+\s*=[^;]*&\s*{re.escape(line_grant)}[^;]*;', original)).group()
                write_address = re.search(r'\.W0_addr\s*\([^\n]+\)', data_ports[0][0]).group()
                line_update = next(update for update in re.findall(r'line <=[^;]+;', original) if 'reading' in update)
                checks += [('mutation-line-grant', line_candidate, line_candidate.replace('& ' + line_grant, "& 1'h1")),
                           ('mutation-line-publication', publish, 'wire publish = lineFilling;'),
                           ('mutation-line-invalidate', line_fill, line_fill.replace('~invalidated', "1'h1")),
                           ('mutation-line-address', write_address, write_address.replace('beat}', "3'h0}")),
                           ('mutation-line-retry', line_update, line_update.replace('<=', '<= fault |', 1))]
        if unit == 'ReadQueue':
            payload_modes = [f'prove-payload-bits-{bit}' for bit in range(0, 64, read_bit_step)] if manifest['parameters']['hartCount'] > 2 or manifest['parameters']['axiDataBits'] > 64 else ['prove-payload']
            storage_modes = [mode.replace('payload', 'storage') for mode in payload_modes]
            if read_bit_step == 4:
                payload_modes = [f'{mode}-ports-{port}' for mode in payload_modes for port in range(0, 32, 8)]
            response_modes = [f'prove-response-{port}' for port in range(0, 32, 8)] if read_slots > 2 and manifest['parameters']['hartCount'] == 16 else []
            checks[:1] = [(mode, before, after) for mode in ('prove-permission', 'prove-permission-hold', 'prove-read-data', 'prove-control', *response_modes, *storage_modes, *payload_modes)]
            if read_slots > 1:
                checks += [('prove-schedule', before, after), ('cover-schedule', before, after)]
            if manifest['parameters']['hartCount'] > 2:
                cover_index = next(i for i, check in enumerate(checks) if check[0] == 'cover')
                checks[cover_index:cover_index+1] = [('cover-global', before, after)] + [(f'cover-harts-{hart}', before, after) for hart in range(0, manifest['parameters']['hartCount'], 4)]
            original = sources[module + '.sv']
            if read_slots > 1:
                selected = [m for m in re.findall(r'address(?:Next|Slot) <=[^;]+;', original)
                            if not re.search(r"<=\s*(?:\d+'[hd])?0\s*;", m)][-1]
                checks.append(('mutation-schedule', selected, selected.split('<=', 1)[0] + '<= 0;'))
            shifted = re.search(r'wire\s+\[[^]]+\]\s+shifted\s*=[^;]+;', original).group()
            offset = re.search(r'request_address\[[^]]+\]', shifted).group()
            checks.append(('mutation-lane', shifted, shifted.replace(offset, "6'h0")))
            permission = re.search(r'wire rq_dut_permission_0 = (\w+);', body)[1]
            update = re.search(r'wire\s+' + permission + r'\s*=[^;]+;', original).group()
            checks.append(('mutation-permission', update, update.split('=', 1)[0] + "= 1'h1;"))
            peer = min(2, 2 * manifest['parameters']['hartCount'] - 1)
            update = re.search(rf'assign ports_{peer}_response_valid\s*=[^;]+;', original).group()
            checks.append(('mutation-route', update, f'assign ports_{peer}_response_valid = ports_0_response_valid;'))
            for mode, signal in (('tag', 'ports_0_response_bits_tag'), ('data', 'ports_0_response_bits_data'), ('id', 'ar_bits_id')):
                update = re.search(r'assign ' + signal + r'\s*=[^;]+;', original).group()
                checks.append(('mutation-' + mode, update, 'assign ' + signal + f" = {int(mode == 'id')};"))
            if manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes') == 64:
                update = re.search(r'assign ports_0_response_bits_last\s*=[^;]+;', original).group()
                checks.append(('mutation-line-last', update, 'assign ports_0_response_bits_last = 1;'))
                if manifest['parameters']['axiDataBits'] < 512:
                    update = re.search(r'ports_0_response_ready[^;]*?beat\s*<=\s*beat \+ 3\x27h1;', original).group()
                    checks.append(('mutation-line-count', update, update.replace("+ 3'h1", "+ 3'h0")))
                if manifest['parameters']['axiDataBits'] > 64:
                    update = re.findall(r'(?:else if \([^;]*?\)\s*)?slice <=[^;]+;', original)[-1]
                    checks.append(('mutation-line-order', update, re.sub(r'slice <=[^;]+;', 'slice <= 0;', update)))
            checks.append(('mutation-sticky-fault', 'fault | poisoned', 'poisoned'))
            update = re.search(r'assign empty\s*=[^;]+;', original).group()
            checks.append(('mutation-fault-release', update, update.replace('~poisoned', "1'h1")))
            if read_slots > 2:
                checks.append(('mutation-capacity', 'assign empty =', f'assign empty = (state{read_suffixes[-1]} != 0) |'))
        if unit == 'Coherence':
            failure = re.search(r'wire\s+writebackFault\s*=[^;]+;', sources[module + '.sv']).group()
            checks += [('mutation-probe-offer', 'assign probe_0_request_valid =', "assign probe_0_request_valid = 1'h0 &"),
                       ('mutation-acknowledgement', 'assign probe_0_response_ready =', "assign probe_0_response_ready = 1'h1 |"),
                       ('mutation-writeback-error', failure, "wire writebackFault = 1'h0;")]
        if name == 'PipelineBackend' and manifest['parameters']['issueWidth'] > 1:
            checks[:1] = [(f'prove-bits-{bit}', before, after) for bit in range(0, pipeline_identity_bits(manifest['parameters']), 4 if manifest['parameters']['issueWidth'] == 3 else 8)]
        if name == 'PipelineBackend' and (manifest['parameters']['issueWidth'] > 1 or manifest['parameters'].get('loadQueueEntries', 1) == 2 or manifest['parameters'].get('enableBranchPrediction')):
            checks[:0] = [('prove-control', before, after), ('prove-owned', before, after), ('prove-forward', before, after)]
            checks = [('prove-identity' if mode == 'prove' else mode, *rest) for mode, *rest in checks]
            checks.sort(key=lambda check: check[0].startswith('prove'))
        if name == 'WfiFrontend' and manifest['parameters'].get('branchPredictorEntries'):
            checks[:1] = [('prove-predictor', before, after), ('prove-query', before, after), ('prove-control', before, after),
                          *((f'prove-bits-{bit}', before, after) for bit in range(0, 301, 8))]
            if manifest['parameters']['branchPredictorEntries'] == 16:
                position = next(i for i, check in enumerate(checks) if check[0] == 'cover')
                checks[position:position+1] = [(f'cover-{i}', before, after) for i in range(body.count('cover('))]
            for field in ('tags', 'targets'):
                updates = re.findall(r'\b' + field + r'_0 <=[^;]+;', original)
                update = next(update for update in reversed(updates) if original.count(update) == 1)
                checks.append(('mutation-predictor-' + field, update, field + "_0 <= 0;"))
            high_update = re.search(r'\bbhtHigh <=\s+bhtHigh[^;]+;', original).group()
            checks.append(('mutation-predictor-counters', high_update, 'bhtHigh <= 0;'))
            update = re.search(r'bhtValid <= prediction_clear \?[^;]+;', original).group()
            checks.append(('mutation-predictor-clear', update, update.replace('prediction_clear', "1'b0", 1)))
        elif name == 'WfiFrontend' and manifest['parameters']['issueWidth'] >= 2 and manifest['parameters'].get('iCacheBytes') and not manifest['parameters'].get('enableC'):
            wfi_bits = 236 + int(bool(manifest['parameters'].get('enableBranchPrediction')))
            checks[:1] = [('prove-control', before, after), *((f'prove-bits-{bit}', before, after) for bit in range(0, wfi_bits, 16))]
        if name == 'HypervisorTranslation' and checks[0][0] in ('prove-shape', 'prove-control'):
            (directory / 'hypervisortranslation-input.sv').write_text(files[module + '.sv'])
        proof_top = top
        for check in checks:
            top = proof_top
            files.pop('witness.sv', None)
            files.pop('pair.sv', None)
            if name in ('HypervisorBackend', 'HypervisorTranslation'): files.pop('wrapper.sv', None)
            mode, before, after, *target = check
            if mutations is not None and mode not in mutations:
                continue
            parents = set()
            mutated_file = target[0] if target else module + '.sv'
            mutating = mode.startswith('mutation')
            proving = mode.startswith('prove')
            witness = ({'WfiBackend': wfi_witness, 'SynchronizationBackend': synchronization_witness,
                        'InterruptBackend': interrupt_witness, 'CsrBackend': csr_witness, 'CounterBackend': counter_witness,
                        'HypervisorBackend': hypervisor_backend_witness}.get(name) or
                       (pipeline_witness if name == 'PipelineBackend' and (mode.startswith('cover') or mutating) else None) or
                       (resource_witness if name == 'Backend' else None)) if not proving else None
            work = directory / f'{name.lower()}-{mode}'
            work.mkdir(exist_ok=True)
            for filename, text in files.items():
                if name == 'HypervisorTranslation' and mutating and filename == module + '.sv':
                    banks = translation_banks(manifest['parameters'])
                    bank, valid, _, _, owner = banks[0] if banks else ('tlb', None, None, 0, None)
                    negative_prefix = {'mutation-guest-return': 'assert(level == h_vs_level);',
                              'mutation-guest-permit': 'assert($past(h_ordinary && formal_permit && !h_cancel));',
                              'mutation-cache-global': f'assert({{{bank}_0_vpn,',
                              'mutation-cache-flush': f'assert({valid} == 0 &&' if manifest['parameters'].get('dTlbEntries') == 4 else None,
                              'mutation-cache-granule': f'assert(h{owner or 0}_packet =='}.get(mode)
                    if not any(bank[4] is not None for bank in translation_banks(manifest['parameters'])): negative_prefix = None
                    negative_prefix = {'mutation-type-enable': 'assert({address, level, walkPhase, fault, pageFault, guestFault} ==',
                        'mutation-type-priority': 'assert(h1_packet ==', 'mutation-table-type': 'assert(memory_request_bits_pbmt ==',
                        'mutation-guest-napot': 'assert({address, level, walkPhase, fault, pageFault, guestFault} ==',
                        'mutation-management-dirty': 'assert({address, level, walkPhase, fault, pageFault, guestFault} ==',
                        'mutation-management-pmp': 'assert($past(formal_pmp_management =='}.get(mode, negative_prefix)
                    if negative_prefix:
                        selected = [m[0] for m in re.finditer(r'\bassert\([^;]+;', text) if m[0].startswith(negative_prefix)]
                        assert len(selected)==1, 'Missing consuming negative property'
                        text = re.sub(r'\bassert\([^;]+;', lambda m: m[0] if m[0]==selected[0] else 'assert(1);', text)
                if unit == 'Translation' and proving and mode not in ('prove', 'prove-shape') and filename == module + '.sv':
                    if mode not in ('prove-control', 'prove-state'):
                        parents.add('prove-control')
                    def payload_bank(match):
                        owner = re.match(r'assert\((?:\$stable\(\{|\{)?(tlb|instructionTlb|dataTlb|atomicTlb)_\d+_(?:vpn|asid)\b', match[0])
                        return owner[1] if owner else None
                    inventory = [payload_bank(m) for m in re.finditer(r'\bassert\([^;]+;', text)]
                    assert {bank: inventory.count(bank) for bank in translation_sizes} == {bank: size * (2 + int(name != 'HypervisorTranslation' and bank == 'tlb' and bool(manifest['parameters'].get('asidBits')))) for bank, size in translation_sizes.items()} and set(inventory) - {None} == set(translation_sizes), 'Incomplete translation payload inventory'
                    def partition_translation(match):
                        bank = payload_bank(match)
                        if mode in ('prove-control', 'prove-state'): return 'assert(1);' if bank else match[0]
                        return (match[0] if mode == 'prove-' + bank else 'assert(1);') if bank else match[0].replace('assert(', 'assume(', 1)
                    text = re.sub(r'\bassert\([^;]+;', partition_translation, text)
                if name == 'CsrBackend' and filename == module + '.sv' and not proving:
                    changing = mode == 'cover-2' and (manifest['parameters'].get('enableInterrupts') or manifest['parameters'].get('enableCounters'))
                    if not changing or manifest['parameters'].get('enableInterrupts'):
                        text = text.replace('endmodule', f'  always @* assume(csr_bit=={11 if changing else 0});\nendmodule', 1)
                    if mode.startswith('cover-'):
                        text = partition_covers(text, int(mode.rsplit('-', 1)[-1]), body.count('cover('))
                if name == 'RvfiExecute' and filename == 'wrapper.sv':
                    insn = mode.rsplit('-', 1)[-1]
                    text = text.replace('RVFI_MODEL', insn).replace('RVFI_ENCODING', {'add':'00000033','sub':'40000033','andn':'40007033'}[insn])
                if name == 'WfiFrontend' and mode.startswith('cover-') and filename == module + '.sv':
                    text = partition_covers(text, int(mode.rsplit('-', 1)[1]), body.count('cover('))
                if name in ('CounterCsr', 'CounterBackend', 'HypervisorCsr', 'HypervisorBackend', 'HypervisorTranslation', 'LsuContext', 'DebugCsr') and mode.startswith('cover-') and filename == module + '.sv':
                    text = partition_covers(text, int(mode.rsplit('-', 1)[1]), body.count('cover('))
                if name == 'LsuContext' and not proving and filename == module + '.sv':
                    text = text.replace('endmodule', '''  always @* begin
    assume(privilege != 2 && (!virtualMode || privilege <= 1));
    if (input_valid) assume(((input_bits_instruction_instruction == 32'h68304073 && virtualMode) || input_bits_instruction_instruction == 32'h00006003) &&
      input_bits_load && !input_bits_store && !input_bits_atomic && input_bits_memorySize == 2 && input_bits_unsignedLoad && !input_bits_instruction_fault);
  end
endmodule''', 1)
                if name == 'DebugCsr' and mode in ('mutation-virtual-entry', 'mutation-virtual-return', 'mutation-guest-ebreak') and filename == module + '.sv':
                    entering = mode == 'mutation-virtual-entry'
                    text = text.replace('endmodule', f'''  reg [3:0] debug_witness_cycle = 0;
  always @(posedge clock) if (debug_witness_cycle != 15) debug_witness_cycle <= debug_witness_cycle + 1;
  always @* begin
    assume(reset == (debug_witness_cycle == 0) && !trap && !sret && debug_cause == 3);
    assume(write == (debug_witness_cycle == {1 if entering else 2}) && writeAddress == 12'h{'300' if entering else '7b0'});
    assume(writeData == 64'h{('8000000800' if entering else '20021' if mode == 'mutation-guest-ebreak' else '21')});
    assume(mret == {('(debug_witness_cycle == 2)' if entering else '0')});
    assume(debug_enter == (debug_witness_cycle == {3 if entering else 1}) && debug_dret == {('0' if entering else '(debug_witness_cycle == 3)')});
  end
endmodule''', 1)
                if name == 'HypervisorCsr' and not proving and filename == module + '.sv':
                    text = text.replace('endmodule', '''  always @* assume(!write || (writeAddress[11:10]!=3 && (writeAddress[9:8]<=privilege ||
    (writeAddress[9:8]==2 && !virtualMode && privilege==1))));
endmodule''', 1)
                    if mode in ('mutation-guest-cause', 'mutation-guest-bank', 'mutation-guest-address', 'mutation-implicit'):
                        interrupt = mode == 'mutation-guest-cause'
                        values = [(0x603,4),(0x304,4),(0x645,4),(0x200,2),(0x300,0x8000000800)] if interrupt else [
                            (0x302,1 << (13 if mode=='mutation-guest-bank' else 21)),
                            *(([(0x602,1 << 13)]) if mode=='mutation-guest-bank' else []),(0x300,1 << 39)]
                        writes = ''.join(f"hc_witness_cycle=={n} ? 12'h{a:x} : " for n,(a,_) in enumerate(values,1))+"12'd0"
                        payload = ''.join(f"hc_witness_cycle=={n} ? 64'h{v:x} : " for n,(_,v) in enumerate(values,1))+"64'd0"
                        returned, taken = len(values)+1, len(values)+2
                        cause = 0x8000000000000002 if interrupt else 13 if mode=='mutation-guest-bank' else 21
                        text = text.replace('endmodule', f'''  reg [3:0] hc_witness_cycle=0;
  always @(posedge clock) if(hc_witness_cycle!=15) hc_witness_cycle<=hc_witness_cycle+1;
  always @* begin
    assume(reset==(hc_witness_cycle==0));
    assume(write==(hc_witness_cycle>=1 && hc_witness_cycle<={len(values)}));
    assume(writeAddress==({writes}) && writeData==({payload}));
    assume(mret==(hc_witness_cycle=={returned}) && !sret);
    assume(trap==(hc_witness_cycle=={taken}) && trapCause==64'h{cause:x});
    assume(trapValue==64'h{0 if interrupt else 0x4000:x} && trapGuestValue==62'h{0 if interrupt else 0x1000:x} && trapGva=={int(not interrupt)});
    assume(trapImplicitRead=={int(mode=='mutation-implicit')});
    assume(!interrupts_external && !interrupts_timer && !interrupts_software);
    {f'if(hc_witness_cycle=={taken}) assert(interruptPending && interruptCause==trapCause);' if interrupt else ''}
  end
endmodule''', 1)
                if name == 'CounterCsr' and mode in ('mutation-pending', 'mutation-filter-vs') and filename == module + '.sv' and manifest['parameters'].get('enableHypervisorMode'):
                    vs_filter = mode == 'mutation-filter-vs'
                    write_cycles = 'cc_witness_cycle==1 || cc_witness_cycle==2' + ('' if vs_filter else ' || cc_witness_cycle==3')
                    addresses = "cc_witness_cycle==1 ? 12'h323 : 12'h300" if vs_filter else "cc_witness_cycle==1 ? 12'h323 : cc_witness_cycle==2 ? 12'hb03 : 12'h344"
                    payload = "cc_witness_cycle==1 ? 64'h0800000000000001 : 64'h0000008000000800" if vs_filter else "cc_witness_cycle==1 ? 64'd1 : cc_witness_cycle==2 ? 64'hffffffffffffffff : 64'd0"
                    text = text.replace('endmodule', f'''  reg [3:0] cc_witness_cycle=0;
  always @(posedge clock) if(cc_witness_cycle!=15) cc_witness_cycle<=cc_witness_cycle+1;
  always @* begin
    assume(reset==(cc_witness_cycle==0));
    assume(!trap && {'mret==(cc_witness_cycle==3)' if vs_filter else '!mret'} && !sret && retiredCount==0);
    assume(write==({write_cycles}));
    assume(writeAddress==({addresses}));
    assume(writeData==({payload}));
  end
endmodule''', 1)
                if name == 'WfiFrontend' and filename == module + '.sv' and manifest['parameters'].get('branchPredictorEntries'):
                    if mode == 'prove-predictor':
                        text = re.sub(r'\bassert\([^;]+;', lambda m: m[0] if re.search(r'front_(?:valid|tag|targets|counters|conditional)', m[0]) else 'assert(1);', text)
                    elif mode in ('prove-query', 'prove-control') or mode.startswith('prove-bits-'):
                        parents.add('prove-predictor')
                        model = predictor_state(manifest['parameters'])
                        assert text.count(model) == 1
                        text = text.replace(model, predictor_state(manifest['parameters'], abstract=True))
                        if mode == 'prove-query':
                            text = re.sub(r'\bassert\([^;]+;', lambda m: m[0] if 'query_' in m[0] else 'assert(1);', text)
                        else:
                            parents.add('prove-query')
                            words = (4 if manifest['parameters']['issueWidth'] >= 2 else 1) if manifest['parameters'].get('iCacheBytes') and not manifest['parameters'].get('enableC') else 1
                            fqueries = frontend_queries(sources[module + '.sv'], words)
                            if all(t == 'finalTarget' for _, _, t in fqueries):
                                text, count = re.subn(r'\bwire\s+(\[[^]]+\]\s+)?finalTarget\s*=[^;]+;',
                                    lambda m: '(* anyseq *) reg ' + (m[1] or '') + 'finalTarget;', text)
                                assert count == 1, 'Unknown prediction cutpoint'
                                for lane, (_, taken, _) in enumerate(fqueries):
                                    text, count = re.subn(r'\bwire\s+(\[[^]]+\]\s+)?' + taken + r'\s*=[^;]+;',
                                        lambda m: '(* anyseq *) reg ' + (m[1] or '') + taken + f'; always @* assume({lane} < _fetch_output_bits_count || !{taken});', text)
                                    assert count == 1, 'Unknown prediction cutpoint'
                                    text, count = re.subn(r'wire front_predict_' + str(lane) + r' =[^;]+;', f'wire front_predict_{lane} = {taken} && !_fetch_output_bits_fault;', text)
                                    assert count == 1
                                    text, count = re.subn(r'wire \[63:0\] front_prediction_pc_' + str(lane) + r' =[^;]+;', f'wire [63:0] front_prediction_pc_{lane} = finalTarget;', text)
                                    assert count == 1
                            else:
                                for lane, (_, taken, target) in enumerate(fqueries):
                                    for signal in (taken, target):
                                        text, count = re.subn(r'\bwire\s+(\[[^]]+\]\s+)?' + signal + r'\s*=[^;]+;',
                                            lambda m: '(* anyseq *) reg ' + (m[1] or '') + signal + ';', text)
                                        assert count == 1, 'Unknown prediction cutpoint'
                                    text, count = re.subn(r'wire front_predict_' + str(lane) + r' =[^;]+;', f'wire front_predict_{lane} = {taken} && !_fetch_output_bits_fault;', text)
                                    assert count == 1
                                    text, count = re.subn(r'wire \[63:0\] front_prediction_pc_' + str(lane) + r' =[^;]+;', f'wire [63:0] front_prediction_pc_{lane} = {target};', text)
                                    assert count == 1
                            text = re.sub(r'assert\(query_[^;]+;', 'assert(1);', text)
                        if mode == 'prove-control':
                            text = re.sub(r'\bassert\([^;]+;', lambda m: 'assert(1);' if '[front_bit]' in m[0] else m[0], text)
                        elif mode.startswith('prove-bits-'):
                            parents.add('prove-control')
                            text = re.sub(r'\bassert\([^;]+;', lambda m: m[0] if '[front_bit]' in m[0] else m[0].replace('assert(', 'assume(', 1), text)
                            declaration = '(* anyconst *) reg [8:0] front_bit;'
                            assert text.count(declaration) == 1
                            bit = int(mode.rsplit('-', 1)[1])
                            text = text.replace(declaration, f"(* anyconst *) reg [2:0] front_offset; wire [8:0] front_bit = 9'd{bit} + front_offset;")
                if name == 'WfiFrontend' and filename == module + '.sv' and not manifest['parameters'].get('branchPredictorEntries') and manifest['parameters']['issueWidth'] >= 2 and manifest['parameters'].get('iCacheBytes') and not manifest['parameters'].get('enableC'):
                    if mode == 'prove-control':
                        text = re.sub(r'\bassert\([^;]+;', lambda m: 'assert(1);' if '[front_bit]' in m[0] else m[0], text)
                    elif mode.startswith('prove-bits-'):
                        parents.add('prove-control')
                        text = re.sub(r'\bassert\([^;]+;', lambda m: m[0] if '[front_bit]' in m[0] else m[0].replace('assert(', 'assume(', 1), text)
                        bit = int(mode.rsplit('-', 1)[1])
                        text, cnt = re.subn(r'\(\* anyconst \*\) reg \[(\d+):0\] front_bit;',
                            lambda m: f"(* anyconst *) reg [3:0] front_offset; wire [{m[1]}:0] front_bit = {int(m[1])+1}'d{bit} + front_offset;", text)
                        assert cnt == 1
                if name == 'PipelineBackend' and (manifest['parameters']['issueWidth'] > 1 or manifest['parameters'].get('loadQueueEntries', 1) == 2 or manifest['parameters'].get('enableBranchPrediction')) and proving:
                    if mode != 'prove-control':
                        parents.add('prove-control')
                    if mode not in ('prove-control', 'prove-owned', 'prove-forward'):
                        parents.add('prove-owned')
                        parents.add('prove-forward')
                    def partition_pipeline(match):
                        s = match[0]
                        identity = '[pipeline_bit]' in s
                        forward = '== pipeline_operand_' in s
                        wide_meta = '_nextPc ==' in s or '_nextPc !=' in s or 'backend_lsu_second ==' in s
                        owned = 'pipeline_owned ==' in s
                        unrelated_data = any(k in s for k in ('pipeline_operand_', '_rdWrite', '_rd ==', '_rd !=', '_wdata_'))
                        if mode == 'prove-control':
                            return 'assert(1);' if identity or owned or wide_meta else s.split(' && ')[0] + ');' if forward else s
                        if mode == 'prove-owned':
                            return 'assert(1);' if identity or forward or wide_meta or unrelated_data else s if owned else s.replace('assert(', 'assume(', 1)
                        if mode == 'prove-forward':
                            return 'assert(1);' if identity or owned else s if forward or wide_meta else s.replace('assert(', 'assume(', 1)
                        return s if identity else 'assert(1);' if forward or wide_meta or unrelated_data else s.replace('assert(', 'assume(', 1)
                    text = re.sub(r'\bassert\([^;]+;', partition_pipeline, text)
                if name == 'DataCacheWriteback' and 'storage' in mode:
                    if filename == module + '.sv':
                        if mutating:
                            text = re.sub(r'\bassert\([^;]+;', 'assert(1);', text)
                        elif proving:
                            text = text.replace('assert(', 'assume(')
                        authorization = writeback_storage_case(manifest['parameters'])
                        active = ('SHAPE', 'BYTES', 'FRAME').index({'prove-storage-shape': 'SHAPE', 'prove-storage-bytes': 'BYTES'}.get(mode, 'FRAME'))
                        if proving:
                            parents.update(('prove', 'prove-storage-shape', 'prove-storage-bytes')[:active+1])
                        for position, role in enumerate(('SHAPE', 'BYTES', 'FRAME')):
                            if proving and position > active:
                                authorization = re.sub(r'AUTH_' + role + r'\([^;]+;', 'assert(1);', authorization)
                            authorization = authorization.replace('AUTH_' + role + '(', 'assume(' if proving and position < active else 'assert(')
                        text = text.replace('endmodule', authorization + '\nendmodule', 1)
                        for memory, instance, prefix in cache_memories[1:]:
                            watch = 'auth_watched' + ('[' + str((manifest['parameters']['dCacheBytes'] // 8 - 1).bit_length()-1) + ':3]' if prefix == 'TAG' else '')
                            text, bound = re.subn(r'(' + memory + r'\s+' + instance + r'\s*\()',
                                rf'\1 .formal_watch({watch}), .formal_value(auth_native_{"tag" if prefix == "TAG" else "dirty"}),', text)
                            assert bound == 1
                    elif filename in watched_types:
                        text = license + watched_memory_model(sources[filename])
                if unit == 'MemoryFabric' and filename == 'DitDahA1ReadQueue.sv' and mode.startswith(('prove-ports-', 'prove-tags', 'prove-stability-')):
                    text = text.replace('assert(', 'assume(')
                if unit == 'MemoryFabric' and filename == module + '.sv' and mode.startswith('prove-'):
                    if mode != 'prove-control':
                        parents.add('prove-control')
                    if mode.startswith(('prove-tags', 'prove-stability-')):
                        parents.update(port_modes)
                    if mode.startswith('prove-stability-'):
                        parents.update(tag_modes)
                    def partition_fabric(match):
                        expression = match[0]
                        port = re.search(r'\b((?:instruction|data)_\d+)_response_bits_data\b', expression)
                        endpoint = re.search(r'\b(instruction|data)_(\d+)_', expression)
                        tag = 'tag' in expression
                        tag_control = 'fabric_tags[' in expression and '!=' in expression
                        if mode == 'prove-control': return 'assert(1);' if port or port_modes and endpoint and not tag_control else expression
                        if mode.startswith('prove-ports-'):
                            if port or tag: return 'assert(1);'
                            if not endpoint: return expression.replace('assert(', 'assume(', 1)
                            first = int(mode.rsplit('-', 1)[1])
                            index = 2 * int(endpoint[2]) + int(endpoint[1] == 'data')
                            return expression if first <= index < first + 8 else 'assert(1);'
                        if mode.startswith('prove-tags'):
                            if port: return 'assert(1);'
                            if not tag: return expression.replace('assert(', 'assume(', 1)
                            if tag_control:
                                return expression.replace('assert(', 'assume(', 1)
                            if mode != 'prove-tags':
                                bit = int(mode.rsplit('-', 1)[1])
                                expression = re.sub(r'(formal_queue(?:_slot)?_tags)\[(\d+)\+:8\]', lambda m: f'{m[1]}[{int(m[2])+bit}]', expression)
                                expression = re.sub(r'fabric_tags\[(\d+)\]', rf'fabric_tags[\1][{bit}]', expression)
                                expression = re.sub(r'\b(\w*(?:_tag|_tag_\d+))\b', rf'\1[{bit}]', expression)
                            return expression
                        if not port: return expression.replace('assert(', 'assume(', 1)
                        i = int(mode.rsplit('-', 1)[1])
                        return expression if port[1] == f"{'instruction' if i % 2 == 0 else 'data'}_{i//2}" else 'assert(1);'
                    text = re.sub(r'\bassert\([^;]+;', partition_fabric, text)
                if unit == 'MemoryFabric' and filename == module + '.sv' and port_modes and mode in ('cover', 'cover-response'):
                    text = re.sub(r'\bcover\([^;]+;', lambda m: m[0] if ('fabric_single && |fabric_replied' in m[0]) == (mode == 'cover-response') else 'begin end', text)
                if unit == 'MemoryFabric' and filename == module + '.sv' and mode in ('cover', 'cover-response', 'mutation', 'mutation-drain', 'mutation-isolation', 'mutation-fairness') and manifest['parameters']['hartCount'] == 16:
                    base = next((int(r['base']) + 7) & ~7 for r in manifest['parameters']['memoryRegions'] if r['executable'] and r['writable'] and not r['device'] and
                                (mode != 'mutation' or r['atomic']) and
                                ((int(r['base']) + 7) & ~7) + 8 <= int(r['base']) + int(r['size']))
                    read_base = next((int(r['base']) + 7) & ~7 for r in manifest['parameters']['memoryRegions'] if r['executable'] and r['readable'] and not r['device'] and (not manifest['parameters'].get('dCacheWriteback') or not r.get('dataCacheable')))
                    guidance = '  (* anyconst *) reg fabric_read_scenario;\n  always @* begin\n    assume(fabric_read_scenario || data_15_request_valid);\n    assume(axi_ar_ready && axi_r_bits_data == 0 && axi_r_bits_resp == 0 && axi_r_bits_last);\n'
                    if mutating:
                        guidance += f'    assume(fabric_read_scenario == {int(mode != "mutation")});\n'
                    readers = 1 if mode == 'mutation-isolation' else read_slots
                    for port in range(32):
                        prefix = f'{"instruction" if port % 2 == 0 else "data"}_{port//2}_request'
                        if port != 31:
                            guidance += f'    assume({prefix}_valid == {"fabric_read_scenario" if port % 2 == 0 and port // 2 < readers else "0"});\n'
                        guidance += f"    assume({prefix}_bits_cacheOperation == 0 && {prefix}_bits_address == 64'd{base if port == 31 else read_base} && {prefix}_bits_size == {3 if port == 31 else 2} && {prefix}_bits_tag == 0 && {prefix}_bits_data == 0 && {prefix}_bits_mask == 255);\n"
                        guidance += f'    assume({prefix}_bits_atomic == {int(port == 31 and mode == "mutation")} && {prefix}_bits_atomicOperation == 0 && {prefix}_bits_write == {int(port == 31)} && {prefix}_bits_fetch == {int(port != 31)});\n'
                    text = text.replace('\nendmodule', '\n' + guidance + '  end\nendmodule')
                if unit == 'MemoryFabric' and filename == module + '.sv' and mode == 'mutation-cache-routing':
                    base = cache_routing_base
                    guidance = f"  always @* begin assume(data_0_request_valid && data_0_request_bits_cacheOperation == 2 && data_0_request_bits_address == 64'd{base} && data_0_request_bits_size == 3 && !data_0_request_bits_write && !data_0_request_bits_atomic && !data_0_request_bits_fetch);\n"
                    for port in range(2 * manifest['parameters']['hartCount']):
                        if port != 1:
                            guidance += f'    assume(!{"instruction" if port % 2 == 0 else "data"}_{port//2}_request_valid);\n'
                    text = text.replace('\nendmodule', '\n' + guidance + '  end\nendmodule')
                if unit == 'MemoryFabric' and filename == module + '.sv' and mode == 'mutation-data' and manifest['parameters']['hartCount'] > 2:
                    region = next(r for r in manifest['parameters']['memoryRegions'] if r['executable'] and not r['device'] and int(r['size']) >= 4)
                    guidance = f'''  reg fabric_witness_pending = 0;
  always @(posedge clock) if (reset) fabric_witness_pending <= 0;
    else if (axi_ar_valid && axi_ar_ready) fabric_witness_pending <= 1;
    else if (axi_r_valid && axi_r_ready) fabric_witness_pending <= 0;
  always @* begin
    assume(instruction_0_request_valid && !instruction_0_response_ready && axi_ar_ready && fabric_bit == 0);
    assume(!instruction_0_request_bits_write && !instruction_0_request_bits_atomic && instruction_0_request_bits_fetch);
    assume(instruction_0_request_bits_size == 2 && instruction_0_request_bits_address == 64'd{(int(region['base']) + 3) & ~3});
    assume(axi_r_valid == fabric_witness_pending && axi_r_bits_id == 0 && axi_r_bits_last && axi_r_bits_resp == 0);
'''
                    for port in range(1, 2 * manifest['parameters']['hartCount']):
                        guidance += f'    assume(!{"instruction" if port % 2 == 0 else "data"}_{port//2}_request_valid);\n'
                    text = text.replace('\nendmodule', '\n' + guidance + '  end\nendmodule')
                if unit == 'Axi' and filename == module + '.sv' and mode in ('prove-control', 'prove-payload-state', *axi_output_modes()):
                    if mode != 'prove-control':
                        parents.add('prove-control')
                    if mode.startswith('prove-payload-output-'):
                        parents.add('prove-payload-state')
                    def partition_axi(match):
                        expression = match.group()
                        payload = re.search(r'\b(request_data|old_value|axi_w_bits_data|memory_response_bits_data|block)\b', expression)
                        if mode == 'prove-control':
                            return 'assert(1);' if payload else expression
                        output = 'axi_w_bits_data' in expression
                        output_mode = mode.startswith('prove-payload-output-')
                        selected = payload and (output if output_mode else not output)
                        if selected and output_mode:
                            selection = '!is_rmw || !valid_rmw'
                            if mode != 'prove-payload-output-other':
                                operation, word = map(int, mode.rsplit('-', 2)[1:])
                                selection = f'is_rmw && valid_rmw && accepted_operation == {operation} && (accepted_size == 2) == {word}'
                            return f'if ({selection}) ' + expression
                        return expression if selected else expression.replace('assert(', 'assume(', 1)
                    text = re.sub(r'\bassert\([^;]+;', partition_axi, text)
                if unit == 'ReadQueue' and filename == module + '.sv':
                    read_body = "  (* anyconst *) reg [5:0] rq_bit;\n"
                    for slot, suffix in enumerate(read_suffixes):
                        expression = re.search(r'wire \[63:0\] rq_word_' + str(slot) + r' =[^;]+;', body).group()
                        read_body += expression + '\n'
                        lane_bits = (manifest['parameters']['axiDataBits'] // 8 - 1).bit_length()
                        offset = f'(request_address{suffix}[{lane_bits-1}:0] * 8 + rq_bit)'
                        expected = f"(request_size{suffix} <= 3 && rq_bit < (7'd8 << request_size{suffix}) && {offset} < {manifest['parameters']['axiDataBits']} && r_bits_data[{offset}])"
                        if manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes') == 64:
                            line = f"!request_write{suffix} && !request_atomic{suffix} && request_size{suffix} == 6 && (request_fetch{suffix} ? {int(bool(manifest['parameters'].get('enableBurstRefill')))} : {int(manifest['parameters'].get('dCacheRefillBytes') == 64)})"
                            stream_take = f'rStreamTake_{slot}' if re.search(rf'\brStreamTake_{slot}\b', sources[module + '.sv']) else "1'b0"
                            expected = f"(state{suffix} == 6 ? 1'b0 : ((state{suffix} == 3 || {stream_take}) && {line}) ? r_bits_data[rq_bit] : {expected})"
                        read_body += f'  always @* assert(rq_word_{slot}[rq_bit] == {expected});\n'
                    permission_body = '\n'.join(line for line in body.splitlines() if 'wire rq_permission_' in line or 'wire rq_dut_permission_' in line)
                    permission_body += '\n  always @* begin ' + ' '.join(f'assert(rq_dut_permission_{n} == rq_permission_{n});' for n in range(read_slots)) + ' end\n'
                    if mode in ('prove-schedule', 'cover-schedule', 'mutation-schedule'):
                        text = text.replace(body, read_schedule_case(read_slots) + '\n'.join(re.findall(r'wire (?:rq_dut_permission_\d|\[63:0\] rq_word_\d) =[^;]+;', body)))
                    elif mode in ('prove-permission', 'mutation-permission'):
                        text = text.replace(body, permission_body + '\n'.join(re.findall(r'wire \[63:0\] rq_word_\d =[^;]+;', body)))
                    elif mode == 'prove-permission-hold':
                        hold = '\n'.join(re.findall(r'wire (?:rq_dut_permission_\d|\[63:0\] rq_word_\d) =[^;]+;', body))
                        hold += '\n  reg permission_past = 0;\n  always @(posedge clock) begin\n    permission_past <= 1;\n    if (!permission_past) assume(reset); else assume(!reset);\n'
                        for slot, suffix in enumerate(read_suffixes):
                            hold += f'    if (permission_past && $past(!reset && state{suffix} != 0)) assert($stable(rq_dut_permission_{slot}));\n'
                            hold += f'    if (permission_past && $past(!reset && state{suffix} == 0) && state{suffix} == 2) assert(rq_dut_permission_{slot});\n'
                        text = text.replace(body, hold + '  end\n')
                    elif mode in ('prove-read-data', 'mutation-lane'):
                        text = text.replace(body, read_body)
                    else:
                        for slot, suffix in enumerate(read_suffixes):
                            text = re.sub(r'wire rq_permission_' + str(slot) + r' =[^;]+;',
                                          f'wire rq_permission_{slot} = rq_dut_permission_{slot};', text)
                        if mode == 'prove-control' or mode.startswith(('prove-response', 'prove-storage', 'prove-payload')):
                            parents.update(('prove-permission', 'prove-permission-hold', 'prove-read-data'))
                            if mode != 'prove-control':
                                parents.add('prove-control')
                            if mode.startswith(('prove-storage', 'prove-payload')):
                                parents.update(response_modes)
                            if mode.startswith('prove-payload'):
                                parents.add(mode.split('-ports-')[0].replace('payload', 'storage'))
                            for slot, suffix in enumerate(read_suffixes):
                                driver = re.search(r'wire rq_dut_permission_' + str(slot) + r' = (\w+);', body)[1]
                                shape = f'!request_write{suffix} && !request_atomic{suffix} && (request_size{suffix} <= 3 || (request_size{suffix} == 6 && (request_fetch{suffix} ? {int(bool(manifest["parameters"].get("enableBurstRefill")))} : {int(manifest["parameters"].get("dCacheRefillBytes") == 64)})))'
                                text, changed = re.subn(r'wire\s+' + driver + r'\s*=[^;]+;',
                                    f'(* anyseq *) reg rq_grant_{slot}; wire {driver} = rq_grant_{slot} && {shape};', text)
                                assert changed == 1
                                text = text.replace('\nendmodule', f'\n  always @(posedge clock) if (rq_past && $past(!reset && state{suffix} != 0)) assume($stable(rq_dut_permission_{slot}));\n  always @(posedge clock) if (rq_past && $past(!reset && state{suffix} == 0) && state{suffix} == 2) assume(rq_dut_permission_{slot});\nendmodule')
                            def partition(match):
                                expression = match.group()
                                payload = any(token in expression for token in ('rq_address', 'rq_offset', 'rq_data', 'rq_bit',
                                    *(() if manifest['parameters'].get('loadQueueEntries', 1) == 2 else ('rq_tag',))))
                                port = re.search(r'ports_(\d+)_', expression)
                                if mode == 'prove-control':
                                    return 'assert(1);' if payload or response_modes and port else expression
                                if mode.startswith('prove-response-'):
                                    if payload: return 'assert(1);'
                                    if not port: return expression.replace('assert(', 'assume(', 1)
                                    first = int(mode.rsplit('-', 1)[1])
                                    return expression if first <= int(port[1]) < first + 8 else 'assert(1);'
                                if not payload: return expression.replace('assert(', 'assume(', 1)
                                if mode.startswith('prove-storage'):
                                    return 'assert(1);' if 'ports_' in expression else expression
                                if port and '-ports-' in mode:
                                    first = int(mode.rsplit('-', 1)[1])
                                    if not first <= int(port[1]) < first + 8: return 'assert(1);'
                                return expression if 'ports_' in expression else expression.replace('assert(', 'assume(', 1)
                            text = re.sub(r'\bassert\([^;]+;', partition, text)
                        if mode.startswith(('prove-storage-bits-', 'prove-payload-bits-')):
                            declaration = '(* anyconst *) reg [5:0] rq_bit;'
                            assert text.count(declaration) == 1
                            bits = (read_bit_step - 1).bit_length()
                            text = text.replace(declaration, f"(* anyconst *) reg [{bits-1}:0] rq_bit_offset; "
                                                f"wire [5:0] rq_bit = {{{6-bits}'b0, rq_bit_offset}} + 6'd{mode.split('-bits-', 1)[1].split('-')[0]};")
                if unit == 'ReadQueue' and filename == module + '.sv' and mode.startswith('cover-') and mode != 'cover-schedule':
                    first_hart = None if mode == 'cover-global' else int(mode.rsplit('-', 1)[1])
                    def select_cover(match):
                        hart = re.search(r'rq_hart_(\d+)_', match[0])
                        selected = first_hart is not None and first_hart <= int(hart[1]) < first_hart + 4 if hart else first_hart is None
                        return match[0] if selected else ''
                    text = re.sub(r'^\s*cover\([^;\n]+;\n', select_cover, text, flags=re.M)
                    if read_slots > 2 and manifest['parameters']['hartCount'] == 16:
                        harts = [0, 1, 2, 15] if first_hart is None else range(first_hart, first_hart + 4)
                        region = next(r for r in manifest['parameters']['memoryRegions'] if not r['device'] and r['executable'] and
                                      ((int(r['base']) + 63) & ~63) + 64 <= int(r['base']) + int(r['size']))
                        guidance = '  always @* begin\n    assume(r_bits_data == 0 && rq_bit == 0);\n'
                        witnesses = ''
                        if first_hart is None:
                            witnesses = '  reg rq_full_seen = 0;\n  always @(posedge clock) if (reset) rq_full_seen <= 0; else if (&rq_waiting) rq_full_seen <= 1;\n'
                            guidance += '    assume(!r_valid || rq_full_seen);\n'
                        for port in range(32):
                            prefix = f'ports_{port}_request'
                            if port % 2 or port // 2 not in harts:
                                guidance += f'    assume(!{prefix}_valid);\n'
                            else:
                                witnesses += f'  reg rq_cover_sent_{port} = 0;\n  always @(posedge clock) if (reset) rq_cover_sent_{port} <= 0; else if (rq_accept_{port}) rq_cover_sent_{port} <= 1;\n'
                                guidance += f'    assume({prefix}_valid == !rq_cover_sent_{port} && ports_{port}_response_ready);\n'
                                guidance += f'    assume(!{prefix}_bits_write && !{prefix}_bits_atomic && {prefix}_bits_fetch);\n'
                                guidance += f"    assume({prefix}_bits_address == 64'd{(int(region['base']) + 63) & ~63} && {prefix}_bits_tag == 0);\n"
                                if first_hart is None:
                                    guidance += f'    assume({prefix}_bits_size == 2 || {prefix}_bits_size == 6);\n'
                        text = text.replace('\nendmodule', '\n' + witnesses + guidance + '  end\nendmodule')
                if unit == 'ReadQueue' and filename == module + '.sv' and mode in ('mutation', 'mutation-capacity'):
                    base = next((int(r['base']) + 3) & ~3 for r in manifest['parameters']['memoryRegions'] if r['executable'] and r['readable'] and not r['device'] and
                                ((int(r['base']) + 3) & ~3) + 4 <= int(r['base']) + int(r['size']))
                    readers = read_slots if mode == 'mutation-capacity' else 1
                    guidance = f'  always @* begin\n    assume(ar_ready == {int(mode == "mutation")} && !r_valid);\n'
                    for port in range(2 * manifest['parameters']['hartCount']):
                        prefix = f'ports_{port}_request'
                        guidance += f'    assume({prefix}_valid == {int(port < readers)} && !ports_{port}_response_ready);\n'
                        guidance += f"    assume(!{prefix}_bits_write && !{prefix}_bits_atomic && {prefix}_bits_fetch == {int(port % 2 == 0)} && {prefix}_bits_size == 2 && {prefix}_bits_address == 64'd{base});\n"
                    text = text.replace('\nendmodule', '\n' + guidance + '  end\nendmodule')
                if unit == 'ReadQueue' and filename == module + '.sv' and (mode.startswith('mutation-line-') or mode in ('mutation-sticky-fault', 'mutation-fault-release')):
                    line = mode.startswith('mutation-line-')
                    fetch = line and bool(manifest['parameters'].get('enableBurstRefill'))
                    region = next(r for r in manifest['parameters']['memoryRegions'] if not r['device'] and
                                  (r['executable'] if fetch else r['readable'] and (not line or r.get('dataCacheable'))) and int(r['size']) >= 128)
                    base = (int(region['base']) + 63) & ~63
                    size, identity = (6 if line else 2), ('(rq_poison ? 0 : 1)' if mode == 'mutation-fault-release' else '0')
                    last = f'(rq_beats[0] == {512 // manifest["parameters"]["axiDataBits"] - 1})' if line else 'rq_fault[0]' if mode == 'mutation-sticky-fault' else '1'
                    words = sum((part + 1) << (64 * part) for part in range(manifest['parameters']['axiDataBits'] // 64))
                    guidance = f'''  always @* begin
    assume(ports_0_request_valid && ports_0_response_ready && ar_ready);
    assume(!ports_0_request_bits_write && !ports_0_request_bits_atomic && ports_0_request_bits_fetch == {int(fetch)});
    assume(ports_0_request_bits_size == {size} && ports_0_request_bits_address == 64'h{base:x});
    assume(r_valid == (rq_waiting[0] && rq_count[0] == 0));
    assume(r_bits_id == {identity} && r_bits_last == {last} && r_bits_resp == 0);
    assume(r_bits_data == {manifest['parameters']['axiDataBits']}'h{words:x});
'''
                    for port in range(1, 2 * manifest['parameters']['hartCount']):
                        guidance += f'    assume(!ports_{port}_request_valid);\n'
                    text = text.replace('\nendmodule', '\n' + guidance + '  end\nendmodule')
                if unit == 'ReadQueue' and filename == module + '.sv' and mode in ('mutation-route', 'mutation-data', 'mutation-tag', 'mutation-id'):
                    region = next((r for r in manifest['parameters']['memoryRegions'] if r['readable'] and r['executable'] and not r['device'] and int(r['size']) >= 8 and int(r['base']) % 4 == 0), None)
                    if region is not None:
                        peer = min(2, 2 * manifest['parameters']['hartCount'] - 1)
                        constraints = [f'assume(r_valid == ($countones(rq_waiting) == {min(2, read_slots)}) && r_bits_id == 0 && r_bits_resp == 0 && r_bits_last);',
                                       f'assume(ar_ready && ports_0_response_ready && ports_{peer}_response_ready && rq_bit == 0);',
                                       f"assume(r_bits_data == {manifest['parameters']['axiDataBits']}'h{(1 << manifest['parameters']['axiDataBits']) - 1:x});"]
                        for port in range(2 * manifest['parameters']['hartCount']):
                            if port in (0, peer):
                                constraints.append(f'assume(ports_{port}_request_valid && ports_{port}_request_bits_tag == {37+port});')
                                constraints.append(f"assume(!ports_{port}_request_bits_write && !ports_{port}_request_bits_atomic && ports_{port}_request_bits_fetch == {int(port % 2 == 0)} && ports_{port}_request_bits_size == 2 && ports_{port}_request_bits_address == {manifest['parameters']['physicalAddressBits']}'d{int(region['base']) + 4});")
                            else:
                                constraints.append(f'assume(!ports_{port}_request_valid);')
                        guidance = '  always @* begin\n    ' + '\n    '.join(constraints) + '\n  end\n'
                        guidance += ('  always @(posedge clock) if (!reset && r_valid && r_ready)\n'
                                     f'    assert(rq_owned[0] && rq_sent[0]{" && rq_owned[1] && rq_sent[1] && owner != owner_0" if read_slots > 1 else ""});\n')
                        text = text.replace('\nendmodule', '\n' + guidance + 'endmodule')
                if unit == 'Backend' and proving and filename == 'DitDahA1Gpr.sv':
                    text = license + header(text)
                    for lane in range(manifest['parameters']['issueWidth']):
                        for operand in (1, 2):
                            text += f'\n(* anyseq *) reg [63:0] arbitrary_{operand}_{lane};\nassign rdata{operand}_{lane} = raddr{operand}_{lane} == 0 ? 0 : arbitrary_{operand}_{lane};\n'
                    text += '\nendmodule\n'
                if name == 'PipelineBackend' and mode.startswith('prove-bits-') and filename == module + '.sv':
                    text = pipeline_bits_proof(text, manifest['parameters'], int(mode.rsplit('-', 1)[1]))
                if name == 'WfiFrontend' and mutating and filename == module + '.sv' and manifest['parameters'].get('enableBranchPrediction'):
                    first = "32'h0080006f" if mode.startswith('mutation-prediction') else "32'h13"
                    words = (4 if manifest['parameters']['issueWidth'] >= 2 else 1) if manifest['parameters'].get('iCacheBytes') and not manifest['parameters'].get('enableC') else 1
                    guidance = f"  always @* assume(_fetch_output_bits_instruction == {first});\n"
                    if manifest['parameters'].get('branchPredictorEntries') and not mode.startswith('mutation-predictor-'):
                        guidance += f"  always @* assume(!prediction_valid && prediction_clear == {('invalidate' if manifest['parameters'].get('iCacheBytes') else '0')});\n"
                    if mode == 'mutation-restart' and words > manifest['parameters']['issueWidth']:
                        pend_name = '(pendingCount != 0)' if manifest['parameters'].get('iCacheBytes') and words > 1 and not manifest['parameters'].get('enableC') else 'pending'
                        guidance += f'''  always @* begin
    assume(!halt && !redirect && output_ready);
    assume(invalidate == (queued != 0 && {pend_name}));
    assume(_fetch_output_valid == (formal_fetch_pending && !front_flush));
    assume(!_fetch_output_bits_fault && _fetch_output_bits_count == formal_fetch_count);
  end
'''
                    for lane in range(1, words):
                        guidance += f"  always @* assume(_fetch_output_bits_following_{lane-1} == 32'h13);\n"
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if name == 'WfiFrontend' and mode.startswith('mutation-predictor-') and filename == module + '.sv':
                    guidance = "  reg [3:0] predictor_cycle = 0;\n  always @(posedge clock) if (reset) predictor_cycle <= 0; else if (predictor_cycle != 15) predictor_cycle <= predictor_cycle + 1;\n"
                    guidance += "  always @* begin assume(prediction_pc == 64'h100 && prediction_nextPc == 64'h108 && prediction_conditional && prediction_taken);\n"
                    guidance += f"    assume(prediction_valid == (predictor_cycle == 0) && prediction_clear == ({('predictor_cycle == 1' if mode == 'mutation-predictor-clear' else '0')})); end\n"
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if name == 'PipelineBackend' and mutating and filename == module + '.sv':
                    if mode == 'mutation-store-cancel':
                        early_sig = 'earlyRedirect' if re.search(r'\bwire\s+earlyRedirect\b', text) else 'lane0Mispred'
                        text = text.replace('endmodule', f'  reg backend_bad_cancel = 0;\n  always @(posedge clock) backend_bad_cancel <= !reset && {early_sig};\nendmodule', 1)
                    bit = 40 if mode in ('mutation', 'mutation-dual-owner') else 96 if mode == 'mutation-recovery-metadata' else 0
                    size = (pipeline_identity_bits(manifest['parameters'])-1).bit_length()
                    text = text.replace(f'(* anyconst *) reg [{size-1}:0] pipeline_bit;', f"wire [{size-1}:0] pipeline_bit = {size}'d{bit};")
                if name == 'PipelineBackend' and mode.startswith('cover') and filename == module + '.sv':
                    def cover_mode(expression):
                        return 'cover-atomic-retirement' if 'pipeline_atomic_complete' in expression else 'cover-dual' if expression.startswith('extraCount') else 'cover-drain' if expression.startswith('memoryFault') else 'cover-recovery' if expression.startswith(('earlyRedirect', 'lane0Mispred', 'commitResolved', '!commitPackets_0_instruction_fault')) else 'cover-memory' if expression.startswith('memoryPending') else 'cover-dependency' if 'decodedCount ==' in expression else 'cover'
                    text = re.sub(r'^\s*cover\((.*?)\);\n', lambda match: match[0] if cover_mode(match[1]) == mode else '', text, flags=re.M)
                if name == 'HypervisorTranslation' and filename == module + '.sv' and (mode.startswith('cover') or mutating):
                    atomic_only = [bank[0] for bank in translation_banks(manifest['parameters'])] == ['atomicTlb']
                    ppn_mask = ((1 << manifest['parameters']['physicalAddressBits']) - 1) >> 12
                    vs_root_mask = (1 << (44 + manifest['parameters'].get('asidBits', 0))) - 1
                    root_mask = ppn_mask | (((1 << manifest['parameters'].get('asidBits', 0)) - 1) << 44)
                    guidance = f'''
  always @* begin
    assume(state_satp == 0 || paged_mode(state_satp[63:60]) && (state_satp[59:0] & ~64'h{root_mask:x}) == 0);
    assume(state_vsatp == 0 || paged_mode(state_vsatp[63:60]) && (state_vsatp[59:0] & ~64'h{vs_root_mask:x}) == 0);
    assume(state_hgatp == 0 || paged_mode(state_hgatp[63:60]) && (state_hgatp[59:0] & ~64'h{ppn_mask & ~3:x}) == 0);
    if (ports_0_request_valid) assume(ports_0_request_bits_fetch && !ports_0_request_bits_write && !ports_0_request_bits_atomic && !ports_0_request_bits_executeRead && ports_0_request_bits_privilege != 2);
    if (ports_1_request_valid) assume(!ports_1_request_bits_fetch && ports_1_request_bits_privilege != 2);
    if (ports_1_request_valid && ports_1_request_bits_executeRead) assume(ports_1_request_bits_virtualMode && !ports_1_request_bits_write);
    if (memory_response_valid) assume(memory_response_bits_last);
  end
'''
                    for port in range(2):
                        fields = ', '.join(f'ports_{port}_request_bits_{field}' for field in ('address', 'privilege', 'fetch', 'write', 'atomic', 'virtualMode', 'executeRead'))
                        if manifest['parameters'].get('enableZicbom'): fields += f', ports_{port}_request_bits_management'
                        guidance += f'''  always @(posedge clock) if (translation_past && !reset && $past(!reset && ports_{port}_request_valid && !ports_{port}_request_ready){' && !cancelInstruction' if port == 0 else ''})
    assume(ports_{port}_request_valid && $stable({{{fields}}}));
'''
                    if manifest['parameters'].get('enableSvpbmt'): guidance += '  always @* assume(!state_vsPbmte || state_pbmte);\n'
                    if manifest['parameters'].get('enableZicbom'): guidance += '  always @* begin if (ports_0_request_valid) assume(!ports_0_request_bits_management); if (ports_1_request_valid && ports_1_request_bits_management) assume(ports_1_request_bits_write && !ports_1_request_bits_atomic && !ports_1_request_bits_executeRead); end\n'
                    napot_cover = typed_cover = implicit_cover = False
                    if mode.startswith('cover-') and any(manifest['parameters'].get(k) for k in ('enableSvpbmt','enableSvnapot','enableZicbom')):
                        selected_cover = re.findall(r'\bcover\(([^;]+)\);', body)[int(mode.rsplit('-',1)[1])]
                        napot_cover = 'h_pte[63]' in selected_cover and any(b[4] is not None for b in translation_banks(manifest['parameters']))
                        typed_cover = 'h_vs_type == 1 && h_pte[62:61] == 2' in selected_cover or manifest['parameters'].get('dTlbEntries') == 4 and 'h_table_type == 1' in selected_cover
                        implicit_cover = manifest['parameters'].get('dTlbEntries') == 4 and selected_cover.startswith('h_reply && h_implicit') and 'vsLevel == 1' in selected_cover
                        if any(p in selected_cover for p in ('hc_dataTlb_promote', 'hc_atomicTlb_promote')):
                            guidance += "  always @* assume(memory_response_bits_data[63:61] == 0);\n"
                            if manifest['parameters'].get('enableSvpbmt'): guidance += '  always @* assume(!state_pbmte && !state_vsPbmte);\n'
                            if manifest['parameters'].get('enableZicbom'): guidance += '  always @* assume(!ports_0_request_bits_management && !ports_1_request_bits_management);\n'
                    if mode in ('mutation-guest-return', 'mutation-cache-global', 'mutation-type-priority', 'mutation-table-type', 'mutation-guest-napot') or napot_cover or typed_cover or implicit_cover or mode == 'mutation' and manifest['parameters'].get('dTlbEntries') == 4:
                        guidance += '''
  reg [4:0] h_witness_cycle = 0;
  reg [63:0] h_witness_address;
  always @(posedge clock) begin
    if (reset) h_witness_cycle <= 0; else if (h_witness_cycle != 31) h_witness_cycle <= h_witness_cycle + 1;
    if (memory_request_valid && memory_request_ready) h_witness_address <= memory_request_bits_address;
  end
  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid == (h_witness_cycle == 0));
    assume(state_satp == 0 && state_vsatp == 64'h8000000000040000 && state_hgatp == 64'h8000000000080004);
    assume(!state_sum && !state_mxr && !state_vsSum && !state_vsMxr && !cancelInstruction && formal_permit);
    assume(ports_1_request_bits_address == 64'h100 && ports_1_request_bits_privilege == 1 && ports_1_request_bits_virtualMode);
    assume(!ports_1_request_bits_write && !ports_1_request_bits_atomic && !ports_1_request_bits_executeRead);
    assume(ports_0_response_ready && ports_1_response_ready && memory_request_ready);
    assume(memory_response_valid == bus_owned && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == (h_witness_address == 64'h80004008 ? 64'h200000df :
      h_witness_address == 64'h80000000 ? 64'h10000401 : 64'h100000cf));
  end
'''
                        if any(bank[4] is not None for bank in translation_banks(manifest['parameters'])):
                            guidance += "  always @* assume(!invalidate && !maintenance_valid && !ports_0_request_bits_virtualMode && ports_0_request_bits_privilege == 3 && ports_0_request_bits_address == 0);\n"
                        if mode == 'mutation-cache-global':
                            guidance = guidance.replace("64'h200000df", "64'h200000ff").replace("64'h10000401", "64'h100000cf")
                            if atomic_only: guidance = guidance.replace('!ports_1_request_bits_atomic', 'ports_1_request_bits_atomic')
                            guidance += '  always @* assume(!invalidate && !maintenance_valid);\n'
                        if mode in ('mutation-type-priority', 'mutation-table-type') or typed_cover:
                            guidance = guidance.replace("64'h200000df", "64'h20000000200000df").replace("64'h10000401", "64'h20000000000000cf").replace("64'h100000cf", "64'h40000000200000df")
                            guidance += '  always @* assume(state_pbmte && state_vsPbmte);\n'
                        if mode == 'mutation-guest-napot' or napot_cover:
                            vs_walk = napot_cover and '!h_g_stage' in selected_cover
                            guidance = guidance.replace("state_vsatp == 64'h8000000000040000", "state_vsatp == 64'h8000000000080004" if vs_walk else 'state_vsatp == 0')
                            if vs_walk: guidance = guidance.replace("state_hgatp == 64'h8000000000080004", 'state_hgatp == 0')
                            guidance = guidance.replace("h_witness_address == 64'h80004008 ? 64'h200000df", "h_witness_address == 64'h80004000 ? 64'h20001401").replace("h_witness_address == 64'h80000000 ? 64'h10000401 : 64'h100000cf", "h_witness_address == 64'h80005000 ? 64'h20001801 : 64'h80000000200020"+('cf' if vs_walk else 'df'))
                            if napot_cover and atomic_translation_entries(manifest['parameters']): guidance = guidance.replace('!ports_1_request_bits_atomic', 'ports_1_request_bits_atomic')
                    if mode in ('mutation-cache-flush', 'mutation-cache-refill', 'mutation-cache-asid', 'mutation-cache-atomic', 'mutation-type-enable', 'mutation-management-dirty', 'mutation-management-pmp') or mode == 'mutation-guest-metadata' and translation_banks(manifest['parameters']):
                        instruction = mode == 'mutation-guest-metadata'
                        port = 0 if instruction else 1
                        typed_probe, management_probe = mode == 'mutation-type-enable', mode.startswith('mutation-management-')
                        host_root = 0x8000000000080040 | (2 << 44 if manifest['parameters'].get('asidBits') else 0)
                        vs_root = (0x8000000000040000 if instruction else 0x8000000000080004) | (1 << 44 if manifest['parameters'].get('asidBits') else 0)
                        write_shape = ('' if management_probe else '!') + f'ports_{port}_request_bits_write'
                        pte_value = 0 if instruction else 0x20000000200000df if typed_probe else 0x20000043 if management_probe else 0x200000cf
                        actual_ports = {p for _, _, p in module_ports(sources[module+'.sv'])}
                        local_invalidate = 'invalidate' if 'invalidate' in actual_ports else "1'b0"
                        local_maintenance = 'maintenance_valid' if 'maintenance_valid' in actual_ports else "1'b0"
                        guidance += f'''
  reg [4:0] hc_witness_cycle = 0;
  always @(posedge clock) if (reset) hc_witness_cycle <= 0; else if (hc_witness_cycle != 31) hc_witness_cycle <= hc_witness_cycle + 1;
  always @* begin
    assume(ports_{port}_request_valid == (hc_witness_cycle == 0) && !ports_{1-port}_request_valid);
    assume(state_satp == 64'h{host_root:016x} && state_vsatp == 64'h{0 if typed_probe else vs_root:x} && state_hgatp == 64'h{('8000000000080004' if instruction or typed_probe else '0')});
    assume(!state_sum && !state_mxr && !state_vsSum && !state_vsMxr && !cancelInstruction && formal_permit);
    assume(ports_{port}_request_bits_address == 64'h100 && ports_{port}_request_bits_privilege == 1 && ports_{port}_request_bits_virtualMode);
    assume({write_shape} && ports_{port}_request_bits_atomic == {int(mode == 'mutation-cache-atomic' or atomic_only and mode.startswith('mutation-cache-'))} && !ports_{port}_request_bits_executeRead);
    assume(ports_0_response_ready && ports_1_response_ready && memory_request_ready && !{local_maintenance});
    assume({local_invalidate} == {('(hc_witness_cycle == 5)' if mode == 'mutation-cache-flush' else '(hc_witness_cycle == 4)' if mode == 'mutation-cache-refill' else '0')});
    assume(memory_response_valid == (bus_owned {'&& hc_witness_cycle >= 6' if mode == 'mutation-cache-refill' else ''}) && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == 64'h{pte_value:x});
  end
'''
                        if typed_probe: guidance += '  always @* assume(state_pbmte && !state_vsPbmte);\n'
                        if manifest['parameters'].get('enableZicbom'): guidance += f'  always @* assume(ports_{port}_request_bits_management == {int(management_probe)});\n'
                    if mode in ('mutation-cache-guest', 'mutation-cache-granule'):
                        granule = mode == 'mutation-cache-granule'
                        port = int(atomic_only)
                        guidance += f'''
  reg [1:0] hc_issued = 0, hc_completed = 0;
  reg [63:0] hc_memory_address;
  always @(posedge clock) begin
    if (reset) begin hc_issued <= 0; hc_completed <= 0; end
    else begin
      if (ports_{port}_request_valid && ports_{port}_request_ready) hc_issued <= hc_issued + 1;
      if (ports_{port}_response_valid && ports_{port}_response_ready) hc_completed <= hc_completed + 1;
    end
    if (memory_request_valid && memory_request_ready) hc_memory_address <= memory_request_bits_address;
  end
  always @* begin
    assume(ports_{port}_request_valid == (hc_issued == hc_completed && hc_issued < 2) && !ports_{1-port}_request_valid);
    assume(state_satp == 64'h8000000000080040 && state_vsatp == 64'h{('0' if granule else '8000000000080004')} && state_hgatp == 64'h{('8000000000080004' if granule else '0')});
    assume(ports_{port}_request_bits_address == {("(hc_completed == 0 ? 64'h100 : 64'h1100)" if granule else "64'h100")});
    assume(ports_{port}_request_bits_virtualMode == {('1' if granule else '(hc_completed == 0)')} && ports_{port}_request_bits_privilege == 1);
    assume(!ports_{port}_request_bits_write && {('ports_' + str(port) + '_request_bits_atomic' if atomic_only else '!ports_' + str(port) + '_request_bits_atomic')} && !ports_{port}_request_bits_executeRead);
    assume(!state_sum && !state_mxr && !state_vsSum && !state_vsMxr && !cancelInstruction && !invalidate && !maintenance_valid && formal_permit);
    assume(ports_0_response_ready && ports_1_response_ready && memory_request_ready);
    assume(memory_response_valid == bus_owned && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == {("(hc_memory_address == 64'h80004000 ? 64'h20001401 : hc_memory_address == 64'h80005000 ? 64'h20001801 : hc_memory_address == 64'h80006000 ? 64'h200040df : 64'h200044df)" if granule else "64'h200000cf")});
  end
'''
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if unit == 'Translation' and name != 'HypervisorTranslation' and filename == module + '.sv' and (mode in ('cover', 'mutation-tlb-isolation', 'mutation-tlb-promotion') or mode in translation_witnesses or mode.startswith('mutation-atomic-')):
                    guidance = '''
  always @* begin
    if (ports_0_request_valid) assume(ports_0_request_bits_fetch && !ports_0_request_bits_write && ports_0_request_bits_privilege != 2);
    if (ports_1_request_valid) assume(!ports_1_request_bits_fetch && ports_1_request_bits_privilege != 2);
    if (memory_response_valid) assume(memory_response_bits_last);
  end
  always @(posedge clock) if (translation_past && !reset && $past(!reset)) begin
    if ($past(ports_0_request_valid && !ports_0_request_ready) && !cancelInstruction)
      assume(ports_0_request_valid && $stable({ports_0_request_bits_address, ports_0_request_bits_privilege, ports_0_request_bits_fetch, ports_0_request_bits_write}));
    if ($past(ports_1_request_valid && !ports_1_request_ready))
      assume(ports_1_request_valid && $stable({ports_1_request_bits_address, ports_1_request_bits_privilege, ports_1_request_bits_fetch, ports_1_request_bits_write}));
  end
'''
                    if 'ports_0_request_bits_atomic' in original:
                        guidance += "  always @* if (ports_1_request_valid && ports_1_request_bits_atomic) assume(ports_1_request_bits_address[1:0] == 0);\n"
                        guidance = guidance.replace('assume(ports_0_request_bits_fetch &&', 'assume(!ports_0_request_bits_atomic && ports_0_request_bits_fetch &&')
                        for port in range(2): guidance = guidance.replace(f'ports_{port}_request_bits_write}}', f'ports_{port}_request_bits_write, ports_{port}_request_bits_atomic}}')
                    if mode in translation_witnesses:
                        guidance = guidance.replace('ports_0_request_bits_privilege != 2', f'ports_0_request_bits_privilege != 2 && ports_0_request_bits_address[{0 if manifest["parameters"].get("enableC") else 1}:0] == 0')
                        if manifest['parameters'].get('enableZicbom'):
                            guidance += f'''  always @* begin
    if (ports_0_request_valid) assume(!ports_0_request_bits_management);
    if (ports_1_request_valid && ports_1_request_bits_management) assume(ports_1_request_bits_write{" && !ports_1_request_bits_atomic" if 'ports_1_request_bits_atomic' in original else ""});
  end
'''
                            for port in range(2):
                                tail = 'atomic' if f'ports_{port}_request_bits_atomic' in original else 'write'
                                guidance = guidance.replace(f'ports_{port}_request_bits_{tail}}}', f'ports_{port}_request_bits_{tail}, ports_{port}_request_bits_management}}')
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if unit == 'Translation' and filename == module + '.sv' and mode in ('mutation-tlb-isolation', 'mutation-tlb-promotion'):
                    base, root = int(manifest['parameters']['resetVector']), int(manifest['parameters']['resetVector']) + 4096
                    isolation = mode == 'mutation-tlb-isolation'
                    address = "64'h200100" if isolation else "(tlbValid ? 64'h40000100 : 64'h100)"
                    valids = ('!active && (|dataValid)', '!active && !(|dataValid)') if isolation else ('!active', 'bus_owned && !client && (|tlbValid)')
                    pte = f"(client && walk_level == 2 ? 64'h{((root + 4096) >> 12) << 10 | 1:x} : 64'h{(base >> 12) << 10 | 0xcf:x})" if isolation else f"(virtual_address[30] ? 64'h{((base ^ (1 << 30)) >> 12) << 10 | 0xcf:x} : 64'h{(base >> 12) << 10 | 0xcf:x})"
                    text = text.replace('endmodule', f'''
  always @* begin
    assume(state_satp == 64'h{(8 << 60) | (root >> 12):x} && !state_sum && !state_mxr && !cancelInstruction && !invalidate && !maintenance_valid && formal_permit);
    assume(ports_0_request_valid == ({valids[0]}) && ports_1_request_valid == ({valids[1]}));
    assume(ports_0_request_bits_address == {address} && ports_1_request_bits_address == 64'h100);
    assume(ports_0_request_bits_privilege == 1 && ports_1_request_bits_privilege == 1 && !ports_1_request_bits_write);
    assume(!ports_1_request_bits_atomic);
    {"assume(!ports_1_request_bits_management);" if manifest['parameters'].get('enableZicbom') else ""}
    assume(ports_0_response_ready && ports_1_response_ready && memory_request_ready);
    assume(memory_response_valid == bus_owned && !memory_response_bits_fault && memory_response_bits_tag == 0 && memory_response_bits_data == {pte});
  end
endmodule''', 1)
                if unit == 'Translation' and mode == 'mutation-alias' and filename == module + '.sv':
                    base = int(manifest['parameters']['resetVector'])
                    guidance = f'''
  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid && ports_1_response_ready);
    assume(ports_1_request_bits_address == 64'h12345100 && ports_1_request_bits_privilege == 1);
    assume(!ports_1_request_bits_fetch && !ports_1_request_bits_write && !cancelInstruction);
    assume(state_satp == 64'h{(8 << 60) | (base >> 12):x} && !state_sum && !state_mxr);
    assume(memory_request_ready && memory_response_valid == memory_response_ready);
    assume(!memory_response_bits_fault && memory_response_bits_tag == 0 && formal_permit);
    assume(memory_response_bits_data == (walk_level == 2 ? 64'h{(((base + 4096) >> 12) << 10) | 1:x} :
      walk_level == 1 ? 64'h{(((base + 8192) >> 12) << 10) | 1:x} : 64'h400000cf));
  end
'''
                    if any(manifest['parameters'].get(key) for key in ('tlbEntries', 'iTlbEntries', 'dTlbEntries')):
                        guidance += '  always @* assume(!invalidate);\n'
                    if 'maintenance_valid' in sources[module + '.sv']:
                        guidance += '  always @* assume(!maintenance_valid);\n'
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if unit == 'Translation' and mode == 'mutation-tlb-flush' and filename == module + '.sv' and 'maintenance_valid' in sources[module + '.sv']:
                    base = int(manifest['parameters']['resetVector'])
                    guidance = f'''
  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid && ports_1_response_ready);
    assume(ports_1_request_bits_address == 64'h100 && ports_1_request_bits_privilege == 1);
    assume(!ports_1_request_bits_fetch && !ports_1_request_bits_write && !cancelInstruction);
    assume(state_satp == 64'h{(8 << 60) | (base >> 12):x} && !state_sum && !state_mxr);
    assume(!maintenance_valid && invalidate == (|tlbValid) && formal_permit && memory_request_ready);
    assume(memory_response_valid == memory_response_ready && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == 64'h{((base >> 12) << 10) | 0xcf:x});
  end
'''
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if unit == 'Translation' and mode == 'mutation-tlb-global' and filename == module + '.sv':
                    base = int(manifest['parameters']['resetVector'])
                    guidance = f'''
  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid && ports_1_response_ready);
    assume(ports_1_request_bits_address == 64'h100 && ports_1_request_bits_privilege == 1);
    assume(!ports_1_request_bits_fetch && !ports_1_request_bits_write && !cancelInstruction);
    assume(state_satp == 64'h{(8 << 60) | (base >> 12):x} && !state_sum && !state_mxr);
    assume(!invalidate && !maintenance_valid && formal_permit && memory_request_ready);
    assume(memory_response_valid == memory_response_ready && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == (walk_level == 2 ? 64'h{(((base + 4096) >> 12) << 10) | 33:x} : 64'h{((base >> 12) << 10) | 0xcf:x}));
  end
'''
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if unit == 'Translation' and mode in ('mutation-tlb-asid-select', 'mutation-tlb-address-select') and filename == module + '.sv':
                    base = int(manifest['parameters']['resetVector'])
                    address_select = mode == 'mutation-tlb-address-select'
                    guidance = f'''
  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid && ports_1_response_ready);
    assume(ports_1_request_bits_address == 64'h100 && ports_1_request_bits_privilege == 1);
    assume(!ports_1_request_bits_fetch && !ports_1_request_bits_write && !cancelInstruction);
    assume(state_satp == 64'h{(8 << 60) | (1 << 44) | (base >> 12):x} && !state_sum && !state_mxr);
    assume(!invalidate && formal_permit && memory_request_ready);
    assume(memory_response_valid == memory_response_ready && !memory_response_bits_fault && memory_response_bits_tag == 0);
    assume(memory_response_bits_data == 64'h{((base >> 12) << 10) | 0xcf:x});
    assume(maintenance_valid == (|tlbValid) && maintenance_fence);
    assume(maintenance_addressValid == {int(address_select)} && maintenance_address == 64'h40000100);
    assume(maintenance_asidValid == {int(not address_select)} && maintenance_asid == 2);
  end
'''
                    text = text.replace('endmodule', guidance + 'endmodule', 1)
                if name == 'WideFetch' and mode == 'cover':
                    base = (min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r['executable'] and not r['device'] and int(r['size']) >= 64) + 63) & ~63
                    if filename == module + '.sv':
                        guidance = f"""
  (* anyconst *) reg wide_warm;
  reg [3:0] wide_beat;
  always @(posedge clock) begin
    if (memory_request_valid && memory_request_ready) wide_beat <= 0;
    else if (memory_response_valid && memory_response_ready) wide_beat <= wide_beat + 1;
  end
  always @* if (wide_warm) begin
    assume(request_bits_pc == 64'h{base:x} && request_bits_tag == 0 && request_valid && output_ready);
    assume(!cancel && !invalidate && memory_request_ready && privilege == 3);
    assume(memory_response_valid == fetch_physical_owned && !memory_response_bits_fault && memory_response_bits_tag == 0 && memory_response_bits_data == 0);
    assume(memory_response_bits_last == (!fetch_physical_line || wide_beat == 7));
    {f'assume({pmp_allowed});' if enabled else ''}
  end
"""
                        if manifest['parameters'].get('virtualAddressBits') in (39, 48):
                            guidance += f"  always @* if (wide_warm) begin assume(translation_request_ready && translation_response_valid == translation_owned); assume(translation_response_bits_address == 64'h{base:x} && !translation_response_bits_fault); end\n"
                        count = 4 if manifest['parameters']['issueWidth'] >= 2 and not manifest['parameters'].get('enableC') else 1
                        text = text.replace(f'cover(output_valid && output_bits_count == {count});', f'cover(wide_warm && output_valid && output_bits_count == {count});')
                        text = text.replace('endmodule', guidance + 'endmodule', 1)
                    if re.fullmatch(r'instructions_\d+x32\.sv', filename):
                        text = text.replace('(* anyseq *) reg [31:0] arbitrary_read;', "wire [31:0] arbitrary_read = 0;")
                    if filename == 'DitDahA1InstructionCache.sv':
                        tag_shift = (manifest['parameters']['iCacheBytes'] // 64 - 1).bit_length() + 6
                        text = text.replace('endmodule', f"  always @* assume(_tags_ext_R0_data == {base >> tag_shift});\nendmodule", 1)
                if name == 'SupervisorFetch' and mutating and filename == module + '.sv':
                    text = text.replace('endmodule', "  always @* assume(privilege == (state == 0 ? 2'd1 : 2'd3));\nendmodule", 1)
                if unit == 'MemoryArbiter' and mode != 'prove' and filename == module + '.sv':
                    guidance = ''.join(f'    assume(ports_{i}_request_valid);\n' + ''.join(
                        f"    assume(ports_{i}_request_bits_{field} == 0);\n"
                        for field in ('address', 'data', 'size', 'mask', 'tag', 'write', 'fetch', 'atomic', 'atomicOperation', 'scEligible'))
                        for i in range(2 * manifest['parameters']['hartCount']))
                    guidance += f'''    assume(downstream_request_ready == (witness_age != 1));
    assume(downstream_response_valid == sent);
    assume(downstream_response_bits_last == {"1" if mode == "mutation-release" else "(witness_age >= 5)"});
    assume(consumers == (witness_age == 3 ? 0 : {2 * manifest['parameters']['hartCount']}'d{(1 << (2 * manifest['parameters']['hartCount'])) - 1}));
'''
                    text = text.replace('endmodule', '''  reg [2:0] witness_age = 0;
  always @(posedge clock) if (reset) witness_age <= 0;
  else if (witness_age != 7) witness_age <= witness_age + 1;
  always @* begin
''' + guidance + '  end\nendmodule', 1)
                if unit == 'Axi' and mutating and not mode.startswith('mutation-line-') and filename == module + '.sv':
                    width = manifest['parameters']['axiDataBits']
                    atomic_operation = {'mutation-minmax': 16, 'mutation-word-sign': 16, 'mutation-or': 8, 'mutation-swap': 1, 'mutation-lr-write': 2,
                                        'mutation-sc-empty': 3, 'mutation-sc-retry': 3, 'mutation-sc-status': 3,
                                        'mutation-read-identity': 2, 'mutation-write-identity': 3}.get(mode, 0)
                    identity = int('identity' in mode)
                    read_code = 2 if mode == 'mutation-read-error' else 1
                    write_code = '0' if mode in ('mutation-retry', 'mutation-sc-retry', 'mutation-sc-status') else '2' if mode == 'mutation-write-error' else '(retried ? 1 : 0)' if mode == 'mutation-stale' else '1'
                    if mode == 'mutation-event-failed': write_code = '0'
                    atomic_address = 8
                    if mode.startswith('mutation-event-'):
                        ram = next((r for r in manifest['parameters']['memoryRegions'] if r['atomic'] and r['readable'] and r['writable'] and not r['device'] and int(r['size']) >= 16), None)
                        if ram is not None: atomic_address = int(ram['base']) + 8
                    atomic_size = 2 if mode == 'mutation-word-sign' else 3
                    read_value = (1 << 31) if atomic_size == 2 else (1 << 63) if mode == 'mutation-minmax' else 7
                    guidance = f'''
  always @* begin
    assume(memory_request_valid && memory_request_bits_atomic && memory_request_bits_write == {int(atomic_operation != 2)} && !memory_request_bits_fetch);
    assume(memory_request_bits_atomicOperation == {atomic_operation} && memory_request_bits_scEligible == {int(mode != 'mutation-sc-empty')});
    assume(hartId == {"(held ? 0 : 1)" if mode == 'mutation-read-identity' else identity});
    assume(memory_request_bits_address == {atomic_address} && memory_request_bits_data == 1 && memory_request_bits_tag == 37);
    assume(memory_request_bits_size == {atomic_size} && memory_request_bits_mask == {0 if atomic_operation == 2 else (1 << (1 << atomic_size)) - 1} && memory_response_ready);
    assume(axi_ar_ready && axi_aw_ready && axi_w_ready);
    assume(axi_r_valid == read_owned && axi_b_valid == (address_sent && data_sent));
    assume(axi_r_bits_id == {identity} && axi_r_bits_last && axi_b_bits_id == {1 if mode == "mutation-event-id" else identity});
    assume(axi_r_bits_resp == {read_code} && axi_b_bits_resp == {write_code});
    assume(axi_r_bits_data == ((retried ? {width}'d11 : {width}'d{read_value}) << {8 * (atomic_address % (width // 8))}));
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                    if mode.startswith('mutation-event-'):
                        text = text.replace('endmodule', '  always @* assume(memory_request_bits_cacheOperation == 0 && memory_request_bits_privileged);\nendmodule', 1)
                    if mode == 'mutation-privilege':
                        text = text.replace('endmodule', '  always @* assume(!memory_request_bits_privileged);\nendmodule', 1)
                if unit == 'Axi' and mode.startswith('mutation-line-') and filename == module + '.sv':
                    width = manifest['parameters']['axiDataBits']
                    words = sum((index + 1) << (64 * index) for index in range(width // 64))
                    guidance = f'''
  always @* begin
    assume(memory_request_valid && memory_request_bits_fetch == {int(bool(manifest['parameters'].get('enableBurstRefill')))} && !memory_request_bits_write && !memory_request_bits_atomic && memory_request_bits_size == 6 && memory_request_bits_address == 0);
    assume(memory_response_ready && axi_ar_ready && !axi_b_valid);
    assume(axi_r_valid == (line_owned && line_address_sent && !line_last_seen && !line_buffered));
    assume(axi_r_bits_last == (line_beat == {512 // width - 1}) && axi_r_bits_id == line_id && axi_r_bits_resp == 0);
    assume(axi_r_bits_data == {width}'h{words:x});
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if name == 'LsuReads' and manifest['parameters'].get('floatingPointBits') and manifest['parameters'].get('enableZfhmin') and mutating and filename == module + '.sv':
                    text = text.replace('endmodule', "  always @* assume(input_bits_fpWrite && input_bits_memorySize == 1 && !input_bits_unsignedLoad && input_bits_instruction_instruction == 32'h11087"
                                        ' && input_bits_instruction_length == 4 && input_bits_rd == 1 && !input_bits_rdWrite && input_bits_fpFlags == 0);\nendmodule', 1)
                    if mode == 'mutation-boxing':
                        text = text.replace('endmodule', '  always @* assume(q_bit == 16 && !memory_response_bits_data[15]);\nendmodule', 1)
                if name == 'Lsu' and mutating and filename == module + '.sv':
                    load = mode == 'mutation-extension'
                    atomic = mode in ('mutation-consume', 'mutation-pair', 'mutation-alias', 'mutation-lr-fault', 'mutation-pmp-direction', 'mutation-reservation-loss', 'mutation-reservation-reply', 'mutation-reservation-capture', 'mutation-begin-class')
                    guidance = f'''
  always @* begin
    assume(input_valid && !input_bits_instruction_fault && !input_bits_atomic && storeAllowed && output_ready);
    assume(input_bits_memorySize == 2 && !input_bits_unsignedLoad);
    assume(input_bits_load == {int(load)} && input_bits_store == {int(not load)});
    assume(input_bits_instruction_instruction == 32'h{0x00402283 if load else 0x00102223:x});
    assume(input_bits_address == 4 && input_bits_instruction_tag == 37);
    assume(memory_request_ready && memory_response_valid == (word_sent && !word_replied));
    assume(memory_response_bits_data == 64'h80000000 && memory_response_bits_tag == 37 && !memory_response_bits_fault);
  end
'''
                    if atomic:
                        amo = mode in ('mutation-pmp-direction', 'mutation-begin-class')
                        guidance = f'''
  reg [1:0] pair_sequence = 0;
  always @(posedge clock) if (!reset && output_valid && output_ready && pair_sequence != 2) pair_sequence <= pair_sequence + 1;
  always @* begin
    assume(input_valid && !input_bits_instruction_fault && input_bits_atomic && storeAllowed && output_ready);
    assume(input_bits_memorySize == 3 && !input_bits_unsignedLoad && input_bits_value == 0);
    assume(input_bits_load == {"1" if amo else '(pair_sequence == 0)'} && input_bits_store == {"1" if amo else '(pair_sequence != 0)'});
    assume(input_bits_instruction_instruction == {"32'h0030b12f" if amo else "(pair_sequence == 0 ? 32'h1000b12f : 32'h1830b12f)"});
    assume(input_bits_address == {f"(pair_sequence == 1 ? 64'h{(1 << manifest['parameters']['physicalAddressBits']) + 8:x} : 64'd8)" if mode == 'mutation-alias' else "64'd8"} && input_bits_storeData == 13 && input_bits_instruction_tag == 37);
    assume(memory_request_ready && memory_response_valid == (word_sent && !word_replied));
    assume(memory_response_bits_data == 0 && memory_response_bits_tag == 37 && memory_response_bits_fault == {int(mode == 'mutation-lr-fault')});
  end
'''
                    guidance += "  always @* begin assume(reservation_begin == (memory_request_valid && memory_request_ready && word_atomic && word_operation == 2)); assume(reservation_invalidate == " + ("(word_begun && word_reservation && !word_replied)" if mode in ('mutation-reservation-loss', 'mutation-reservation-reply') else "(input_valid && input_ready && input_bits_instruction_instruction[31:27] == 3)" if mode == 'mutation-reservation-capture' else "0") + "); end\n"
                    if mode == 'mutation-begin-class': guidance = guidance.replace('(memory_request_valid && memory_request_ready && word_atomic && word_operation == 2)', '(word_sent && !word_replied && word_operation == 0)')
                    if mode in ('mutation-reservation-loss', 'mutation-reservation-reply'):
                        guidance = guidance.replace('memory_response_valid == (word_sent && !word_replied)', 'memory_response_valid == (word_sent && !word_replied && word_begun && !word_reservation)')
                    if manifest['parameters'].get('virtualAddressBits') in (39, 48):
                        guidance += "  always @* begin assume(translation_request_ready && translation_response_valid == (word_translation_sent && !word_translated)); assume(!translation_response_bits_fault && translation_response_bits_address == word_address + 64'h1000); end\n"
                    if enabled:
                        guidance += f"  always @* assume({pmp_allowed} == {int(mode != 'mutation-permission')});\n"
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if name == 'LsuFragments' and mutating and filename == module + '.sv':
                    store = mode in ('mutation-mask', 'mutation-shift', 'mutation-pmp-write')
                    permission_guidance = ''
                    if enabled:
                        permission_guidance = f"    assume({pmp_allowed} == {'(f_offset == 0)' if mode == 'mutation-permission' else '1'});\n"
                        if mode == 'mutation-pmp-privilege': permission_guidance += '    assume(privilege == (f_owned ? 0 : 3));\n'
                    text = text.replace('endmodule', f'''
  always @* begin
    assume(input_valid && !input_bits_instruction_fault && input_bits_memorySize == 3 && !f_fp_input);
    assume(input_bits_address == 1 && input_bits_instruction_tag == 37 && f_bit == 0);
    assume(input_bits_load == {int(not store)} && input_bits_store == {int(store)});
    assume(storeAllowed && output_ready && memory_request_ready);
    assume(input_bits_storeData == 64'h123456789abcdef && memory_response_bits_data == 64'h123456789abcdef);
    assume(memory_response_valid == (f_pending {"&& f_cancel_pending" if mode == 'mutation-killed' else ""}) && memory_response_bits_tag == f_transport_tag);
    assume(memory_response_bits_fault == {"(f_offset != 0)" if mode == 'mutation-tval' else "0"});
    {"assume(cancel == " + ("(f_owned && f_prepared && !f_pending && f_offset != 0)" if mode == 'mutation-cancel' else "(f_pending && !f_cancel_pending)" if mode == 'mutation-killed' else "0") + ");" if manifest['parameters'].get('loadQueueEntries', 1) == 2 else ""}
{permission_guidance}  end
endmodule''', 1)
                if name == 'IntegerExecute' and mutating and filename == module + '.sv':
                    op, instruction, immediate, first = {
                        'mutation': (28, 0x3401f2f3, 0, 0),
                        'mutation-word': (23, 0xfff0009b, (1 << 64) - 1, 0),
                        'mutation-shift': (21, 0x02009093, 32, 1),
                        'mutation-branch': (25, 0x00009463, 8, 1),
                        'mutation-wfi': (29, 0x10500073, 0, 0),
                        'mutation-atomic': (30, 0x1830b12f, 0, 8)}[mode]
                    guidance = f'''
  always @* begin
    assume(input_valid && !input_bits_decoded_instruction_fault && csrLegal);
    assume(input_bits_decoded_operation == {op} && input_bits_decoded_instruction_instruction == 32'h{instruction:x});
    assume(input_bits_decoded_instruction_pc == 0 && input_bits_decoded_instruction_length == 4);
    assume(input_bits_decoded_rs1 == {(instruction >> 15) & 31});
    assume(input_bits_decoded_immediate == 64'h{immediate:x} && input_bits_operand1 == {first} && input_bits_operand2 == 0);
    assume(csrValue == 15);
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if unit == 'MulDiv' and mode in ('cover-short', 'cover-long') and filename == module + '.sv':
                    text = partition_covers(text, (5, 6, 7) if mode == 'cover-long' else (0, 1, 2, 3, 4), 8)
                if unit == 'MulDiv' and mode == 'cover-long' and filename == module + '.sv':
                    text = text.replace('endmodule', "  always @* assume(input_valid && output_ready && (input_bits_decoded_instruction_instruction == 32'h0220d333 || input_bits_decoded_instruction_instruction == 32'h0220433b) && (input_bits_operand1 == 64'h8000000000000000 || input_bits_operand1 == 64'hffffffff80000000) && (input_bits_operand2 == 0 || input_bits_operand2 == 2));\nendmodule", 1)
                if unit == 'MulDiv' and mode == 'cover-short' and filename == module + '.sv':
                    text = text.replace('endmodule', '''
  always @* begin
    assume(input_bits_decoded_instruction_instruction == 32'h02000033 ||
           input_bits_decoded_instruction_instruction == 32'h02005033 ||
           input_bits_decoded_instruction_instruction == 32'h0200503b);
    assume(input_bits_operand1 == 0 || input_bits_operand1 == 64'hffffffffffffffff);
    assume(input_bits_operand2 == 0 || input_bits_operand2 == 1 || input_bits_operand2 == 2 || input_bits_operand2 == 64'hffffffffffffffff);
  end
  always @(posedge clock) if (past_valid && $past(!reset && input_valid && !input_ready))
    assume(input_valid && $stable({input_bits_decoded_instruction_instruction, input_bits_operand1, input_bits_operand2}));
endmodule''', 1)
                if name == 'UserExecute' and mutating and filename == module + '.sv':
                    operation = 12 if mode == 'mutation' or mode.startswith('mutation-breakpoint') else 13
                    text = text.replace('endmodule', f'  always @* assume(input_valid && !input_bits_decoded_instruction_fault && input_bits_decoded_operation == {operation} && privilege == 0);\nendmodule', 1)
                if unit == 'MulDiv' and mode in ('mutation-mode', 'mutation-word') and filename == module + '.sv':
                    instruction, first, second = (0x0220d333, 0, 0) if mode == 'mutation-mode' else (0x0220833b, (1 << 64) - 1, 1)
                    text = text.replace('endmodule', f"  always @* assume(input_valid && output_ready && input_bits_decoded_instruction_instruction == 32'h{instruction:x} && input_bits_operand1 == 64'h{first:x} && input_bits_operand2 == {second});\nendmodule", 1)
                if name in ('UserExecute', 'SupervisorExecute') and mode.startswith('mutation-breakpoint') and filename == module + '.sv':
                    text = text.replace('endmodule', "  always @* assume(input_valid && !input_bits_decoded_instruction_fault && input_bits_decoded_operation == 12 && input_bits_decoded_instruction_instruction == 32'h00100073 && input_bits_decoded_instruction_pc == 64'h104);\nendmodule", 1)
                if name == 'IntegerDecode' and mode in ('mutation-atomic-width', 'mutation-lr-source', 'mutation-atomic-operation', 'mutation-atomic-disabled') and filename == module + '.sv':
                    instruction = {'mutation-atomic-width': 0x4000912f, 'mutation-lr-source': 0x1010b12f, 'mutation-atomic-operation': 0x2800b12f, 'mutation-atomic-disabled': 0x1820a12f}[mode]
                    text = text.replace('endmodule', f"  always @* assume(input_valid && !input_bits_fault && input_bits_instruction == 32'h{instruction:x});\nendmodule", 1)
                if unit == 'InstructionCache' and mode != 'prove' and filename == module + '.sv':
                    scenario = {'mutation': 7, 'mutation-hold': 1, 'mutation-word': 0,
                                'mutation-invalidate': 6, 'mutation-denied': 3, 'mutation-line-fault': 4,
                                'mutation-bank-read': 0, 'mutation-count': 0}.get(mode)
                    guidance = '''
  (* anyconst *) reg [2:0] cache_scenario;
  reg cache_waited = 0;
  always @(posedge clock) cache_waited <= !reset && cache_bus;
  always @* begin
    assume(cache_scenario <= SCENARIO_MAX);
    assume(upstream_request_valid && upstream_request_bits_address == 0 && upstream_request_bits_tag == 0);
    assume(upstream_response_ready == (cache_scenario != 1));
    assume(downstream_request_ready == (cache_scenario != 1 || killed || state != 3));
    assume(downstream_response_valid == (cache_bus && (cache_scenario != 1 || cache_waited)));
    assume(downstream_response_bits_tag == 0 && _tags_ext_R0_data == 0);
    assume(downstream_response_bits_fault == (cache_scenario == 4 || (cache_scenario == 5 && word == 1 && !bypass)));
    assume(allowed == !(cache_scenario == 3 && word == 1));
    assume(invalidate == ((cache_scenario == 2 && state == 4 && word == 15) || (cache_scenario == 6 && valid != 0)));
    assume(cancel == ((cache_scenario == 1 && (state == 3 || state == 4)) ||
      (cache_scenario == 7 && state == 4 && word == 15) || invalidate));
  end
'''
                    if manifest['parameters'].get('enableBurstRefill'):
                        guidance = guidance.replace('downstream_response_valid == (cache_bus &&', 'downstream_response_valid == (cache_bus && state == 4 &&')
                        guidance = guidance.replace('assume(allowed == !(cache_scenario == 3 && word == 1));', 'assume(allowed == (cache_scenario != 3));')
                        guidance = guidance.replace('state == 4 && word == 15', 'state == 4 && word == 14' if banks > 1 else 'state == 6 && word == 15')
                        guidance += "  always @* assume(downstream_response_bits_last == (bypass || word >= 14));\n"
                    if banks > 1:
                        wide_size = banks.bit_length() + 1
                        if manifest['parameters'].get('enableC'):
                            req_addr = "(cache_scenario == 5 ? 64'h6 : 64'h2)" if manifest['parameters'].get('enableBurstRefill') else "64'h2"
                            guidance = guidance.replace('upstream_request_bits_address == 0', f'upstream_request_bits_address == {req_addr} && upstream_request_bits_size == {wide_size}')
                        else:
                            req_addr = "(cache_scenario == 5 ? 64'h4 : 64'h0)" if manifest['parameters'].get('enableBurstRefill') else "64'h0"
                            guidance = guidance.replace('upstream_request_bits_address == 0', f'upstream_request_bits_address == {req_addr} && upstream_request_bits_size == {wide_size}')
                    elif manifest['parameters'].get('enableC'):
                        guidance = guidance.replace('upstream_request_bits_address == 0', 'upstream_request_bits_address == 2 && upstream_request_bits_size == 1')
                    scenario_max = '5' if (scenario is None and banks > 1 and manifest['parameters'].get('enableBurstRefill')) else ('4' if scenario is None else '7')
                    guidance = guidance.replace('SCENARIO_MAX', scenario_max)
                    if scenario is not None:
                        guidance += f'  always @* assume(cache_scenario == {scenario});\n'
                    if mode == 'mutation-count' and banks == 1:
                        guidance += f'  always @* assume(cache_scenario == 0 && upstream_request_bits_size == {banks.bit_length()+1} && upstream_request_bits_tag == 0);\n'
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if name == 'DataCacheAssociativity' and proving and manifest['parameters'].get('dCacheWriteback') and filename == module + '.sv':
                    payload = 'probe_response_bits_data, probe_response_bits_mask, probe_response_bits_word'
                    held = f'assert(probe_response_valid && $stable({{{payload}, probe_response_bits_last}}));'
                    assert text.count(held) == 1 and text.count('assert(') == ways_assert_count
                    victims = ('assert(victim == ways_victim);', 'assert(parked_victim == ways_parked_victim);')
                    if partition_victims: assert all(text.count(prop) == 1 for prop in victims), 'Unknown victim assertions'
                    if mode == 'prove':
                        text = text.replace(held, 'begin end')
                        if partition_victims:
                            for prop in victims: text = text.replace(prop, 'begin end')
                    else:
                        if mode == 'prove-last':
                            parents.add('prove')
                        selected = victims if mode == 'prove-victims' else (held,)
                        probe_idle = 'assert(probeState == 0 || state != 1);'
                        text = re.sub(r'\bassert\([^;]+;', lambda match: match[0] if match[0] in selected else ('assume(probeState == 0 || state != 1);' if mode == 'prove-last' and match[0] == probe_idle else 'begin end'), text)
                        if mode != 'prove-victims':
                            expression = '{' + payload + '}' if mode == 'prove-response' else 'probe_response_bits_last'
                            text = text.replace(held, f'assert(probe_response_valid && $stable({expression}));')
                if name == 'DataCacheAssociativity' and not proving and filename == module + '.sv':
                    base = min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r.get('dataCacheable'))
                    span = manifest['parameters']['dCacheBytes'] // 2
                    event_witness = cache_write_events and (mode.startswith('mutation-write-event-') or mode == f'cover-{ways_cover_count-1}')
                    victim_witness = mode == 'mutation-way-victim'
                    atomic_witness = atomic_offer and mode in ('cover-4', 'mutation-atomic-offer')
                    admission_witness = atomic_offer and mode in ('cover-5', 'mutation-atomic-admission')
                    address = f"(ways_done[0] ? 64'd{base+span} : 64'd{base})"
                    limit, probe_after, write, refill = 4, 4, '0', '0'
                    tag0, tag1 = base // span, base // span + 1
                    if victim_witness:
                        tag0, tag1, write = tag1, tag0, '(ways_done == 1)'
                        if manifest['parameters'].get('dCacheRefillBytes') == 64:
                            limit, refill = 3, '(ways_done == 2 ? 6 : 0)'
                            address = f"(ways_done == 2 ? 64'd{base+span+8} : 64'd{base+span})"
                        else:
                            address = f"(ways_done == 3 ? 64'd{base+2*span} : ways_done == 2 ? 64'd{base} : 64'd{base+span})"
                    cover_index = int(mode.rsplit('-', 1)[1]) if mode.startswith('cover-') else None
                    if cover_index is not None:
                        limit = 2 if cover_index in (0, 3) else 3
                        probe_after = 2 if cover_index == 3 else -1
                        if cover_index == 2:
                            address = f"(ways_done == 0 ? 64'd{base} : 64'd{base+span})"
                        text = partition_covers(text, cover_index, ways_cover_count)
                    if event_witness: limit, probe_after, write, address, tag0, tag1 = 2, -1, '(ways_done == 1)', f"64'd{base+span+8}", base // span + 1, base // span
                    if atomic_witness: limit = 1
                    if admission_witness: address = f"64'd{base+span}"
                    guide = f'''
  reg [2:0] ways_done = 0;
  reg ways_probed = 0;
  always @(posedge clock) if (!reset) begin
    if (upstream_response_valid && upstream_response_ready) ways_done <= ways_done + 1;
    if (probe_request_valid && probe_request_ready) ways_probed <= 1;
  end
  always @* begin
    assume(upstream_request_valid == {("(ways_done < 2 && (state == 0 || !request_atomic))" if admission_witness else f"(state == 0 && ways_done < {limit})")});
    assume(upstream_response_ready && downstream_request_ready == {('!ways_probe_owned' if atomic_witness else '1')} && probe_response_ready);
    assume(upstream_request_bits_address == {address});
    assume(upstream_request_bits_size == 3 && upstream_request_bits_refillSize == {refill});
    assume(upstream_request_bits_tag == 0 && upstream_request_bits_cacheOperation == 0);
    assume(!upstream_request_bits_fetch && upstream_request_bits_atomic == {("(state != 0 || ways_done != 0)" if admission_witness else int(atomic_witness))} && upstream_request_bits_privileged);
    {('assume(upstream_request_bits_atomicOperation == 2 && !upstream_request_bits_scEligible);' if atomic_witness or admission_witness else '')}
    assume(upstream_request_bits_write == {write});
    assume(upstream_request_bits_mask == {0 if atomic_witness or admission_witness else 255} && upstream_request_bits_data == {0 if atomic_witness or admission_witness else 91});
    assume(downstream_response_valid == (state == 3 && {("probeState == 0 && !releasing" if manifest['parameters'].get('dCacheWriteback') else "1")} {("&& !offered" if atomic_witness or admission_witness else "")}));
    assume(!downstream_response_bits_fault && downstream_response_bits_last && downstream_response_bits_tag == 0);
    assume(FORMAL_TAG0_R0_data == {tag0} && FORMAL_TAG1_R0_data == {tag1});
    assume(probe_request_valid == {("(state == 4 && ways_done == 0 && !ways_probed)" if admission_witness else "(state == 1 && !ways_probed)" if atomic_witness else "0" if victim_witness or probe_after < 0 else f"(ways_done == {probe_after} && !ways_probed)")});
    assume(probe_request_bits_address == {base+span} && probe_request_bits_invalidate);
  end
'''
                    text = text.replace('endmodule', guide + '\nendmodule', 1)
                if name == 'DataCacheWriteback' and not proving and filename == module + '.sv':
                    cover_index = int(mode.rsplit('-', 1)[1]) if mode.startswith('cover-') and mode != 'cover-storage' else None
                    if cover_index is not None:
                        text = partition_covers(text, cover_index, 4)
                    base = min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r.get('dataCacheable') and r['writable'])
                    base = (base + 63) & ~63
                    guidance = f'''
  reg [2:0] wb_witness_completed = 0;
  reg wb_witness_probe = 0, wb_witness_waited = 0;
  (* anyconst *) reg wb_witness_error;
  always @(posedge clock) if (!reset) begin
    if (upstream_response_valid && upstream_response_ready && wb_witness_completed != 7)
      wb_witness_completed <= wb_witness_completed + 1;
    if (wb_probe_accept) wb_witness_probe <= 1;
    if (probe_response_valid) wb_witness_waited <= 1;
  end
  always @* begin
    assume(upstream_request_valid == (state == 0 && wb_witness_completed < 3));
    assume(upstream_response_ready && downstream_request_ready);
    assume(upstream_request_bits_address == (wb_witness_completed == 2 ? 64'h{base+manifest['parameters']['dCacheBytes']:x} : 64'h{base:x}));
    assume(upstream_request_bits_size == 3 && upstream_request_bits_tag == 0);
    assume(upstream_request_bits_write == (wb_witness_completed == 1));
    assume(!upstream_request_bits_fetch && !upstream_request_bits_atomic && upstream_request_bits_privileged);
    assume(upstream_request_bits_refillSize == 0 && upstream_request_bits_mask == 1 && upstream_request_bits_data == 91);
    assume(downstream_response_valid == (wb_bus && !wb_probe_owned &&
      (wb_operation != 2 || !dirtyLines[{(base // 64) % (manifest['parameters']['dCacheBytes'] // 64)}])));
    assume(downstream_response_bits_fault == (wb_witness_error && wb_operation == 1));
    assume(downstream_response_bits_last && downstream_response_bits_tag == 0 && downstream_response_bits_data == 0);
    assume(probe_request_valid == (wb_bus && wb_operation == 2 && !wb_witness_probe));
    assume(probe_request_bits_address == 64'h{base:x} && probe_request_bits_invalidate);
    assume(probe_response_ready == wb_witness_waited);
    assume(_dataTags_ext_R0_data == {base >> ((manifest['parameters']['dCacheBytes'] - 1).bit_length())});
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                    if cover_index is not None:
                        text = text.replace('(* anyconst *) reg wb_witness_error;', f'wire wb_witness_error = {int(cover_index == 2)};')
                    if 'storage' in mode:
                        sector = (manifest['parameters']['dCacheBytes'] // 8 - 1).bit_length()
                        watched = (base >> 3) % (1 << sector)
                        text = text.replace('endmodule', f'  always @* assume(auth_watched == {watched});\nendmodule', 1)
                        if mode == 'cover-storage' and manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
                            text = text.replace('upstream_request_bits_refillSize == 0', 'upstream_request_bits_refillSize == 6')
                            text = text.replace('assume(downstream_response_bits_last && downstream_response_bits_tag', 'assume(downstream_response_bits_last == (wb_size != 6 || beat == 7) && downstream_response_bits_tag')
                if name == 'DataCache' and mode == 'mutation' and filename == module + '.sv':
                    text = text.replace('endmodule', '  always @* assume(probe_request_valid && probe_request_bits_invalidate);\nendmodule', 1)
                if name == 'DataCache' and mode.startswith('mutation-store-') and filename == module + '.sv':
                    base = min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r.get('dataCacheable') and r['writable'])
                    base = (base + 63) & ~63
                    tag_shift = (manifest['parameters']['dCacheBytes'] // 64 - 1).bit_length() + 6
                    guidance = f'''
  reg cache_witness_store = 0;
  always @(posedge clock) if (reset) cache_witness_store <= 0;
  else if (upstream_response_valid && upstream_response_ready) cache_witness_store <= 1;
  always @* begin
    assume(upstream_request_valid && upstream_response_ready && downstream_request_ready);
    assume(upstream_request_bits_address == (cache_witness_store ? 64'h{base+3:x} : 64'h{base:x}));
    assume(upstream_request_bits_size == (cache_witness_store ? 0 : 3) && upstream_request_bits_tag == 0);
    assume(upstream_request_bits_write == cache_witness_store && !upstream_request_bits_fetch && !upstream_request_bits_atomic);
    assume(upstream_request_bits_refillSize == 0 && upstream_request_bits_mask == 1 && upstream_request_bits_data == 91);
    assume(downstream_response_valid == (cache_bus && (!cache_witness_store || {int(mode != 'mutation-store-invalidate')} || cache_killed)));
    assume(downstream_response_bits_fault == (cache_witness_store && {int(mode == 'mutation-store-error')}) && downstream_response_bits_tag == 0);
    assume(downstream_response_bits_last && downstream_response_bits_data == 0);
    assume(invalidate_valid == ({int(mode == 'mutation-store-invalidate')} && cache_witness_store && cache_bus && !cache_killed));
    assume(invalidate_bits == 64'h{base:x} && _dataTags_ext_R0_data == {base >> tag_shift});
    assume(cache_watched == {(base >> 3) % (manifest['parameters']['dCacheBytes'] // 8)});
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if unit == 'DataCache' and mode == 'mutation-tag-lifetime' and filename == module + '.sv':
                    base = min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r.get('dataCacheable'))
                    base = (base + 63) & ~63
                    tag_shift = (manifest['parameters']['dCacheBytes'] // 64 - 1).bit_length() + 6
                    guidance = f'''
  reg cache_witness_second = 0;
  always @(posedge clock) if (reset) cache_witness_second <= 0;
  else if (upstream_response_valid && upstream_response_ready) cache_witness_second <= 1;
  always @* begin
    assume(upstream_request_valid && upstream_response_ready && downstream_request_ready && !invalidate_valid);
    assume(upstream_request_bits_address == (cache_witness_second ? 64'h{base+8:x} : 64'h{base:x}));
    assume(upstream_request_bits_size == 3 && upstream_request_bits_tag == 0);
    assume(upstream_request_bits_refillSize == 0);
    assume(!upstream_request_bits_write && !upstream_request_bits_fetch && !upstream_request_bits_atomic);
    assume(downstream_response_valid == cache_bus && !downstream_response_bits_fault && downstream_response_bits_tag == 0);
    assume(_dataTags_ext_R0_data == (state == 1 ? {base >> tag_shift} : {(base >> tag_shift) ^ 1}));
    assume(cache_watched == {(base >> 3) % (manifest['parameters']['dCacheBytes'] // 8)});
  end
'''
                    text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if unit == 'DataCache' and manifest['parameters'].get('dCacheRefillBytes', 8) == 64 and mode.startswith('cover') and filename == module + '.sv':
                    def line_cover(match):
                        selected = match[1].startswith(('cache_publish', 'cache_reply && cache_line', 'state == 5'))
                        return match[0] if selected == (mode == 'cover-line') else ''
                    text = re.sub(r'^\s*cover\((.*?)\);\n', line_cover, text, flags=re.M)
                    if mode == 'cover-line':
                        base = min(int(r['base']) for r in manifest['parameters']['memoryRegions'] if r.get('dataCacheable') and r['readable'] and not r['device'] and int(r['size']) >= 64)
                        base = (base + 63) & ~63
                        guidance = f'''
  (* anyconst *) reg [1:0] cache_scenario;
  always @* begin
    assume(upstream_request_valid && upstream_response_ready && downstream_request_ready);
    assume(upstream_request_bits_address == (cache_scenario == 0 ? 64'h{base+56:x} : 64'h{base:x}));
    assume(upstream_request_bits_size == 3 && upstream_request_bits_refillSize == 6 && upstream_request_bits_tag == 0);
    assume(!upstream_request_bits_write && !upstream_request_bits_fetch && !upstream_request_bits_atomic);
    assume(downstream_response_valid == cache_bus && !downstream_response_bits_fault && downstream_response_bits_tag == 0 && downstream_response_bits_data == 0);
    assume(downstream_response_bits_last == (cache_scenario == 3 ? cache_beats == 8 : cache_beats == 7));
    assume(invalidate_valid == (cache_scenario == 2 && cache_bus && cache_beats == 7) && invalidate_bits == 64'h{base:x});
  end
'''
                        text = text.replace('endmodule', guidance + '\nendmodule', 1)
                if unit == 'Coherence' and mode == 'mutation-acknowledgement' and filename == module + '.sv':
                    text = text.replace('endmodule', "  always @* assume(probe_0_response_bits_mask != 0);\nendmodule", 1)
                if name in ('DataCacheWriteback', 'DataCacheAssociativity') and not proving and filename == module + '.sv':
                    addresses = re.findall(r'assume\(upstream_request_bits_address == ([^\n]+)\);', text)
                    assert len(addresses) == 1, 'Ambiguous cache witness address'
                    text, count = re.subn(r'\binput(\s+\[63:0\]\s+)upstream_request_bits_address\b', r'input\1formal_unused_address', text)
                    assert count == 1, 'Missing witness address input'
                    text = text.replace('endmodule', f'wire [63:0] upstream_request_bits_address = {addresses[0]};\nendmodule', 1)
                    if name == 'DataCacheWriteback' and 'storage' in mode:
                        rows = re.findall(r'assume\(auth_watched == ([^;\n]+)\);', text)
                        assert len(rows) == 1, 'Ambiguous storage witness row'
                        text, count = re.subn(r'\(\* anyconst \*\) reg (\[[^]]+\]) auth_watched;', r'wire \1 auth_watched = ' + rows[0] + ';', text)
                        assert count == 1, 'Missing storage witness row'
                if name == 'FloatingBackend' and not proving and filename == module + '.sv':
                    fp_words = ([0x40100093, 0x00309093, 0x30009073, 0x30445073] if manifest['parameters']['enableInterrupts'] else [0x000020b7, 0x30009073])+[0xf0008053, 0x13]
                    fp_instruction = ''.join(f"fp_sequence=={n}?32'h{word:x}:" for n, word in enumerate(fp_words[:-1]))+"32'h13"
                    fp_drives = [('instruction_bits_packets_0_instruction', 32, fp_instruction), ('instruction_bits_count', manifest['parameters']['issueWidth'].bit_length(), '1'), ('instruction_valid', 1, '1')]
                    fp_drives += [('instruction_bits_packets_0_'+pin, width, value) for pin, width, value in (('pc',64,"64'h100+fp_sequence*4"),('tag',8,'0'),('length',3,'4'),('fault',1,'0'),('predictedTaken',1,'0'),('predictedPc',64,'0'))]
                    if manifest['parameters']['enableInterrupts']:
                        fp_drives += [('interrupts_software',1,'fp_interrupt_witness && fp_owner'),('interrupts_timer',1,'0'),('interrupts_external',1,'0')]
                        text = text.replace('endmodule', f'wire fp_interrupt_witness={int(mode=="cover-0")};\nendmodule', 1)
                    for pin, width, expression in fp_drives:
                        fp_header, fp_impl = text.split(');', 1)
                        fp_header, count = re.subn(r'\b'+pin+r'\b', 'formal_unused_'+pin, fp_header)
                        text = fp_header+');'+fp_impl
                        assert count == 1
                        text = text.replace('endmodule', f"wire [{width-1}:0] {pin}={expression};\nendmodule", 1)
                    text = re.sub(r'\(\* anyconst \*\) reg (\[[^]]+\]) (fp_row|fp_bit);', lambda match: f'wire {match[1]} {match[2]}={13 if match[2]=="fp_bit" else 0};', text)
                    text = text.replace('endmodule', f'''
  reg [{(len(fp_words)-1).bit_length()-1}:0] fp_sequence=0;
  always @(posedge clock) if(reset)fp_sequence<=0;
  else if(instruction_valid && instruction_ready && fp_sequence!={len(fp_words)-1})fp_sequence<=fp_sequence+1;
endmodule''', 1)
                    if mode.startswith('cover-'):
                        text = partition_covers(text, int(mode.split('-')[-1]), 3)
                if name == 'FloatingBackend' and not proving and filename == 'DitDahA1Fpu.sv':
                    fp_expected = (0xffffffff00000000 if manifest['parameters']['floatingPointBits']==64 else 0) | (0x2008 if manifest['parameters']['enableInterrupts'] else 0x2000)
                    text = text.replace('(* anyseq *) reg [68:0] result;', f"wire [68:0] result=69'h{fp_expected:x};")
                    if manifest['parameters']['enableInterrupts']:
                        text = text.replace('(* anyseq *) reg finish;', "wire finish=1;")
                if mutating and filename == mutated_file:
                    wfi_two = name == 'WfiFrontend' and mode == 'mutation' and bool(manifest['parameters'].get('iCacheBytes') and manifest['parameters']['issueWidth'] > 1 and not manifest['parameters'].get('enableC'))
                    mutation_sites = manifest['parameters'].get('loadQueueEntries', 1) if name == 'LsuFragments' and mode == 'mutation-offset' else 2 if name == 'Csr' or wfi_two else 1
                    assert text.count(before) == mutation_sites, (name, before)
                    text = text.replace(before, after, mutation_sites if name in ('LsuFragments', 'WfiFrontend') else 1)
                if unit == 'Translation' and mode in ('mutation-napot-map', 'mutation-tag') and filename == module + '.sv':
                    table = next((int(r['base']) + 4095) & ~4095 for r in manifest['parameters']['memoryRegions']
                                 if r['readable'] and not r['device'] and ((int(r['base']) + 4095) & ~4095) + 0x3008 <= int(r['base']) + int(r['size']))
                    leaf = (1 << 63) | ((((table + 0x10000) & ~0xffff) >> 12 | 8) << 10) | 0xdf
                    if mode == 'mutation-tag': leaf = ((table + 0x10000) >> 2) | 0xdf
                    text = text.replace('endmodule', f'''  always @* begin
    assume(!ports_0_request_valid && ports_1_request_valid && ports_1_response_ready);
    assume(ports_1_request_bits_address == 64'h40001000 && ports_1_request_bits_privilege == 0);
    assume(!ports_1_request_bits_fetch && !ports_1_request_bits_write && !ports_1_request_bits_atomic);
    assume(state_satp == 64'h{(8 << 60) | ((table + 0x1000) >> 12):x} && !state_sum && !state_mxr);
    assume(!formal_invalidate && !cancelInstruction && formal_permit && memory_request_ready);
    assume(memory_response_valid == bus_owned && !memory_response_bits_fault && memory_response_bits_tag == {int(mode == 'mutation-tag')} && memory_response_bits_last);
    assume(memory_response_bits_data == (walk_level == 2 ? 64'h{((table + 0x2000) >> 2) | 1:x} :
      walk_level == 1 ? 64'h{((table + 0x3000) >> 2) | 1:x} : 64'h{leaf:x}));
    {"assume(!ports_1_request_bits_management);" if manifest['parameters'].get('enableZicbom') else ""}
  end
endmodule''', 1)
                if name == 'WideFetch' and filename == module + '.sv':
                    for instance, prefix in (('DitDahA1InstructionCache', 'CACHE'), ('DitDahA1Pmp', 'PMP')):
                        connected = instance_ports(text, instance)
                        if connected:
                            assert len(connected) == 1
                            for pin, expression in connected[0][1].items():
                                value = "1'b1" if 'unused' in expression else '(' + expression + ')'
                                text = re.sub(rf'\bFORMAL_FETCH_{prefix}_{pin}\b', lambda _: value, text)
                    assert 'FORMAL_FETCH_' not in text
                if unit == 'InstructionCache' and filename == module + '.sv':
                    for bank, (_, pins) in enumerate(instance_ports(text)):
                        for pin, expression in pins.items():
                            text = text.replace(f'FORMAL_CACHE_PIN_{bank}_{pin}', expression)
                    assert 'FORMAL_CACHE_PIN_' not in text
                if unit == 'DataCache' and filename == module + '.sv':
                    for memory, instance, prefix in cache_memories:
                        pins = instance_ports(text, memory, instance)[0][1]
                        for pin, expression in pins.items():
                            text = text.replace(f'FORMAL_{prefix}_{pin}', '(' + expression + ')')
                        if not proving and 'storage' not in mode and prefix.startswith('TAG'):
                            value = pins['R0_data']
                            fixed = re.findall(r'assume\(\(?' + re.escape(value) + r"\)? == (\d+|\d+'[hdb][0-9a-fA-F]+)\);", text)
                            if fixed:
                                assert len(fixed) == 1
                                primitive = re.search(r'(\w+)\s+' + instance + r'\s*\(', text)[1]
                                assert 'assign R0_data = arbitrary_read;\nendmodule' in files[primitive + '.sv']
                                connection = re.compile(r'\.R0_data\s*\(' + re.escape(value) + r'\)')
                                text, count = connection.subn('.R0_data ()', text)
                                assert count == 1
                                text = text.replace('endmodule', f'assign {value} = {fixed[0]};\nendmodule', 1)
                    assert 'FORMAL_DATA_' not in text and 'FORMAL_TAG_' not in text
                if unit == 'Backend' and filename == module + '.sv':
                    text = re.sub(r'\binstruction_bits_(pc|tag|instruction|length|fault|cause|tval)\b',
                                  r'instruction_bits_packets_0_\1', text)
                    width = manifest['parameters']['issueWidth']
                    text = text.replace('endmodule', f'  always @* assume(!instruction_valid || (instruction_bits_count >= 1 && instruction_bits_count <= {width}));\nendmodule', 1)
                    if mode != 'prove' and name in ('Backend', 'InterruptBackend', 'SynchronizationBackend', 'WfiBackend'):
                        text = text.replace('endmodule', '  always @* assume(instruction_bits_count == 1);\nendmodule', 1)
                    if name == 'InterruptBackend' and mode != 'prove':
                        dual_irq = manifest['parameters'].get('loadQueueEntries', 1) == 2
                        if dual_irq and manifest['parameters'].get('enableMisaligned') and mode.startswith('cover'): text = partition_covers(text, 16 if mode == 'cover-fragments' else set(range(16)), 17)
                        text = text.replace(');', f', output [{5 if dual_irq else 4}:0] formal_events);', 1)
                        irq_ev = 'takeInterrupt_layerCapture' if re.search(r'\btakeInterrupt_layerCapture\b', text) else 'takeInterrupt'
                        text = text.replace('endmodule', '  assign formal_events = {' + ('backend_memory_owned == 2, ' if dual_irq else '') + f"(issuedCount != 0 && issuedPackets_0_decoded_instruction_instruction[6:0] == 7'h0f), {irq_ev}, irq_memory_owned, _mulDiv_output_valid, owned}};\nendmodule", 1)
                if name == 'PipelineBackend' and proving and filename in (module + '.sv', 'DitDahA1Execute.sv'):
                    text = re.sub(r'wire \[63:0\]\s+(alu(?:_\d+)?)\s*=[^;]+;', r'(* anyseq *) reg [63:0] \1;', text)
                text = re.sub(r"(wire\s+\[\d+:\d+\]\[\d+:\d+\]\s+\w+\s*=\s*)'\{", r"\1{", text)
                (work / filename).write_text(text)
            if name == 'HypervisorBackend' and proving and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                prepared = {filename: (work / filename).read_text() for filename in files}
                prepared, top, backend_original_assertions = hypervisor_backend_proof(manifest['parameters'], prepared, mode, parents, license)
                for filename, text in prepared.items():
                    (work / filename).write_text(text)
                    if filename not in files: files[filename] = text
            if name == 'HypervisorTranslation' and mode in ('prove-shape', 'prove-state', 'prove-control') and hypervisor_translation_shaped(manifest['parameters']):
                source = (work / (module + '.sv')).read_text()
                shapes, local = hypervisor_translation_shape(source)
                if mode == 'prove-shape':
                    source = re.sub(r'\bassert\([^;]+;', ';', source)
                    source = source.replace('endmodule', '\n'.join(shapes) + '\n' + local + '\nendmodule', 1)
                    top = 'formal_translation'
                    files['wrapper.sv'] = observation_wrapper(source, top, license)
                    (work / 'wrapper.sv').write_text(files['wrapper.sv'])
                else:
                    parents.add('prove-shape')
                    for shape in shapes:
                        assert source.count(shape) == 1
                        source = source.replace(shape, shape.replace('assert(', 'assume('), 1)
                    source = source.replace('endmodule', local.replace('assert(', 'assume(') + '\nendmodule', 1)
                    if hypervisor_translation_state_split(manifest['parameters']):
                        if mode != 'prove-state':
                            parents.add('prove-state')
                        source = hypervisor_translation_control(source, mode)
                (work / (module + '.sv')).write_text(source)
            if unit == 'MulDiv' and 'latency' in mode:
                source, paired = muldiv_latency((work / (module + '.sv')).read_text().replace(body, ''), mode, all(manifest['parameters'].get(key) for key in ('enableC', 'enableZcb', 'enableM')))
                (work / (module + '.sv')).write_text(source)
                files['pair.sv'] = license + paired
                (work / 'pair.sv').write_text(files['pair.sv'])
                top = 'formal_muldiv_pair'
            if witness:
                files['witness.sv'] = license + witness_wrapper((work / (module + '.sv')).read_text(), *witness(manifest['parameters'], mode))
                (work / 'witness.sv').write_text(files['witness.sv'])
                top = 'formal_witness'
            task = 'bmc' if mutating else 'prove' if proving else 'cover' if mode.startswith('cover') else mode
            if mode == 'mutation' and name == 'Fetch':
                task = 'prove'
            engine = 'abc pdr' if task == 'prove' and unit not in ('Gpr', 'MulDiv', 'Fpu', 'Pmp', 'PmpInterval', 'PmpSubset', 'Csr', 'Memory', 'Axi', 'InstructionCache', 'DataCache', 'Coherence', 'SharedCache', 'Decode', 'Execute', 'LocalInterrupts', 'Translation') and name not in ('SynchronizationBackend', 'WfiBackend') else 'smtbmc z3'
            if unit == 'ReadQueue':
                engine = 'smtbmc z3'
                if (mode == 'prove-control' or mode.startswith('prove-response-') or read_bit_step == 4 and mode.startswith('prove-storage-')) and manifest['parameters']['hartCount'] > 2:
                    engine = 'smtbmc --syn --unroll z3'
            if unit == 'MemoryFabric' and (mode == 'prove-control' or mode.startswith(('prove-ports-', 'prove-tags', 'prove-stability-'))):
                engine = 'smtbmc z3'
            if unit == 'MemoryFabric' and (mode == 'prove-control' or mode.startswith(('prove-ports-', 'prove-tags'))) and manifest['parameters']['hartCount'] > 2:
                engine = 'smtbmc --syn --unroll z3'
            if unit == 'MemoryFabric' and mode == 'prove-control' and manifest['parameters']['hartCount'] == 16 and read_slots == 4:
                engine = 'abc pdr'
            if name in ('WideFetch', 'WfiFrontend', 'Gpr', 'PipelineBackend'):
                engine = 'smtbmc z3' if name == 'WideFetch' else 'abc pdr' if name == 'PipelineBackend' and mode == 'prove-control' else 'smtbmc --unroll z3'
            if name == 'RvfiExecute' and proving:
                engine = 'abc pdr'
            if name == 'FloatingFpu' and proving:
                engine = 'abc pdr'
            if name == 'Gpr' or name == 'PipelineBackend' and not proving:
                engine = 'smtbmc --syn --unroll z3'
            if unit == 'Backend' and task != 'prove':
                engine = 'smtbmc --syn --unroll z3'
            if name in ('LsuFragments', 'InterruptBackend') and manifest['parameters'].get('loadQueueEntries', 1) == 2 and proving:
                word_level = not enabled and not any(manifest['parameters'].get(key) for key in (
                    'virtualAddressBits', 'floatingPointBits', 'enableSsnpm', 'enableSupervisorMode'))
                engine = 'smtbmc --unroll z3' if word_level else 'smtbmc --syn --unroll z3'
            if name == 'FloatingBackend' and task != 'prove':
                engine = 'smtbmc --nopresat --unroll z3' if mutating else 'smtbmc --unroll z3'
            if witness:
                engine = 'smtbmc --nopresat --unroll z3' if name == 'CounterBackend' and mutating else 'smtbmc --unroll z3'
            if name in ('WfiBackend', 'SynchronizationBackend') and task == 'prove':
                engine = 'smtbmc --syn --unroll z3'
            timeout = 120 if name == 'CounterBackend' and task != 'prove' else 90 if name == 'FloatingBackend' and task != 'prove' else 180 if name in ('SharedCache', 'InterruptBackend', 'SynchronizationBackend') and task == 'cover' else 60
            if name == 'LsuFragments' and task == 'prove' and engine == 'abc pdr':
                timeout = 180
            if unit == 'MulDiv' and mode == 'cover-long':
                timeout = 180
            if name == 'PipelineBackend' and mode == 'cover-recovery' and manifest['parameters']['issueWidth'] >= 2:
                timeout = 120
            if name == 'InterruptBackend' and task == 'cover' and manifest['parameters']['issueWidth'] == 3:
                timeout = 600
            if name in ('InterruptBackend', 'PipelineBackend') and mutating and manifest['parameters']['issueWidth'] == 3:
                timeout = 180
            if name == 'WfiFrontend' and task == 'prove' and manifest['parameters']['issueWidth'] >= 2:
                timeout = 300
            if name == 'WfiFrontend' and task == 'prove' and manifest['parameters'].get('branchPredictorEntries'):
                engine = 'abc pdr'
            if name in ('SynchronizationBackend', 'WfiBackend', 'PipelineBackend') and task == 'prove':
                timeout = max(timeout, 180)
            if name == 'SynchronizationBackend' and task == 'cover':
                timeout = max(timeout, 300)
            if unit == 'Backend' and task == 'prove' and (manifest['parameters']['issueWidth'] > 1 or manifest['parameters'].get('loadQueueEntries', 1) == 2):
                timeout = 420 if (name == 'HypervisorBackend' and manifest['parameters']['issueWidth'] > 1) else 600 if (name == 'PipelineBackend' and manifest['parameters'].get('enableC') and manifest['parameters']['issueWidth'] == 3) else 300 if (name == 'PipelineBackend' and (manifest['parameters']['issueWidth'] == 3 or manifest['parameters'].get('loadQueueEntries', 1) == 2)) else 180
            if (name == 'PipelineBackend' and mode == 'prove-control'
                    and manifest['parameters'].get('enableC')
                    and manifest['parameters']['issueWidth'] == 3):
                timeout = 2400
            if (name == 'HypervisorBackend' and mode == 'prove-queue-core'
                    and manifest['parameters']['issueWidth'] >= 3):
                timeout = 1800
            if unit == 'Translation' and mutating:
                timeout = 180
            if unit == 'Translation' and task == 'cover':
                timeout = 120
            if name == 'TranslationCore' and proving: engine = 'smtbmc --syn --unroll z3'
            if unit == 'Fpu':
                depth = 4 if task == 'prove' else 12
            if name == 'WideFetch' and task == 'cover' and manifest['parameters'].get('virtualAddressBits') in (39, 48):
                timeout = 180
            if name == 'DataCacheWriteback' and task == 'cover':
                timeout = 180 if mode == 'cover-storage' and manifest['parameters'].get('dCacheRefillBytes', 8) == 64 else 90
            if unit == 'DataCache' and task == 'prove':
                timeout = 180
                if name == 'DataCache' and manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
                    engine = 'smtbmc --syn --unroll z3'
            if name == 'DataCache' and mutating and manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
                timeout = 180
            if name == 'DataCacheAssociativity' and (task == 'cover' or mutating) and manifest['parameters']['dCacheBytes'] == 65536 and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                timeout = 240
            if unit == 'MemoryArbiter' and task == 'prove' and manifest['parameters']['hartCount'] > 2:
                timeout = 180
            if name == 'DataCacheWriteback' and (mode == 'prove-storage' or
                    mode == 'prove-storage-bytes' and manifest['parameters']['dCacheBytes'] > 8192):
                engine = 'smtbmc --syn --unroll z3'
            if name == 'DataCacheAssociativity' and mode in ('prove', 'prove-response') and manifest['parameters'].get('dCacheWriteback'):
                if bitwuzla and manifest['parameters']['dCacheBytes'] > 8192:
                    engine = 'smtbmc --unroll z3' if mode == 'prove-response' else 'smtbmc z3'
                else:
                    engine = 'abc pdr'
                if manifest['parameters']['dCacheBytes'] > 8192:
                    timeout = 300
            if name == 'DataCacheAssociativity' and mode == 'prove-last' and manifest['parameters'].get('dCacheWriteback'):
                depth = 2
            if unit == 'ReadQueue' and mode.startswith(('prove-storage-bits-', 'prove-payload-bits-')):
                timeout = 180
            if unit == 'ReadQueue' and mode == 'cover-global' and read_slots > 2:
                timeout = 120
            if unit == 'ReadQueue' and mode == 'prove-control' and read_slots > 2 and manifest['parameters']['hartCount'] == 16:
                timeout = 300
            if unit == 'Axi' and task == 'prove' and manifest['parameters']['axiDataBits'] == 512:
                timeout = 120
            if unit == 'MemoryFabric' and (mode == 'prove-control' or mode.startswith(('prove-ports-', 'prove-tags'))) and manifest['parameters']['hartCount'] > 2:
                timeout = 300
            if unit == 'MemoryFabric' and mode.startswith('prove-stability-') and port_modes:
                timeout = 120
            if (unit == 'MemoryFabric' and mode == 'prove-control' and read_slots == 2 and
                    manifest['parameters']['hartCount'] == 16 and manifest['parameters']['axiDataBits'] == 512 and
                    manifest['parameters'].get('loadQueueEntries', 1) == 1 and manifest['parameters']['dCacheBytes'] > 0 and
                    manifest['parameters'].get('dCacheRefillBytes', 8) == 64 and
                    not any(manifest['parameters'].get(key) for key in ('dCacheWriteback', 'enableSvpbmt', 'l2CacheBytes')) and
                    all(manifest['parameters'].get(key) is None for key in ('localInterruptBase', 'debugBase'))):
                engine, timeout = 'smtbmc --unroll z3', 240
            if unit == 'MemoryFabric' and mutating and manifest['parameters']['hartCount'] == 16:
                timeout = 180
            if unit == 'MemoryFabric' and mode == 'cover' and manifest['parameters']['hartCount'] == 16 and manifest['parameters'].get('dCacheWriteback'):
                timeout = 180
            if unit == 'PlatformMemory':
                engine = 'smtbmc z3'
            if name == 'HypervisorBackend' and mode == 'prove-memory': engine = 'smtbmc z3'
            if name == 'HypervisorTranslation' and mode == 'prove-shape': engine = 'abc pdr'
            if name == 'Translation' and mode in translation_witnesses:
                engine = 'abc bmc3'
            witness_option = 'aigsmt z3\n' if engine.startswith('abc ') else ''
            preparation = (f'hierarchy -check -top {top}\nproc\nflatten\nopt_expr -keepdc\nopt_clean\nwreduce\nopt_clean\ncheck'
                           if name.startswith('Pmp') else f'prep -top {top} -flatten')
            if unit == 'PlatformMemory':
                platform = json.loads((rtl / 'manifest.json').read_text())
                actual = platform['parameters']
                preparation = 'chparam ' + ' '.join(f'-set {key} {value}' for key, value in actual.items()) + f' {module}\n' + preparation
            if unit == 'SharedCache':
                timeout = 180
            depth = 2 if unit == 'Axi' and mode.startswith('prove-payload-output-') else 6 * manifest['parameters']['hartCount'] + 8 if unit == 'MemoryArbiter' else 72 if task == 'cover' or (unit == 'InstructionCache' and mode in ('mutation', 'mutation-invalidate', 'mutation-count')) else 1 if name.startswith('Pmp') or unit in ('Decode', 'Execute') else (3 if task == 'prove' else 8) if unit == 'Csr' else 6 if unit in ('DataCache', 'Coherence', 'SharedCache') and task == 'prove' else 4 if name in ('Gpr', 'MulDiv', 'Memory', 'Axi', 'SynchronizationBackend', 'WfiBackend', 'InstructionCache', 'LocalInterrupts') and task == 'prove' else 24
            if mode == 'mutation-buffer-stage' and manifest['parameters'].get('enableBurstRefill'):
                depth = 40
            if name == 'HypervisorCsr' and mode == 'mutation-guest-cause':
                depth = 12
            if name == 'MulDiv' and mode == 'mutation-word':
                depth = 40
            if unit == 'PlatformMemory' and task == 'prove':
                depth = 4
            if unit == 'ReadQueue' and task == 'prove':
                depth = 1 if mode in ('prove-permission', 'prove-read-data') else 4
            if unit == 'MemoryFabric' and (mode == 'prove-control' or mode.startswith(('prove-ports-', 'prove-tags', 'prove-stability-'))):
                depth = 4
            if unit == 'Translation' and (mode == 'prove-instructionTlb' and (manifest['parameters'].get('asidBits') or manifest['parameters'].get('tlbEntries')) or
                    mode == 'prove-control' and manifest['parameters'].get('enableSvnapot') or
                    name == 'Translation' and mode == 'prove-atomicTlb' and manifest['parameters'].get('tlbEntries') == 4 or
                    name == 'HypervisorTranslation' and manifest['parameters'].get('dTlbEntries') == 4 and
                    (mode == 'prove-dataTlb' or task == 'cover' and re.search(r'cover\(hc_(?:instructionTlb|dataTlb)_promote && hc_fill', (work / (module + '.sv')).read_text()))):
                engine = 'smtbmc --syn --unroll z3'
            if unit == 'Translation' and task == 'prove':
                depth = 6
                if any(manifest['parameters'].get(key) for key in ('asidBits', 'iTlbEntries', 'dTlbEntries')):
                    timeout = 180
                    if manifest['parameters']['virtualAddressBits'] == 48:
                        timeout = 360
                if name == 'Translation' and mode == 'prove-control':
                    engine, timeout = 'abc pdr', 600
                if name == 'HypervisorTranslation' and mode == 'prove':
                    engine, timeout = 'abc pdr', 360
                if name == 'HypervisorTranslation' and hypervisor_translation_partitioned(manifest['parameters']):
                    depth = 3
                    if mode.startswith('prove-') and mode != 'prove-shape':
                        engine = 'smtbmc --syn --unroll z3'
                        timeout = 900 if manifest['parameters']['virtualAddressBits'] == 48 else 360
            if name == 'HypervisorCsr' and task == 'prove':
                timeout = 300
            if name in ('WideFetch', 'WfiFrontend', 'PipelineBackend') and task == 'prove':
                depth = 6 if name == 'WideFetch' else (2 if manifest['parameters'].get('loadQueueEntries', 1) == 2 else 1) if name == 'PipelineBackend' and mode == 'prove-forward' else 1 if name == 'PipelineBackend' and mode.startswith('prove-bits-') else 2 if name == 'PipelineBackend' and mode == 'prove-owned' else 2 if name == 'WfiFrontend' and mode.startswith('prove-bits-') and not manifest['parameters'].get('branchPredictorEntries') else 4
            if name == 'LsuFragments' and manifest['parameters'].get('loadQueueEntries', 1) == 2 and proving: depth = 2
            if name == 'InterruptBackend' and manifest['parameters'].get('loadQueueEntries', 1) == 2 and proving: depth = 4
            if name in ('FloatingBackend', 'WfiBackend', 'InterruptBackend') and mutating:
                depth = 32 if name == 'WfiBackend' else 40
            if name == 'PipelineBackend' and mutating and mode.startswith('mutation-atomic-') and manifest['parameters'].get('virtualAddressBits') in (39, 48) and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                depth = 40
            if name == 'HypervisorBackend' and mutating:
                timeout = 180
            if name == 'HypervisorBackend' and mode in ('prove-control', 'prove-queue-core', 'prove-queue', 'prove-encoding', 'prove-guest-input', 'prove-guest', 'prove') and manifest['parameters'].get('issueWidth', 1) >= 3:
                timeout = 900
            if name == 'HypervisorBackend' and mode == 'prove-memory':
                depth = 2
                if manifest['parameters'].get('issueWidth', 1) > 1:
                    engine, timeout = 'smtbmc --unroll z3', 600
            if name == 'HypervisorBackend' and mode in ('prove-queue-core', 'prove-queue'): depth = 3
            if name == 'HypervisorTranslation' and mutating and any(bank[4] is not None for bank in translation_banks(manifest['parameters'])):
                engine, timeout = 'smtbmc --nopresat z3', 300
            floating_proof = name == 'FloatingBackend' and proving
            if floating_proof or engine == 'abc pdr':
                # Map variable bit selects before AIG export. Leave any
                # out-of-range bits unconstrained, including queue indices.
                preparation += '\ntechmap t:$shiftx\nsetundef -anyseq'
                if name == 'WfiFrontend':
                    # Remove redundant predictor muxes before model export.
                    preparation += '\nopt -fast -keepdc'
            if floating_proof:
                timeout = max(timeout, 1200)
            timeout = formal_timeout(timeout)
            engine = partition_engine(
                name, mode, engine, bitwuzla,
                refill_bytes=manifest['parameters'].get('dCacheRefillBytes', 8))
            task_files = reachable_sources({filename: (work / filename).read_text() for filename in files}, top)
            multiclock = 'multiclock on\n' if name == 'DmiBridge' else ''
            model_defines = '-D RISCV_FORMAL_XLEN=64 -D RISCV_FORMAL_ILEN=32 ' if name == 'RvfiExecute' else ''
            if name == 'DebugModule':
                read_command = f"read_slang --top {top} {' '.join(task_files)}"
            else:
                read_command = f"""read -formal -sv {model_defines}{'-noautowire ' if name in ('TranslationCore', 'DmiBridge', 'MulDiv', 'RvfiExecute', 'ZktControl', 'FloatingFpu', 'FloatingBackend', 'CounterCsr', 'CounterBackend', 'HypervisorCsr', 'HypervisorBackend', 'HypervisorTranslation', 'CsrBackend', 'PipelineBackend', 'LsuFragments', 'LsuContext', 'DataCacheAssociativity', 'MemoryFabric') or name == 'DebugCsr' and manifest['parameters'].get('enableHypervisorMode') else ''}{' '.join(task_files)}"""
            config = f'''[options]
mode {task}
depth {depth}
timeout {timeout}
vcd off
{multiclock}{witness_option}[engines]
{engine}
[script]
{read_command}
{preparation}
[files]
''' + '\n'.join(task_files) + '\n'
            (work / 'check.sby').write_text(config)
            counted = (work / (module + '.sv')).read_text() if unit in ('PlatformMemory', 'ReadQueue', 'Axi', 'DataCache', 'MemoryFabric', 'Translation') or name in ('FloatingBackend', 'CounterCsr', 'CounterBackend', 'HypervisorCsr', 'HypervisorBackend', 'CsrBackend', 'PipelineBackend', 'WfiFrontend', 'InterruptBackend', 'LsuContext', 'DebugCsr') else body
            if name == 'HypervisorBackend' and proving and manifest['parameters'].get('loadQueueEntries', 1) == 2:
                counted += (work / 'DitDahA1Lsu.sv').read_text()
            if unit == 'MulDiv' and 'latency' in mode:
                counted = paired
            dependencies = {f'{name.lower()}-{p}' for p in parents}
            if name == 'Pmp' and proving:
                dependencies.update(('pmpinterval-prove', 'pmpdecode-prove'))
            assertions = len(re.findall(r'assert\((?!1\);)', counted))
            action = partial(run_check, work, timeout, name, mode, module, engine, depth, assertions, counted.count('cover('), tuple(task_files))
            if work.name in tasks:
                raise ValueError(f'Duplicate proof {work.name}')
            default_estimate = max(timeout, 120) if proving else 60 if mode == 'cover' else 40 if mutating else 25
            estimate = estimates.get((name, mode, engine), default_estimate)
            tasks[work.name] = Task(action, tuple(sorted(dependencies)), estimate)
    workers = formal_workers(jobs)
    receipts = Path(tempfile.mkdtemp(prefix='run-', dir=directory)) / 'receipts'
    reports = schedule(critical_path_estimates(tasks), workers, receipts)
    assert all((rtl / p).read_text() == text for p, text in sources.items()) and (not observation_sources or backend_dv.read_text() == observation_sources[backend_dv.name]), 'RTL changed during proofs'
    assert scheduler_hash == hashlib.sha256(Path(scheduler_file).read_bytes()).hexdigest(), 'Scheduler changed during proofs'
    assert checker_hash == hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'Checker changed during proofs'
    assert helper_hash == hashlib.sha256(Path(binding_helper_file).read_bytes()).hexdigest(), 'Binding helper changed during proofs'
    assert model_hash is None or model_hash == hashlib.sha256(Path(model_file).read_bytes()).hexdigest(), 'Instruction model changed during proofs'
    assert all(hashlib.sha256(Path(p).read_bytes()).hexdigest() == h for p, h in manifest['sourceHashes'].items())
    assert all((Path(rvfi_dir) / 'insns' / filename.removeprefix('rvfi_').replace('.sv', '.v')).read_text()==text for filename,text in rvfi_sources.items()), 'Instruction models changed during proofs'
    proved = {report['propertyGroup'] for report in reports if report['mode'].startswith('prove') and report['status'] == 'PASS'}
    if mutations is not None:
        assert set(mutations) == {report['mode'] for report in reports}, 'Incomplete negative-control selection'
    if 'Translation' in proved and (atomic_translation_entries(manifest['parameters']) or any(manifest['parameters'].get(key) for key in ('iTlbEntries', 'dTlbEntries'))):
        assert {'prove-control', *('prove-' + bank for bank in translation_sizes)} <= {r['mode'] for r in reports if r['propertyGroup'] == 'Translation'}, 'Incomplete translation partitions'
        assert sum(r['assertions'] for r in reports if r['propertyGroup'] == 'Translation' and r['mode'].startswith('prove')) == len(re.findall(r'assert\((?!1\);)', (directory / 'translation-cover/DitDahA1Translation.sv').read_text())), 'Incomplete translation assertions'
    if 'Translation' in proved and atomic_translation_entries(manifest['parameters']):
        assert {'mutation-atomic-sample', 'mutation-atomic-allocation', 'mutation-atomic-maintenance', 'mutation-tlb-refill' if manifest['parameters'].get('tlbEntries') else 'mutation-atomic-stale'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'Translation'}, 'Incomplete atomic translation controls'
        assert next(r['covers'] for r in reports if r['propertyGroup'] == 'Translation' and r['mode'] == 'cover') == translation_case(manifest['parameters'])[1].count('cover('), 'Incomplete atomic translation covers'
    if 'RvfiExecute' in proved and mutations is None:
        assert {mode+'-'+insn for insn in rvfi_models for mode in ('prove','cover','mutation-value','mutation-decode')} <= {r['mode'] for r in reports if r['propertyGroup']=='RvfiExecute'}, 'Incomplete execution model checks'
    if 'MulDiv' in proved and mutations is None:
        assert {'prove-latency', 'cover-latency', 'mutation-latency', 'mutation-latency-word'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'MulDiv'}, 'Incomplete multiplication latency checks'
        if all(manifest['parameters'].get(key) for key in ('enableC', 'enableZcb', 'enableM')):
            assert any(r['mode']=='mutation-latency-compressed' for r in reports if r['propertyGroup']=='MulDiv'), 'Missing compressed multiplication negative control'
    if 'LsuReads' in proved and mutations is None and manifest['parameters'].get('floatingPointBits') and manifest['parameters'].get('enableZfhmin'):
        assert {'prove', 'cover', 'mutation', 'mutation-value', 'mutation-cancel', 'mutation-boxing'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'LsuReads'}, 'Incomplete floating read checks'
        assert next(r['covers'] for r in reports if r['propertyGroup'] == 'LsuReads' and r['mode'] == 'cover') == 7
    if 'Lsu' in proved and mutations is None:
        word_reports = [r for r in reports if r['propertyGroup'] == 'Lsu']
        assert {'prove', 'cover', 'mutation', 'mutation-mask', 'mutation-extension', 'mutation-refill-certificate', 'mutation-consume', 'mutation-pair', 'mutation-alias', 'mutation-lr-fault', 'mutation-reservation-loss', 'mutation-reservation-reply', 'mutation-reservation-capture', 'mutation-begin-class'} <= {r['mode'] for r in word_reports}, 'Incomplete word reservation checks'
        assert next(r['covers'] for r in word_reports if r['mode'] == 'cover') >= 18, 'Incomplete word reservation covers'
    if 'LsuContext' in proved and mutations is None:
        covers = lsu_context_case(manifest['parameters'])[1].count('cover(') + (2 if manifest['parameters'].get('enableJtag') and manifest['parameters'].get('debugBase') is not None else 0)
        expected = {'prove', *(f'cover-{n}' for n in range(covers)), 'mutation', 'mutation-privilege', 'mutation-execute'}
        if enabled: expected.add('mutation-pmp-execute')
        if manifest['parameters'].get('enableJtag') and manifest['parameters'].get('debugBase') is not None: expected.add('mutation-origin')
        assert {r['mode'] for r in reports if r['propertyGroup'] == 'LsuContext'} == expected, 'Incomplete LSU context checks'
    if 'DebugCsr' in proved and mutations is None and manifest['parameters'].get('enableHypervisorMode'):
        expected = {'prove', *(f'cover-{n}' for n in range(debug_csr_case(manifest['parameters'])[1].count('cover('))), 'mutation', 'mutation-pc', 'mutation-isa', 'mutation-virtual-entry', 'mutation-virtual-return', 'mutation-guest-ebreak'}
        if manifest['parameters'].get('debugBase') is not None: expected.add('mutation-scratch')
        assert {r['mode'] for r in reports if r['propertyGroup'] == 'DebugCsr'} == expected, 'Incomplete virtual Debug CSR checks'
    if 'LsuFragments' in proved and mutations is None:
        assert {'prove', 'cover', 'mutation', 'mutation-offset', 'mutation-mask', 'mutation-shift', 'mutation-assembly', 'mutation-tval', 'mutation-parent'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'LsuFragments'}, 'Incomplete fragment safety checks'
        if manifest['parameters'].get('loadQueueEntries', 1) == 2: assert {'mutation-cancel', 'mutation-killed'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'LsuFragments'}, 'Incomplete fragment cancellation checks'
        if not manifest['parameters'].get('enableA', True): assert 'mutation-sc-disabled' in {r['mode'] for r in reports if r['propertyGroup'] == 'LsuFragments'}, 'Incomplete disabled atomic check'
        if enabled: assert {'mutation-permission', *('mutation-pmp-' + port for port in ('address', 'size', 'privilege', 'write', 'state_config', 'state_address'))} <= {r['mode'] for r in reports if r['propertyGroup'] == 'LsuFragments'}, 'Incomplete fragment authorization checks'
    if 'InterruptBackend' in proved and mutations is None and manifest['parameters'].get('loadQueueEntries', 1) == 2:
        assert {'prove', 'cover', 'mutation', 'mutation-pc', 'mutation-write', 'mutation-admission'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'InterruptBackend'}, 'Incomplete dual interrupt checks'
        if manifest['parameters'].get('enableMisaligned'):
            assert {r['mode']: r['covers'] for r in reports if r['propertyGroup'] == 'InterruptBackend' and r['mode'].startswith('cover')} == {'cover': 16, 'cover-fragments': 1}, 'Incomplete interrupt fragment covers'
    if 'DataCacheWriteback' in proved:
        covers = {f'cover-{i}' for i in range(4)} if manifest['parameters'].get('dCacheRefillBytes') == 64 else {'cover'}
        assert {'prove', *covers, 'mutation', 'mutation-store-missing', 'prove-storage-shape', 'prove-storage-bytes', 'prove-storage', 'cover-storage', 'mutation-storage-mask', 'mutation-storage-word'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'DataCacheWriteback'}, 'Incomplete writeback authorization proof'
        assert sum(r['covers'] for r in reports if r['propertyGroup'] == 'DataCacheWriteback' and r['mode'] in covers) == 4, 'Incomplete writeback covers'
    if 'DataCacheAssociativity' in proved:
        covers = {f'cover-{i}' for i in range(ways_cover_count)} if manifest['parameters']['dCacheBytes'] > 8192 or atomic_offer or cache_write_events else {'cover'}
        expected = {'prove', *covers, 'mutation', 'mutation-way-tag', 'mutation-way-duplicate'} | ({'mutation-way-victim'} if manifest['parameters'].get('dCacheWriteback') else set())
        if manifest['parameters'].get('dCacheWriteback'):
            expected |= {'prove-response', 'prove-last'}
            if partition_victims: expected.add('prove-victims')
            assert sum(r['assertions'] for r in reports if r['propertyGroup'] == 'DataCacheAssociativity' and r['mode'].startswith('prove')) == ways_assert_count + 1, 'Incomplete associativity assertions'
        if atomic_offer: expected |= {'mutation-atomic-offer', 'mutation-atomic-admission'}
        if cache_write_events: expected |= {'mutation-write-event-'+pin for pin in ('valid', 'address', 'mask', 'early')}
        assert expected <= {r['mode'] for r in reports if r['propertyGroup'] == 'DataCacheAssociativity'}, 'Incomplete associativity proof'
        assert sum(r['covers'] for r in reports if r['propertyGroup'] == 'DataCacheAssociativity' and r['mode'] in covers) == ways_cover_count, 'Incomplete associativity covers'
    if 'TranslationCore' in proved and mutations is None:
        assert {'prove', 'cover', 'mutation', 'mutation-turn', 'mutation-reply'} <= {r['mode'] for r in reports if r['propertyGroup']=='TranslationCore'} and next(r['covers'] for r in reports if r['propertyGroup']=='TranslationCore' and r['mode']=='cover') == 3, 'Incomplete inline translation arbitration checks'
    if 'ZktControl' in proved:
        assert {r['mode'] for r in reports if r['propertyGroup']=='ZktControl'} >= {'prove', 'cover', 'mutation'}
    if 'CsrBackend' in proved:
        covers = 4 if manifest['parameters'].get('enableInterrupts') or manifest['parameters'].get('enableCounters') else 3
        assert {'prove', *(f'cover-{n}' for n in range(covers)), 'mutation', 'mutation-value', 'mutation-hold'} <= {r['mode'] for r in reports if r['propertyGroup']=='CsrBackend'}, 'Incomplete CSR retirement checks'
        assert sum(r['covers'] for r in reports if r['propertyGroup']=='CsrBackend' and r['mode'].startswith('cover-')) == covers
    if 'CounterCsr' in proved and mutations is None:
        covers = counter_csr_case(manifest['parameters'], sources['DitDahA1Csr.sv'])[1].count('cover(')
        expected = {'prove', 'mutation', *(f'cover-{n}' for n in range(covers))}
        expected |= {'mutation-pending'} if manifest['parameters']['hpmCounters'] else set()
        expected |= {'mutation-timer'} if manifest['parameters'].get('enableSstc') else set()
        if manifest['parameters'].get('enableHypervisorMode'):
            expected |= {'mutation-time-delta', 'mutation-counter-access'}
            expected |= {'mutation-filter-vs'} if manifest['parameters']['hpmCounters'] else set()
            expected |= {'mutation-virtual-timer'} if manifest['parameters'].get('enableSstc') else set()
        assert expected == {r['mode'] for r in reports if r['propertyGroup']=='CounterCsr'}, 'Incomplete counter CSR checks'
        assert sum(r['covers'] for r in reports if r['propertyGroup']=='CounterCsr' and r['mode'].startswith('cover-')) == covers
    if 'CounterBackend' in proved and mutations is None:
        covers = manifest['parameters']['issueWidth'] + 2
        assert {'prove','mutation',*(f'cover-{n}' for n in range(covers))} == {r['mode'] for r in reports if r['propertyGroup']=='CounterBackend'}, 'Incomplete successful retirement checks'
    if 'HypervisorBackend' in proved and mutations is None:
        covers = len(hypervisor_backend_words(manifest['parameters']))
        expected = {*hypervisor_backend_modes(manifest['parameters']), 'mutation', 'mutation-fence', 'mutation-guest-privilege', 'mutation-guest-virtualMode', *(f'cover-{n}' for n in range(covers))}
        if manifest['parameters'].get('enableSsnpm'): expected.add('mutation-guest-pointerMask')
        assert expected == {r['mode'] for r in reports if r['propertyGroup']=='HypervisorBackend'}, 'Incomplete guest context producer checks'
        if manifest['parameters'].get('loadQueueEntries', 1) == 2:
            assert sum(r['assertions'] for r in reports if r['propertyGroup']=='HypervisorBackend' and r['mode'].startswith('prove')) == backend_original_assertions + 61, 'Incomplete backend proof inventory'
        assert sum(r['covers'] for r in reports if r['propertyGroup']=='HypervisorBackend' and r['mode'].startswith('cover-')) == covers
    if 'HypervisorCsr' in proved and mutations is None:
        covers = hypervisor_csr_case(manifest['parameters'], sources['DitDahA1Csr.sv'])[1].count('cover(')
        expected = {'prove', 'mutation', 'mutation-return', 'mutation-guest-cause', 'mutation-guest-bank', 'mutation-guest-address', 'mutation-implicit', 'mutation-data-virtual', *(f'cover-{n}' for n in range(covers))}
        assert expected == {r['mode'] for r in reports if r['propertyGroup']=='HypervisorCsr'}, 'Incomplete virtualization CSR checks'
        assert sum(r['covers'] for r in reports if r['propertyGroup']=='HypervisorCsr' and r['mode'].startswith('cover-')) == covers
    if 'HypervisorTranslation' in proved and mutations is None:
        partitioned = hypervisor_translation_partitioned(manifest['parameters'])
        proof_modes = {'prove-control', *('prove-' + bank for bank in translation_sizes)} if partitioned else {'prove'}
        if hypervisor_translation_shaped(manifest['parameters']): proof_modes.add('prove-shape')
        if hypervisor_translation_state_split(manifest['parameters']): proof_modes.add('prove-state')
        covers = {f'cover-{n}' for n in range(hypervisor_translation_case(manifest['parameters'])[1].count('cover('))} if partitioned or any(manifest['parameters'].get(k) for k in ('enableSvpbmt','enableSvnapot','enableZicbom')) else {'cover'}
        expected = proof_modes | covers | {'mutation', 'mutation-guest-root', 'mutation-guest-return', 'mutation-guest-metadata'}
        if enabled: expected |= {'mutation-guest-permit', 'mutation-guest-privilege'}
        if translation_banks(manifest['parameters']):
            expected |= {'mutation-cache-guest', 'mutation-cache-granule', 'mutation-cache-refill', 'mutation-cache-flush', 'mutation-cache-global'}
            if manifest['parameters'].get('asidBits'): expected.add('mutation-cache-asid')
            if atomic_translation_entries(manifest['parameters']): expected.add('mutation-cache-atomic')
        if manifest['parameters'].get('enableSvpbmt'): expected |= {'mutation-type-enable','mutation-type-priority','mutation-table-type'}
        if manifest['parameters'].get('enableSvnapot'): expected.add('mutation-guest-napot')
        if manifest['parameters'].get('enableZicbom'):
            expected.add('mutation-management-dirty')
            if enabled: expected.add('mutation-management-pmp')
        assert expected == {r['mode'] for r in reports if r['propertyGroup']=='HypervisorTranslation'}, 'Incomplete two-stage walk checks'
        if partitioned:
            total = len(re.findall(r'assert\((?!1\);)', (directory / 'hypervisortranslation-input.sv').read_text()))
            assert sum(r['assertions'] for r in reports if r['propertyGroup']=='HypervisorTranslation' and r['mode'] in proof_modes) == total + 5 * int(hypervisor_translation_shaped(manifest['parameters']))
        assert sum(r['covers'] for r in reports if r['propertyGroup']=='HypervisorTranslation' and r['mode'] in covers) == hypervisor_translation_case(manifest['parameters'])[1].count('cover(')
    if 'PipelineBackend' in proved:
        covers = {'cover', 'cover-memory', 'cover-recovery'} | ({'cover-dependency'} if manifest['parameters']['issueWidth'] > 1 else set())
        if manifest['parameters'].get('enableBranchPrediction'):
            covers.add('prove-control')
        if manifest['parameters'].get('loadQueueEntries', 1) == 2:
            covers |= {'prove-control', 'cover-dual', 'cover-drain', 'mutation-dual-owner', 'mutation-dual-drain'}
            if manifest['parameters'].get('enableMisaligned'): covers.add('mutation-store-cancel')
            if manifest['parameters']['issueWidth'] == 1:
                covers |= {'prove-identity'}
        if manifest['parameters'].get('enableA', True): covers |= {'cover-atomic-retirement', 'mutation-atomic-retirement'}
        if manifest['parameters'].get('enableA', True) and manifest['parameters'].get('loadQueueEntries', 1) == 2: covers.add('mutation-atomic-append')
        if manifest['parameters'].get('enableA', True) and manifest['parameters'].get('virtualAddressBits') in (39, 48): covers |= {'mutation-atomic-translation', 'mutation-atomic-address'}
        assert covers <= {report['mode'] for report in reports if report['propertyGroup'] == 'PipelineBackend'}, 'Incomplete pipeline covers'
        if manifest['parameters'].get('enableA', True): assert next(r['covers'] for r in reports if r['propertyGroup'] == 'PipelineBackend' and r['mode'] == 'cover-atomic-retirement') == 2 + int(manifest['parameters'].get('virtualAddressBits') in (39, 48)), 'Incomplete atomic parent covers'
    if 'WfiFrontend' in proved and manifest['parameters'].get('branchPredictorEntries'):
        covers = {f'cover-{i}' for i in range(frontend_case(manifest['parameters']).count('cover('))} if manifest['parameters']['branchPredictorEntries'] == 16 else {'cover'}
        assert {'prove-predictor', 'prove-query', 'prove-control', *(f'prove-bits-{bit}' for bit in range(0, 301, 8)), *covers, 'mutation-prediction-target', 'mutation-prediction-metadata', 'mutation-predictor-tags', 'mutation-predictor-targets', 'mutation-predictor-counters', 'mutation-predictor-clear'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'WfiFrontend'}, 'Incomplete predictor composition'
        if manifest['parameters']['branchPredictorEntries'] == 16:
            assert sum(r['covers'] for r in reports if r['propertyGroup'] == 'WfiFrontend' and r['mode'] in covers) == len(covers), 'Incomplete predictor covers'
    if 'PipelineBackend' in proved and manifest['parameters']['issueWidth'] > 1:
        assert {f'prove-bits-{bit}' for bit in range(0, pipeline_identity_bits(manifest['parameters']), 4 if manifest['parameters']['issueWidth'] == 3 else 8)} <= {report['mode'] for report in reports}, 'Incomplete identity proof'
    if 'ReadQueue' in proved:
        payload_modes = {f'prove-payload-bits-{bit}' for bit in range(0, 64, read_bit_step)} if manifest['parameters']['hartCount'] > 2 or manifest['parameters']['axiDataBits'] > 64 else {'prove-payload'}
        expected = {'prove-permission', 'prove-permission-hold', 'prove-read-data', 'prove-control'} | {mode.replace('payload', 'storage') for mode in payload_modes}
        expected |= {f'{mode}-ports-{port}' for mode in payload_modes for port in range(0, 32, 8)} if read_bit_step == 4 else payload_modes
        cover_modes = {'cover-global'} | {f'cover-harts-{hart}' for hart in range(0, manifest['parameters']['hartCount'], 4)} if manifest['parameters']['hartCount'] > 2 else {'cover'}
        expected |= cover_modes | {'mutation', 'mutation-lane', 'mutation-permission', 'mutation-route', 'mutation-tag', 'mutation-data', 'mutation-id', 'mutation-fault-release', 'mutation-sticky-fault'}
        line = manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes') == 64
        if line:
            expected.add('mutation-line-last')
            if manifest['parameters']['axiDataBits'] < 512:
                expected.add('mutation-line-count')
            if manifest['parameters']['axiDataBits'] > 64:
                expected.add('mutation-line-order')
        if read_slots > 1:
            expected |= {'prove-schedule', 'cover-schedule', 'mutation-schedule'}
        if read_slots > 2:
            expected.add('mutation-capacity')
            if manifest['parameters']['hartCount'] == 16:
                expected |= {f'prove-response-{port}' for port in range(0, 32, 8)}
        assert sum(r['covers'] for r in reports if r['propertyGroup'] == 'ReadQueue' and r['mode'] in cover_modes) == 4 * manifest['parameters']['hartCount'] + (4 if line else 3) + (2 if line else 1) * (read_slots > 1) + int(manifest['parameters'].get('loadQueueEntries', 1) == 2 and read_slots > 1), 'Incomplete read queue covers'
        assert expected <= {r['mode'] for r in reports if r['propertyGroup'] == 'ReadQueue'}, 'Incomplete read queue proof'
    if 'Pmp' in proved:
        assert {'PmpInterval', 'PmpDecode'} <= proved, 'Missing PMP composition prerequisites'
        if manifest['parameters'].get('dCacheRefillBytes', 8) == 64:
            assert 'PmpSubset' in proved, 'Missing PMP containment proof'
    if any(r['propertyGroup'] == 'MemoryFabric' and r['mode'] == 'prove-control' for r in reports):
        tag_modes = {f'prove-tags-{bit}' for bit in range(8)} if read_slots > 2 else {'prove-tags'}
        port_modes = {f'prove-ports-{port}' for port in range(0, 32, 8)} if read_slots > 2 and manifest['parameters']['hartCount'] == 16 else set()
        if port_modes:
            assert {r['mode']: r['covers'] for r in reports if r['propertyGroup'] == 'MemoryFabric' and r['mode'] in ('cover', 'cover-response')} == {'cover': 3 + (manifest['parameters']['hartCount'] if manifest['parameters'].get('dCacheWriteback') else 0) + int(manifest['parameters'].get('loadQueueEntries', 1) == 2 and read_slots > 1), 'cover-response': 1}, 'Incomplete fabric covers'
        assert {'prove-control', *port_modes, *tag_modes, 'cover', 'mutation-data', 'mutation-response-tag', *({'mutation-probe-reply'} if manifest['parameters'].get('dCacheWriteback') else set()), *(f'prove-stability-{i}' for i in range(2 * manifest['parameters']['hartCount']))} <= {r['mode'] for r in reports if r['propertyGroup'] == 'MemoryFabric'}, 'Incomplete fabric proof'
    if 'FloatingBackend' in proved and mutations is None: assert {'prove', 'cover-0', 'cover-1', 'cover-2', 'mutation'} <= {r['mode'] for r in reports if r['propertyGroup']=='FloatingBackend'}, 'Incomplete floating ownership proof'
    if 'Axi' in proved:
        assert {'prove-control', 'prove-payload-state', *axi_output_modes(), 'cover'} <= {r['mode'] for r in reports if r['propertyGroup'] == 'Axi'}, 'Incomplete AXI proof'
        if manifest['parameters'].get('enableA', True):
            control = (directory / 'axi-prove-control/DitDahA1Axi.sv').read_text()
            covers = (directory / 'axi-cover/DitDahA1Axi.sv').read_text()
            assert len(set(re.findall(r'assert\([^;]*\bwriteEvent_\w+[^;]*;', control))) == 3, 'Incomplete write event assertions'
            assert len(set(re.findall(r'cover\([^;]*\bwriteEvent_valid\b[^;]*;', covers))) == 6, 'Incomplete write event covers'
            if mutations is None: assert {'mutation-event-'+name for name in ('failed', 'id', 'mask', 'address')} <= {r['mode'] for r in reports if r['propertyGroup']=='Axi'}, 'Incomplete write event controls'
    summary.write_text(json.dumps(dict(
        scope='selected negative controls only' if mutations is not None else 'module-level safety, cover reachability and mutation detection',
        selectedMutations=mutations, propertyGroups=sorted(proved),
        platformMemory=('AXI IDs, beats and held replies; independent watched-ID reservation geometry/replacement, SC status and strobed-byte RAM write invalidation; independent AW/W with arbitrary order/backpressure; RAM data abstracted, no byte-content or eventuality proof' if platform['parameters']['ENABLE_A'] else 'AXI IDs, beats and held replies with arbitrary order/backpressure; atomic monitor disabled, no reservation, byte-content or eventuality proof') if 'PlatformMemory' in proved else None,
        debugModule='single registered reply ownership on DMI and hart memory, captured tag/denial and blocked-payload stability, no effect from forbidden memory accesses and command-owner isolation; hart reset cancels only the hart-memory owner; initial power reset, unrestricted hart state and independent concurrent DMI/memory requests' if 'DebugModule' in proved else None,
        debugTransport='independent source/system ownership and payload ledgers; arbitrary independent clocks and backpressure, initial global reset only, stable blocked inputs and responses to accepted requests; ideal digital CDC safety without service fairness or analogue timing/MTBF claims' if 'DmiBridge' in proved else None,
        floatingRetirement='actual backend FPR bank watched over every row and bit, retired fault/write/dirty gates and independent M/F accepted-owner ledgers; arithmetic replies abstracted with arbitrary latency and payload, no progress claim' if 'FloatingBackend' in proved else None,
        floatingTransport='actual shared service and selected FLEN; arithmetic format interfaces abstract numerical payloads and arbitrary completion delay, with a private accepted-request ledger per format; no progress or arithmetic-equivalence claim' if 'FloatingFpu' in proved else None,
        assumptions='initial reset, then no reset except CSR proofs; Fetch responses require accepted requests and stable blocked payloads; enabled control proofs abstract combinational authorization',
        fabricProbeAssumptions='probe responses require accepted requests and stable held frames; concrete cache endpoint proofs discharge these contracts; controller/physical ownership overlap and retained maintenance tags are checked, including noncacheable-line-base internal releases' if any(r['propertyGroup'] == 'MemoryFabric' and r['mode'] == 'prove-control' for r in reports) and manifest['parameters'].get('dCacheBytes') else None,
        cacheRoutingMutation=dict(applicable=cache_routing_base is not None, lineBase=cache_routing_base,
            scope='internal release whose line base bypasses cacheable and device classification') if 'MemoryFabric' in proved and manifest['parameters'].get('dCacheWriteback') else None,
        fabricComposition='independent ownership ledger at configured capacity; control and exclusive-path/buffer invariants, then captured tags across the queue and exclusive path, then arbitrary-bit stalled data per port; each partition assumes only earlier proved assertions; input data and arbitration unrestricted' if any(r['propertyGroup'] == 'MemoryFabric' and r['mode'] == 'prove-control' for r in reports) else None,
        readQueueComposition='PMA expressions and busy-slot permission stability proved first; arbitrary permission outcomes retain the proved shape and hold conditions; independent ledger at configured capacity tracks accepted requests, RID, RDATA, beats and faults; control, stored values/address and port payload proofs consume only previously proved assertions; exhaustive data/address bit partitions for wide configurations; safety has no request-value restrictions' if 'ReadQueue' in proved else None,
        readQueueWitnessGuidance='For 16 harts and more than two slots, covers drive four selected harts once; global covers wait for all slots before R. Negative controls fix relevant traffic. These witness constraints are absent from safety proofs.' if 'ReadQueue' in proved else None,
        fabricWitnessGuidance='For 16 harts, covers select read pressure or one writer; negative controls direct exclusive reads, held replies, early drain, isolation and bypass faults. These witness constraints are absent from safety proofs.' if 'MemoryFabric' in proved else None,
        pmpComposition='Pmp uses independently proved PmpInterval identities and PmpDecode request spans; no table-value restrictions; data-line configurations also prove that one arbitrary priority-fold entry preserves whole-range permission implying contained-demand permission, assuming only the prior-fold implication whose initial M-mode defaults are equal' if 'Pmp' in proved else None,
        registerFile='arbitrary nonzero architectural register and immutable data bit, exact reset and ordered multiport writes, zero-register isolation and every asynchronous read port; unrestricted addresses, data and same-address writes' if 'Gpr' in proved else None,
        backendAbstraction='arbitrary mulDiv result and completion delay; safety overapproximates nonzero GPR reads, with actual GPR retained for covers/mutations; resource and register contracts are separately proved',
        resourceWitnessGuidance='cover/mutations only: faulting SD or configured PMP update followed by MUL and NOP, arbitrary response delay and quiescent interrupts' if 'Backend' in proved else None,
        pipelineMutationGuidance='mutations only: legal ADDI forwarding/dependency groups, SD/ALU/JAL or leading-JAL recovery sequences, faulted grouped LD and ALUs, or two loads with reverse returns or an older fault; observed PC/prediction bit selected for identity corruption; actual arithmetic and register storage' if 'PipelineBackend' in proved else None,
        pipelineCoverGuidance='cover only: independent ADDI groups, a leading SD with arbitrary response delay, lane-0-to-lane-1 RAW, recovery, or two loads with reverse returns or an older fault; translated witnesses use retained identity replies' if 'PipelineBackend' in proved else None,
        pipelineComposition='control, ownership, metadata and architectural write/forwarding contracts proved first; accepted identity FIFO then consumes only those proved assertions' if 'PipelineBackend' in proved and (manifest['parameters'].get('loadQueueEntries', 1) == 2 or manifest['parameters'].get('enableBranchPrediction')) else None,
        pipelineAtomicOwnership='accepted store/atomic parent ledger, no younger LSU valid during atomic MEM ownership, sampled MEM VA and atomic/write to actual translation consumer; request safety and finite LR witnesses, no whole-processor progress' if 'PipelineBackend' in proved and manifest['parameters'].get('enableA', True) else None,
        predictorComposition='independent feedback state model first; per-word query and earliest target/count consume that state correspondence; frontend control and full FIFO metadata partitions use unrestricted query direction/target cutpoints after query proof; metadata consumes proved control; feedback PC word aligned; no progress theorem' if 'WfiFrontend' in proved and manifest['parameters'].get('branchPredictorEntries') else None,
        pipeline='independent FIFO of accepted PC/encoding/prediction bits checks every valid stage lane; multi-issue partitions all identity bits into four- or eight-bit proof domains; prediction provenance covers every pre-issue lane and each later head, whose control operations execute alone; greedy oldest prefix, youngest older writer, scalar effect ownership and every GPR write port; generated observation registers inlined; safety overapproximates nonzero GPR reads, with actual GPR retained for covers/mutations and separately proved' if 'PipelineBackend' in proved else None,
        synchronization='raw barrier encodings, independent accepted-data ownership until retirement, sequential instruction synchronization redirect and younger flush; no data response timing assumptions' if 'SynchronizationBackend' in proved else None,
        synchronizationWitnessGuidance='cover/mutations only: port-driven zero-address SD, FENCE/FENCE.I, one request and response stall, faulted FENCE.I and quiescent interrupts; unrestricted safety proof' if 'SynchronizationBackend' in proved else None,
        instructionCache='control proof at configured geometry; arbitrary native SRAM read outputs; independent ownership, authorization, response fault/tag/last history, native write data, complete publication, invalidation and precise fallback; functional array contents require separate simulation' if 'InstructionCache' in proved else None,
        cacheWriteEvents='Actual DATA store write enables correspond to aligned word and mask events, current merge operands and dirty writes; no independent accepted-parent or stored-byte provenance claim' if 'DataCacheAssociativity' in proved and manifest['parameters'].get('dCacheWriteback') and manifest['parameters'].get('enableA', True) else None,
        associativeCache='independent tag/valid/empty/LRU selection, exclusive way writes, tag installation, captured victim and probe-way identity with arbitrary SRAM read values; finite cover and mutations use directed legal demands; does not prove stored-byte provenance, full cache contents or producer authorization' if 'DataCacheAssociativity' in proved else None,
        writebackCache='control safety with arbitrary data, tag and dirty-metadata SRAM outputs; captured request/probe ownership, stable native samples, terminal-only dirty release, required successful-acquire byte merge and dirty-mask union; upstream scalar size<=3 and internal operation zero, replies require owned requests, scalar/acquire replies terminate and held replies/probes persist; no full-cache contents, global coherence, privilege or progress theorem' if 'DataCacheWriteback' in proved else None,
        writebackCacheWitnessGuidance='cover/mutations only: legal refill, store grant or fault, dirty-victim replacement and held probe frames; safety has no witness restrictions' if 'DataCacheWriteback' in proved else None,
        writebackStorage='storage safety consumes the earlier unrestricted control assertions, then proves request/tag shape, stored-byte provenance and frame output in dependency order; arbitrary watched native dirty-metadata word and its line tag preserve emitted registered-address/current-array-value timing; independent accepted store shape/PMA and byte authorization history prove dirty masks and emitted physical-word identity; other rows and data SRAM remain arbitrary; upstream PMP authorization is a producer composition prerequisite, not proved at this cache boundary; storage mutations disable earlier control assertions only to target the authorization properties' if 'DataCacheWriteback' in proved else None,
        sharedCache='transaction ownership, retained metadata, independent response error history, terminal-only publication and watched-sector write invalidation; arbitrary SRAM read outputs; native simulation supplies stored-byte provenance' if 'SharedCache' in proved else None,
        dataCache='control safety with arbitrary native SRAM reads; independently captured requests, physical ownership, valid-sector/tag-qualified sampling, fault/tag attribution, index invalidation, byte-masked write-through hit updates and failed-write eviction; line mode adds saturating segment history, terminal-only ownership release and one exact fallback; functional SRAM contents require separate simulation' if 'DataCache' in proved else None,
        dataRefillProtection='largest PMA-qualified read range first, recorded grant and effective privilege, at most two narrower queries, original VA faults and no extra successful-line query; arbitrary PMP outcomes compose with concrete PMP span/priority and containment proofs' if 'Lsu' in proved and manifest['parameters'].get('dCacheRefillBytes', 8) == 64 else None,
        dataCacheWitnessGuidance='store mutations use a permitted refill followed by a byte store with success, invalidation or error; tag-lifetime mutation uses two sectors and unrelated later SRAM output; line covers use first/last-sector demands, immediate service, terminal invalidation or overlong response; safety unrestricted' if 'DataCache' in proved else None,
        coherence='independent accepted-request, probe-issued/completed and physical ownership ledgers; masked dirty-frame writes retain ownership across backpressure, errors and malformed nonterminal responses; only successful terminal completion releases a frame; ownership grants retain original tags; internal requests require cacheable PMA access; endpoint handshake/hold assumptions with arbitrary payloads, delays and errors; no full-cache, reservation, DMA or progress claim' if 'Coherence' in proved else None,
        coherenceWitnessGuidance='acknowledgement mutation only fixes a nonzero dirty mask on probe port zero; unrestricted safety and cover retain arbitrary masks' if 'Coherence' in proved else None,
        cacheWitnessGuidance='cover/mutations only: zero-address demand, successful service, canceled stalls, last-beat/post-fill invalidation, permission denial and demand/speculative fault scenarios; unrestricted safety proof' if 'InstructionCache' in proved else None,
        translationArbitration='actual Core inline LSU/PTW arbitration, full held-request payload, at most one opposing accept per continuous request, and tag2 replies through actual consumer inputs independent of held request; abstract child outputs and checked folded producer constants; no child execution, service latency or whole-system progress claim' if 'TranslationCore' in proved else None,
        arbitration='one retained request and owner, hart identity from independent accepted requester/2 through response; at most 2N-1 other completions while continuously requesting; no bound on external service delay' if 'MemoryArbiter' in proved else None,
        interruptProgress=('with eligibility held and new parent admission stopped, the last outstanding successful parent output reaches interrupt entry or priority synchronous trap within two cycles' if manifest['parameters'].get('loadQueueEntries', 1) == 2 else 'with eligibility held, successful matching parent output reaches interrupt entry or priority synchronous trap within two cycles' if manifest['parameters'].get('enableMisaligned') else 'with eligibility held, successful matching data response reaches interrupt entry or priority synchronous trap within three cycles') + '; memory service itself is external' if any(r['propertyGroup'] == 'InterruptBackend' for r in reports) else None,
        witnessGuidance=('InterruptBackend cover/mutations drive ADDI and mie/mstatus at clocks 0/8/16, then SD, AMOADD.D, MUL, SD-to-MUL, SD-to-FENCE.I or FENCE.I; fixed PC/tag, successful data service, request stall and read-only ownership events select interrupt timing; unrestricted safety proof' + ('; dual context also drives two aligned reads and a third queued read, with ordered finite replies and a held eligible interrupt' if manifest['parameters'].get('loadQueueEntries', 1) == 2 else '')) if 'InterruptBackend' in proved else None,
        arbiterWitnessGuidance='cover/mutations hold all requesters valid with zero payloads, one request stall and one response stall then immediate service; unrestricted proof' if 'MemoryArbiter' in proved else None,
        readStreaming='one accepted line and external AR; independent beat/chunk counters, buffered data ordering, response-last ownership, stalled payloads and malformed-last drain; endpoint R data, ID, status, last and delays unrestricted' if 'Axi' in proved and (manifest['parameters'].get('enableBurstRefill') or manifest['parameters'].get('dCacheRefillBytes', 8) == 64) else None,
        cachedFetch='actual cache upstream scalar connections retain request/response ownership; external scalar responses terminate, line responses may fault or end early/late; cancel and invalidate are independent' if 'Fetch' in proved and manifest['parameters'].get('iCacheBytes') else None,
        wideFetch='actual cache connections, captured privilege and permission, full-block and scalar fallback shapes, bounded suffix count, short-return barrier, stable payload and cancellation drain; arbitrary native SRAM read outputs; translation replies require accepted requests and successful replies preserve the page offset' if 'WideFetch' in proved else None,
        frontendQueue='actual queue RTL with abstract single-owner fetch contract; arbitrary stalls, payloads, cancellation and 1-to-demand-suffix returns; independent credit history and complete reference FIFO over an arbitrary immutable packet bit proves conservation of every field through compaction, stable groups and oldest restart; concrete fetch and translation proofs are composition prerequisites' if 'WfiFrontend' in proved else None,
        wideFetchWitnessGuidance='cover only: full-count return uses aligned repeated demand, granted permission, successful immediate service, zero data and matching tag-array reads; other covers retain arbitrary requests and responses with zero native instruction reads; safety and mutations unrestricted' if 'WideFetch' in proved else None,
        atomicTransport='independent request and AXI channel ownership and retained hart identity; LR read-only, one-shot SC status/no-bus failure, W/D standard AMO updates, exclusive retry and error isolation; no external-memory atomicity or eventual-success theorem' if 'Axi' in proved else None,
        axiAssumptions='initial reset only; R requires accepted AR, B requires accepted AW and W; blocked response payloads persist; all request metadata, hart/response IDs, data, responses, last and delays unrestricted' if 'Axi' in proved else None,
        axiComposition='control, retained values and stable operands proved first; arithmetic/output consumes those facts; all original assertions retained without new environmental constraints' if 'Axi' in proved else None,
        axiWriteEvents='matching successful B, captured 8-byte word and byte mask; scalar shape and physical authorization owned upstream; no external monitor or error-side-effect claim' if 'Axi' in proved and manifest['parameters'].get('enableA', True) else None,
        axiMutationGuidance='mutations only: aligned W/D atomic transfers, immediate service and targeted fault/identity codes; write-event controls use configured atomic RAM when present, otherwise unit address8; remaining controls use address8; prove and cover unrestricted' if 'Axi' in proved else None,
        wordMemory='independent decode and execution metadata, accepted LSU ownership, size/mask, alignment, authorization, narrow extension and response fault attribution; metadata inputs unrestricted, functional completion checked for byte/halfword/word/doubleword sizes' + ('; enabled ordinary inputs are naturally aligned; original atomic domain retained' if manifest['parameters'].get('enableMisaligned') else '') if 'Lsu' in proved else None,
        lsuContext='actual accepted LSU virtual/privilege/execute-read context at translation and concrete PMP consumer; arbitrary input and downstream changes, no internal-state assumptions; no complete LSU ownership, retirement or permission-function theorem' if 'LsuContext' in proved else None,
        dualReadOwnership=('Bare naturally aligned integer and floating reads at configured FLEN; independent two-context size/sign/data-bit/boxing and destination-metadata ledger; arbitrary stalls/data/errors/tags/cancellation, in-order completion and held-request retention; no device, translation, retirement or progress claim' if manifest['parameters'].get('floatingPointBits') and manifest['parameters'].get('enableZfhmin') else 'Bare aligned ordinary doubleword reads without PMP; independent two-context acceptance and completion ledger, arbitrary stalls/data/errors/tags/cancellation, all payload bits, in-order completion and held-request retention; no device, translation or progress claim') if 'LsuReads' in proved else None,
        fragmentMemory=('Bare LQ2 serial split parents of 2/4/8 bytes, physical slot ownership, held offers, cancellation and poisoned reply drain' if manifest['parameters'].get('loadQueueEntries', 1) == 2 else 'Bare LQ1 ordinary parents of 1/2/4/8 bytes') + ('; per-child PMP ports and sampled grant, arbitrary changing PMP bank and permit; PMP semantics proved separately' if enabled else '; no PMP') + '; no data cache; independent parent/child ledger and result bits; single last=1 child reply, arbitrary data/errors/tags/delays; no translation, complete PMA, architectural retirement or progress claim' if 'LsuFragments' in proved else None,
        reservation='independent live-LR qualified begin, physical word, size and loss ledger; raw begin outside live LR unrestricted; successful matching terminal reply requires prior begin and cannot restore a lost pair; atomic acceptance consumes, same-cycle loss wins SC capture, held sideband is stable; endpoint exclusivity and progress are separate' if 'Lsu' in proved else None,
        physicalMemory='independent configured region/permission/shape model; D-only atomic directions/opcodes, malformed and denied SC isolation regardless of eligibility, retained local-fault response and complete request payload forwarding' if 'Memory' in proved else None,
        dataIndependentControl=dict(instructions=[e[0] for e in zkt_inventory(manifest['parameters'])], hintFormsRequired=False, scope='actual stateless Decode/Issue/Execute pair, arbitrary distinct consistent GPR data, shared public instruction/control, no whole-Core or RVFI claim') if 'ZktControl' in proved else None,
        integerExecution='independent raw encoding validity and dependency decode, D-only atomic encodings/LR rs2 and direction metadata, integer ALU and 5/6-bit shifts, word truncation/sign extension, branches, narrow metadata and CSR semantics; combinational safety with unrestricted inputs' if 'IntegerExecute' in proved else None,
        userMode='M/U trap stack, fixed UXL64, MPP WARL, MPRV effective data access and lower-return clearing, TW legality, CSR minimum privilege and U ECALL/MRET/WFI exceptions; CSR write/mret inputs are legal retired effects' if 'UserCsr' in proved else None,
        supervisorMode='M/S/U trap target and bank isolation, shared CSR aliases, interrupt target priority, effective data mode and legal return effects; legal retired CSR/return inputs, unrestricted pending levels and trap causes' if 'SupervisorCsr' in proved else None,
        hypervisorMode='M/HS/VS trap routing and bank isolation, guest fault metadata, CSR aliases, MRET/HS-SRET/VS-SRET stacks and effective data/virtual controls; exclusive effect ports and legal returns, unrestricted CSR writes and trap causes, initial reset; optional Debug transitions disabled, no retirement, translation, complete CSR or liveness theorem' if 'HypervisorCsr' in proved else None,
        hypervisorProducers='actual retired root writes/fences globally invalidate and redirect; accepted nonfault standard H memory uses guest privilege, virtual and optional pointer context; raw encoding/effect binding, initial reset, arbitrary PMP outcome and existing GPR safety abstraction; Core port equality is a separate topology audit, no whole-Core or LSU captured-context theorem' if 'HypervisorBackend' in proved else None,
        hypervisorTranslation=('cached' if translation_banks(manifest['parameters']) else 'no-cache') + f' {manifest["implementation"]["translation"]} admission and priority, full accepted context, independent PTE step predicates, implicit G return, original fault metadata, sampled S-read protection and cancelled/stalled transport; arbitrary PTEs, response errors and delays, {"enabled attribute contracts reported separately; no progress theorem" if any(manifest["parameters"].get(k) for k in ("enableSvpbmt","enableSvnapot","enableZicbom")) else "no PBMT/NAPOT or progress theorem"}' if 'HypervisorTranslation' in proved else None,
        hypervisorTranslationCache='complete combined VS/G entry storage, independent stage identity/granules/permissions/metadata, selected shared-hit promotion, replacement/overlap eviction, invalidation and stale-refill exclusion; global guest-fence producer is a separate obligation' if 'HypervisorTranslation' in proved and translation_banks(manifest['parameters']) else None,
        hypervisorTranslationAssumptions='initial reset, owned stable memory replies, virtual effective privilege below M; arbitrary live CSR/PMP/PMA inputs, abstract arbitrary PMP permit with concrete consumer ports checked' if 'HypervisorTranslation' in proved else None,
        hypervisorTranslationWitnessGuidance='cover/mutations only: legal I/D request shapes and root WARL domain, blocked request holds, single-beat replies; return control uses one fixed nested walk addressed by accepted physical requests; unrestricted safety otherwise' if any(r['propertyGroup']=='HypervisorTranslation' for r in reports) else None,
        hypervisorTranslationAttributes='enabled attribute contracts: captured VS/G PBMTE, reserved PTE fields, 64KiB NAPOT stage mapping/matching, CMO A/read-or-write without D, VS-over-G final type and implicit PTE read attributes; fault type zero and full blocked payload stable, canceled type value outside architectural scope' if 'HypervisorTranslation' in proved and any(manifest['parameters'].get(k) for k in ('enableSvpbmt','enableSvnapot','enableZicbom')) else None,
        addressTranslation='independent accepted VA/access/status, PTE interpreter and physical ownership; all configured page sizes, permission/reserved/A-D faults, physical read authorization, original access fault classes, cancellation drain and fair client ownership; arbitrary response data/errors/tags/delays, no service progress assumption' if 'Translation' in proved else None,
        translationProtection='PMP outcome abstracted with arbitrary permit; actual full-width address, size=8 bytes, S effective privilege and read type checked before each first offer; separate PMP proofs and simulation compose the concrete protection function' if 'Translation' in proved else None,
        translationCache='actual small register entries, complete PTE/VPN/page-size storage, independent lookup permissions and offsets, overlap eviction, local invalidation and stale-refill exclusion' if 'Translation' in proved and translation_sizes else None,
        translationAtomicContext='one atomic-filled private entry; ordinary queries do not fill or evict; independent sampled atomic identity; no progress theorem' if 'Translation' in proved and atomic_translation_entries(manifest['parameters']) else None,
        translationMutationGuidance='alias fixes a legal three-level S read and high PPN; cover, private-bank, atomic and cache-mutation witnesses constrain legal I/D classes, stable blocked payloads and single-beat replies; safety unrestricted' if any(r['propertyGroup'] == 'Translation' for r in reports) else None,
        wfi='raw retired encoding drives independent wait/continuation model; wake priority, younger flush, no new work while waiting, frontend halt and retained requests; sleep is architectural wait, not physical idle' if 'WfiBackend' in proved else None,
        wfiWitnessGuidance='cover/mutations only: port-driven ADDI/mie/WFI/MUL at clocks 0/8/16/17, pending at 17 or 24 or fetch fault, fixed PC/tag and no data service; safety inputs unrestricted' if 'WfiBackend' in proved else None,
        wordMutationGuidance='mutations only: SW/LW at address4 or valid D LR/SC/ADD sequences at address8, high-EA SC alias, faulted LR, matching tag37, begin at request acceptance, delayed reply after loss for loss/reply controls; immediate service otherwise and permission grant except denial mutant; unrestricted safety and cover' if 'Lsu' in proved else None,
        localInterrupts='independent request-driven MSIP, MTIME and MTIMECMP model; exact register widths, WARL bit, invalid-access isolation, read snapshots, write-once side effects, tag ownership and timer comparison; timeTick unrestricted' if 'LocalInterrupts' in proved else None,
        configurations=manifest['parameters'], sourceHashes=manifest['sourceHashes'],
        rtlHashes={p: hashlib.sha256(text.encode()).hexdigest() for p, text in (sources | observation_sources).items()},
        executionModels=dict(scope='actual Decode/Issue/Execute with symbolic consistent GPR reads; nonzero rd value, next PC and effects; no retirement, memory, CSR or mode proof; alternate arithmetic and MISA branch disabled', files={name: hashlib.sha256(text.encode()).hexdigest() for name,text in rvfi_sources.items()}) if rvfi_sources else None,
        csrRetirement='all six standard CSR encodings; accepted EX source watched over every bit, unique read-port ownership, current-state RMW, canonical Commit/GPR values, younger-issue exclusion and cancellation; matching DV trace when present; GPR read data abstracted in safety proofs' if 'CsrBackend' in proved else None,
        counterState='actual 64-bit base/HPM state, old-control inhibition and mode filtering, write priority, sticky overflow and delayed request publication, permissions and unsigned supervisor time comparison; arbitrary inputs after initial reset, no Core retirement or shared-time wiring claim' if 'CounterCsr' in proved else None,
        counterVirtualState='M/H/S permissions, five privilege filters, modulo64 guest time, host/guest timer alias isolation, virtual exception priority and pending delivery; no trap/return, complete CSR or translation proof' if 'CounterCsr' in proved and manifest['parameters'].get('enableHypervisorMode') else None,
        counterWitnessGuidance='overflow-pending and VS-filter negatives only: CSR writes and MRET through real inputs; unrestricted safety proof' if any(r['propertyGroup']=='CounterCsr' and r['mode'] in ('mutation-pending', 'mutation-filter-vs') for r in reports) and manifest['parameters'].get('enableHypervisorMode') else None,
        counterRetirement='actual Csr retiredCount connection equals the sum of valid nonfault Commit slots; all retirement counts and a fault are reachable; no hidden trace or fault-consuming retirement count used' if 'CounterBackend' in proved else None,
        csrWitnessGuidance='cover and mutations only: one real CSR or a pure CSR read followed by an independent ADDI; pending changes through an external input after EX; unrestricted safety proof' if any(r['propertyGroup']=='CsrBackend' for r in reports) else None,
        solverSelection=dict(requested=smt_solver, preferredAvailable=bool(available)),
        timingSummary=dict(
            wallSeconds=monotonic() - wall_start,
            totalCpuSeconds=sum(r['seconds'] for r in reports),
            uncachedCpuSeconds=sum(r.get('uncachedSeconds', r['seconds']) for r in reports),
            baseSeconds=sum(r.get('phases', {}).get('base', 0) for r in reports),
            prepSeconds=sum(r.get('phases', {}).get('prep', 0) for r in reports),
            modelSeconds=sum(r.get('phases', {}).get('model', 0) for r in reports),
            solveSeconds=sum(r.get('phases', {}).get('solve', 0) for r in reports),
            cacheHits=sum(r.get('cache') == 'hit' for r in reports),
            cacheMisses=sum(r.get('cache') != 'hit' for r in reports),
            workers=workers,
            taskCount=len(reports),
        ),
        slowestTasks=[
            dict(
                task=f"{r['propertyGroup']}/{r['mode']}",
                engine=r['engine'],
                solver=r['solver'],
                seconds=round(r['seconds'], 3),
                uncachedSeconds=round(r.get('uncachedSeconds', r['seconds']), 3),
                phases=r.get('phases', {}),
                status=r['status'],
                cache=r.get('cache', 'disabled'),
            )
            for r in sorted(reports, key=lambda r: r['seconds'], reverse=True)[:10]
        ],
        schedulerHash=scheduler_hash, checkerHash=checker_hash, bindingHelperHash=helper_hash, instructionModelHash=model_hash, tools=tools, reports=reports), indent=2) + '\n')
    ranked = sorted(reports, key=lambda r: r['seconds'], reverse=True)[:5]
    top_summary = ', '.join(
        f"{r['propertyGroup']}/{r['mode']}={r['seconds']:.1f}s"
        f"(prep={r['phases']['base']+r['phases']['prep']}s,mod={r['phases']['model']}s,solve={r['phases']['solve']}s,{r['solver']})"
        for r in ranked
    )
    print(f'Formal timing ({len(reports)} tasks, {workers} workers, wall={monotonic()-wall_start:.1f}s): {top_summary}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--rtl', type=Path, default=Path('result/production'))
    parser.add_argument('--output', type=Path, default=Path('result/formal'))
    parser.add_argument('--mutations', nargs='+')
    parser.add_argument('--jobs', type=int, default=None)
    parser.add_argument('--modules', nargs='+', choices=('ZktControl', 'RvfiExecute', 'PlatformMemory', 'DebugModule', 'DmiBridge', 'DebugCsr', 'CounterCsr', 'CounterBackend', 'CsrBackend', 'FloatingBackend', 'FloatingFpu', 'Fetch', 'CompressedFetch', 'WideFetch', 'Gpr', 'MulDiv', 'Backend', 'PipelineBackend', 'Pmp', 'PmpDecode', 'PmpInterval', 'PmpSubset', 'Csr', 'FloatingCsr', 'UserCsr', 'UserExecute', 'HypervisorCsr', 'HypervisorBackend', 'HypervisorTranslation', 'SupervisorCsr', 'SupervisorExecute', 'SupervisorFetch', 'Lsu', 'LsuReads', 'LsuFragments', 'LsuContext', 'InterruptCsr', 'InterruptBackend', 'SynchronizationBackend', 'SharedCache', 'InstructionCache', 'DataCache', 'DataCacheWriteback', 'DataCacheAssociativity', 'Coherence', 'MemoryArbiter', 'ReadQueue', 'MemoryFabric', 'Memory', 'Axi', 'WordDecode', 'WordExecute', 'BitManipDecode', 'BitManipExecute', 'IntegerDecode', 'IntegerExecute', 'WfiBackend', 'WfiFrontend', 'LocalInterrupts', 'Translation', 'TranslationCore'))
    parser.add_argument('--smt-solver', choices=('auto', 'z3'), default='auto')
    parser.add_argument('--instruction-model-dir', type=Path)
    args = parser.parse_args()
    verify(args.rtl, args.output, args.modules, args.mutations, args.jobs, args.instruction_model_dir, args.smt_solver)
