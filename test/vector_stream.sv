// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT

module VectorLaneStream #(parameter FLOAT = 0)(input clock, output reg done);
  reg reset, flush, req_valid, resp_ready;
  wire req_ready, resp_valid;
  reg [3:0] tag;
  reg [1:0] sew;
  reg [63:0] a, b, c;
  reg [7:0] mask;
  reg [6:0] op;
  wire [63:0] result;
  wire [7:0] writeMask;
  wire [3:0] responseTag;
  wire [4:0] flags;

  if (FLOAT) begin
    DitDahA1VectorFp lane(.clock, .reset, .flush, .req_ready, .req_valid, .resp_ready, .resp_valid,
      .req_bits_tag(tag), .req_bits_op(op[5:0]), .req_bits_sew(sew), .req_bits_frm(3'b0),
      .req_bits_widening(1'b0), .req_bits_narrowing(1'b0), .req_bits_masked(1'b0),
      .req_bits_vs1(a), .req_bits_vs2(b), .req_bits_vs2Hi(64'b0), .req_bits_vd(c),
      .req_bits_mask(4'b0), .req_bits_elemActive(4'b0011), .req_bits_byteMask(mask), .req_bits_byteMaskHi(8'b0),
      .resp_bits_tag(responseTag), .resp_bits_result(result), .resp_bits_byteMask(writeMask),
      .resp_bits_fflags(flags), .resp_bits_resultHi(), .resp_bits_byteMaskHi(), .resp_bits_maskResult());
  end else begin
    assign flags = 0;
    DitDahA1VectorInt lane(.clock, .reset, .flush, .req_ready, .req_valid, .resp_ready, .resp_valid,
      .req_bits_tag(tag), .req_bits_op(op), .req_bits_sew(sew), .req_bits_vxrm(2'b0),
      .req_bits_widening(1'b0), .req_bits_narrowing(1'b0), .req_bits_masked(1'b0),
      .req_bits_vs1(a), .req_bits_vs2(b), .req_bits_vs2Hi(64'b0), .req_bits_vd(c),
      .req_bits_mask(8'b0), .req_bits_activeMask(8'b11), .req_bits_signed(1'b0), .req_bits_carryMask(1'b0),
      .resp_bits_tag(responseTag), .resp_bits_result(result), .resp_bits_byteMask(writeMask),
      .resp_bits_resultHi(), .resp_bits_byteMaskHi(), .resp_bits_maskResult(), .resp_bits_vxsat());
  end

  integer sent, received;
  reg [63:0] expected[128];
  reg [7:0] expectedMask[128];
  initial begin
    reset = 1;
    flush = 0;
    req_valid = 0;
    resp_ready = 0;
    sent = 0;
    received = 0;
    done = 0;
    repeat (3) @(posedge clock);
    for (integer cycle = 0; cycle < 145; cycle++) begin
      @(negedge clock);
      reset = 0;
      flush = cycle == 72;
      req_valid = cycle < 116 && !flush;
      resp_ready = cycle < 48 || (cycle >= 65 && cycle % 9 != 0);
      sew = sent[0] ? 3 : 2;
      tag = sent[3:0];
      mask = 8'(sent * 23);
      if (FLOAT) begin
        op = 9;
        a = sew == 3 ? 64'h4000000000000000 : 64'hbf800000_3f800000;
        b = sew == 3 ? 64'h4010000000000000 : 64'h40000000_40800000;
        c = sew == 3 ? 64'hbff0000000000000 : 64'h3f800000_40000000;
      end else begin
        op = sent % 3 == 0 ? 0 : sent % 3 == 1 ? 39 : 44;
        a = {32'(17 - sent), 32'(sent * 257)};
        b = {32'(sent + 3), 32'(5 - sent)};
        c = {32'(sent * 13), 32'(11 - sent)};
      end
      #1;
      if (cycle < 40 && !req_ready) $fatal(1, "Input bubble at clock %d", cycle);
      if (cycle < 40 && received > 0 && !resp_valid) $fatal(1, "Output bubble at clock %d", cycle);
      if (flush) received = sent;
      if (!flush && resp_valid) begin
        if (received >= sent || result !== expected[received] || writeMask !== expectedMask[received] ||
            responseTag !== received[3:0] || flags !== 0)
          $fatal(1, "FLOAT=%d beat=%d got=%h expected=%h tag=%d mask=%h flags=%h",
                 FLOAT, received, result, expected[received], responseTag, writeMask, flags);
        if (resp_ready) received++;
      end
      if (req_valid && req_ready) begin
        if (FLOAT) expected[sent] = sew == 3 ? 64'h401c000000000000 : 64'hbf800000_40c00000;
        else if (sew == 3) expected[sent] = op == 0 ? a + b : a * b + (op == 44 ? c : 0);
        else for (int i = 0; i < 2; i++) begin
          expected[sent][32*i +: 32] = op == 0 ? a[32*i +: 32] + b[32*i +: 32] :
            a[32*i +: 32] * b[32*i +: 32] + (op == 44 ? c[32*i +: 32] : 0);
        end
        expectedMask[sent] = FLOAT ? mask : 8'hff;
        sent++;
      end
    end
    if (received != sent || sent < 80) $fatal(1, "Missing lane responses");
    done = 1;
  end
endmodule

module VectorStreamTest;
  bit clock;
  wire integerDone, floatDone;
  always #5 clock = !clock;
  VectorLaneStream integerLane(clock, integerDone);
  VectorLaneStream #(1) floatLane(clock, floatDone);
  initial begin
    wait (integerDone && floatDone);
    $display("Consecutive lane beats, backpressure and flush passed");
    $finish;
  end
endmodule
