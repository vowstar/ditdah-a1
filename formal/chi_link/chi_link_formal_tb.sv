// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
// Synchronous reset harness for AMBA 5 CHI Issue E link formal proofs.

module chi_link_formal_sync_reset (
  input logic clock,
  input logic reset
);
  reg f_init = 1'b1;

  always @(posedge clock) begin
    f_init <= 1'b0;
    if (f_init)
      assume (reset);
    else
      assume (!reset);
  end
endmodule
