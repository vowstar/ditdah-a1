// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module DitDahA1ClockMux #(
  parameter int INVERT_CLK0 = 0
) (
  input  logic clk0,
  input  logic clk1,
  input  logic sel,
  output logic clkOut
);
  wire clk0Effective = (INVERT_CLK0 != 0) ? ~clk0 : clk0;
  assign clkOut = sel ? clk1 : clk0Effective;
endmodule
