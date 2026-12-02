// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT

module DitDahA1VectorFmaPipe #(parameter E = 11, parameter S = 53)(
  input               clock,
  input               reset,
  input               inValid,
  input  [1:0]        operation,
  input  [E+S:0]      a,
  input  [E+S:0]      b,
  input  [E+S:0]      c,
  input  [2:0]        roundingMode,
  output              outValid,
  output [E+S:0]      result,
  output [4:0]        flags
);
  localparam DISTANCE = $clog2(S + 1);
  localparam METADATA = 6 + (E + 2) + DISTANCE + (S + 2) + 3;

  wire [S-1:0]         left, right;
  wire [2*S-1:0]       lowAddend;
  wire [5:0]           state;
  wire signed [E+1:0]  exponent;
  wire [DISTANCE-1:0]  distance;
  wire [S+1:0]         highAddend;

  mulAddRecFNToRaw_preMul #(E, S) align(
    1'b1, operation, a, b, c, roundingMode,
    left, right, lowAddend, state, exponent, distance, highAddend
  );

  reg                  alignedValid;
  reg [S-1:0]          heldLeft, heldRight;
  reg [2*S-1:0]        heldAddend;
  reg [METADATA-1:0]   alignedMetadata;
  wire [2*S-1:0]       prod = heldLeft * heldRight;
  wire [2*S:0]         multiplySum = {1'b0, prod} + {1'b0, heldAddend};

  always @(posedge clock) begin
    if (reset) begin
      alignedValid <= 1'b0;
    end else begin
      alignedValid <= inValid;
      if (inValid) begin
        heldLeft        <= left;
        heldRight       <= right;
        heldAddend      <= lowAddend;
        alignedMetadata <= {state, exponent, distance, highAddend, roundingMode};
      end
    end
  end

  reg                  summedValid;
  reg [2*S:0]          heldSum;
  reg [METADATA-1:0]   heldMetadata;

  always @(posedge clock) begin
    if (reset) begin
      summedValid <= 1'b0;
    end else begin
      summedValid <= alignedValid;
      if (alignedValid) begin
        heldSum      <= multiplySum;
        heldMetadata <= alignedMetadata;
      end
    end
  end

  wire [5:0]           summedState;
  wire signed [E+1:0]  summedExponent, rawExponent;
  wire [DISTANCE-1:0]  summedDistance;
  wire [S+1:0]         summedHighAddend;
  wire [2:0]           summedRounding;
  wire                 invalid, nan, infinity, zero, sign;
  wire [S+2:0]         significand;

  assign {summedState, summedExponent, summedDistance, summedHighAddend, summedRounding} = heldMetadata;

  mulAddRecFNToRaw_postMul #(E, S) normalize(
    summedState, summedExponent, summedDistance,
    summedHighAddend, heldSum, summedRounding,
    invalid, nan, infinity, zero, sign, rawExponent, significand
  );

  reg                  normValid, normInvalid, normNan, normInf, normZero, normSign;
  reg signed [E+1:0]   normExponent;
  reg [S+2:0]          normSignificand;
  reg [2:0]            normRounding;

  always @(posedge clock) begin
    if (reset) begin
      normValid <= 1'b0;
    end else begin
      normValid <= summedValid;
      if (summedValid) begin
        normInvalid     <= invalid;
        normNan         <= nan;
        normInf         <= infinity;
        normZero        <= zero;
        normSign        <= sign;
        normExponent    <= rawExponent;
        normSignificand <= significand;
        normRounding    <= summedRounding;
      end
    end
  end

  assign outValid = normValid;
  roundRawFNToRecFN #(E, S, 0) roundResult(
    1'b1, normInvalid, 1'b0, normNan, normInf, normZero, normSign,
    normExponent, normSignificand, normRounding, result, flags
  );
endmodule

module DitDahA1VectorEst7 #(parameter W = 32)(
  input  [W-1:0] in,
  input  [2:0]   frm,
  input          isRec7,
  output [W-1:0] out,
  output [4:0]   flags
);
  localparam E = (W == 32) ? 8 : 11;
  localparam S = W - E;
  localparam F = S - 1;
  localparam integer BIAS = (1 << (E - 1)) - 1;
  localparam [W-1:0] CANON_NAN = {1'b0, {E{1'b1}}, 1'b1, {(F - 1){1'b0}}};
  localparam [W-1:0] MAX_FINITE_MAG = {1'b0, {(E - 1){1'b1}}, 1'b0, {F{1'b1}}};

  function automatic [6:0] rsqrt7Table(input [6:0] idx);
    begin
      case (idx)
        7'd0:   rsqrt7Table = 7'd52;  7'd1:   rsqrt7Table = 7'd51;
        7'd2:   rsqrt7Table = 7'd50;  7'd3:   rsqrt7Table = 7'd48;
        7'd4:   rsqrt7Table = 7'd47;  7'd5:   rsqrt7Table = 7'd46;
        7'd6:   rsqrt7Table = 7'd44;  7'd7:   rsqrt7Table = 7'd43;
        7'd8:   rsqrt7Table = 7'd42;  7'd9:   rsqrt7Table = 7'd41;
        7'd10:  rsqrt7Table = 7'd40;  7'd11:  rsqrt7Table = 7'd39;
        7'd12:  rsqrt7Table = 7'd38;  7'd13:  rsqrt7Table = 7'd36;
        7'd14:  rsqrt7Table = 7'd35;  7'd15:  rsqrt7Table = 7'd34;
        7'd16:  rsqrt7Table = 7'd33;  7'd17:  rsqrt7Table = 7'd32;
        7'd18:  rsqrt7Table = 7'd31;  7'd19:  rsqrt7Table = 7'd30;
        7'd20:  rsqrt7Table = 7'd30;  7'd21:  rsqrt7Table = 7'd29;
        7'd22:  rsqrt7Table = 7'd28;  7'd23:  rsqrt7Table = 7'd27;
        7'd24:  rsqrt7Table = 7'd26;  7'd25:  rsqrt7Table = 7'd25;
        7'd26:  rsqrt7Table = 7'd24;  7'd27:  rsqrt7Table = 7'd23;
        7'd28:  rsqrt7Table = 7'd23;  7'd29:  rsqrt7Table = 7'd22;
        7'd30:  rsqrt7Table = 7'd21;  7'd31:  rsqrt7Table = 7'd20;
        7'd32:  rsqrt7Table = 7'd19;  7'd33:  rsqrt7Table = 7'd19;
        7'd34:  rsqrt7Table = 7'd18;  7'd35:  rsqrt7Table = 7'd17;
        7'd36:  rsqrt7Table = 7'd16;  7'd37:  rsqrt7Table = 7'd16;
        7'd38:  rsqrt7Table = 7'd15;  7'd39:  rsqrt7Table = 7'd14;
        7'd40:  rsqrt7Table = 7'd14;  7'd41:  rsqrt7Table = 7'd13;
        7'd42:  rsqrt7Table = 7'd12;  7'd43:  rsqrt7Table = 7'd12;
        7'd44:  rsqrt7Table = 7'd11;  7'd45:  rsqrt7Table = 7'd10;
        7'd46:  rsqrt7Table = 7'd10;  7'd47:  rsqrt7Table = 7'd9;
        7'd48:  rsqrt7Table = 7'd9;   7'd49:  rsqrt7Table = 7'd8;
        7'd50:  rsqrt7Table = 7'd7;   7'd51:  rsqrt7Table = 7'd7;
        7'd52:  rsqrt7Table = 7'd6;   7'd53:  rsqrt7Table = 7'd6;
        7'd54:  rsqrt7Table = 7'd5;   7'd55:  rsqrt7Table = 7'd4;
        7'd56:  rsqrt7Table = 7'd4;   7'd57:  rsqrt7Table = 7'd3;
        7'd58:  rsqrt7Table = 7'd3;   7'd59:  rsqrt7Table = 7'd2;
        7'd60:  rsqrt7Table = 7'd2;   7'd61:  rsqrt7Table = 7'd1;
        7'd62:  rsqrt7Table = 7'd1;   7'd63:  rsqrt7Table = 7'd0;
        7'd64:  rsqrt7Table = 7'd127; 7'd65:  rsqrt7Table = 7'd125;
        7'd66:  rsqrt7Table = 7'd123; 7'd67:  rsqrt7Table = 7'd121;
        7'd68:  rsqrt7Table = 7'd119; 7'd69:  rsqrt7Table = 7'd118;
        7'd70:  rsqrt7Table = 7'd116; 7'd71:  rsqrt7Table = 7'd114;
        7'd72:  rsqrt7Table = 7'd113; 7'd73:  rsqrt7Table = 7'd111;
        7'd74:  rsqrt7Table = 7'd109; 7'd75:  rsqrt7Table = 7'd108;
        7'd76:  rsqrt7Table = 7'd106; 7'd77:  rsqrt7Table = 7'd105;
        7'd78:  rsqrt7Table = 7'd103; 7'd79:  rsqrt7Table = 7'd102;
        7'd80:  rsqrt7Table = 7'd100; 7'd81:  rsqrt7Table = 7'd99;
        7'd82:  rsqrt7Table = 7'd97;  7'd83:  rsqrt7Table = 7'd96;
        7'd84:  rsqrt7Table = 7'd95;  7'd85:  rsqrt7Table = 7'd93;
        7'd86:  rsqrt7Table = 7'd92;  7'd87:  rsqrt7Table = 7'd91;
        7'd88:  rsqrt7Table = 7'd90;  7'd89:  rsqrt7Table = 7'd88;
        7'd90:  rsqrt7Table = 7'd87;  7'd91:  rsqrt7Table = 7'd86;
        7'd92:  rsqrt7Table = 7'd85;  7'd93:  rsqrt7Table = 7'd84;
        7'd94:  rsqrt7Table = 7'd83;  7'd95:  rsqrt7Table = 7'd82;
        7'd96:  rsqrt7Table = 7'd80;  7'd97:  rsqrt7Table = 7'd79;
        7'd98:  rsqrt7Table = 7'd78;  7'd99:  rsqrt7Table = 7'd77;
        7'd100: rsqrt7Table = 7'd76;  7'd101: rsqrt7Table = 7'd75;
        7'd102: rsqrt7Table = 7'd74;  7'd103: rsqrt7Table = 7'd73;
        7'd104: rsqrt7Table = 7'd72;  7'd105: rsqrt7Table = 7'd71;
        7'd106: rsqrt7Table = 7'd70;  7'd107: rsqrt7Table = 7'd70;
        7'd108: rsqrt7Table = 7'd69;  7'd109: rsqrt7Table = 7'd68;
        7'd110: rsqrt7Table = 7'd67;  7'd111: rsqrt7Table = 7'd66;
        7'd112: rsqrt7Table = 7'd65;  7'd113: rsqrt7Table = 7'd64;
        7'd114: rsqrt7Table = 7'd63;  7'd115: rsqrt7Table = 7'd63;
        7'd116: rsqrt7Table = 7'd62;  7'd117: rsqrt7Table = 7'd61;
        7'd118: rsqrt7Table = 7'd60;  7'd119: rsqrt7Table = 7'd59;
        7'd120: rsqrt7Table = 7'd59;  7'd121: rsqrt7Table = 7'd58;
        7'd122: rsqrt7Table = 7'd57;  7'd123: rsqrt7Table = 7'd56;
        7'd124: rsqrt7Table = 7'd56;  7'd125: rsqrt7Table = 7'd55;
        7'd126: rsqrt7Table = 7'd54;  7'd127: rsqrt7Table = 7'd53;
        default: rsqrt7Table = 7'd0;
      endcase
    end
  endfunction

  function automatic [6:0] rec7Table(input [6:0] idx);
    begin
      case (idx)
        7'd0:   rec7Table = 7'd127; 7'd1:   rec7Table = 7'd125;
        7'd2:   rec7Table = 7'd123; 7'd3:   rec7Table = 7'd121;
        7'd4:   rec7Table = 7'd119; 7'd5:   rec7Table = 7'd117;
        7'd6:   rec7Table = 7'd116; 7'd7:   rec7Table = 7'd114;
        7'd8:   rec7Table = 7'd112; 7'd9:   rec7Table = 7'd110;
        7'd10:  rec7Table = 7'd109; 7'd11:  rec7Table = 7'd107;
        7'd12:  rec7Table = 7'd105; 7'd13:  rec7Table = 7'd104;
        7'd14:  rec7Table = 7'd102; 7'd15:  rec7Table = 7'd100;
        7'd16:  rec7Table = 7'd99;  7'd17:  rec7Table = 7'd97;
        7'd18:  rec7Table = 7'd96;  7'd19:  rec7Table = 7'd94;
        7'd20:  rec7Table = 7'd93;  7'd21:  rec7Table = 7'd91;
        7'd22:  rec7Table = 7'd90;  7'd23:  rec7Table = 7'd88;
        7'd24:  rec7Table = 7'd87;  7'd25:  rec7Table = 7'd85;
        7'd26:  rec7Table = 7'd84;  7'd27:  rec7Table = 7'd83;
        7'd28:  rec7Table = 7'd81;  7'd29:  rec7Table = 7'd80;
        7'd30:  rec7Table = 7'd79;  7'd31:  rec7Table = 7'd77;
        7'd32:  rec7Table = 7'd76;  7'd33:  rec7Table = 7'd75;
        7'd34:  rec7Table = 7'd74;  7'd35:  rec7Table = 7'd72;
        7'd36:  rec7Table = 7'd71;  7'd37:  rec7Table = 7'd70;
        7'd38:  rec7Table = 7'd69;  7'd39:  rec7Table = 7'd68;
        7'd40:  rec7Table = 7'd66;  7'd41:  rec7Table = 7'd65;
        7'd42:  rec7Table = 7'd64;  7'd43:  rec7Table = 7'd63;
        7'd44:  rec7Table = 7'd62;  7'd45:  rec7Table = 7'd61;
        7'd46:  rec7Table = 7'd60;  7'd47:  rec7Table = 7'd59;
        7'd48:  rec7Table = 7'd58;  7'd49:  rec7Table = 7'd57;
        7'd50:  rec7Table = 7'd56;  7'd51:  rec7Table = 7'd55;
        7'd52:  rec7Table = 7'd54;  7'd53:  rec7Table = 7'd53;
        7'd54:  rec7Table = 7'd52;  7'd55:  rec7Table = 7'd51;
        7'd56:  rec7Table = 7'd50;  7'd57:  rec7Table = 7'd49;
        7'd58:  rec7Table = 7'd48;  7'd59:  rec7Table = 7'd47;
        7'd60:  rec7Table = 7'd46;  7'd61:  rec7Table = 7'd45;
        7'd62:  rec7Table = 7'd44;  7'd63:  rec7Table = 7'd43;
        7'd64:  rec7Table = 7'd42;  7'd65:  rec7Table = 7'd41;
        7'd66:  rec7Table = 7'd40;  7'd67:  rec7Table = 7'd40;
        7'd68:  rec7Table = 7'd39;  7'd69:  rec7Table = 7'd38;
        7'd70:  rec7Table = 7'd37;  7'd71:  rec7Table = 7'd36;
        7'd72:  rec7Table = 7'd35;  7'd73:  rec7Table = 7'd35;
        7'd74:  rec7Table = 7'd34;  7'd75:  rec7Table = 7'd33;
        7'd76:  rec7Table = 7'd32;  7'd77:  rec7Table = 7'd31;
        7'd78:  rec7Table = 7'd31;  7'd79:  rec7Table = 7'd30;
        7'd80:  rec7Table = 7'd29;  7'd81:  rec7Table = 7'd28;
        7'd82:  rec7Table = 7'd28;  7'd83:  rec7Table = 7'd27;
        7'd84:  rec7Table = 7'd26;  7'd85:  rec7Table = 7'd25;
        7'd86:  rec7Table = 7'd25;  7'd87:  rec7Table = 7'd24;
        7'd88:  rec7Table = 7'd23;  7'd89:  rec7Table = 7'd23;
        7'd90:  rec7Table = 7'd22;  7'd91:  rec7Table = 7'd21;
        7'd92:  rec7Table = 7'd21;  7'd93:  rec7Table = 7'd20;
        7'd94:  rec7Table = 7'd19;  7'd95:  rec7Table = 7'd19;
        7'd96:  rec7Table = 7'd18;  7'd97:  rec7Table = 7'd17;
        7'd98:  rec7Table = 7'd17;  7'd99:  rec7Table = 7'd16;
        7'd100: rec7Table = 7'd15;  7'd101: rec7Table = 7'd15;
        7'd102: rec7Table = 7'd14;  7'd103: rec7Table = 7'd14;
        7'd104: rec7Table = 7'd13;  7'd105: rec7Table = 7'd12;
        7'd106: rec7Table = 7'd12;  7'd107: rec7Table = 7'd11;
        7'd108: rec7Table = 7'd11;  7'd109: rec7Table = 7'd10;
        7'd110: rec7Table = 7'd9;   7'd111: rec7Table = 7'd9;
        7'd112: rec7Table = 7'd8;   7'd113: rec7Table = 7'd8;
        7'd114: rec7Table = 7'd7;   7'd115: rec7Table = 7'd7;
        7'd116: rec7Table = 7'd6;   7'd117: rec7Table = 7'd5;
        7'd118: rec7Table = 7'd5;   7'd119: rec7Table = 7'd4;
        7'd120: rec7Table = 7'd4;   7'd121: rec7Table = 7'd3;
        7'd122: rec7Table = 7'd3;   7'd123: rec7Table = 7'd2;
        7'd124: rec7Table = 7'd2;   7'd125: rec7Table = 7'd1;
        7'd126: rec7Table = 7'd1;   7'd127: rec7Table = 7'd0;
        default: rec7Table = 7'd0;
      endcase
    end
  endfunction

  wire         sign     = in[W-1];
  wire [E-1:0] exp      = in[W-2:F];
  wire [F-1:0] frac     = in[F-1:0];
  wire         expZero  = (exp == {E{1'b0}});
  wire         expOnes  = (&exp);
  wire         fracZero = (frac == {F{1'b0}});
  wire         isZero   = expZero && fracZero;
  wire         isSub    = expZero && !fracZero;
  wire         isInf    = expOnes && fracZero;
  wire         isNaN    = expOnes && !fracZero;
  wire         isSNaN   = isNaN && !frac[F-1];

  integer k;
  reg [31:0]  lzInt;
  reg         found;
  always @* begin
    lzInt = 32'd0;
    found = 1'b0;
    for (k = F - 1; k >= 0; k = k - 1) begin
      if (!found && frac[k]) begin
        lzInt = (F - 1 - k);
        found = 1'b1;
      end
    end
  end
  wire [5:0] lz = lzInt[5:0];

  localparam integer RSQRT_BIAS_I = 3 * BIAS - 1;
  localparam integer REC_BIAS_I   = 2 * BIAS - 1;
  localparam signed [E+2:0] RSQRT_BIAS = RSQRT_BIAS_I[E+2:0];
  localparam signed [E+2:0] REC_BIAS   = REC_BIAS_I[E+2:0];
  localparam signed [E+2:0] NEG_ONE_S  = -1;
  localparam signed [E+2:0] ZERO_S     = 0;

  wire signed [E+2:0] normExp  = isSub ? -$signed({{(E+3-6){1'b0}}, lz}) : $signed({3'b0, exp});
  wire [F-1:0]        normFrac = isSub ? (frac << (lz + 6'd1)) : frac;

  wire [6:0] rsqrtIdx = {normExp[0], normFrac[F-1 -: 6]};
  wire [6:0] recIdx   = normFrac[F-1 -: 7];
  wire [6:0] rsqrtSig = rsqrt7Table(rsqrtIdx);
  wire [6:0] recSig   = rec7Table(recIdx);

  wire signed [E+2:0] rsqrtExpFull = RSQRT_BIAS - normExp;
  wire [E-1:0]        rsqrtExpOut  = rsqrtExpFull[E:1];

  wire signed [E+2:0] recExpFull   = REC_BIAS - normExp;

  wire ovfToInf = (frm == 3'd0) || (frm == 3'd4) ||
                  ((frm == 3'd2) && sign) ||
                  ((frm == 3'd3) && !sign);
  wire [W-1:0] recOvfVal = ovfToInf ? {sign, {E{1'b1}}, {F{1'b0}}} : {sign, MAX_FINITE_MAG[W-2:0]};

  reg [W-1:0] outReg;
  reg [4:0]   flagsReg;

  always @* begin
    outReg   = {W{1'b0}};
    flagsReg = 5'b00000;
    if (!isRec7) begin
      // vfrsqrt7.v
      if (isNaN) begin
        outReg   = CANON_NAN;
        flagsReg = isSNaN ? 5'b10000 : 5'b00000;
      end else if (isZero) begin
        outReg   = {sign, {E{1'b1}}, {F{1'b0}}};
        flagsReg = 5'b01000; // DZ
      end else if (sign) begin
        outReg   = CANON_NAN;
        flagsReg = 5'b10000; // NV
      end else if (isInf) begin
        outReg   = {W{1'b0}};
        flagsReg = 5'b00000;
      end else begin
        outReg   = {1'b0, rsqrtExpOut, rsqrtSig, {(F - 7){1'b0}}};
        flagsReg = 5'b00000;
      end
    end else begin
      // vfrec7.v
      if (isNaN) begin
        outReg   = CANON_NAN;
        flagsReg = isSNaN ? 5'b10000 : 5'b00000;
      end else if (isZero) begin
        outReg   = {sign, {E{1'b1}}, {F{1'b0}}};
        flagsReg = 5'b01000; // DZ
      end else if (isInf) begin
        outReg   = {sign, {(W - 1){1'b0}}};
        flagsReg = 5'b00000;
      end else if (normExp < NEG_ONE_S) begin
        outReg   = recOvfVal;
        flagsReg = 5'b00101; // OF | NX
      end else if (recExpFull == ZERO_S) begin
        outReg   = {sign, {E{1'b0}}, 1'b1, recSig, {(F - 8){1'b0}}};
        flagsReg = 5'b00000;
      end else if (recExpFull == NEG_ONE_S) begin
        outReg   = {sign, {E{1'b0}}, 2'b01, recSig, {(F - 9){1'b0}}};
        flagsReg = 5'b00000;
      end else begin
        outReg   = {sign, recExpFull[E-1:0], recSig, {(F - 7){1'b0}}};
        flagsReg = 5'b00000;
      end
    end
  end

  assign out   = outReg;
  assign flags = flagsReg;
endmodule

module DitDahA1VectorElemMisc #(parameter W = 32)(
  input  [5:0]   op,
  input  [W-1:0] vs2,
  input  [W-1:0] vs1,
  input  [2:0]   frm,
  output [W-1:0] result,
  output         cmpResult,
  output [4:0]   flags
);
  localparam E = (W == 32) ? 8 : 11;
  localparam S = W - E;
  localparam [W-1:0] CANON_NAN = ({W{1'b1}} >> 1) ^ ((1 << (S - 2)) - 1);

  // VectorFpOp codes for misc/cmp/est7
  localparam [5:0] OP_RSQRT7 = 6'd7;
  localparam [5:0] OP_REC7   = 6'd8;
  localparam [5:0] OP_MIN    = 6'd19;
  localparam [5:0] OP_MAX    = 6'd20;
  localparam [5:0] OP_SGNJ   = 6'd21;
  localparam [5:0] OP_SGNJN  = 6'd22;
  localparam [5:0] OP_SGNJX  = 6'd23;
  localparam [5:0] OP_CLASS  = 6'd24;
  localparam [5:0] OP_CMPEQ  = 6'd25;
  localparam [5:0] OP_CMPNE  = 6'd26;
  localparam [5:0] OP_CMPLT  = 6'd27;
  localparam [5:0] OP_CMPLE  = 6'd28;
  localparam [5:0] OP_CMPGT  = 6'd29;
  localparam [5:0] OP_CMPGE  = 6'd30;

  wire [W:0] vs2Rec, vs1Rec;
  fNToRecFN #(E, S) encVs2(vs2, vs2Rec);
  fNToRecFN #(E, S) encVs1(vs1, vs1Rec);

  wire signaling = (op == OP_CMPLT) || (op == OP_CMPLE) || (op == OP_CMPGT) || (op == OP_CMPGE);
  wire lt, eq, gt, unordered;
  wire [4:0] cmpFlags;
  compareRecFN #(E, S) cmpUnit(vs2Rec, vs1Rec, signaling, lt, eq, gt, unordered, cmpFlags);

  wire nan2  = (&vs2[W-2:S-1]) && (|vs2[S-2:0]);
  wire nan1  = (&vs1[W-2:S-1]) && (|vs1[S-2:0]);
  wire zero2 = (vs2[W-2:0] == {(W - 1){1'b0}});
  wire zero1 = (vs1[W-2:0] == {(W - 1){1'b0}});

  wire [W-1:0] minVal = nan2 ? (nan1 ? CANON_NAN : vs1) :
                        nan1 ? vs2 :
                        (zero2 && zero1) ? {vs2[W-1] | vs1[W-1], {(W - 1){1'b0}}} :
                        lt ? vs2 : vs1;
  wire [W-1:0] maxVal = nan2 ? (nan1 ? CANON_NAN : vs1) :
                        nan1 ? vs2 :
                        (zero2 && zero1) ? {vs2[W-1] & vs1[W-1], {(W - 1){1'b0}}} :
                        gt ? vs2 : vs1;

  wire expZero  = (vs2[W-2:S-1] == {E{1'b0}});
  wire expOnes  = (&vs2[W-2:S-1]);
  wire fracZero = (vs2[S-2:0] == {(S - 1){1'b0}});
  wire [9:0] clsBits = {
    expOnes && !fracZero && vs2[S-2],
    expOnes && !fracZero && !vs2[S-2],
    !vs2[W-1] && expOnes && fracZero,
    !vs2[W-1] && !expZero && !expOnes,
    !vs2[W-1] && expZero && !fracZero,
    !vs2[W-1] && zero2,
    vs2[W-1] && zero2,
    vs2[W-1] && expZero && !fracZero,
    vs2[W-1] && !expZero && !expOnes,
    vs2[W-1] && expOnes && fracZero
  };

  wire [W-1:0] estOut;
  wire [4:0]   estFlags;
  DitDahA1VectorEst7 #(W) estUnit(vs2, frm, op == OP_REC7, estOut, estFlags);

  reg [W-1:0] resReg;
  reg         cmpReg;
  reg [4:0]   flgReg;

  always @* begin
    resReg = {W{1'b0}};
    cmpReg = 1'b0;
    flgReg = 5'b00000;
    case (op)
      OP_RSQRT7, OP_REC7: begin
        resReg = estOut;
        flgReg = estFlags;
      end
      OP_MIN: begin
        resReg = minVal;
        flgReg = cmpFlags;
      end
      OP_MAX: begin
        resReg = maxVal;
        flgReg = cmpFlags;
      end
      OP_SGNJ:  resReg = {vs1[W-1],            vs2[W-2:0]};
      OP_SGNJN: resReg = {~vs1[W-1],           vs2[W-2:0]};
      OP_SGNJX: resReg = {vs2[W-1] ^ vs1[W-1], vs2[W-2:0]};
      OP_CLASS: resReg = {{(W - 10){1'b0}}, clsBits};
      OP_CMPEQ: begin cmpReg = eq;        flgReg = cmpFlags; end
      OP_CMPNE: begin cmpReg = !eq;       flgReg = cmpFlags; end
      OP_CMPLT: begin cmpReg = lt;        flgReg = cmpFlags; end
      OP_CMPLE: begin cmpReg = lt || eq;  flgReg = cmpFlags; end
      OP_CMPGT: begin cmpReg = gt;        flgReg = cmpFlags; end
      OP_CMPGE: begin cmpReg = gt || eq;  flgReg = cmpFlags; end
      default: begin end
    endcase
  end

  assign result    = resReg;
  assign cmpResult = cmpReg;
  assign flags     = flgReg;
endmodule

module DitDahA1VectorCvt #(parameter ZVFHMIN = 1)(
  input  [5:0]  op,
  input  [1:0]  sew,
  input  [2:0]  frm,
  input         widening,
  input         narrowing,
  input  [63:0] vs2,
  input  [63:0] vs2Hi,
  input  [3:0]  elemActive,
  output [63:0] result,
  output [63:0] resultHi,
  output [4:0]  fflags
);
  localparam [5:0] OP_CVT_XU_F     = 6'd31;
  localparam [5:0] OP_CVT_X_F      = 6'd32;
  localparam [5:0] OP_CVT_F_XU     = 6'd33;
  localparam [5:0] OP_CVT_F_X      = 6'd34;
  localparam [5:0] OP_CVT_RTZ_XU_F = 6'd35;
  localparam [5:0] OP_CVT_RTZ_X_F  = 6'd36;
  localparam [5:0] OP_CVT_FF       = 6'd37;
  localparam [5:0] OP_CVT_ROD_FF   = 6'd38;

  wire isSigned = (op == OP_CVT_X_F) || (op == OP_CVT_F_X) || (op == OP_CVT_RTZ_X_F);
  wire isRtz    = (op == OP_CVT_RTZ_XU_F) || (op == OP_CVT_RTZ_X_F);
  wire [2:0] intRm = isRtz ? 3'd1 : frm;
  wire [2:0] ffRm  = (op == OP_CVT_ROD_FF) ? 3'd6 : frm;

  function automatic [4:0] mapIntFlags(input [2:0] f);
    begin
      mapIntFlags = {|f[2:1], 3'b000, f[0] && !(|f[2:1])};
    end
  endfunction

  // Four 32-bit FP inputs (from {vs2Hi, vs2}) for SEW=16 narrowing and SEW=32 single/widening
  wire [31:0] f32In [0:3];
  wire [32:0] f32Rec [0:3];
  assign f32In[0] = vs2[31:0];
  assign f32In[1] = vs2[63:32];
  assign f32In[2] = vs2Hi[31:0];
  assign f32In[3] = vs2Hi[63:32];

  genvar g;
  generate
    for (g = 0; g < 4; g = g + 1) begin : gen_f32_enc
      fNToRecFN #(8, 24) enc32(f32In[g], f32Rec[g]);
    end
  endgenerate

  // Two 64-bit FP inputs (vs2, vs2Hi) for SEW=64 single and SEW=32 narrowing
  wire [63:0] f64In [0:1];
  wire [64:0] f64Rec [0:1];
  assign f64In[0] = vs2;
  assign f64In[1] = vs2Hi;
  generate
    for (g = 0; g < 2; g = g + 1) begin : gen_f64_enc
      fNToRecFN #(11, 53) enc64(f64In[g], f64Rec[g]);
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=16 Widening (4 elements): INT16 -> FP32 and Zvfhmin FP16 -> FP32
  // -------------------------------------------------------------------------
  wire [31:0] i16ToF32 [0:3];
  wire [4:0]  i16ToF32Fl [0:3];
  wire [31:0] f16ToF32 [0:3];
  wire [4:0]  f16ToF32Fl [0:3];

  generate
    for (g = 0; g < 4; g = g + 1) begin : gen_sew16_w
      wire [15:0] hIn = vs2[16*g +: 16];
      wire [32:0] iRec;
      iNToRecFN #(16, 8, 24) cvtI16F32(1'b1, isSigned, hIn, frm, iRec, i16ToF32Fl[g]);
      recFNToFN #(8, 24) decI16F32(iRec, i16ToF32[g]);
      if (ZVFHMIN != 0) begin : gen_zvfhmin_w
        wire [16:0] hRec;
        wire [32:0] wRec;
        fNToRecFN #(5, 11) encH(hIn, hRec);
        recFNToRecFN #(5, 11, 8, 24) cvtHF32(1'b1, hRec, frm, wRec, f16ToF32Fl[g]);
        recFNToFN #(8, 24) decHF32(wRec, f16ToF32[g]);
      end else begin : gen_no_zvfhmin_w
        assign f16ToF32[g]   = 32'b0;
        assign f16ToF32Fl[g] = 5'b0;
      end
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=16 Narrowing (4 elements): FP32 -> INT16 and Zvfhmin FP32 -> FP16
  // -------------------------------------------------------------------------
  wire [15:0] f32ToI16 [0:3];
  wire [2:0]  f32ToI16Fl [0:3];
  wire [15:0] f32ToF16 [0:3];
  wire [4:0]  f32ToF16Fl [0:3];

  generate
    for (g = 0; g < 4; g = g + 1) begin : gen_sew16_n
      recFNToIN #(8, 24, 16) cvtF32I16(1'b1, f32Rec[g], intRm, isSigned, f32ToI16[g], f32ToI16Fl[g]);
      if (ZVFHMIN != 0) begin : gen_zvfhmin_n
        wire [16:0] hOutRec;
        recFNToRecFN #(8, 24, 5, 11) cvtF32H(1'b1, f32Rec[g], frm, hOutRec, f32ToF16Fl[g]);
        recFNToFN #(5, 11) decF32H(hOutRec, f32ToF16[g]);
      end else begin : gen_no_zvfhmin_n
        assign f32ToF16[g]   = 16'b0;
        assign f32ToF16Fl[g] = 5'b0;
      end
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=32 Single (2 elements): FP32 <-> INT32
  // -------------------------------------------------------------------------
  wire [31:0] f32ToI32 [0:1];
  wire [2:0]  f32ToI32Fl [0:1];
  wire [31:0] i32ToF32 [0:1];
  wire [4:0]  i32ToF32Fl [0:1];

  generate
    for (g = 0; g < 2; g = g + 1) begin : gen_sew32_s
      wire [32:0] rRec;
      recFNToIN #(8, 24, 32) cvtF32I32(1'b1, f32Rec[g], intRm, isSigned, f32ToI32[g], f32ToI32Fl[g]);
      iNToRecFN #(32, 8, 24) cvtI32F32(1'b1, isSigned, vs2[32*g +: 32], frm, rRec, i32ToF32Fl[g]);
      recFNToFN #(8, 24) decI32F32(rRec, i32ToF32[g]);
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=32 Widening (2 elements): FP32 -> INT64, INT32 -> FP64, FP32 -> FP64
  // -------------------------------------------------------------------------
  wire [63:0] f32ToI64 [0:1];
  wire [2:0]  f32ToI64Fl [0:1];
  wire [63:0] i32ToF64 [0:1];
  wire [4:0]  i32ToF64Fl [0:1];
  wire [63:0] f32ToF64 [0:1];
  wire [4:0]  f32ToF64Fl [0:1];

  generate
    for (g = 0; g < 2; g = g + 1) begin : gen_sew32_w
      wire [64:0] iRec, fRec;
      recFNToIN #(8, 24, 64) cvtF32I64(1'b1, f32Rec[g], intRm, isSigned, f32ToI64[g], f32ToI64Fl[g]);
      iNToRecFN #(32, 11, 53) cvtI32F64(1'b1, isSigned, vs2[32*g +: 32], frm, iRec, i32ToF64Fl[g]);
      recFNToFN #(11, 53) decI32F64(iRec, i32ToF64[g]);
      recFNToRecFN #(8, 24, 11, 53) cvtF32F64(1'b1, f32Rec[g], frm, fRec, f32ToF64Fl[g]);
      recFNToFN #(11, 53) decF32F64(fRec, f32ToF64[g]);
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=32 Narrowing (2 elements): FP64 -> INT32, INT64 -> FP32, FP64 -> FP32 (frm / rod)
  // -------------------------------------------------------------------------
  wire [31:0] f64ToI32 [0:1];
  wire [2:0]  f64ToI32Fl [0:1];
  wire [31:0] i64ToF32 [0:1];
  wire [4:0]  i64ToF32Fl [0:1];
  wire [31:0] f64ToF32 [0:1];
  wire [4:0]  f64ToF32Fl [0:1];

  generate
    for (g = 0; g < 2; g = g + 1) begin : gen_sew32_n
      wire [32:0] iRec, fRec;
      recFNToIN #(11, 53, 32) cvtF64I32(1'b1, f64Rec[g], intRm, isSigned, f64ToI32[g], f64ToI32Fl[g]);
      iNToRecFN #(64, 8, 24) cvtI64F32(1'b1, isSigned, f64In[g], frm, iRec, i64ToF32Fl[g]);
      recFNToFN #(8, 24) decI64F32(iRec, i64ToF32[g]);
      recFNToRecFN #(11, 53, 8, 24) cvtF64F32(1'b1, f64Rec[g], ffRm, fRec, f64ToF32Fl[g]);
      recFNToFN #(8, 24) decF64F32(fRec, f64ToF32[g]);
    end
  endgenerate

  // -------------------------------------------------------------------------
  // SEW=64 Single (1 element): FP64 <-> INT64
  // -------------------------------------------------------------------------
  wire [63:0] f64ToI64;
  wire [2:0]  f64ToI64Fl;
  wire [63:0] i64ToF64;
  wire [4:0]  i64ToF64Fl;
  wire [64:0] i64ToF64Rec;

  recFNToIN #(11, 53, 64) cvtF64I64(1'b1, f64Rec[0], intRm, isSigned, f64ToI64, f64ToI64Fl);
  iNToRecFN #(64, 11, 53) cvtI64F64(1'b1, isSigned, vs2, frm, i64ToF64Rec, i64ToF64Fl);
  recFNToFN #(11, 53) decI64F64(i64ToF64Rec, i64ToF64);

  // Output mux + active-element fflags masking
  wire toInt = (op == OP_CVT_XU_F) || (op == OP_CVT_X_F) || (op == OP_CVT_RTZ_XU_F) || (op == OP_CVT_RTZ_X_F);
  wire toFlt = (op == OP_CVT_F_XU) || (op == OP_CVT_F_X);
  wire toFF  = (op == OP_CVT_FF)   || (op == OP_CVT_ROD_FF);

  reg [63:0] resLoReg, resHiReg;
  reg [4:0]  f0, f1, f2, f3;

  always @* begin
    resLoReg = 64'b0;
    resHiReg = 64'b0;
    f0 = 5'b0; f1 = 5'b0; f2 = 5'b0; f3 = 5'b0;

    if (sew == 2'd1) begin
      // SEW=16 (4 elements)
      if (widening) begin
        if (toFlt) begin
          resLoReg = {i16ToF32[1], i16ToF32[0]};
          resHiReg = {i16ToF32[3], i16ToF32[2]};
          f0 = i16ToF32Fl[0]; f1 = i16ToF32Fl[1]; f2 = i16ToF32Fl[2]; f3 = i16ToF32Fl[3];
        end else if (toFF) begin
          resLoReg = {f16ToF32[1], f16ToF32[0]};
          resHiReg = {f16ToF32[3], f16ToF32[2]};
          f0 = f16ToF32Fl[0]; f1 = f16ToF32Fl[1]; f2 = f16ToF32Fl[2]; f3 = f16ToF32Fl[3];
        end
      end else if (narrowing) begin
        if (toInt) begin
          resLoReg = {f32ToI16[3], f32ToI16[2], f32ToI16[1], f32ToI16[0]};
          f0 = mapIntFlags(f32ToI16Fl[0]);
          f1 = mapIntFlags(f32ToI16Fl[1]);
          f2 = mapIntFlags(f32ToI16Fl[2]);
          f3 = mapIntFlags(f32ToI16Fl[3]);
        end else if (toFF) begin
          resLoReg = {f32ToF16[3], f32ToF16[2], f32ToF16[1], f32ToF16[0]};
          f0 = f32ToF16Fl[0]; f1 = f32ToF16Fl[1]; f2 = f32ToF16Fl[2]; f3 = f32ToF16Fl[3];
        end
      end
    end else if (sew == 2'd2) begin
      // SEW=32 (2 elements)
      if (widening) begin
        if (toInt) begin
          resLoReg = f32ToI64[0];
          resHiReg = f32ToI64[1];
          f0 = mapIntFlags(f32ToI64Fl[0]);
          f1 = mapIntFlags(f32ToI64Fl[1]);
        end else if (toFlt) begin
          resLoReg = i32ToF64[0];
          resHiReg = i32ToF64[1];
          f0 = i32ToF64Fl[0];
          f1 = i32ToF64Fl[1];
        end else if (toFF) begin
          resLoReg = f32ToF64[0];
          resHiReg = f32ToF64[1];
          f0 = f32ToF64Fl[0];
          f1 = f32ToF64Fl[1];
        end
      end else if (narrowing) begin
        if (toInt) begin
          resLoReg = {f64ToI32[1], f64ToI32[0]};
          f0 = mapIntFlags(f64ToI32Fl[0]);
          f1 = mapIntFlags(f64ToI32Fl[1]);
        end else if (toFlt) begin
          resLoReg = {i64ToF32[1], i64ToF32[0]};
          f0 = i64ToF32Fl[0];
          f1 = i64ToF32Fl[1];
        end else if (toFF) begin
          resLoReg = {f64ToF32[1], f64ToF32[0]};
          f0 = f64ToF32Fl[0];
          f1 = f64ToF32Fl[1];
        end
      end else begin
        // Single-width SEW=32
        if (toInt) begin
          resLoReg = {f32ToI32[1], f32ToI32[0]};
          f0 = mapIntFlags(f32ToI32Fl[0]);
          f1 = mapIntFlags(f32ToI32Fl[1]);
        end else if (toFlt) begin
          resLoReg = {i32ToF32[1], i32ToF32[0]};
          f0 = i32ToF32Fl[0];
          f1 = i32ToF32Fl[1];
        end
      end
    end else if (sew == 2'd3) begin
      // SEW=64 Single (1 element)
      if (toInt) begin
        resLoReg = f64ToI64;
        f0 = mapIntFlags(f64ToI64Fl);
      end else if (toFlt) begin
        resLoReg = i64ToF64;
        f0 = i64ToF64Fl;
      end
    end
  end

  assign result   = resLoReg;
  assign resultHi = resHiReg;
  assign fflags   = (elemActive[0] ? f0 : 5'b0) |
                    (elemActive[1] ? f1 : 5'b0) |
                    (elemActive[2] ? f2 : 5'b0) |
                    (elemActive[3] ? f3 : 5'b0);
endmodule

module DitDahA1VectorFpu #(parameter ZVFHMIN = 1)(
  input         clock,
  input         reset,
  input         flush,
  input         req_valid,
  output        req_ready,
  input  [3:0]  req_bits_tag,
  input  [5:0]  req_bits_op,
  input  [1:0]  req_bits_sew,
  input  [2:0]  req_bits_frm,
  input         req_bits_widening,
  input         req_bits_narrowing,
  input         req_bits_masked,
  input  [63:0] req_bits_vs1,
  input  [63:0] req_bits_vs2,
  input  [63:0] req_bits_vs2Hi,
  input  [63:0] req_bits_vd,
  input  [3:0]  req_bits_mask,
  input  [3:0]  req_bits_elemActive,
  input  [7:0]  req_bits_byteMask,
  input  [7:0]  req_bits_byteMaskHi,
  output        resp_valid,
  input         resp_ready,
  output [3:0]  resp_bits_tag,
  output [63:0] resp_bits_result,
  output [63:0] resp_bits_resultHi,
  output [3:0]  resp_bits_maskResult,
  output [7:0]  resp_bits_byteMask,
  output [7:0]  resp_bits_byteMaskHi,
  output [4:0]  resp_bits_fflags
);
  // VectorFpOp constants (matching DitDahA1VectorFp.scala)
  localparam [5:0] OP_ADD          = 6'd0;
  localparam [5:0] OP_SUB          = 6'd1;
  localparam [5:0] OP_RSUB         = 6'd2;
  localparam [5:0] OP_MUL          = 6'd3;
  localparam [5:0] OP_DIV          = 6'd4;
  localparam [5:0] OP_RDIV         = 6'd5;
  localparam [5:0] OP_SQRT         = 6'd6;
  localparam [5:0] OP_RSQRT7       = 6'd7;
  localparam [5:0] OP_REC7         = 6'd8;
  localparam [5:0] OP_MACC         = 6'd9;
  localparam [5:0] OP_NMACC        = 6'd10;
  localparam [5:0] OP_MSAC         = 6'd11;
  localparam [5:0] OP_NMSAC        = 6'd12;
  localparam [5:0] OP_MADD         = 6'd13;
  localparam [5:0] OP_NMADD        = 6'd14;
  localparam [5:0] OP_MSUB         = 6'd15;
  localparam [5:0] OP_NMSUB        = 6'd16;
  localparam [5:0] OP_ADDW         = 6'd17;
  localparam [5:0] OP_SUBW         = 6'd18;
  localparam [5:0] OP_MIN          = 6'd19;
  localparam [5:0] OP_MAX          = 6'd20;
  localparam [5:0] OP_SGNJ         = 6'd21;
  localparam [5:0] OP_SGNJN        = 6'd22;
  localparam [5:0] OP_SGNJX        = 6'd23;
  localparam [5:0] OP_CLASS        = 6'd24;
  localparam [5:0] OP_CMPEQ        = 6'd25;
  localparam [5:0] OP_CMPNE        = 6'd26;
  localparam [5:0] OP_CMPLT        = 6'd27;
  localparam [5:0] OP_CMPLE        = 6'd28;
  localparam [5:0] OP_CMPGT        = 6'd29;
  localparam [5:0] OP_CMPGE        = 6'd30;
  localparam [5:0] OP_CVT_XU_F     = 6'd31;
  localparam [5:0] OP_CVT_X_F      = 6'd32;
  localparam [5:0] OP_CVT_F_XU     = 6'd33;
  localparam [5:0] OP_CVT_F_X      = 6'd34;
  localparam [5:0] OP_CVT_RTZ_XU_F = 6'd35;
  localparam [5:0] OP_CVT_RTZ_X_F  = 6'd36;
  localparam [5:0] OP_CVT_FF       = 6'd37;
  localparam [5:0] OP_CVT_ROD_FF   = 6'd38;
  localparam [5:0] OP_MERGE        = 6'd39;
  localparam [5:0] OP_MOVE_BITS    = 6'd40;

  localparam [31:0] ONE32 = 32'h3f800000;
  localparam [63:0] ONE64 = 64'h3ff0000000000000;
  localparam [31:0] NAN32 = 32'h7fc00000;
  localparam [63:0] NAN64 = 64'h7ff8000000000000;

  // Operation classification on incoming request
  wire isFmaOp = (req_bits_op <= OP_MUL) ||
                 ((req_bits_op >= OP_MACC) && (req_bits_op <= OP_SUBW));
  wire isDivOp = (req_bits_op == OP_DIV) || (req_bits_op == OP_RDIV) || (req_bits_op == OP_SQRT);
  wire isCvtOp = (req_bits_op >= OP_CVT_XU_F) && (req_bits_op <= OP_CVT_ROD_FF);
  wire isMoveOp = (req_bits_op == OP_MERGE) || (req_bits_op == OP_MOVE_BITS);
  wire isMiscOp = !isFmaOp && !isDivOp && !isCvtOp && !isMoveOp;

  wire isFma32 = isFmaOp && (req_bits_sew == 2'd2) && !req_bits_widening;
  wire isFma64 = isFmaOp && ((req_bits_sew == 2'd3) || req_bits_widening);
  wire isDiv32 = isDivOp && (req_bits_sew == 2'd2);
  wire isDiv64 = isDivOp && (req_bits_sew == 2'd3);

  // FSM state
  localparam [2:0] ST_IDLE   = 3'd0;
  localparam [2:0] ST_FMA32  = 3'd1;
  localparam [2:0] ST_FMA64  = 3'd2;
  localparam [2:0] ST_FMAW0  = 3'd3;
  localparam [2:0] ST_FMAW1  = 3'd4;
  localparam [2:0] ST_DIV32  = 3'd5;
  localparam [2:0] ST_DIV64  = 3'd6;

  reg [2:0]  st;
  reg        respValidReg;
  reg        flushedDiv;
  reg [3:0]  curTag;
  reg [3:0]  curElemActive;
  reg [7:0]  curByteMask;
  reg [7:0]  curByteMaskHi;
  reg [63:0] outResLo;
  reg [63:0] outResHi;
  reg [3:0]  outMaskRes;
  reg [4:0]  outFflags;

  // Latched state for 2-element widening FMA64 (cycle 0 feeds elem0, cycle 1 feeds elem1)
  reg        widenFeed1;
  reg [1:0]  widenFmaOp1;
  reg [64:0] widenA1, widenB1, widenC1;
  reg [2:0]  widenFrm1;
  reg [4:0]  widenPreFlags0, widenPreFlags1;

  // Latched completion state for dual FP32 dividers
  reg        div32Done0, div32Done1;
  reg [31:0] div32Val0, div32Val1;
  reg [4:0]  div32Flg0, div32Flg1;

  // Divider ready wires
  wire div32Ready0, div32Ready1, div64Ready;
  wire accept = req_valid && req_ready && !flush;

  // =========================================================================
  // 1. Combinational 1-cycle units: Misc/Cmp/Est7, Cvt, Merge/MoveBits
  // =========================================================================
  wire [31:0] misc32Res [0:1];
  wire        misc32Cmp [0:1];
  wire [4:0]  misc32Flg [0:1];
  DitDahA1VectorElemMisc #(32) misc32_0(
    req_bits_op, req_bits_vs2[31:0], req_bits_vs1[31:0], req_bits_frm,
    misc32Res[0], misc32Cmp[0], misc32Flg[0]
  );
  DitDahA1VectorElemMisc #(32) misc32_1(
    req_bits_op, req_bits_vs2[63:32], req_bits_vs1[63:32], req_bits_frm,
    misc32Res[1], misc32Cmp[1], misc32Flg[1]
  );

  wire [63:0] misc64Res;
  wire        misc64Cmp;
  wire [4:0]  misc64Flg;
  DitDahA1VectorElemMisc #(64) misc64_0(
    req_bits_op, req_bits_vs2, req_bits_vs1, req_bits_frm,
    misc64Res, misc64Cmp, misc64Flg
  );

  wire [63:0] cvtResLo, cvtResHi;
  wire [4:0]  cvtFlags;
  DitDahA1VectorCvt #(ZVFHMIN) cvtUnit(
    req_bits_op, req_bits_sew, req_bits_frm,
    req_bits_widening, req_bits_narrowing,
    req_bits_vs2, req_bits_vs2Hi, req_bits_elemActive,
    cvtResLo, cvtResHi, cvtFlags
  );

  // Merge / MoveBits (strictly constant-latency bit selection, zero data-dependent branching)
  wire [63:0] merge32 = {
    (req_bits_masked && !req_bits_mask[1]) ? req_bits_vs2[63:32] : req_bits_vs1[63:32],
    (req_bits_masked && !req_bits_mask[0]) ? req_bits_vs2[31:0]  : req_bits_vs1[31:0]
  };
  wire [63:0] merge64 = (req_bits_masked && !req_bits_mask[0]) ? req_bits_vs2 : req_bits_vs1;
  wire [63:0] moveRes = (req_bits_op == OP_MOVE_BITS) ? req_bits_vs1 :
                        (req_bits_sew == 2'd2) ? merge32 : merge64;

  // =========================================================================
  // 2. FP32 Recoding & Widening FP32 -> FP64 Pre-Conversion (2 elements)
  // =========================================================================
  wire [32:0] vs1Rec32 [0:1];
  wire [32:0] vs2Rec32 [0:1];
  wire [32:0] vdRec32  [0:1];
  wire [32:0] oneRec32;
  fNToRecFN #(8, 24) encOne32(ONE32, oneRec32);

  wire [64:0] vs1Widen64 [0:1];
  wire [64:0] vs2Widen64 [0:1];
  wire [4:0]  vs1WidenFl [0:1];
  wire [4:0]  vs2WidenFl [0:1];

  genvar i;
  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_enc32
      fNToRecFN #(8, 24) eVs1(req_bits_vs1[32*i +: 32], vs1Rec32[i]);
      fNToRecFN #(8, 24) eVs2(req_bits_vs2[32*i +: 32], vs2Rec32[i]);
      fNToRecFN #(8, 24) eVd (req_bits_vd [32*i +: 32], vdRec32[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs1(1'b1, vs1Rec32[i], req_bits_frm, vs1Widen64[i], vs1WidenFl[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs2(1'b1, vs2Rec32[i], req_bits_frm, vs2Widen64[i], vs2WidenFl[i]);
    end
  endgenerate

  // FP64 Recoding
  wire [64:0] vs1Rec64, vs2Rec64, vs2HiRec64, vdRec64, oneRec64;
  fNToRecFN #(11, 53) encOne64  (ONE64,          oneRec64);
  fNToRecFN #(11, 53) encVs1_64 (req_bits_vs1,   vs1Rec64);
  fNToRecFN #(11, 53) encVs2_64 (req_bits_vs2,   vs2Rec64);
  fNToRecFN #(11, 53) encVs2H_64(req_bits_vs2Hi, vs2HiRec64);
  fNToRecFN #(11, 53) encVd_64  (req_bits_vd,    vdRec64);

  // Helper: map VectorFpOp to mulAddRecFN 2-bit op
  function automatic [1:0] decodeFmaOp(input [5:0] op);
    begin
      case (op)
        OP_SUB, OP_RSUB, OP_SUBW, OP_MSAC, OP_MSUB: decodeFmaOp = 2'b01;
        OP_NMSAC, OP_NMSUB:                         decodeFmaOp = 2'b10;
        OP_NMACC, OP_NMADD:                         decodeFmaOp = 2'b11;
        default:                                    decodeFmaOp = 2'b00;
      endcase
    end
  endfunction

  wire [1:0] fmaOpCode = decodeFmaOp(req_bits_op);

  // =========================================================================
  // 3. Dual FP32 FMA Pipelines (parallel single-width FP32)
  // =========================================================================
  wire [32:0] fma32A [0:1];
  wire [32:0] fma32B [0:1];
  wire [32:0] fma32C [0:1];
  wire        fma32OutValid [0:1];
  wire [32:0] fma32OutRec   [0:1];
  wire [31:0] fma32OutFn    [0:1];
  wire [4:0]  fma32OutFl    [0:1];

  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_fma32
      wire mulSign = req_bits_vs2[32*i + 31] ^ req_bits_vs1[32*i + 31];
      wire [32:0] mulZeroRec = {mulSign, 32'b0};
      wire isAddSub = (req_bits_op == OP_ADD) || (req_bits_op == OP_SUB);
      wire isRSub   = (req_bits_op == OP_RSUB);
      wire isMul    = (req_bits_op == OP_MUL);
      wire isMaccGrp = (req_bits_op >= OP_MACC) && (req_bits_op <= OP_NMSAC);

      assign fma32A[i] = isRSub ? vs1Rec32[i] :
                         (isAddSub || isMul) ? vs2Rec32[i] : vs1Rec32[i];
      assign fma32B[i] = (isAddSub || isRSub) ? oneRec32 :
                         isMul ? vs1Rec32[i] :
                         isMaccGrp ? vs2Rec32[i] : vdRec32[i];
      assign fma32C[i] = isAddSub ? vs1Rec32[i] :
                         isRSub ? vs2Rec32[i] :
                         isMul ? mulZeroRec :
                         isMaccGrp ? vdRec32[i] : vs2Rec32[i];

      DitDahA1VectorFmaPipe #(8, 24) pipe32(
        clock, reset || flush, accept && isFma32, fmaOpCode,
        fma32A[i], fma32B[i], fma32C[i], req_bits_frm,
        fma32OutValid[i], fma32OutRec[i], fma32OutFl[i]
      );
      recFNToFN #(8, 24) decFma32(fma32OutRec[i], fma32OutFn[i]);
    end
  endgenerate

  // =========================================================================
  // 4. Single FP64 FMA Pipeline (single-width FP64 + 2-beat widening FP32->FP64)
  // =========================================================================
  wire isWAddSub = req_bits_widening && ((req_bits_op == OP_ADD) || (req_bits_op == OP_SUB));
  wire isWWAddSub = req_bits_widening && ((req_bits_op == OP_ADDW) || (req_bits_op == OP_SUBW));
  wire isWMul    = req_bits_widening && (req_bits_op == OP_MUL);
  wire isWMacc   = req_bits_widening && (req_bits_op >= OP_MACC) && (req_bits_op <= OP_NMSAC);

  wire isS64AddSub  = !req_bits_widening && ((req_bits_op == OP_ADD) || (req_bits_op == OP_SUB));
  wire isS64RSub    = !req_bits_widening && (req_bits_op == OP_RSUB);
  wire isS64Mul     = !req_bits_widening && (req_bits_op == OP_MUL);
  wire isS64MaccGrp = !req_bits_widening && (req_bits_op >= OP_MACC) && (req_bits_op <= OP_NMSAC);

  wire [64:0] mulZero64_s  = {req_bits_vs2[63] ^ req_bits_vs1[63], 64'b0};
  wire [64:0] mulZero64_w0 = {req_bits_vs2[31] ^ req_bits_vs1[31], 64'b0};
  wire [64:0] mulZero64_w1 = {req_bits_vs2[63] ^ req_bits_vs1[63], 64'b0};

  // Element 0 FP64 FMA inputs (either single FP64 or widening elem0)
  wire [64:0] fma64A_e0 = req_bits_widening ?
    (isWWAddSub ? vs2Rec64 : (isWMacc ? vs1Widen64[0] : vs2Widen64[0])) :
    (isS64RSub ? vs1Rec64 : ((isS64AddSub || isS64Mul) ? vs2Rec64 : vs1Rec64));

  wire [64:0] fma64B_e0 = req_bits_widening ?
    ((isWAddSub || isWWAddSub) ? oneRec64 : (isWMacc ? vs2Widen64[0] : vs1Widen64[0])) :
    ((isS64AddSub || isS64RSub) ? oneRec64 : (isS64Mul ? vs1Rec64 : (isS64MaccGrp ? vs2Rec64 : vdRec64)));

  wire [64:0] fma64C_e0 = req_bits_widening ?
    ((isWAddSub || isWWAddSub) ? vs1Widen64[0] : (isWMul ? mulZero64_w0 : vdRec64)) :
    (isS64AddSub ? vs1Rec64 : (isS64RSub ? vs2Rec64 : (isS64Mul ? mulZero64_s : (isS64MaccGrp ? vdRec64 : vs2Rec64))));

  // Element 1 FP64 FMA inputs (widening elem1; for widening FMA, vdHi arrives on req_bits_vs2Hi)
  wire [64:0] fma64A_e1 = isWWAddSub ? vs2HiRec64 : (isWMacc ? vs1Widen64[1] : vs2Widen64[1]);
  wire [64:0] fma64B_e1 = (isWAddSub || isWWAddSub) ? oneRec64 : (isWMacc ? vs2Widen64[1] : vs1Widen64[1]);
  wire [64:0] fma64C_e1 = (isWAddSub || isWWAddSub) ? vs1Widen64[1] : (isWMul ? mulZero64_w1 : vs2HiRec64);

  wire [4:0] preFl0 = isWWAddSub ? vs1WidenFl[0] : (vs1WidenFl[0] | vs2WidenFl[0]);
  wire [4:0] preFl1 = isWWAddSub ? vs1WidenFl[1] : (vs1WidenFl[1] | vs2WidenFl[1]);

  wire        fma64InValid = (accept && isFma64) || widenFeed1;
  wire [1:0]  fma64InOp    = widenFeed1 ? widenFmaOp1 : fmaOpCode;
  wire [64:0] fma64InA     = widenFeed1 ? widenA1     : fma64A_e0;
  wire [64:0] fma64InB     = widenFeed1 ? widenB1     : fma64B_e0;
  wire [64:0] fma64InC     = widenFeed1 ? widenC1     : fma64C_e0;
  wire [2:0]  fma64InFrm   = widenFeed1 ? widenFrm1   : req_bits_frm;

  wire        fma64OutValid;
  wire [64:0] fma64OutRec;
  wire [63:0] fma64OutFn;
  wire [4:0]  fma64OutFl;

  DitDahA1VectorFmaPipe #(11, 53) pipe64(
    clock, reset || flush, fma64InValid, fma64InOp,
    fma64InA, fma64InB, fma64InC, fma64InFrm,
    fma64OutValid, fma64OutRec, fma64OutFl
  );
  recFNToFN #(11, 53) decFma64(fma64OutRec, fma64OutFn);

  // =========================================================================
  // 5. Dual FP32 + Single FP64 Div/Sqrt Units
  // =========================================================================
  wire isSqrt = (req_bits_op == OP_SQRT);
  wire isRDiv = (req_bits_op == OP_RDIV);

  wire [32:0] div32A [0:1];
  wire [32:0] div32B [0:1];
  wire        div32OutValid [0:1];
  wire [32:0] div32OutRec   [0:1];
  wire [31:0] div32OutDec   [0:1];
  wire [31:0] div32OutFn    [0:1];
  wire [4:0]  div32OutFl    [0:1];
  wire        div32SqrtOut  [0:1];
  wire        div32RdyArr   [0:1];

  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_div32
      assign div32A[i] = isRDiv ? vs1Rec32[i] : vs2Rec32[i];
      assign div32B[i] = isRDiv ? vs2Rec32[i] : vs1Rec32[i];
      divSqrtRecFN_small #(8, 24, 0) divU32(
        ~reset, clock, 1'b1, div32RdyArr[i],
        accept && isDiv32, isSqrt,
        div32A[i], div32B[i], req_bits_frm,
        div32OutValid[i], div32SqrtOut[i], div32OutRec[i], div32OutFl[i]
      );
      recFNToFN #(8, 24) decDiv32(div32OutRec[i], div32OutDec[i]);
      assign div32OutFn[i] = (div32OutRec[i][31:29] == 3'd0) ? {div32OutRec[i][32], 31'b0} :
                             (div32OutRec[i][31:29] == 3'd6) ? {div32OutRec[i][32], 8'hff, 23'b0} :
                             (div32OutRec[i][31:29] == 3'd7) ? NAN32 : div32OutDec[i];
    end
  endgenerate
  assign div32Ready0 = div32RdyArr[0];
  assign div32Ready1 = div32RdyArr[1];

  wire [64:0] div64A = isRDiv ? vs1Rec64 : vs2Rec64;
  wire [64:0] div64B = isRDiv ? vs2Rec64 : vs1Rec64;
  wire        div64OutValid;
  wire        div64SqrtOut;
  wire [64:0] div64OutRec;
  wire [63:0] div64OutDec;
  wire [63:0] div64OutFn;
  wire [4:0]  div64OutFl;

  divSqrtRecFN_small #(11, 53, 0) divU64(
    ~reset, clock, 1'b1, div64Ready,
    accept && isDiv64, isSqrt,
    div64A, div64B, req_bits_frm,
    div64OutValid, div64SqrtOut, div64OutRec, div64OutFl
  );
  recFNToFN #(11, 53) decDiv64(div64OutRec, div64OutDec);
  assign div64OutFn = (div64OutRec[63:61] == 3'd0) ? {div64OutRec[64], 63'b0} :
                      (div64OutRec[63:61] == 3'd6) ? {div64OutRec[64], 11'h7ff, 52'b0} :
                      (div64OutRec[63:61] == 3'd7) ? NAN64 : div64OutDec;

  // =========================================================================
  // 6. Control FSM & Output Registers
  // =========================================================================
  assign req_ready = (st == ST_IDLE) && !respValidReg && !flushedDiv &&
                     div32Ready0 && div32Ready1 && div64Ready;
  assign resp_valid           = respValidReg;
  assign resp_bits_tag        = curTag;
  assign resp_bits_result     = outResLo;
  assign resp_bits_resultHi   = outResHi;
  assign resp_bits_maskResult = outMaskRes;
  assign resp_bits_byteMask   = curByteMask;
  assign resp_bits_byteMaskHi = curByteMaskHi;
  assign resp_bits_fflags     = outFflags;

  wire nextDiv32Done0 = div32Done0 || div32OutValid[0];
  wire nextDiv32Done1 = div32Done1 || div32OutValid[1];
  wire [31:0] nextDiv32Val0 = div32OutValid[0] ? div32OutFn[0] : div32Val0;
  wire [31:0] nextDiv32Val1 = div32OutValid[1] ? div32OutFn[1] : div32Val1;
  wire [4:0]  nextDiv32Flg0 = div32OutValid[0] ? div32OutFl[0] : div32Flg0;
  wire [4:0]  nextDiv32Flg1 = div32OutValid[1] ? div32OutFl[1] : div32Flg1;

  always @(posedge clock) begin
    if (reset) begin
      st             <= ST_IDLE;
      respValidReg   <= 1'b0;
      flushedDiv     <= 1'b0;
      widenFeed1     <= 1'b0;
      div32Done0     <= 1'b0;
      div32Done1     <= 1'b0;
      curTag         <= 4'b0;
      curElemActive  <= 4'b0;
      curByteMask    <= 8'b0;
      curByteMaskHi  <= 8'b0;
      outResLo       <= 64'b0;
      outResHi       <= 64'b0;
      outMaskRes     <= 4'b0;
      outFflags      <= 5'b0;
      widenFmaOp1    <= 2'b0;
      widenA1        <= 65'b0;
      widenB1        <= 65'b0;
      widenC1        <= 65'b0;
      widenFrm1      <= 3'b0;
      widenPreFlags0 <= 5'b0;
      widenPreFlags1 <= 5'b0;
      div32Val0      <= 32'b0;
      div32Val1      <= 32'b0;
      div32Flg0      <= 5'b0;
      div32Flg1      <= 5'b0;
    end else begin
      widenFeed1 <= 1'b0;

      if (respValidReg && resp_ready) begin
        respValidReg <= 1'b0;
      end

      if (flushedDiv) begin
        if (div32Ready0 && div32Ready1 && div64Ready) begin
          flushedDiv <= 1'b0;
        end
      end

      if (flush) begin
        respValidReg <= 1'b0;
        widenFeed1   <= 1'b0;
        div32Done0   <= 1'b0;
        div32Done1   <= 1'b0;
        if ((st == ST_DIV32) || (st == ST_DIV64)) begin
          flushedDiv <= 1'b1;
        end
        st <= ST_IDLE;
      end else begin
        case (st)
          ST_IDLE: begin
            if (accept) begin
              curTag        <= req_bits_tag;
              curElemActive <= req_bits_elemActive;
              curByteMask   <= req_bits_byteMask;
              curByteMaskHi <= req_bits_byteMaskHi;

              if (isMoveOp) begin
                // Strictly 1-cycle constant-latency bit move / merge
                outResLo     <= moveRes;
                outResHi     <= 64'b0;
                outMaskRes   <= 4'b0;
                outFflags    <= 5'b0;
                respValidReg <= 1'b1;
              end else if (isCvtOp) begin
                outResLo     <= cvtResLo;
                outResHi     <= cvtResHi;
                outMaskRes   <= 4'b0;
                outFflags    <= cvtFlags;
                respValidReg <= 1'b1;
              end else if (isMiscOp) begin
                if (req_bits_sew == 2'd2) begin
                  outResLo   <= {misc32Res[1], misc32Res[0]};
                  outResHi   <= 64'b0;
                  outMaskRes <= {2'b0, misc32Cmp[1], misc32Cmp[0]};
                  outFflags  <= (req_bits_elemActive[0] ? misc32Flg[0] : 5'b0) |
                                (req_bits_elemActive[1] ? misc32Flg[1] : 5'b0);
                end else begin
                  outResLo   <= misc64Res;
                  outResHi   <= 64'b0;
                  outMaskRes <= {3'b0, misc64Cmp};
                  outFflags  <= req_bits_elemActive[0] ? misc64Flg : 5'b0;
                end
                respValidReg <= 1'b1;
              end else if (isFma32) begin
                st <= ST_FMA32;
              end else if (isFma64) begin
                if (req_bits_widening) begin
                  widenFeed1     <= 1'b1;
                  widenFmaOp1    <= fmaOpCode;
                  widenA1        <= fma64A_e1;
                  widenB1        <= fma64B_e1;
                  widenC1        <= fma64C_e1;
                  widenFrm1      <= req_bits_frm;
                  widenPreFlags0 <= preFl0;
                  widenPreFlags1 <= preFl1;
                  st <= ST_FMAW0;
                end else begin
                  st <= ST_FMA64;
                end
              end else if (isDiv32) begin
                div32Done0 <= 1'b0;
                div32Done1 <= 1'b0;
                st <= ST_DIV32;
              end else if (isDiv64) begin
                st <= ST_DIV64;
              end
            end
          end

          ST_FMA32: begin
            if (fma32OutValid[0]) begin
              outResLo     <= {fma32OutFn[1], fma32OutFn[0]};
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= (curElemActive[0] ? fma32OutFl[0] : 5'b0) |
                              (curElemActive[1] ? fma32OutFl[1] : 5'b0);
              respValidReg <= 1'b1;
              st           <= ST_IDLE;
            end
          end

          ST_FMA64: begin
            if (fma64OutValid) begin
              outResLo     <= fma64OutFn;
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= curElemActive[0] ? fma64OutFl : 5'b0;
              respValidReg <= 1'b1;
              st           <= ST_IDLE;
            end
          end

          ST_FMAW0: begin
            if (fma64OutValid) begin
              outResLo  <= fma64OutFn;
              outFflags <= curElemActive[0] ? (widenPreFlags0 | fma64OutFl) : 5'b0;
              st        <= ST_FMAW1;
            end
          end

          ST_FMAW1: begin
            if (fma64OutValid) begin
              outResHi     <= fma64OutFn;
              outMaskRes   <= 4'b0;
              outFflags    <= outFflags | (curElemActive[1] ? (widenPreFlags1 | fma64OutFl) : 5'b0);
              respValidReg <= 1'b1;
              st           <= ST_IDLE;
            end
          end

          ST_DIV32: begin
            if (div32OutValid[0]) begin
              div32Done0 <= 1'b1;
              div32Val0  <= div32OutFn[0];
              div32Flg0  <= div32OutFl[0];
            end
            if (div32OutValid[1]) begin
              div32Done1 <= 1'b1;
              div32Val1  <= div32OutFn[1];
              div32Flg1  <= div32OutFl[1];
            end
            if (nextDiv32Done0 && nextDiv32Done1) begin
              outResLo     <= {nextDiv32Val1, nextDiv32Val0};
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= (curElemActive[0] ? nextDiv32Flg0 : 5'b0) |
                              (curElemActive[1] ? nextDiv32Flg1 : 5'b0);
              respValidReg <= 1'b1;
              div32Done0   <= 1'b0;
              div32Done1   <= 1'b0;
              st           <= ST_IDLE;
            end
          end

          ST_DIV64: begin
            if (div64OutValid) begin
              outResLo     <= div64OutFn;
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= curElemActive[0] ? div64OutFl : 5'b0;
              respValidReg <= 1'b1;
              st           <= ST_IDLE;
            end
          end

          default: st <= ST_IDLE;
        endcase
      end
    end
  end
endmodule
