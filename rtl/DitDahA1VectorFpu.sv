// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT

module DitDahA1FpDelay #(parameter W = 1, parameter N = 1)(
  input clock, enable, input [W-1:0] d, output [W-1:0] q
);
  wire [W-1:0] tap [0:N];
  assign tap[0] = d;
  for (genvar i = 0; i < N; i = i + 1) begin : delay
    reg [W-1:0] value;
    always @(posedge clock) if (enable) value <= tap[i];
    assign tap[i+1] = value;
  end
  assign q = tap[N];
endmodule

// Each node chooses between two independently encoded halves.
module DitDahA1FpClz #(parameter W = 64, localparam L = $clog2(W))(
  input [W-1:0] value, output [L-1:0] count
);
  wire [(1<<L)-1:0] padded = {value, {((1<<L)-W){1'b0}}};
  for (genvar h = 1; h <= L; h = h+1) begin : tree
    localparam HALF = 1 << (h-1);
    for (genvar n = 0; n < (1<<(L-h)); n = n+1) begin : node
      wire emptyHigh = !(|padded[(2*n+1)*HALF +: HALF]);
      wire [h-1:0] zeros;
      assign zeros[h-1] = emptyHigh;
      if (h > 1) assign zeros[h-2:0] = emptyHigh ? tree[h-1].node[2*n].zeros :
                                                   tree[h-1].node[2*n+1].zeros;
    end
  end
  assign count = tree[L].node[0].zeros;
endmodule

// Carry into each digit depends only on lower generate/propagate groups.
module DitDahA1FpAdd #(parameter W = 64, parameter K = 6)(
  input [W-1:0] a, b, input cin, output [W-1:0] sum
);
  localparam N = (W+K-1)/K;
  wire [N-1:0] prop, genCarry;
  for (genvar i = 0; i < N; i = i+1) begin : digit
    localparam B = W-i*K < K ? W-i*K : K;
    wire [B-1:0] x = a[i*K +: B], y = b[i*K +: B];
    assign prop[i] = &(x | y);
    assign genCarry[i] = x > ~y;
    wire [i:0] terms;
    if (i == 0) assign terms[0] = cin;
    else assign terms[0] = cin && (&prop[i-1:0]);
    for (genvar j = 0; j < i; j = j+1) begin : prior
      if (j == i-1) assign terms[j+1] = genCarry[j];
      else assign terms[j+1] = genCarry[j] && (&prop[i-1:j+1]);
    end
    assign sum[i*K +: B] = x + y + (|terms);
  end
endmodule

// Round a normalized significand with guard and sticky bits. A subnormal
// moves the rounding position within the significand; the recoded result
// keeps its normalized representation until the IEEE output register.
module DitDahA1FpRound #(parameter E = 11, parameter S = 53, parameter X = E+3)(
  input clock, enable, input invalid, nan, inf, zero, sign,
  input signed [X-1:0] exponent,
  input [S-1:0] discard, input [S+1:0] sig, input [2:0] rm,
  output reg [E+S:0] result, output reg [4:0] flags
);
  localparam signed [X-1:0] MIN_NORM = (1 << (E-1)) + 2;
  localparam signed [X-1:0] MIN_SUB = MIN_NORM - X'(S-1);
  localparam signed [X-1:0] OVERFLOW_EXP = 6 << (E-2);
  localparam [E:0] INF_EXP = 6 << (E-2);
  localparam [E:0] NAN_EXP = 7 << (E-2);
  wire [S+1:0] mask = {discard, 2'b11};
  wire [S+1:0] guardPos = mask & ~(mask >> 1);
  reg [S-1:0] truncated, incrementBase, unitBit;
  reg guardBit, sticky, oddLsb, rangeGuard, rangeExtra;
  reg signed [X-1:0] expQ;
  reg [2:0] mode;
  reg nv, isNan, isInf, isZero, negative;
  always @(posedge clock) if (enable) begin
    truncated <= sig[S+1:2] & ~discard;
    incrementBase <= sig[S+1:2] | discard;
    unitBit <= guardPos[S:1];
    guardBit <= |(sig & guardPos);
    sticky <= |(sig & (mask >> 1));
    oddLsb <= |(sig & (guardPos << 1));
    rangeGuard <= sig[1];
    rangeExtra <= sig[0];
    {expQ, mode, nv, isNan, isInf, isZero, negative} <=
      {exponent, rm, invalid, nan, inf, zero, sign};
  end

  wire inexact = guardBit || sticky;
  wire directed = (mode == 2 && negative) || (mode == 3 && !negative);
  wire nearest = mode == 0 || mode == 4;
  wire increment = (directed && inexact) ||
      (nearest && expQ >= MIN_SUB-1 && guardBit && (mode == 4 || sticky || oddLsb));
  wire [S-1:0] increased;
  DitDahA1FpAdd #(S) incSig(incrementBase, {S{1'b0}}, 1'b1, increased);
  wire carry = increment && (&incrementBase);
  wire [S-1:0] rounded = increment ? increased[S-1:0] :
                         truncated | ((mode == 6 && inexact) ? unitBit : {S{1'b0}});
  wire overflow = (expQ >= OVERFLOW_EXP) ||
                  (expQ == OVERFLOW_EXP-1 && carry);
  // At the normal boundary, test tininess after rounding to full precision.
  wire tiny = expQ < MIN_NORM && !(expQ == MIN_NORM-1 && carry && guardBit &&
                ((nearest && rangeGuard) || (directed && (rangeGuard || rangeExtra))));
  wire belowMin = expQ < MIN_SUB && !(expQ == MIN_SUB-1 && carry);
  wire [E:0] expRounded = carry ? expQ[E:0] + 1'b1 : expQ[E:0];
  always @(posedge clock) if (enable) begin
    flags <= 5'b0;
    if (nv || isNan) begin
      result <= {1'b0, NAN_EXP, 1'b1, {(S-2){1'b0}}};
      flags[4] <= nv;
    end else if (isInf) begin
      result <= {negative, INF_EXP, {(S-1){1'b0}}};
    end else if (isZero) begin
      result <= {negative, {(E+S){1'b0}}};
    end else if (overflow) begin
      result <= (nearest || directed) ? {negative, INF_EXP, {(S-1){1'b0}}} :
                                       {negative, (INF_EXP - 1'b1), {(S-1){1'b1}}};
      flags <= 5'b00101;
    end else if (belowMin) begin
      result <= {negative, (directed || mode == 6) ? (E+1)'(MIN_SUB) : {(E+1){1'b0}}, {(S-1){1'b0}}};
      flags <= 5'b00011;
    end else begin
      result <= {negative, expRounded, rounded[S-2:0]};
      flags <= {3'b0, tiny && inexact, inexact};
    end
  end
endmodule

// Reduce partial products without propagating carries between bit positions.
module DitDahA1FpCompress #(parameter W = 106, parameter N = 16)(
  input [N*W-1:0] terms, output [W-1:0] sum, carry
);
  if (N == 2) begin
    assign {carry, sum} = terms;
  end else begin
    localparam GROUPS = N / 3;
    localparam REST = N % 3;
    wire [(2*GROUPS+REST)*W-1:0] nextTerms;
    for (genvar i = 0; i < GROUPS; i = i+1) begin : groupTerms
      wire [W-1:0] a, b, c;
      assign {a, b, c} = terms[3*i*W +: 3*W];
      assign nextTerms[2*i*W +: W] = a ^ b ^ c;
      assign nextTerms[(2*i+1)*W +: W] = ((a & b) | (a & c) | (b & c)) << 1;
    end
    if (REST != 0) assign nextTerms[2*GROUPS*W +: REST*W] = terms[3*GROUPS*W +: REST*W];
    DitDahA1FpCompress #(W, 2*GROUPS+REST) reduce(nextTerms, sum, carry);
  end
endmodule

module DitDahA1VectorFmaPipe #(parameter E = 11, parameter S = 53)(
  input clock, enable, reset, inValid, input [1:0] operation,
  input [E+S:0] a, b, c, input [2:0] roundingMode,
  output outValid, output [E+S:0] result, output [4:0] flags
);
  reg [E+S:0] operandA, operandB, operandC;
  reg [1:0] op;
  reg [2:0] rm;
  always @(posedge clock) if (enable) {operandA, operandB, operandC, op, rm} <= {a, b, c, operation, roundingMode};
  // Recoded exponent prefixes identify zero, infinity and NaN without unpacking.
  wire [2:0] kindA = operandA[E+S-1 -: 3], kindB = operandB[E+S-1 -: 3], kindC = operandC[E+S-1 -: 3];
  wire zeroAB = kindA == 0 || kindB == 0;
  wire infAB = kindA == 6 || kindB == 6;
  wire signAB = operandA[E+S] ^ operandB[E+S] ^ op[1];
  wire signC = operandC[E+S] ^ op[0];
  wire nan = kindA == 7 || kindB == 7 || kindC == 7;
  wire invalid = (kindA == 7 && !operandA[S-2]) || (kindB == 7 && !operandB[S-2]) ||
                 (kindC == 7 && !operandC[S-2]) || (zeroAB && infAB) ||
                 (!nan && infAB && kindC == 6 && signAB != signC);
  wire [S-1:0] left = {kindA != 0, operandA[S-2:0]};
  wire [S-1:0] right = {kindB != 0, operandB[S-2:0]};
  localparam N = S > 32 ? 6 : 4;
  localparam LIMB = (S+N-1)/N;
  localparam P = 2*S;
  wire [N*LIMB-1:0] lhs = (N*LIMB)'(left), rhs = (N*LIMB)'(right);
  wire [N*N*P-1:0] terms;
  for (genvar i = 0; i < N; i = i+1) begin : row
    for (genvar j = 0; j < N; j = j+1) begin : column
      reg [2*LIMB-1:0] product;
      always @(posedge clock) if (enable) product <= lhs[i*LIMB +: LIMB] * rhs[j*LIMB +: LIMB];
      assign terms[(N*i+j)*P +: P] = P'(product) << ((i+j)*LIMB);
    end
  end
  wire [P-1:0] sum, carry;
  DitDahA1FpCompress #(P, N*N) reduce(terms, sum, carry);
  reg [P-1:0] sumQ, carryQ, product;
  wire [P-1:0] productSum;
  DitDahA1FpAdd #(P) addProduct(sumQ, carryQ, 1'b0, productSum);
  always @(posedge clock) if (enable) begin
    {sumQ, carryQ} <= {sum, carry};
    product <= productSum;
  end

  localparam EW = E+3;
  reg signed [EW-1:0] prodExp, addExp;
  reg [S-1:0] addSig;
  reg pZero, cZero, pSign, cSign;
  always @(posedge clock) if (enable) begin
    prodExp <= EW'(operandA[E+S-1:S-1]) + EW'(operandB[E+S-1:S-1]) - (1<<E);
    addExp <= EW'(operandC[E+S-1:S-1]);
    addSig <= {kindC != 0, operandC[S-2:0]};
    {pZero, cZero, pSign, cSign} <= {zeroAB, kindC == 0, signAB, signC};
  end
  // The common binary point is at 2*S+1. Three extra low bits retain
  // guard, round and sticky information when the smaller operand shifts.
  localparam W = P+5;
  localparam D = $clog2(W);
  wire signed [EW-1:0] difference = prodExp - addExp;
  wire useC = pZero || (!cZero && difference < 0);
  wire [EW-1:0] gap = useC ? -difference : difference;
  reg [D-1:0] distance;
  reg [S-1:0] alignedC;
  reg dominantC, primarySign, subtract;
  reg signed [EW-1:0] baseExp;
  always @(posedge clock) if (enable) begin
    distance <= gap >= W ? D'(W) : gap[D-1:0];
    baseExp <= useC ? addExp : prodExp;
    {alignedC, dominantC, primarySign, subtract} <= {addSig, useC, useC ? cSign : pSign, pSign ^ cSign};
  end
  wire [D-1:0] shift;
  wire [S-1:0] cSig;
  wire chooseC;
  DitDahA1FpDelay #(D+S+1) alignControl(clock, enable, {distance, alignedC, dominantC}, {shift, cSig, chooseC});
  wire [W-1:0] prodExt = {2'b0, product, 3'b0};
  wire [W-1:0] cExt = {3'b0, cSig, {(S+2){1'b0}}};
  wire [W-1:0] largeMag = chooseC ? cExt : prodExt;
  wire [W-1:0] smallMag = chooseC ? prodExt : cExt;
  wire [W-1:0] shifted = smallMag >> shift;
  wire [W-1:0] lostMask = ~({W{1'b1}} << shift);
  reg [W-1:0] largeQ, smallQ, total;
  always @(posedge clock) if (enable) {largeQ, smallQ} <= {largeMag, shifted[W-1:1], shifted[0] || (|(smallMag & lostMask))};
  wire sub;
  DitDahA1FpDelay #(1,2) alignSub(clock, enable, subtract, sub);
  wire [W-1:0] combined;
  DitDahA1FpAdd #(W) addAligned(largeQ, smallQ ^ {W{sub}}, sub, combined);
  always @(posedge clock) if (enable) total <= combined;
  wire [W-1:0] magnitude;
  for (genvar lo = 0; lo < W; lo = lo+6) begin : absoluteDigit
    localparam N = W-lo < 6 ? W-lo : 6;
    reg complement;
    reg [N-1:0] digit, localAbs;
    if (lo == 0) begin
      always @(posedge clock) if (enable) complement <= 1'b0;
    end else begin
      always @(posedge clock) if (enable) complement <= total[W-1] && (|total[lo-1:0]);
    end
    always @(posedge clock) if (enable) begin
      digit <= total[lo +: N];
      localAbs <= total[W-1] ? -total[lo +: N] : total[lo +: N];
    end
    assign magnitude[lo +: N] = complement ? ~digit : localAbs;
  end
  wire [D-1:0] leading;
  DitDahA1FpClz #(W) clz(magnitude, leading);
  reg [W-1:0] normMagnitude;
  reg [D-1:0] normLeading;
  always @(posedge clock) if (enable) {normMagnitude, normLeading} <= {magnitude, leading};
  wire [W-1:0] normalized = normMagnitude << normLeading;
  reg [S+1:0] sig;
  reg signed [EW-1:0] exponent;
  wire signed [EW-1:0] commonExp;
  DitDahA1FpDelay #(EW,5) alignExp(clock, enable, baseExp, commonExp);
  always @(posedge clock) if (enable) begin
    sig <= {normalized[W-1 -: S+1], |normalized[W-S-2:0]};
    exponent <= commonExp + 3 - EW'(normLeading);
  end

  wire primary;
  DitDahA1FpDelay #(1,3) alignSign(clock, enable, primarySign, primary);
  wire sumSign;
  DitDahA1FpDelay #(1,2) absSign(clock, enable, primary ^ total[W-1], sumSign);
  wire infSign = infAB ? signAB : signC;
  wire zeroSign = signAB == signC ? signAB : rm == 2;
  wire inf, nanQ, invalidQ, specialSign, cancelSign;
  wire [2:0] mode;
  DitDahA1FpDelay #(8,7) alignClass(clock, enable,
    {infAB || kindC == 6, nan, invalid, infSign, zeroSign, rm},
    {inf, nanQ, invalidQ, specialSign, cancelSign, mode});
  reg infOut, nanOut, invalidOut, zeroOut, signOut;
  reg [2:0] roundMode;
  always @(posedge clock) if (enable) begin
    {infOut, nanOut, invalidOut, zeroOut, roundMode} <= {inf, nanQ, invalidQ, normMagnitude == 0, mode};
    signOut <= inf ? specialSign : normMagnitude == 0 ? cancelSign : sumSign;
  end
  wire [S-1:0] discard;
  for (genvar j = 0; j < S; j = j+1)
    assign discard[j] = exponent < $signed(EW'((1<<(E-1))+2-j));
  DitDahA1FpRound #(E,S) roundResult(clock, enable, invalidOut, nanOut, infOut, zeroOut, signOut,
    exponent, discard, sig, roundMode, result, flags);

  // Widening issues adjacent elements, so keep their valid bits independent.
  reg [10:0] valid;
  always @(posedge clock) if (reset) valid <= 0; else if (enable) valid <= {valid[9:0], inValid};
  assign outValid = valid[10];
endmodule

module DitDahA1VectorEst7 #(parameter W = 32)(
  input          clock,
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

  wire [$clog2(F)-1:0] lz;
  DitDahA1FpClz #(F) count(frac, lz);

  localparam integer RSQRT_BIAS_I = 3 * BIAS - 1;
  localparam integer REC_BIAS_I   = 2 * BIAS - 1;
  localparam signed [E+2:0] RSQRT_BIAS = RSQRT_BIAS_I[E+2:0];
  localparam signed [E+2:0] REC_BIAS   = REC_BIAS_I[E+2:0];
  localparam signed [E+2:0] NEG_ONE_S  = -1;
  localparam signed [E+2:0] ZERO_S     = 0;

  wire [F-1:0] coarse = frac << {lz[$clog2(F)-1:3], 3'b0};
  reg [14:0] window;
  reg [2:0] fine;
  always @(posedge clock) begin
    window <= isSub ? coarse[F-2 -: 15] : frac[F-1 -: 15];
    fine <= isSub ? lz[2:0] : 3'b0;
  end
  wire [14:0] normalized = window << fine;
  reg [6:0] recIdx;
  reg signed [E+2:0] normExp;
  reg recOp, neg, nanQ, snanQ, zeroQ, infQ;
  reg [2:0] mode;
  always @(posedge clock) begin
    recIdx <= normalized[14:8];
    normExp <= isSub ? -$signed((E+3)'(lz)) : $signed({3'b0, exp});
    {recOp, neg, nanQ, snanQ, zeroQ, infQ, mode} <= {isRec7, sign, isNaN, isSNaN, isZero, isInf, frm};
  end
  wire [6:0] rsqrtIdx = {normExp[0], recIdx[6:1]};
  wire [6:0] rsqrtSig, recSig;
  for (genvar b = 0; b < 7; b = b+1) begin : tableColumn
    wire [127:0] rsqrtBits, recBits;
    for (genvar i = 0; i < 128; i = i+1) begin
      localparam [6:0] RSQRT = rsqrt7Table(i[6:0]);
      localparam [6:0] REC = rec7Table(i[6:0]);
      assign rsqrtBits[i] = RSQRT[b];
      assign recBits[i] = REC[b];
    end
    assign rsqrtSig[b] = rsqrtBits[rsqrtIdx];
    assign recSig[b] = recBits[recIdx];
  end

  wire signed [E+2:0] rsqrtExpFull = RSQRT_BIAS - normExp;
  wire [E-1:0]        rsqrtExpOut  = rsqrtExpFull[E:1];

  wire signed [E+2:0] recExpFull   = REC_BIAS - normExp;

  wire ovfToInf = (mode == 3'd0) || (mode == 3'd4) ||
                  ((mode == 3'd2) && neg) ||
                  ((mode == 3'd3) && !neg);
  wire [W-1:0] recOvfVal = ovfToInf ? {neg, {E{1'b1}}, {F{1'b0}}} : {neg, MAX_FINITE_MAG[W-2:0]};

  reg [W-1:0] outReg;
  reg [4:0]   flagsReg;

  always @* begin
    outReg   = {W{1'b0}};
    flagsReg = 5'b00000;
    if (!recOp) begin
      // vfrsqrt7.v
      if (nanQ) begin
        outReg   = CANON_NAN;
        flagsReg = snanQ ? 5'b10000 : 5'b00000;
      end else if (zeroQ) begin
        outReg   = {neg, {E{1'b1}}, {F{1'b0}}};
        flagsReg = 5'b01000; // DZ
      end else if (neg) begin
        outReg   = CANON_NAN;
        flagsReg = 5'b10000; // NV
      end else if (infQ) begin
        outReg   = {W{1'b0}};
        flagsReg = 5'b00000;
      end else begin
        outReg   = {1'b0, rsqrtExpOut, rsqrtSig, {(F - 7){1'b0}}};
        flagsReg = 5'b00000;
      end
    end else begin
      // vfrec7.v
      if (nanQ) begin
        outReg   = CANON_NAN;
        flagsReg = snanQ ? 5'b10000 : 5'b00000;
      end else if (zeroQ) begin
        outReg   = {neg, {E{1'b1}}, {F{1'b0}}};
        flagsReg = 5'b01000; // DZ
      end else if (infQ) begin
        outReg   = {neg, {(W - 1){1'b0}}};
        flagsReg = 5'b00000;
      end else if (normExp < NEG_ONE_S) begin
        outReg   = recOvfVal;
        flagsReg = 5'b00101; // OF | NX
      end else if (recExpFull == ZERO_S) begin
        outReg   = {neg, {E{1'b0}}, 1'b1, recSig, {(F - 8){1'b0}}};
        flagsReg = 5'b00000;
      end else if (recExpFull == NEG_ONE_S) begin
        outReg   = {neg, {E{1'b0}}, 2'b01, recSig, {(F - 9){1'b0}}};
        flagsReg = 5'b00000;
      end else begin
        outReg   = {neg, recExpFull[E-1:0], recSig, {(F - 7){1'b0}}};
        flagsReg = 5'b00000;
      end
    end
  end

  assign out   = outReg;
  assign flags = flagsReg;
endmodule

module DitDahA1VectorElemMisc #(parameter W = 32)(
  input          clock,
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

  wire nan2  = (&vs2[W-2:S-1]) && (|vs2[S-2:0]);
  wire nan1  = (&vs1[W-2:S-1]) && (|vs1[S-2:0]);
  wire zero2 = (vs2[W-2:0] == {(W - 1){1'b0}});
  wire zero1 = (vs1[W-2:0] == {(W - 1){1'b0}});

  wire unordered = nan1 || nan2;
  wire signaling = op >= OP_CMPLT && op <= OP_CMPGE;
  wire [4:0] cmpFlags = {(nan1 && !vs1[S-2]) || (nan2 && !vs2[S-2]) || (signaling && unordered), 4'b0};
  reg magLess, bitsEqual, bothZero, anyNan;
  always @(posedge clock) begin
    magLess <= vs2[W-2:0] < vs1[W-2:0];
    bitsEqual <= vs1 == vs2;
    bothZero <= zero1 && zero2;
    anyNan <= unordered;
  end
  wire eq = !anyNan && (bitsEqual || bothZero);
  wire less = vs2[W-1] != vs1[W-1] ? vs2[W-1] : magLess ^ vs2[W-1];
  wire lt = !anyNan && !eq && less;
  wire gt = !anyNan && !eq && !less;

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
  DitDahA1VectorEst7 #(W) estUnit(clock, vs2, frm, op == OP_REC7, estOut, estFlags);

  reg [W-1:0] resReg;
  reg         cmpReg;
  reg [4:0]   flgReg;

  always @* begin
    resReg = {W{1'b0}};
    cmpReg = 1'b0;
    flgReg = 5'b00000;
    case (op)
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

  wire useEstimate;
  wire [W-1:0] otherResult;
  wire [4:0] otherFlags;
  DitDahA1FpDelay #(W+7) capture(clock, 1'b1,
    {op == OP_RSQRT7 || op == OP_REC7, resReg, cmpReg, flgReg},
    {useEstimate, otherResult, cmpResult, otherFlags});
  assign result = useEstimate ? estOut : otherResult;
  assign flags = useEstimate ? estFlags : otherFlags;
endmodule

// Align the binary point before making the signed rounding and saturation decision.
module DitDahA1FpToInt #(parameter E = 11, parameter S = 53, parameter W = 64)(
  input clock, input [E+S:0] rec, input [2:0] rm, input signedOut,
  output reg [W-1:0] result, output reg [4:0] flags
);
  wire [E:0] exp = rec[E+S-1:S-1];
  wire [S-2:0] fraction = rec[S-2:0];
  wire [2:0] kind = exp[E -: 3];
  wire [W+S-1:0] shifted = (W+S)'({1'b1, fraction}) << exp[$clog2(W)-1:0];
  wire geOne = exp[E], half = exp == (1<<E)-1;
  reg [W-1:0] whole;
  reg guardBit, sticky, huge, nan, negative, isSigned;
  reg nearest, away, directed;
  always @(posedge clock) begin
    whole <= geOne ? shifted[S-1 +: W] : {W{1'b0}};
    guardBit <= geOne ? shifted[S-2] : half;
    sticky <= geOne ? |shifted[S-3:0] : half ? |fraction : kind != 0;
    huge <= exp >= (1<<E)+W;
    {nan, negative, isSigned} <= {kind == 7, rec[E+S], signedOut};
    nearest <= rm == 0;
    away <= rm == 4;
    directed <= (rm == 2 && rec[E+S]) || (rm == 3 && !rec[E+S]);
  end
  wire inexact = guardBit || sticky;
  wire inc = (nearest && guardBit && (sticky || whole[0])) || (away && guardBit) || (inexact && directed);
  wire [W-1:0] limit = negative && !nan ? {isSigned, {(W-1){1'b0}}} : {~isSigned, {(W-1){1'b1}}};
  reg overLimit, atLimit, roundUp, inexactQ, negateCarry;
  reg [W-1:0] limitQ, baseQ, localCarry;
  reg [W/8-1:0] groupCarry;
  wire [W-1:0] carry;
  always @(posedge clock) begin
    overLimit <= huge || whole > limit;
    atLimit <= whole == limit;
    {roundUp, inexactQ, negateCarry} <= {inc, inexact, inc ^ negative};
    limitQ <= limit;
    baseQ <= whole ^ {W{negative}};
  end
  for (genvar g = 0; g < W/8; g = g+1) begin
    wire [7:0] octet = whole[8*g +: 8];
    always @(posedge clock) groupCarry[g] <= negative ? !(|octet) : (&octet);
    wire previous;
    if (g == 0) assign previous = 1'b1;
    else assign previous = &groupCarry[g-1:0];
    for (genvar b = 0; b < 8; b = b+1) begin
      if (b == 0) always @(posedge clock) localCarry[8*g+b] <= 1'b1;
      else always @(posedge clock) localCarry[8*g+b] <= negative ? !(|octet[b-1:0]) : (&octet[b-1:0]);
      assign carry[8*g+b] = localCarry[8*g+b] && previous;
    end
  end
  wire overflow = overLimit || (atLimit && roundUp);
  always @(posedge clock) begin
    result <= overflow ? limitQ : baseQ ^ (carry & {W{negateCarry}});
    flags <= {overflow, 3'b0, !overflow && inexactQ};
  end
endmodule

module DitDahA1FpConvertElement #(
  parameter IW = 32, parameter OW = 64,
  localparam IE = IW == 64 ? 11 : IW == 32 ? 8 : 5,
  localparam OE = OW == 64 ? 11 : OW == 32 ? 8 : 5,
  localparam IS = IW-IE, localparam OS = OW-OE,
  localparam X = (IE > OE ? IE : OE)+3
)(
  input clock, input [IW-1:0] bits, input signedInt, fromInt, toInt,
  input [2:0] rm, output [OW-1:0] result, output [4:0] flags
);
  wire [IW:0] encoded;
  fNToRecFN #(IE, IS) encode(bits, encoded);
  wire negative = signedInt && bits[IW-1];
  wire [IW-1:0] negated;
  DitDahA1FpAdd #(IW) negate(~bits, {IW{1'b0}}, 1'b1, negated);
  reg [IW-1:0] magnitude;
  reg intSign, intInput, signedOutput;
  reg [IW:0] rec;
  reg [2:0] mode;
  always @(posedge clock) begin
    magnitude <= negative ? negated : bits;
    {intSign, intInput, signedOutput, rec, mode} <= {negative, fromInt, signedInt, encoded, rm};
  end

  wire [$clog2(IW)-1:0] leading;
  DitDahA1FpClz #(IW) count(magnitude, leading);
  wire [IW-1:0] intNorm = magnitude << leading;
  wire [2:0] kind = rec[IW-1 -: 3];
  wire [IW-1:0] fpNorm = {1'b1, rec[IS-2:0], {IE{1'b0}}};
  wire [IW-1:0] normalized = intInput ? intNorm : fpNorm;
  wire [X-1:0] intExp = X'((1<<OE) + IW-1) - X'(leading);
  wire [X-1:0] fpExp = X'(rec[IW-1:IS-1]) + ((1<<OE)-(1<<IE));
  wire signed [X-1:0] exponent = intInput ? intExp : fpExp;
  wire nan = !intInput && kind == 7;
  wire inf = !intInput && kind == 6;
  wire zero = intInput ? !(|magnitude) : kind == 0;
  wire sign = intInput ? intSign : rec[IW];
  wire [OS+1:0] sig;
  if (IW > OS+1) assign sig = {normalized[IW-1 -: OS+1], |normalized[IW-OS-2:0]};
  else assign sig = {normalized, {(OS+2-IW){1'b0}}};

  wire [OS-1:0] discard;
  for (genvar j = 0; j < OS; j = j+1) begin
    if (IE > OE) assign discard[j] = !intInput &&
        rec[IW-1:IS-1] < (1<<IE)-(1<<(OE-1))+2-j;
    else assign discard[j] = 1'b0;
  end
  wire [OW:0] rounded;
  wire [4:0] fpFlags;
  reg [4:0] special;
  reg signed [X-1:0] expQ;
  reg [OS-1:0] discardQ;
  reg [OS+1:0] sigQ;
  reg [2:0] modeQ;
  always @(posedge clock) begin
    special <= {nan && !rec[IS-2], nan, inf, zero, sign};
    {expQ, discardQ, sigQ, modeQ} <= {exponent, discard, sig, mode};
  end
  DitDahA1FpRound #(OE, OS, X) roundFloat(clock, 1'b1, special[4], special[3], special[2], special[1], special[0],
      expQ, discardQ, sigQ, modeQ, rounded, fpFlags);
  wire [OW-1:0] fpResult;
  recFNToFN #(OE,OS) decode(rounded, fpResult);

  wire [OW-1:0] intResult;
  wire [4:0] intFlags;
  DitDahA1FpToInt #(IE,IS,OW) toFixed(clock, rec, mode, signedOutput, intResult, intFlags);
  wire selectInt;
  DitDahA1FpDelay #(1,4) alignSelect(clock, 1'b1, toInt, selectInt);
  assign result = selectInt ? intResult : fpResult;
  assign flags = selectInt ? intFlags : fpFlags;
endmodule

module DitDahA1VectorCvt #(parameter ZVFHMIN = 1)(
  input clock, input [5:0] op, input [1:0] sew, input [2:0] frm,
  input widening, narrowing, input [63:0] vs2, vs2Hi, input [3:0] elemActive,
  output [63:0] result, resultHi, output [4:0] fflags
);
  localparam [5:0] XUF = 31, XF = 32, FXU = 33, FX = 34, RTZXU = 35, RTZX = 36, FF = 37, ROD = 38;
  wire signedInt = op == XF || op == FX || op == RTZX;
  wire fromInt = op == FXU || op == FX;
  wire toInt = op == XUF || op == XF || op == RTZXU || op == RTZX;
  wire floatCast = op == FF || op == ROD;
  wire intOp = toInt || fromInt;
  wire halfCast = ZVFHMIN != 0 && floatCast;
  wire [2:0] rm = op == RTZX || op == RTZXU ? 3'd1 : frm;
  wire [127:0] source = {vs2Hi, vs2};
  wire [127:0] words [0:5];
  wire [4:0] exceptions [0:5];
  // Low to high: 16->32, 32->16, 32->32, 32->64, 64->32, 64->64.
  wire [5:0] selectFormat;
  wire [3:0] active;
  DitDahA1FpDelay #(10,4) alignFormat(clock, 1'b1,
    {sew == 3 && intOp, sew == 2 && !widening && narrowing && (intOp || floatCast),
     sew == 2 && widening && (intOp || floatCast), sew == 2 && !widening && !narrowing && intOp,
     sew == 1 && !widening && narrowing && (toInt || halfCast), sew == 1 && widening && (fromInt || halfCast),
     elemActive}, {selectFormat, active});
  for (genvar f = 0; f < 6; f = f+1) begin : format
    localparam IW = f == 0 ? 16 : f < 4 ? 32 : 64;
    localparam OW = f == 1 ? 16 : f == 3 || f == 5 ? 64 : 32;
    localparam N = f < 2 ? 4 : f == 5 ? 1 : 2;
    wire integerInput = IW == OW || (IW == 16 && ZVFHMIN == 0) || (OW != 16 && fromInt);
    wire integerOutput = IW != 16 && (toInt || (OW == 16 && ZVFHMIN == 0));
    wire [2:0] mode = f == 4 && op == ROD ? 3'd6 : rm;
    wire [OW*N-1:0] elements;
    wire [4:0] fl [0:3];
    for (genvar j = 0; j < 4; j = j+1) begin : element
      if (j < N) begin
        wire [4:0] status;
        DitDahA1FpConvertElement #(IW, OW) convert(clock, source[IW*j +: IW],
          signedInt, integerInput, integerOutput, mode, elements[OW*j +: OW], status);
        assign fl[j] = active[j] ? status : 5'b0;
      end else assign fl[j] = 5'b0;
    end
    assign words[f] = selectFormat[f] ? 128'(elements) : 128'b0;
    assign exceptions[f] = selectFormat[f] ? fl[0] | fl[1] | fl[2] | fl[3] : 5'b0;
  end
  assign {resultHi,result} = words[0] | words[1] | words[2] | words[3] | words[4] | words[5];
  assign fflags = exceptions[0] | exceptions[1] | exceptions[2] | exceptions[3] | exceptions[4] | exceptions[5];
endmodule

module DitDahA1FpEncode #(parameter E = 11, parameter S = 53)(
  input clock, enable, input [E+S-1:0] bits, output reg [E+S:0] result
);
  localparam F = S-1;
  localparam [E:0] BIAS = (1 << (E-1)) + 1;
  wire [E-1:0] exponent = bits[F +: E];
  wire [F-1:0] fraction = bits[F-1:0];
  wire [$clog2(F)-1:0] leading;
  DitDahA1FpClz #(F) count(fraction, leading);
  wire [F-1:0] normalized = (fraction << leading) << 1;
  wire [E:0] normalExp = {1'b0, exponent} + BIAS;
  wire [F:0] first;
  assign first[F] = !(|fraction);
  for (genvar n = 0; n < F; n = n+1) begin
    if (n == 0) assign first[n] = fraction[F-1];
    else assign first[n] = fraction[F-1-n] && !(|fraction[F-1 -: n]);
  end
  wire [E:0] subExp;
  for (genvar b = 0; b <= E; b = b+1) begin
    wire [F:0] terms;
    for (genvar n = 0; n <= F; n = n+1)
      assign terms[n] = first[n] && (((BIAS-n) >> b) & 1) && (n < F || b < E-2);
    assign subExp[b] = |terms;
  end
  wire [E:0] specialExp = {2'b11, |fraction, {(E-2){1'b0}}};
  always @(posedge clock) if (enable) result <= {bits[E+S-1],
    exponent == 0 ? subExp : (&exponent) ? specialExp : normalExp,
    exponent == 0 ? normalized : fraction};
endmodule

module DitDahA1FpDivSqrt #(parameter E = 11, parameter S = 53)(
  input clock, reset, flush, input inValid, sqrt, input [E+S:0] a, b, input [2:0] rm,
  output ready, outValid, output [E+S-1:0] result, output [4:0] flags
);
  wire rawValid, nv, dz, nan, inf, zero, sign;
  wire [2:0] rawMode;
  wire signed [E+1:0] rawExp;
  wire [S+2:0] rawSig;
  divSqrtRecFNToRaw_small #(E,S,0) divide(~reset, clock, 1'b1, ready,
    inValid && !flush, sqrt, a, b, rm, rawValid, , rawMode, nv, dz, nan, inf, zero, sign, rawExp, rawSig);

  reg signed [E+2:0] exponent;
  reg [S+1:0] sig;
  reg invalid, isNan, isInf, isZero, negative;
  reg [2:0] mode;
  always @(posedge clock) begin
    exponent <= (E+3)'(rawExp) + $signed((E+3)'(rawSig[S+2]));
    sig <= rawSig[S+2] ? {rawSig[S+2:2], |rawSig[1:0]} : rawSig[S+1:0];
    {invalid, isNan, isInf, isZero, negative, mode} <= {nv, nan, inf || dz, zero, sign, rawMode};
  end

  wire [S-1:0] discard;
  for (genvar j = 0; j < S; j = j+1)
    assign discard[j] = exponent < $signed((E+3)'((1<<(E-1))+2-j));
  wire [E+S:0] rec;
  wire [4:0] roundFlags;
  DitDahA1FpRound #(E,S) roundResult(clock, 1'b1, invalid, isNan, isInf, isZero, negative,
    exponent, discard, sig, mode, rec, roundFlags);
  recFNToFN #(E,S) decode(rec, result);

  reg [2:0] valid;
  always @(posedge clock) valid <= reset || flush ? 0 : {valid[1:0], rawValid};
  assign outValid = valid[2];
  wire divideByZero;
  DitDahA1FpDelay #(1,3) alignException(clock, 1'b1, dz, divideByZero);
  assign flags = {roundFlags[4], divideByZero, roundFlags[2:0]};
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

  reg [5:0] cmdOp;
  reg [1:0] cmdSew;
  reg [2:0] cmdFrm;
  reg cmdWidening;
  reg cmdNarrowing;
  reg cmdMasked;
  reg [63:0] cmdVs1;
  reg [63:0] cmdVs2;
  reg [63:0] cmdVs2Hi;
  reg [63:0] cmdVd;
  reg [3:0] cmdMask;

  // Classify the accepted request.
  wire isFmaOp = (cmdOp <= OP_MUL) ||
                 ((cmdOp >= OP_MACC) && (cmdOp <= OP_SUBW));
  wire isDivOp = (cmdOp == OP_DIV) || (cmdOp == OP_RDIV) || (cmdOp == OP_SQRT);
  wire isCvtOp = (cmdOp >= OP_CVT_XU_F) && (cmdOp <= OP_CVT_ROD_FF);
  wire isMoveOp = (cmdOp == OP_MERGE) || (cmdOp == OP_MOVE_BITS);
  wire isMiscOp = !isFmaOp && !isDivOp && !isCvtOp && !isMoveOp;

  wire isFma32 = isFmaOp && (cmdSew == 2'd2) && !cmdWidening;
  wire isFma64 = isFmaOp && ((cmdSew == 2'd3) || cmdWidening);
  wire isDiv32 = isDivOp && (cmdSew == 2'd2);
  wire isDiv64 = isDivOp && (cmdSew == 2'd3);

  // FSM state
  localparam [3:0] ST_IDLE   = 4'd0;
  localparam [3:0] ST_FMA32  = 4'd1;
  localparam [3:0] ST_FMA64  = 4'd2;
  localparam [3:0] ST_FMAW0  = 4'd3;
  localparam [3:0] ST_FMAW1  = 4'd4;
  localparam [3:0] ST_DIV32  = 4'd5;
  localparam [3:0] ST_DIV64  = 4'd6;

  localparam [3:0] ST_ENCODE = 4'd7, ST_ISSUE = 4'd8, ST_CVT = 4'd9, ST_EST = 4'd10;
  reg [3:0]  st;
  reg [3:0] cvtValid;
  always @(posedge clock) cvtValid <= reset || flush ? 0 : {cvtValid[2:0], st == ST_ENCODE};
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

  // Issue both widening elements from the held request on successive clocks.
  reg widenFeed1;
  reg [4:0] widenPreFlags0, widenPreFlags1;

  // The two FP32 dividers can finish on different clocks.
  reg        div32Done0, div32Done1;
  reg [31:0] div32Val0, div32Val1;
  reg [4:0]  div32Flg0, div32Flg1;

  // Divider ready wires
  wire div32Ready0, div32Ready1, div64Ready;
  wire accept = req_valid && req_ready && !flush;

  wire streamRequest = !req_bits_widening && req_bits_sew[1] &&
                       (req_bits_op <= OP_MUL || (req_bits_op >= OP_MACC && req_bits_op <= OP_NMSUB));
  reg [12:0] streamValid;
  wire streamOut = streamValid[12];
  wire advance = !streamOut || resp_ready;
  always @(posedge clock)
    if (reset || flush) streamValid <= 0;
    else if (advance) streamValid <= {streamValid[11:0], accept && streamRequest};

  wire [3:0] streamTag;
  wire [7:0] streamMask, streamMaskHi;
  wire [1:0] streamActive;
  wire streamDouble;
  DitDahA1FpDelay #(23,13) responseControl(clock, advance,
    {req_bits_tag, req_bits_byteMask, req_bits_byteMaskHi, req_bits_elemActive[1:0], req_bits_sew[0]},
    {streamTag, streamMask, streamMaskHi, streamActive, streamDouble});

  always @(posedge clock) begin
    if (accept) begin
      curTag <= req_bits_tag;
      cmdOp <= req_bits_op;
      cmdSew <= req_bits_sew;
      cmdFrm <= req_bits_frm;
      cmdWidening <= req_bits_widening;
      cmdNarrowing <= req_bits_narrowing;
      cmdMasked <= req_bits_masked;
      cmdVs1 <= req_bits_vs1;
      cmdVs2 <= req_bits_vs2;
      cmdVs2Hi <= req_bits_vs2Hi;
      cmdVd <= req_bits_vd;
      cmdMask <= req_bits_mask;
      curElemActive <= req_bits_elemActive;
      curByteMask <= req_bits_byteMask;
      curByteMaskHi <= req_bits_byteMaskHi;
    end
  end
  wire issue = st == ST_ISSUE && !flush;

  // Element comparisons, estimates, conversions and moves
  wire [31:0] misc32Res [0:1];
  wire        misc32Cmp [0:1];
  wire [4:0]  misc32Flg [0:1];
  DitDahA1VectorElemMisc #(32) misc32_0(
    clock, cmdOp, cmdVs2[31:0], cmdVs1[31:0], cmdFrm,
    misc32Res[0], misc32Cmp[0], misc32Flg[0]
  );
  DitDahA1VectorElemMisc #(32) misc32_1(
    clock, cmdOp, cmdVs2[63:32], cmdVs1[63:32], cmdFrm,
    misc32Res[1], misc32Cmp[1], misc32Flg[1]
  );

  wire [63:0] misc64Res;
  wire        misc64Cmp;
  wire [4:0]  misc64Flg;
  DitDahA1VectorElemMisc #(64) misc64_0(
    clock, cmdOp, cmdVs2, cmdVs1, cmdFrm,
    misc64Res, misc64Cmp, misc64Flg
  );

  wire [63:0] cvtResLo, cvtResHi;
  wire [4:0]  cvtFlags;
  DitDahA1VectorCvt #(ZVFHMIN) cvtUnit(
    clock, cmdOp, cmdSew, cmdFrm,
    cmdWidening, cmdNarrowing,
    cmdVs2, cmdVs2Hi, curElemActive,
    cvtResLo, cvtResHi, cvtFlags
  );

  // Merge / MoveBits (strictly constant-latency bit selection, zero data-dependent branching)
  wire [63:0] merge32 = {
    (cmdMasked && !cmdMask[1]) ? cmdVs2[63:32] : cmdVs1[63:32],
    (cmdMasked && !cmdMask[0]) ? cmdVs2[31:0]  : cmdVs1[31:0]
  };
  wire [63:0] merge64 = (cmdMasked && !cmdMask[0]) ? cmdVs2 : cmdVs1;
  wire [63:0] moveRes = (cmdOp == OP_MOVE_BITS) ? cmdVs1 :
                        (cmdSew == 2'd2) ? merge32 : merge64;

  // FP32 Recoding & Widening FP32 -> FP64 Pre-Conversion (2 elements)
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
      DitDahA1FpEncode #(8, 24) eVs1(clock, advance, cmdVs1[32*i +: 32], vs1Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVs2(clock, advance, cmdVs2[32*i +: 32], vs2Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVd(clock, advance, cmdVd [32*i +: 32], vdRec32[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs1(1'b1, vs1Rec32[i], cmdFrm, vs1Widen64[i], vs1WidenFl[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs2(1'b1, vs2Rec32[i], cmdFrm, vs2Widen64[i], vs2WidenFl[i]);
    end
  endgenerate

  // FP64 Recoding
  wire [64:0] vs1Rec64, vs2Rec64, vs2HiRec64, vdRec64, oneRec64;
  fNToRecFN #(11, 53) encOne64  (ONE64,          oneRec64);
  DitDahA1FpEncode #(11, 53) encVs1_64(clock, advance, cmdVs1,   vs1Rec64);
  DitDahA1FpEncode #(11, 53) encVs2_64(clock, advance, cmdVs2,   vs2Rec64);
  DitDahA1FpEncode #(11, 53) encVs2H_64(clock, advance, cmdVs2Hi, vs2HiRec64);
  DitDahA1FpEncode #(11, 53) encVd_64(clock, advance, cmdVd,    vdRec64);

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

  reg [5:0] encodedOp;
  reg [2:0] encodedFrm;
  reg encodedWide, encodedDouble;
  always @(posedge clock) if (advance)
    {encodedOp, encodedFrm, encodedWide, encodedDouble} <= {cmdOp, cmdFrm, cmdWidening, cmdSew[0]};
  wire [1:0] fmaOpCode = decodeFmaOp(encodedOp);

  // Dual FP32 FMA Pipelines (parallel single-width FP32)
  wire [32:0] fma32A [0:1];
  wire [32:0] fma32B [0:1];
  wire [32:0] fma32C [0:1];
  wire        fma32OutValid [0:1];
  wire [32:0] fma32OutRec   [0:1];
  wire [31:0] fma32OutFn    [0:1];
  wire [4:0]  fma32OutFl    [0:1];

  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_fma32
      wire mulSign = vs2Rec32[i][32] ^ vs1Rec32[i][32];
      wire [32:0] mulZeroRec = {mulSign, 32'b0};
      wire isAddSub = (encodedOp == OP_ADD) || (encodedOp == OP_SUB);
      wire isRSub   = (encodedOp == OP_RSUB);
      wire isMul    = (encodedOp == OP_MUL);
      wire isMaccGrp = (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);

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
        clock, advance, reset || flush, (streamValid[1] && !encodedDouble) || (issue && isFma32), fmaOpCode,
        fma32A[i], fma32B[i], fma32C[i], encodedFrm,
        fma32OutValid[i], fma32OutRec[i], fma32OutFl[i]
      );
      recFNToFN #(8, 24) decFma32(fma32OutRec[i], fma32OutFn[i]);
    end
  endgenerate

  // Single FP64 FMA Pipeline (single-width FP64 + 2-beat widening FP32->FP64)
  wire isWAddSub = encodedWide && ((encodedOp == OP_ADD) || (encodedOp == OP_SUB));
  wire isWWAddSub = encodedWide && ((encodedOp == OP_ADDW) || (encodedOp == OP_SUBW));
  wire isWMul    = encodedWide && (encodedOp == OP_MUL);
  wire isWMacc   = encodedWide && (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);

  wire isS64AddSub  = !encodedWide && ((encodedOp == OP_ADD) || (encodedOp == OP_SUB));
  wire isS64RSub    = !encodedWide && (encodedOp == OP_RSUB);
  wire isS64Mul     = !encodedWide && (encodedOp == OP_MUL);
  wire isS64MaccGrp = !encodedWide && (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);

  wire [64:0] mulZero64_s  = {vs2Rec64[64] ^ vs1Rec64[64], 64'b0};
  wire [64:0] mulZero64_w0 = {vs2Rec32[0][32] ^ vs1Rec32[0][32], 64'b0};
  wire [64:0] mulZero64_w1 = {vs2Rec64[64] ^ vs1Rec64[64], 64'b0};

  // Element 0 FP64 FMA inputs (either single FP64 or widening elem0)
  wire [64:0] fma64A_e0 = encodedWide ?
    (isWWAddSub ? vs2Rec64 : (isWMacc ? vs1Widen64[0] : vs2Widen64[0])) :
    (isS64RSub ? vs1Rec64 : ((isS64AddSub || isS64Mul) ? vs2Rec64 : vs1Rec64));

  wire [64:0] fma64B_e0 = encodedWide ?
    ((isWAddSub || isWWAddSub) ? oneRec64 : (isWMacc ? vs2Widen64[0] : vs1Widen64[0])) :
    ((isS64AddSub || isS64RSub) ? oneRec64 : (isS64Mul ? vs1Rec64 : (isS64MaccGrp ? vs2Rec64 : vdRec64)));

  wire [64:0] fma64C_e0 = encodedWide ?
    ((isWAddSub || isWWAddSub) ? vs1Widen64[0] : (isWMul ? mulZero64_w0 : vdRec64)) :
    (isS64AddSub ? vs1Rec64 : (isS64RSub ? vs2Rec64 : (isS64Mul ? mulZero64_s : (isS64MaccGrp ? vdRec64 : vs2Rec64))));

  // Element 1 FP64 FMA inputs (widening elem1; for widening FMA, vdHi arrives on cmdVs2Hi)
  wire [64:0] fma64A_e1 = isWWAddSub ? vs2HiRec64 : (isWMacc ? vs1Widen64[1] : vs2Widen64[1]);
  wire [64:0] fma64B_e1 = (isWAddSub || isWWAddSub) ? oneRec64 : (isWMacc ? vs2Widen64[1] : vs1Widen64[1]);
  wire [64:0] fma64C_e1 = (isWAddSub || isWWAddSub) ? vs1Widen64[1] : (isWMul ? mulZero64_w1 : vs2HiRec64);

  wire [4:0] preFl0 = isWWAddSub ? vs1WidenFl[0] : (vs1WidenFl[0] | vs2WidenFl[0]);
  wire [4:0] preFl1 = isWWAddSub ? vs1WidenFl[1] : (vs1WidenFl[1] | vs2WidenFl[1]);

  wire        fma64InValid = (streamValid[1] && encodedDouble) || (issue && isFma64) || widenFeed1;
  wire [64:0] fma64InA     = widenFeed1 ? fma64A_e1 : fma64A_e0;
  wire [64:0] fma64InB     = widenFeed1 ? fma64B_e1 : fma64B_e0;
  wire [64:0] fma64InC     = widenFeed1 ? fma64C_e1 : fma64C_e0;

  wire        fma64OutValid;
  wire [64:0] fma64OutRec;
  wire [63:0] fma64OutFn;
  wire [4:0]  fma64OutFl;

  DitDahA1VectorFmaPipe #(11, 53) pipe64(
    clock, advance, reset || flush, fma64InValid, fmaOpCode,
    fma64InA, fma64InB, fma64InC, encodedFrm,
    fma64OutValid, fma64OutRec, fma64OutFl
  );
  recFNToFN #(11, 53) decFma64(fma64OutRec, fma64OutFn);

  // Dual FP32 + Single FP64 Div/Sqrt Units
  wire isSqrt = (cmdOp == OP_SQRT);
  wire isRDiv = (cmdOp == OP_RDIV);

  reg launchDiv32, launchDiv64, divSqrt;
  reg [2:0] divMode;
  always @(posedge clock) begin
    launchDiv32 <= !reset && issue && isDiv32;
    launchDiv64 <= !reset && issue && isDiv64;
    {divSqrt, divMode} <= {isSqrt, cmdFrm};
  end
  wire        div32OutValid [0:1];
  wire [31:0] div32OutFn    [0:1];
  wire [4:0]  div32OutFl    [0:1];
  wire        div32RdyArr   [0:1];

  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_div32
      reg [32:0] a, b;
      always @(posedge clock) begin
        a <= isRDiv ? vs1Rec32[i] : vs2Rec32[i];
        b <= isRDiv ? vs2Rec32[i] : vs1Rec32[i];
      end
      DitDahA1FpDivSqrt #(8, 24) divU32(clock, reset, flush || flushedDiv,
        launchDiv32, divSqrt, a, b, divMode,
        div32RdyArr[i], div32OutValid[i], div32OutFn[i], div32OutFl[i]);
    end
  endgenerate
  assign div32Ready0 = div32RdyArr[0];
  assign div32Ready1 = div32RdyArr[1];

  reg [64:0] div64A, div64B;
  always @(posedge clock) begin
    div64A <= isRDiv ? vs1Rec64 : vs2Rec64;
    div64B <= isRDiv ? vs2Rec64 : vs1Rec64;
  end
  wire        div64OutValid;
  wire [63:0] div64OutFn;
  wire [4:0]  div64OutFl;

  DitDahA1FpDivSqrt #(11, 53) divU64(clock, reset, flush || flushedDiv,
    launchDiv64, divSqrt, div64A, div64B, divMode,
    div64Ready, div64OutValid, div64OutFn, div64OutFl);

  // Control FSM & Output Registers
  assign req_ready = (st == ST_IDLE) && !respValidReg && !flushedDiv && advance &&
                     (streamRequest || streamValid == 0) &&
                     div32Ready0 && div32Ready1 && div64Ready;
  wire [4:0] streamFlags = (streamActive[0] ? (streamDouble ? fma64OutFl : fma32OutFl[0]) : 5'b0) |
                           (streamActive[1] && !streamDouble ? fma32OutFl[1] : 5'b0);
  assign resp_valid           = streamOut || respValidReg;
  assign resp_bits_tag        = streamOut ? streamTag : curTag;
  assign resp_bits_result     = streamOut ? (streamDouble ? fma64OutFn : {fma32OutFn[1], fma32OutFn[0]}) : outResLo;
  assign resp_bits_resultHi   = streamOut ? 64'b0 : outResHi;
  assign resp_bits_maskResult = streamOut ? 4'b0 : outMaskRes;
  assign resp_bits_byteMask   = streamOut ? streamMask : curByteMask;
  assign resp_bits_byteMaskHi = streamOut ? streamMaskHi : curByteMaskHi;
  assign resp_bits_fflags     = streamOut ? streamFlags : outFflags;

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
      outResLo       <= 64'b0;
      outResHi       <= 64'b0;
      outMaskRes     <= 4'b0;
      outFflags      <= 5'b0;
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
          ST_IDLE: if (accept && !streamRequest) st <= ST_ENCODE;
          ST_ENCODE: st <= (cmdOp == OP_RSQRT7 || cmdOp == OP_REC7 || cmdOp == OP_MIN || cmdOp == OP_MAX || (cmdOp >= OP_CMPEQ && cmdOp <= OP_CMPGE)) ? ST_EST : ST_ISSUE;
          ST_EST: st <= ST_ISSUE;
          ST_ISSUE: begin
            st <= ST_IDLE;
            if (isMoveOp) begin
              // Merge uses only the accepted mask and operation.
              outResLo     <= moveRes;
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= 5'b0;
              respValidReg <= 1'b1;
            end else if (isCvtOp) begin
              st <= ST_CVT;
            end else if (isMiscOp) begin
              if (cmdSew == 2'd2) begin
                outResLo   <= {misc32Res[1], misc32Res[0]};
                outResHi   <= 64'b0;
                outMaskRes <= {2'b0, misc32Cmp[1], misc32Cmp[0]};
                outFflags  <= (curElemActive[0] ? misc32Flg[0] : 5'b0) |
                              (curElemActive[1] ? misc32Flg[1] : 5'b0);
              end else begin
                outResLo   <= misc64Res;
                outResHi   <= 64'b0;
                outMaskRes <= {3'b0, misc64Cmp};
                outFflags  <= curElemActive[0] ? misc64Flg : 5'b0;
              end
              respValidReg <= 1'b1;
            end else if (isFma32) begin
              st <= ST_FMA32;
            end else if (isFma64) begin
              if (cmdWidening) begin
                widenFeed1     <= 1'b1;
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

          ST_CVT: if (cvtValid[3]) begin
            outResLo     <= cvtResLo;
            outResHi     <= cvtResHi;
            outMaskRes   <= 4'b0;
            outFflags    <= cvtFlags;
            respValidReg <= 1'b1;
            st <= ST_IDLE;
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
