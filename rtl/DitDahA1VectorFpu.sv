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
  localparam LEVELS = $clog2(N);
  wire [N-1:0] prop [0:LEVELS], genCarry [0:LEVELS];
  for (genvar i = 0; i < N; i = i+1) begin : digit
    localparam B = W-i*K < K ? W-i*K : K;
    wire [B-1:0] x = a[i*K +: B], y = b[i*K +: B];
    assign prop[0][i] = &(x | y);
    assign genCarry[0][i] = (x > ~y) || (i == 0 && cin && prop[0][i]);
    wire carryIn;
    if (i == 0) assign carryIn = cin;
    else assign carryIn = genCarry[LEVELS][i-1];
    assign sum[i*K +: B] = x + y + carryIn;
  end
  for (genvar h = 0; h < LEVELS; h = h+1) begin : prefix
    localparam D = 1 << h;
    for (genvar i = 0; i < N; i = i+1) begin : group
      if (i < D) begin
        assign genCarry[h+1][i] = genCarry[h][i];
        assign prop[h+1][i] = prop[h][i];
      end else begin
        assign genCarry[h+1][i] = genCarry[h][i] | (prop[h][i] & genCarry[h][i-D]);
        assign prop[h+1][i] = prop[h][i] & prop[h][i-D];
      end
    end
  end
endmodule

// Round a normalized significand with guard and sticky bits. A subnormal
// moves the rounding position within the significand; the recoded result
// keeps its normalized representation until the IEEE output register.
module DitDahA1FpRound #(parameter E = 11, parameter S = 53, parameter X = E+3, parameter STAGES = 2)(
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
  wire [S-1:0] truncatedW = sig[S+1:2] & ~discard;
  wire [S-1:0] incrementBaseW = sig[S+1:2] | discard;
  wire [S-1:0] unitBitW = guardPos[S:1];
  wire guardBitW = |(sig & guardPos);
  wire stickyW = |(sig & (mask >> 1));
  wire oddLsbW = |(sig & (guardPos << 1));
  wire rangeGuardW = sig[1];
  wire rangeExtraW = sig[0];

  wire [S-1:0] truncated, incrementBase, unitBit;
  wire guardBit, sticky, oddLsb, rangeGuard, rangeExtra;
  wire signed [X-1:0] expQ;
  wire [2:0] mode;
  wire nv, isNan, isInf, isZero, negative;

  if (STAGES == 2) begin : gen_pipe
    reg [S-1:0] truncatedR, incrementBaseR, unitBitR;
    reg guardBitR, stickyR, oddLsbR, rangeGuardR, rangeExtraR;
    reg signed [X-1:0] expQR;
    reg [2:0] modeR;
    reg nvR, isNanR, isInfR, isZeroR, negativeR;
    always @(posedge clock) if (enable) begin
      truncatedR <= truncatedW;
      incrementBaseR <= incrementBaseW;
      unitBitR <= unitBitW;
      guardBitR <= guardBitW;
      stickyR <= stickyW;
      oddLsbR <= oddLsbW;
      rangeGuardR <= rangeGuardW;
      rangeExtraR <= rangeExtraW;
      {expQR, modeR, nvR, isNanR, isInfR, isZeroR, negativeR} <=
        {exponent, rm, invalid, nan, inf, zero, sign};
    end
    assign truncated = truncatedR;
    assign incrementBase = incrementBaseR;
    assign unitBit = unitBitR;
    assign guardBit = guardBitR;
    assign sticky = stickyR;
    assign oddLsb = oddLsbR;
    assign rangeGuard = rangeGuardR;
    assign rangeExtra = rangeExtraR;
    assign expQ = expQR;
    assign mode = modeR;
    assign nv = nvR;
    assign isNan = isNanR;
    assign isInf = isInfR;
    assign isZero = isZeroR;
    assign negative = negativeR;
  end else begin : gen_comb
    assign truncated = truncatedW;
    assign incrementBase = incrementBaseW;
    assign unitBit = unitBitW;
    assign guardBit = guardBitW;
    assign sticky = stickyW;
    assign oddLsb = oddLsbW;
    assign rangeGuard = rangeGuardW;
    assign rangeExtra = rangeExtraW;
    assign expQ = exponent;
    assign mode = rm;
    assign nv = invalid;
    assign isNan = nan;
    assign isInf = inf;
    assign isZero = zero;
    assign negative = sign;
  end

  wire inexact = guardBit || sticky;
  wire directed = (mode == 2 && negative) || (mode == 3 && !negative);
  wire nearest = mode == 0 || mode == 4;
  wire increment = (directed && inexact) ||
      (nearest && expQ >= MIN_SUB-1 && guardBit && (mode == 4 || sticky || oddLsb));
  wire [S-1:0] increased;
  DitDahA1FpAdd #(S, 4) incSig(incrementBase, {S{1'b0}}, 1'b1, increased);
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
  // Recoded exponent prefixes identify zero, infinity and NaN without unpacking.
  wire [2:0] kindA = a[E+S-1 -: 3], kindB = b[E+S-1 -: 3], kindC = c[E+S-1 -: 3];
  wire zeroAB = kindA == 0 || kindB == 0;
  wire infAB = kindA == 6 || kindB == 6;
  wire signAB = a[E+S] ^ b[E+S] ^ operation[1];
  wire signC = c[E+S] ^ operation[0];
  wire nan = kindA == 7 || kindB == 7 || kindC == 7;
  wire invalid = (kindA == 7 && !a[S-2]) || (kindB == 7 && !b[S-2]) ||
                 (kindC == 7 && !c[S-2]) || (zeroAB && infAB) ||
                 (!nan && infAB && kindC == 6 && signAB != signC);
  wire [S-1:0] left = {kindA != 0, a[S-2:0]};
  wire [S-1:0] right = {kindB != 0, b[S-2:0]};
  localparam N = S > 32 ? 8 : 4;
  localparam LIMB = (S+N-1)/N;
  localparam P = 2*S;
  localparam MERGE_MUL = 0;
  localparam ROUND_STG = 1;
  localparam STG = (MERGE_MUL ? 4 : 5) + ROUND_STG;
  reg [STG-1:0] valid;
  wire takeProduct = enable && inValid;
  wire takeSum = enable && (MERGE_MUL ? inValid : valid[0]);
  wire takeAlign = enable && valid[STG-5];
  wire takeMagnitude = enable && valid[STG-4];
  wire takeNormalize = enable && valid[STG-3];
  wire takeRound = enable && valid[STG-2];
  wire [N*LIMB-1:0] lhs = (N*LIMB)'(left), rhs = (N*LIMB)'(right);
  wire [N*N*P-1:0] terms;
  for (genvar i = 0; i < N; i = i+1) begin : row
    for (genvar j = 0; j < N; j = j+1) begin : column
      if (MERGE_MUL) begin : comb_mul
        wire [2*LIMB-1:0] product = lhs[i*LIMB +: LIMB] * rhs[j*LIMB +: LIMB];
        assign terms[(N*i+j)*P +: P] = P'(product) << ((i+j)*LIMB);
      end else begin : pipe_mul
        reg [2*LIMB-1:0] product;
        always @(posedge clock) if (takeProduct) product <= lhs[i*LIMB +: LIMB] * rhs[j*LIMB +: LIMB];
        assign terms[(N*i+j)*P +: P] = P'(product) << ((i+j)*LIMB);
      end
    end
  end
  wire [P-1:0] sum, carry;
  DitDahA1FpCompress #(P, N*N) reduce(terms, sum, carry);
  reg [P-1:0] sumQ, carryQ;
  always @(posedge clock) if (takeSum) {sumQ, carryQ} <= {sum, carry};
  wire [P-1:0] productSum;
  DitDahA1FpAdd #(P) addProduct(sumQ, carryQ, 1'b0, productSum);

  localparam EW = E+3;
  // The common binary point is at 2*S+1. Three extra low bits retain
  // guard, round and sticky information when the smaller operand shifts.
  localparam W = P+5;
  localparam D = $clog2(W);
  wire signed [EW-1:0] prodExpW = EW'(a[E+S-1:S-1]) + EW'(b[E+S-1:S-1]) - (1<<E);
  wire signed [EW-1:0] addExpW  = EW'(c[E+S-1:S-1]);
  wire [S-1:0] addSigW = {kindC != 0, c[S-2:0]};
  wire signed [EW-1:0] prodExp, addExp;
  wire [S-1:0] addSig;
  wire pZero, cZero, pSign, cSign;
  if (MERGE_MUL) begin : comb_exp
    assign prodExp = prodExpW;
    assign addExp  = addExpW;
    assign addSig  = addSigW;
    assign {pZero, cZero, pSign, cSign} = {zeroAB, kindC == 0, signAB, signC};
  end else begin : pipe_exp
    reg signed [EW-1:0] prodExpR, addExpR;
    reg [S-1:0] addSigR;
    reg pZeroR, cZeroR, pSignR, cSignR;
    always @(posedge clock) if (takeProduct) begin
      prodExpR <= prodExpW;
      addExpR  <= addExpW;
      addSigR  <= addSigW;
      {pZeroR, cZeroR, pSignR, cSignR} <= {zeroAB, kindC == 0, signAB, signC};
    end
    assign prodExp = prodExpR;
    assign addExp  = addExpR;
    assign addSig  = addSigR;
    assign {pZero, cZero, pSign, cSign} = {pZeroR, cZeroR, pSignR, cSignR};
  end
  wire signed [EW-1:0] difference = prodExp - addExp;
  wire useC = pZero || (!cZero && difference < 0);
  wire [EW-1:0] gap = useC ? -difference : difference;
  reg [D-1:0] distance;
  reg [S-1:0] alignedC;
  reg dominantC, primarySign, subtract;
  reg signed [EW-1:0] baseExp;
  always @(posedge clock) if (takeSum) begin
    distance <= gap >= W ? D'(W) : gap[D-1:0];
    baseExp <= useC ? addExp : prodExp;
    {alignedC, dominantC, primarySign, subtract} <= {addSig, useC, useC ? cSign : pSign, pSign ^ cSign};
  end
  wire [W-1:0] prodExt = {2'b0, productSum, 3'b0};
  wire [W-1:0] cExt = {3'b0, alignedC, {(S+2){1'b0}}};
  wire [W-1:0] largeMag = dominantC ? cExt : prodExt;
  wire [W-1:0] smallMag = dominantC ? prodExt : cExt;
  wire [W-1:0] shifted = smallMag >> distance;
  wire [W-1:0] lostMask = ~({W{1'b1}} << distance);
  reg [W-1:0] largeQ, smallQ;
  always @(posedge clock) if (takeAlign) {largeQ, smallQ} <= {largeMag, shifted[W-1:1], shifted[0] || (|(smallMag & lostMask))};
  wire sub;
  DitDahA1FpDelay #(1,1) alignSub(clock, enable, subtract, sub);
  wire [W-1:0] combined;
  DitDahA1FpAdd #(W) addAligned(largeQ, smallQ ^ {W{sub}}, sub, combined);
  wire [W-1:0] magnitude;
  for (genvar lo = 0; lo < W; lo = lo+6) begin : absoluteDigit
    localparam NB = W-lo < 6 ? W-lo : 6;
    wire complement;
    if (lo == 0) begin : gen_lo0
      assign complement = 1'b0;
    end else begin : gen_lo_nz
      assign complement = combined[W-1] && (|combined[lo-1:0]);
    end
    wire [NB-1:0] digit = combined[lo +: NB];
    wire [NB-1:0] localAbs = combined[W-1] ? -digit : digit;
    assign magnitude[lo +: NB] = complement ? ~digit : localAbs;
  end
  reg [W-1:0] absMag;
  always @(posedge clock) if (takeMagnitude) absMag <= magnitude;
  wire [D-1:0] leading;
  DitDahA1FpClz #(W) clz(absMag, leading);
  wire [W-1:0] normalized = absMag << leading;
  reg [S+1:0] sig;
  reg signed [EW-1:0] exponent;
  wire signed [EW-1:0] commonExp;
  DitDahA1FpDelay #(EW,2) alignExp(clock, enable, baseExp, commonExp);
  always @(posedge clock) if (takeNormalize) begin
    sig <= {normalized[W-1 -: S+1], |normalized[W-S-2:0]};
    exponent <= commonExp + 3 - EW'(leading);
  end

  wire primary;
  DitDahA1FpDelay #(1,1) alignSign(clock, enable, primarySign, primary);
  reg sumSign;
  always @(posedge clock) if (takeMagnitude) sumSign <= primary ^ combined[W-1];
  wire infSign = infAB ? signAB : signC;
  wire zeroSign = signAB == signC ? signAB : roundingMode == 2;
  wire inf, nanQ, invalidQ, specialSign, cancelSign;
  wire [2:0] mode;
  DitDahA1FpDelay #(8, MERGE_MUL ? 3 : 4) alignClass(clock, enable,
    {infAB || kindC == 6, nan, invalid, infSign, zeroSign, roundingMode},
    {inf, nanQ, invalidQ, specialSign, cancelSign, mode});
  reg infOut, nanOut, invalidOut, zeroOut, signOut;
  reg [2:0] roundMode;
  always @(posedge clock) if (takeNormalize) begin
    {infOut, nanOut, invalidOut, zeroOut, roundMode} <= {inf, nanQ, invalidQ, absMag == 0, mode};
    signOut <= inf ? specialSign : absMag == 0 ? cancelSign : sumSign;
  end
  wire [S-1:0] discard;
  for (genvar j = 0; j < S; j = j+1)
    assign discard[j] = exponent < $signed(EW'((1<<(E-1))+2-j));
  DitDahA1FpRound #(E, S, E+3, ROUND_STG) roundResult(clock, takeRound, invalidOut, nanOut, infOut, zeroOut, signOut,
    exponent, discard, sig, roundMode, result, flags);

  // Widening issues adjacent elements, so keep their valid bits independent.
  always @(posedge clock) if (reset) valid <= 0; else if (enable) valid <= {valid[STG-2:0], inValid};
  assign outValid = valid[STG-1];
endmodule

module DitDahA1VectorEst7 #(parameter W = 32)(
  input          clock,
  input  [W-1:0] in,
  input  [2:0]   frm,
  input          isRec7,
  output [W-1:0] out,
  output [4:0]   flags
);
  localparam E = (W == 16) ? 5 : (W == 32) ? 8 : 11;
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

  reg [14:0] window;
  reg [2:0] fine;
  generate
    if (F >= 16) begin : gen_est_wide
      wire [F-1:0] coarse = frac << {lz[$clog2(F)-1:3], 3'b0};
      always @(posedge clock) begin
        window <= isSub ? coarse[F-2 -: 15] : frac[F-1 -: 15];
        fine <= isSub ? lz[2:0] : 3'b0;
      end
    end else begin : gen_est_half
      wire [15:0] padded = {frac, {(16 - F){1'b0}}};
      wire [15:0] coarse16 = lz[3] ? {padded[7:0], 8'b0} : padded;
      always @(posedge clock) begin
        window <= isSub ? coarse16[14:0] : {frac, {(15 - F){1'b0}}};
        fine <= isSub ? lz[2:0] : 3'b0;
      end
    end
  endgenerate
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
  localparam E = (W == 16) ? 5 : (W == 32) ? 8 : 11;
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
    huge <= (kind >= 3'd6) || ({1'b0, exp} >= ((1 << E) + W));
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

module DitDahA1Bf16ToRec32(
  input clock, enable, input [15:0] bits, output reg [32:0] result
);
  wire [7:0] exp = bits[14:7];
  wire [6:0] frac = bits[6:0];
  wire [8:0] normalExp = {1'b0, exp} + 9'd129;
  wire [8:0] specialExp = {2'b11, |frac, 6'b0};
  wire [2:0] lz = frac[6] ? 3'd0 : frac[5] ? 3'd1 : frac[4] ? 3'd2 :
                  frac[3] ? 3'd3 : frac[2] ? 3'd4 : frac[1] ? 3'd5 : 3'd6;
  wire [6:0] shifted = frac << lz;
  wire [22:0] normFrac = {shifted[5:0], 17'b0};
  wire [8:0] subExp = (|frac) ? (9'd129 - {6'b0, lz}) : 9'd0;
  always @(posedge clock) if (enable) begin
    result <= {bits[15],
      (exp == 8'b0) ? subExp : (&exp) ? specialExp : normalExp,
      (exp == 8'b0) ? normFrac : {frac, 16'b0}};
  end
endmodule

module DitDahA1Fp32ToBf16(
  input clock, input [31:0] in, input [2:0] rm,
  output [15:0] result, output [4:0] flags
);
  wire s = in[31];
  wire [7:0] exp = in[30:23];
  wire [22:0] frac = in[22:0];
  wire expOnes = &exp;
  wire expZero = (exp == 8'b0);
  wire fracZero = (frac == 23'b0);
  wire isNan = expOnes && !fracZero;
  wire isInf = expOnes && fracZero;
  wire isZero = expZero && fracZero;
  wire lsb = frac[16];
  wire guard = frac[15];
  wire sticky = |frac[14:0];
  wire inexact = guard || sticky;
  wire inc = (rm == 3'd0 && guard && (sticky || lsb)) ||
             (rm == 3'd2 && s && inexact) ||
             (rm == 3'd3 && !s && inexact) ||
             (rm == 3'd4 && guard);
  wire notTiny = (frac[22:16] == 7'h7f) && inc && guard &&
                 (((rm == 3'd0 || rm == 3'd4) && frac[14]) ||
                  (((rm == 3'd2 && s) || (rm == 3'd3 && !s)) && (|frac[14:0])));

  reg sQ, isNanQ, snanQ, isInfQ, isZeroQ, expZeroQ, inexactQ, incQ, notTinyQ;
  reg [14:0] magQ;
  always @(posedge clock) begin
    {sQ, isNanQ, snanQ, isInfQ, isZeroQ, expZeroQ, inexactQ, incQ, notTinyQ} <=
      {s, isNan, isNan && !frac[22], isInf, isZero, expZero, inexact, inc, notTiny};
    magQ <= {exp, frac[22:16]};
  end

  wire [14:0] magSum = magQ + {14'b0, incQ};
  wire ovf = &magSum[14:7];
  wire uf = expZeroQ && !notTinyQ && inexactQ;
  reg [15:0] resQ;
  reg [4:0] flgQ;
  always @(posedge clock) begin
    resQ <= isNanQ ? 16'h7fc0 : (isInfQ || isZeroQ) ? {sQ, magQ[14:7], 7'b0} : {sQ, magSum};
    flgQ <= isNanQ ? {snanQ, 4'b0} : (isInfQ || isZeroQ) ? 5'b0 : ovf ? 5'b00101 : {3'b0, uf, inexactQ};
  end
  DitDahA1FpDelay #(21, 2) alignBf(clock, 1'b1, {resQ, flgQ}, {result, flags});
endmodule

module DitDahA1Int8ToFp16(
  input clock, input [7:0] bits, input signedInt, output [15:0] result
);
  wire neg = signedInt && bits[7];
  wire [7:0] mag = neg ? (~bits + 8'd1) : bits;
  wire [2:0] lz = mag[7] ? 3'd0 : mag[6] ? 3'd1 : mag[5] ? 3'd2 : mag[4] ? 3'd3 :
                  mag[3] ? 3'd4 : mag[2] ? 3'd5 : mag[1] ? 3'd6 : 3'd7;
  wire [7:0] norm = mag << lz;
  wire [4:0] exp = 5'd22 - {2'b0, lz};
  wire [15:0] fp16 = (mag == 8'b0) ? 16'h0000 : {neg, exp, norm[6:0], 3'b0};
  DitDahA1FpDelay #(16, 4) alignI8(clock, 1'b1, fp16, result);
endmodule

module DitDahA1Fp16ToInt8(
  input clock, input [15:0] bits, input signedInt, input [2:0] rm,
  output [7:0] result, output [4:0] flags
);
  wire [16:0] encoded;
  fNToRecFN #(5, 11) encode(bits, encoded);
  reg [16:0] rec;
  reg [2:0] mode;
  reg sgn;
  always @(posedge clock) {rec, mode, sgn} <= {encoded, rm, signedInt};
  DitDahA1FpToInt #(5, 11, 8) toByte(clock, rec, mode, sgn, result, flags);
endmodule

module DitDahA1VectorCvt #(parameter ZVFHMIN = 1, parameter ZVFH = 0, parameter ZVFBFMIN = 0)(
  input clock, input [5:0] op, input [1:0] sew, input [2:0] frm,
  input widening, narrowing, input [63:0] vs2, vs2Hi, input [3:0] elemActive,
  input [7:0] byteMask,
  output [63:0] result, resultHi, output [4:0] fflags
);
  localparam [5:0] XUF = 31, XF = 32, FXU = 33, FX = 34, RTZXU = 35, RTZX = 36, FF = 37, ROD = 38;
  localparam [5:0] BF16W = 41, BF16N = 42;
  wire signedInt = op == XF || op == FX || op == RTZX;
  wire fromInt = op == FXU || op == FX;
  wire toInt = op == XUF || op == XF || op == RTZXU || op == RTZX;
  wire floatCast = op == FF || op == ROD;
  wire intOp = toInt || fromInt;
  wire halfCast = (ZVFHMIN != 0 || ZVFH != 0) && floatCast;
  wire [2:0] rm = op == RTZX || op == RTZXU ? 3'd1 : frm;
  wire [127:0] source = {vs2Hi, vs2};
  wire [127:0] words [0:10];
  wire [4:0] exceptions [0:10];
  // 0:16->32, 1:32->16, 2:32->32, 3:32->64, 4:64->32, 5:64->64,
  // 6:16->16, 7:8->16, 8:16->8, 9:bf16->fp32, 10:fp32->bf16.
  wire [10:0] selectFormat;
  wire [3:0] active;
  wire [7:0] active8;
  DitDahA1FpDelay #(23, 4) alignFormat(clock, 1'b1,
    {ZVFBFMIN != 0 && op == BF16N,
     ZVFBFMIN != 0 && op == BF16W,
     ZVFH != 0 && sew == 0 && !widening && narrowing && toInt,
     ZVFH != 0 && sew == 0 && widening && fromInt,
     ZVFH != 0 && sew == 1 && !widening && !narrowing && intOp,
     sew == 3 && intOp,
     sew == 2 && !widening && narrowing && (intOp || floatCast),
     sew == 2 && widening && (intOp || floatCast),
     sew == 2 && !widening && !narrowing && intOp,
     sew == 1 && !widening && narrowing && (toInt || (ZVFH != 0 && fromInt) || halfCast),
     sew == 1 && widening && (fromInt || (ZVFH != 0 && toInt) || halfCast),
     elemActive, byteMask}, {selectFormat, active, active8});
  for (genvar f = 0; f < 6; f = f+1) begin : format
    localparam IW = f == 0 ? 16 : f < 4 ? 32 : 64;
    localparam OW = f == 1 ? 16 : f == 3 || f == 5 ? 64 : 32;
    localparam N = f < 2 ? 4 : f == 5 ? 1 : 2;
    wire integerInput = fromInt;
    wire integerOutput = toInt;
    wire [2:0] mode = (f == 1 || f == 4) && op == ROD ? 3'd6 : rm;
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
  generate
    if (ZVFH != 0) begin : gen_zvfh_cvt
      wire [63:0] elem16;
      wire [4:0] fl16 [0:3];
      for (genvar j = 0; j < 4; j = j+1) begin : e16
        wire [4:0] st16;
        DitDahA1FpConvertElement #(16, 16) cvt16(clock, source[16*j +: 16],
          signedInt, fromInt, toInt, rm, elem16[16*j +: 16], st16);
        assign fl16[j] = active[j] ? st16 : 5'b0;
      end
      assign words[6] = selectFormat[6] ? {64'b0, elem16} : 128'b0;
      assign exceptions[6] = selectFormat[6] ? (fl16[0] | fl16[1] | fl16[2] | fl16[3]) : 5'b0;

      wire [127:0] elem8to16;
      for (genvar j = 0; j < 8; j = j+1) begin : e8w
        DitDahA1Int8ToFp16 cvt8w(clock, source[8*j +: 8], signedInt, elem8to16[16*j +: 16]);
      end
      assign words[7] = selectFormat[7] ? elem8to16 : 128'b0;
      assign exceptions[7] = 5'b0;

      wire [63:0] elem16to8;
      wire [4:0] fl8 [0:7];
      for (genvar j = 0; j < 8; j = j+1) begin : e8n
        wire [4:0] st8;
        DitDahA1Fp16ToInt8 cvt8n(clock, source[16*j +: 16], signedInt, rm, elem16to8[8*j +: 8], st8);
        assign fl8[j] = active8[j] ? st8 : 5'b0;
      end
      assign words[8] = selectFormat[8] ? {64'b0, elem16to8} : 128'b0;
      assign exceptions[8] = selectFormat[8] ?
        (fl8[0] | fl8[1] | fl8[2] | fl8[3] | fl8[4] | fl8[5] | fl8[6] | fl8[7]) : 5'b0;
    end else begin : gen_no_zvfh_cvt
      assign words[6] = 128'b0; assign exceptions[6] = 5'b0;
      assign words[7] = 128'b0; assign exceptions[7] = 5'b0;
      assign words[8] = 128'b0; assign exceptions[8] = 5'b0;
    end
    if (ZVFBFMIN != 0) begin : gen_bf16_cvt
      wire [127:0] bfWideRaw;
      wire [3:0] bfWideNv;
      for (genvar j = 0; j < 4; j = j+1) begin : bfw
        wire [15:0] b16 = source[16*j +: 16];
        wire isNan = (&b16[14:7]) && (|b16[6:0]);
        assign bfWideRaw[32*j +: 32] = isNan ? 32'h7fc00000 : {b16, 16'h0000};
        assign bfWideNv[j] = isNan && !b16[6];
      end
      wire [127:0] bfWideOut;
      wire [3:0] bfWideNvOut;
      DitDahA1FpDelay #(132, 4) alignBfW(clock, 1'b1, {bfWideRaw, bfWideNv}, {bfWideOut, bfWideNvOut});
      assign words[9] = selectFormat[9] ? bfWideOut : 128'b0;
      assign exceptions[9] = selectFormat[9] ? {|(bfWideNvOut & active), 4'b0} : 5'b0;

      wire [63:0] bfNarOut;
      wire [4:0] bfNarFl [0:3];
      for (genvar j = 0; j < 4; j = j+1) begin : bfn
        wire [4:0] stBf;
        DitDahA1Fp32ToBf16 cvtBfN(clock, source[32*j +: 32], rm, bfNarOut[16*j +: 16], stBf);
        assign bfNarFl[j] = active[j] ? stBf : 5'b0;
      end
      assign words[10] = selectFormat[10] ? {64'b0, bfNarOut} : 128'b0;
      assign exceptions[10] = selectFormat[10] ? (bfNarFl[0] | bfNarFl[1] | bfNarFl[2] | bfNarFl[3]) : 5'b0;
    end else begin : gen_no_bf16_cvt
      assign words[9] = 128'b0; assign exceptions[9] = 5'b0;
      assign words[10] = 128'b0; assign exceptions[10] = 5'b0;
    end
  endgenerate
  assign {resultHi,result} = words[0] | words[1] | words[2] | words[3] | words[4] | words[5] |
                             words[6] | words[7] | words[8] | words[9] | words[10];
  assign fflags = exceptions[0] | exceptions[1] | exceptions[2] | exceptions[3] | exceptions[4] | exceptions[5] |
                  exceptions[6] | exceptions[7] | exceptions[8] | exceptions[9] | exceptions[10];
endmodule

module DitDahA1FpEncode #(parameter E = 11, parameter S = 53)(
  input clock, enable, input [E+S-1:0] bits, output reg [E+S:0] result
);
  localparam F = S-1;
  localparam [E:0] BIAS = (1 << (E-1)) + 1;
  wire [E-1:0] exponent = bits[F +: E];
  wire [F-1:0] fraction = bits[F-1:0];
  wire [E:0] normalExp = {1'b0, exponent} + BIAS;
  wire [E:0] specialExp = {2'b11, |fraction, {(E-2){1'b0}}};

  function automatic [2:0] clz6(input [5:0] x);
    begin
      if (x[5])      clz6 = 3'd0;
      else if (x[4]) clz6 = 3'd1;
      else if (x[3]) clz6 = 3'd2;
      else if (x[2]) clz6 = 3'd3;
      else if (x[1]) clz6 = 3'd4;
      else           clz6 = 3'd5;
    end
  endfunction

  wire [F-1:0] normalized;
  wire [E:0] subExp;
  generate
    if (F == 23) begin : gen_fp32
      wire [23:0] f24 = {fraction, 1'b0};
      wire nz3 = |f24[23:18];
      wire nz2 = |f24[17:12];
      wire nz1 = |f24[11:6];
      wire nz0 = |f24[5:0];
      wire [2:0] fn3 = clz6(f24[23:18]);
      wire [2:0] fn2 = clz6(f24[17:12]);
      wire [2:0] fn1 = clz6(f24[11:6]);
      wire [2:0] fn0 = clz6(f24[5:0]);
      wire [1:0] grp = {!nz3 && !nz2, !nz3 && (nz2 || !nz1)};
      wire [23:0] coarse = (grp == 2'd0) ? f24 :
                           (grp == 2'd1) ? {f24[17:0], 6'b0} :
                           (grp == 2'd2) ? {f24[11:0], 12'b0} :
                                           {f24[5:0], 18'b0};
      wire [2:0] fine = (grp == 2'd0) ? fn3 :
                        (grp == 2'd1) ? fn2 :
                        (grp == 2'd2) ? fn1 : fn0;
      wire [23:0] sh2 = fine[2] ? {coarse[19:0], 4'b0} :
                        fine[1] ? {coarse[21:0], 2'b0} : coarse;
      assign normalized = fine[0] ? {sh2[21:0], 1'b0} : sh2[22:0];
      wire [E:0] grpBase = (grp == 2'd0) ? BIAS :
                           (grp == 2'd1) ? (BIAS - (E+1)'(6)) :
                           (grp == 2'd2) ? (BIAS - (E+1)'(12)) :
                                           (BIAS - (E+1)'(18));
      assign subExp = (nz3 || nz2 || nz1 || nz0) ? (grpBase - {{(E-2){1'b0}}, fine}) : {(E+1){1'b0}};
    end else if (F == 52) begin : gen_fp64
      wire [53:0] f54 = {fraction, 2'b0};
      wire [8:0] nz;
      wire [2:0] fn [0:8];
      genvar k;
      for (k = 0; k < 9; k = k + 1) begin : gen_c6
        assign nz[k] = |f54[6*k +: 6];
        assign fn[k] = clz6(f54[6*k +: 6]);
      end
      wire any2 = nz[8] || nz[7] || nz[6];
      wire any1 = nz[5] || nz[4] || nz[3];
      wire any0 = nz[2] || nz[1] || nz[0];
      wire [53:0] shG2 = nz[8] ? f54 : nz[7] ? {f54[47:0], 6'b0} : {f54[41:0], 12'b0};
      wire [53:0] shG1 = nz[5] ? {f54[35:0], 18'b0} : nz[4] ? {f54[29:0], 24'b0} : {f54[23:0], 30'b0};
      wire [53:0] shG0 = nz[2] ? {f54[17:0], 36'b0} : nz[1] ? {f54[11:0], 42'b0} : {f54[5:0], 48'b0};
      wire [2:0]  fnG2 = nz[8] ? fn[8] : nz[7] ? fn[7] : fn[6];
      wire [2:0]  fnG1 = nz[5] ? fn[5] : nz[4] ? fn[4] : fn[3];
      wire [2:0]  fnG0 = nz[2] ? fn[2] : nz[1] ? fn[1] : fn[0];
      wire [E:0] base2 = nz[8] ? BIAS : nz[7] ? (BIAS - (E+1)'(6)) : (BIAS - (E+1)'(12));
      wire [E:0] base1 = nz[5] ? (BIAS - (E+1)'(18)) : nz[4] ? (BIAS - (E+1)'(24)) : (BIAS - (E+1)'(30));
      wire [E:0] base0 = nz[2] ? (BIAS - (E+1)'(36)) : nz[1] ? (BIAS - (E+1)'(42)) : (BIAS - (E+1)'(48));
      wire [53:0] coarse = any2 ? shG2 : any1 ? shG1 : shG0;
      wire [2:0]  fine   = any2 ? fnG2 : any1 ? fnG1 : fnG0;
      wire [E:0]  grpBase = any2 ? base2 : any1 ? base1 : base0;
      wire [53:0] sh2 = fine[2] ? {coarse[49:0], 4'b0} :
                        fine[1] ? {coarse[51:0], 2'b0} : coarse;
      assign normalized = fine[0] ? sh2[51:0] : sh2[52:1];
      assign subExp = (any2 || any1 || any0) ? (grpBase - {{(E-2){1'b0}}, fine}) : {(E+1){1'b0}};
    end else begin : gen_generic
      wire [$clog2(F)-1:0] leading;
      DitDahA1FpClz #(F) count(fraction, leading);
      assign normalized = (fraction << leading) << 1;
      assign subExp = (|fraction) ? (BIAS - {{(E+1-$clog2(F)){1'b0}}, leading}) : {(E+1){1'b0}};
    end
  endgenerate

  always @(posedge clock) if (enable) result <= {bits[E+S-1],
    exponent == 0 ? subExp : (&exponent) ? specialExp : normalExp,
    exponent == 0 ? normalized : fraction};
endmodule

module DitDahA1FpDivSqrt #(parameter E = 11, parameter S = 53)(
  input clock, reset, flush, input inValid, sqrt, input [E+S:0] a, b, input [2:0] rm,
  output ready, outValid, output [E+S-1:0] result, output [4:0] flags
);
  // Constant-time radix-4 restoring divider and square-root unit (2 bits/cycle).
  localparam K  = (S + 1) / 2;   // 12 for FP32 (24 bits), 27 for FP64 (54 bits)
  localparam P  = 2 * K;         // 24 for FP32, 54 for FP64
  localparam SH = P - (S - 1);   // 1 for FP32, 2 for FP64
  localparam RW = P + 6;         // signed remainder/trial width (30b FP32, 60b FP64)
  localparam CW = $clog2(K + 1);

  wire isNaNA, isInfA, isZeroA, signA;
  wire signed [E+1:0] sExpA;
  wire [S:0] sigAFull;
  recFNToRawFN #(E, S) rawA(a, isNaNA, isInfA, isZeroA, signA, sExpA, sigAFull);
  wire isSigNaNA;
  isSigNaNRecFN #(E, S) sNaNA(a, isSigNaNA);

  wire isNaNB, isInfB, isZeroB, signB;
  wire signed [E+1:0] sExpB;
  wire [S:0] sigBFull;
  recFNToRawFN #(E, S) rawB(b, isNaNB, isInfB, isZeroB, signB, sExpB, sigBFull);
  wire isSigNaNB;
  isSigNaNRecFN #(E, S) sNaNB(b, isSigNaNB);

  wire [S-1:0] sigA = sigAFull[S-1:0];
  wire [S-1:0] sigB = sigBFull[S-1:0];

  wire nvDiv   = (isZeroA && isZeroB) || (isInfA && isInfB);
  wire nvSqrt  = !isNaNA && !isZeroA && signA;
  wire majorExc = sqrt ? (isSigNaNA || nvSqrt)
                       : (isSigNaNA || isSigNaNB || nvDiv || (!isNaNA && !isInfA && isZeroB));
  wire isNaNIn  = sqrt ? (isNaNA || nvSqrt) : (isNaNA || isNaNB || nvDiv);
  wire nvIn     = majorExc && isNaNIn;
  wire dzIn     = majorExc && !isNaNIn;
  wire isInfIn  = sqrt ? isInfA : (isInfA || isZeroB);
  wire isZeroIn = sqrt ? isZeroA : (isZeroA || isInfB);
  wire signIn   = sqrt ? signA : (signA ^ signB);

  // Initial remainder, divisor multiples, and normalized exponent.
  wire [S:0] diffAB, diff2AB;
  DitDahA1FpAdd #(S+1) subAB({1'b0, sigA}, ~{1'b0, sigB}, 1'b1, diffAB);
  DitDahA1FpAdd #(S+1) sub2AB({sigA, 1'b0}, ~{1'b0, sigB}, 1'b1, diff2AB);
  wire aLtB = diffAB[S];
  wire [S-1:0] divR0Raw = aLtB ? diff2AB[S-1:0] : diffAB[S-1:0];
  wire [RW-1:0] divR0 = {{(RW-P-1){1'b0}}, divR0Raw, {SH{1'b0}}};

  wire [RW-1:0] sqrtR0Even = {{(RW-P-1){1'b0}}, 1'b0, sigA[S-2:0], {SH{1'b0}}};
  wire [RW-1:0] sqrtR0Odd  = {{(RW-P-2){1'b0}}, sigA[S-2], !sigA[S-2], sigA[S-3:0], {(SH+1){1'b0}}};
  wire [RW-1:0] initR = sqrt ? (sExpA[0] ? sqrtR0Odd : sqrtR0Even) : divR0;

  wire [P:0] divD = {sigB, {SH{1'b0}}};
  wire [P+2:0] divD3;
  DitDahA1FpAdd #(P+3) addD3({2'b0, divD}, {1'b0, divD, 1'b0}, 1'b0, divD3);

  wire signed [E+2:0] divExp0 = (E+3)'(sExpA) - (E+3)'(sExpB) + $signed((E+3)'(1 << E));
  wire signed [E+2:0] divExp1 = (E+3)'(sExpA) - (E+3)'(sExpB) + $signed((E+3)'((1 << E) - 1));
  wire signed [E+2:0] divExp  = aLtB ? divExp1 : divExp0;
  wire signed [E+2:0] sqrtExp = $signed({sExpA[E+1], sExpA}) >>> 1;
  wire signed [E+2:0] initExp = sqrt ? (sqrtExp + $signed((E+3)'(1 << (E - 1)))) : divExp;

  reg [CW-1:0] cycleCnt;
  reg sqrtQ, invalidQ, dzQ, isNanQ, isInfQ, isZeroQ, signQ;
  reg [2:0] modeQ;
  reg signed [E+2:0] expQ;
  reg [RW-1:0] remQ;
  reg [P:0] quotQ;
  reg [P:0] divDQ;
  reg [P+2:0] q3Q;
  reg [P-1:0] unitQ;
  reg [RW-1:0] neg9Q;

  reg doneRoundIn;
  assign ready = (cycleCnt == {CW{1'b0}}) && !doneRoundIn;
  wire start = inValid && ready && !flush;

  // Radix-4 iteration datapath: compute T - C1, T - C2, T - C3 in parallel.
  wire [RW-1:0] trialT = {remQ[RW-3:0], 2'b00};
  wire [RW-1:0] unitExt = {{(RW-P){1'b0}}, unitQ};
  wire [RW-1:0] c1Term = sqrtQ ? ({{(RW-P-2){1'b0}}, quotQ, 1'b0} | unitExt)
                               : {{(RW-P-1){1'b0}}, divDQ};
  wire [RW-1:0] c2Term = sqrtQ ? ({{(RW-P-3){1'b0}}, quotQ, 2'b00} | {unitExt[RW-3:0], 2'b00})
                               : {{(RW-P-2){1'b0}}, divDQ, 1'b0};
  wire [RW-1:0] c3Base = sqrtQ ? {{(RW-P-4){1'b0}}, q3Q, 1'b0}
                               : {{(RW-P-3){1'b0}}, q3Q};
  wire [RW-1:0] c3Const = sqrtQ ? neg9Q : {RW{1'b0}};
  wire [RW-1:0] c3Not = ~c3Base;
  wire [RW-1:0] csaS = trialT ^ c3Not ^ c3Const;
  wire [RW-1:0] csaC = ((trialT & c3Not) | (trialT & c3Const) | (c3Not & c3Const)) << 1;

  wire [RW-1:0] diff1, diff2, diff3;
  DitDahA1FpAdd #(RW) sub1(trialT, ~c1Term, 1'b1, diff1);
  DitDahA1FpAdd #(RW) sub2(trialT, ~c2Term, 1'b1, diff2);
  DitDahA1FpAdd #(RW) sub3(csaS, csaC, 1'b1, diff3);

  wire ge1 = !diff1[RW-1];
  wire ge2 = !diff2[RW-1];
  wire ge3 = !diff3[RW-1];
  wire [1:0] digit = ge3 ? 2'd3 : ge2 ? 2'd2 : ge1 ? 2'd1 : 2'd0;
  wire [RW-1:0] nextRem = ge3 ? diff3 : ge2 ? diff2 : ge1 ? diff1 : trialT;
  wire [P:0] unitShift1 = {unitQ, 1'b0};
  wire [P:0] nextQuot = quotQ | (digit[0] ? {1'b0, unitQ} : {(P+1){1'b0}})
                              | (digit[1] ? unitShift1 : {(P+1){1'b0}});

  // Parallel Q3 updates for sqrt (Q3 <= Q3 + 3*d*unit).
  wire [P+2:0] u3 = {2'b0, unitQ, 1'b0} | {3'b0, unitQ};
  wire [P+2:0] u6 = {1'b0, unitQ, 2'b0} | {2'b0, unitQ, 1'b0};
  wire [P+2:0] u9 = {unitQ, 3'b0} | {3'b0, unitQ};
  wire [P+2:0] q3P3, q3P6, q3P9;
  DitDahA1FpAdd #(P+3) addQ3_3(q3Q, u3, 1'b0, q3P3);
  DitDahA1FpAdd #(P+3) addQ3_6(q3Q, u6, 1'b0, q3P6);
  DitDahA1FpAdd #(P+3) addQ3_9(q3Q, u9, 1'b0, q3P9);
  wire [P+2:0] nextQ3 = !sqrtQ ? q3Q :
                        ge3 ? q3P9 :
                        ge2 ? q3P6 :
                        ge1 ? q3P3 : q3Q;

  localparam [P-1:0] INIT_UNIT = {{1'b0}, 1'b1, {(P-2){1'b0}}};
  localparam [RW-1:0] INIT_NEG9 = -({{(RW-4){1'b0}}, 4'd9} << (P - 2));

  reg signed [E+2:0] finExp;
  reg finInvalid, finDz, finNan, finInf, finZero, finSign;
  reg [2:0] finMode;

  wire lastIter = (cycleCnt == {{(CW-1){1'b0}}, 1'b1});
  wire [S+1:0] finSig;
  generate
    if (P == S) begin : gen_fin_eq
      assign finSig = {quotQ[P:0], |remQ};
    end else begin : gen_fin_gt
      assign finSig = {quotQ[P:1], quotQ[0] | (|remQ)};
    end
  endgenerate

  always @(posedge clock) begin
    if (reset || flush) begin
      cycleCnt    <= {CW{1'b0}};
      doneRoundIn <= 1'b0;
    end else begin
      doneRoundIn <= 1'b0;
      if (start) begin
        cycleCnt <= K[CW-1:0];
        sqrtQ    <= sqrt;
        invalidQ <= nvIn;
        dzQ      <= dzIn;
        isNanQ   <= isNaNIn;
        isInfQ   <= isInfIn;
        isZeroQ  <= isZeroIn;
        signQ    <= signIn;
        modeQ    <= rm;
        expQ     <= initExp;
        remQ     <= initR;
        quotQ    <= {1'b1, {P{1'b0}}};
        divDQ    <= divD;
        q3Q      <= sqrt ? {3'b011, {P{1'b0}}} : divD3;
        unitQ    <= INIT_UNIT;
        neg9Q    <= INIT_NEG9;
      end else if (cycleCnt != {CW{1'b0}}) begin
        cycleCnt <= cycleCnt - {{(CW-1){1'b0}}, 1'b1};
        remQ     <= nextRem;
        quotQ    <= nextQuot;
        q3Q      <= nextQ3;
        unitQ    <= {2'b00, unitQ[P-1:2]};
        neg9Q    <= {2'b11, neg9Q[RW-1:2]};
        if (lastIter) begin
          doneRoundIn <= 1'b1;
          finExp      <= expQ;
          finInvalid  <= invalidQ;
          finDz       <= dzQ;
          finNan      <= isNanQ;
          finInf      <= isInfQ || dzQ;
          finZero     <= isZeroQ;
          finSign     <= signQ;
          finMode     <= modeQ;
        end
      end
    end
  end

  wire [S-1:0] discard;
  for (genvar j = 0; j < S; j = j+1)
    assign discard[j] = finExp < $signed((E+3)'((1<<(E-1))+2-j));
  wire [E+S:0] rec;
  wire [4:0] roundFlags;
  DitDahA1FpRound #(E,S) roundResult(clock, 1'b1, finInvalid, finNan, finInf, finZero, finSign,
    finExp, discard, finSig, finMode, rec, roundFlags);
  recFNToFN #(E,S) decode(rec, result);

  reg [1:0] valid;
  always @(posedge clock) valid <= (reset || flush) ? 2'b0 : {valid[0], doneRoundIn};
  assign outValid = valid[1];
  wire divideByZero;
  DitDahA1FpDelay #(1,2) alignException(clock, 1'b1, finDz, divideByZero);
  assign flags = {roundFlags[4], divideByZero, roundFlags[2:0]};
endmodule

module DitDahA1VectorFpu #(parameter ZVFHMIN = 1, parameter ZVFH = 0, parameter ZVFBFMIN = 0, parameter ZVFBFWMA = 0)(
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
  localparam [5:0] OP_CVT_BF16_W   = 6'd41;
  localparam [5:0] OP_CVT_BF16_N   = 6'd42;
  localparam [5:0] OP_WMACC_BF16   = 6'd43;

  localparam [15:0] ONE16 = 16'h3c00;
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
                 ((cmdOp >= OP_MACC) && (cmdOp <= OP_SUBW)) ||
                 (cmdOp == OP_WMACC_BF16);
  wire isDivOp = (cmdOp == OP_DIV) || (cmdOp == OP_RDIV) || (cmdOp == OP_SQRT);
  wire isCvtOp = ((cmdOp >= OP_CVT_XU_F) && (cmdOp <= OP_CVT_ROD_FF)) ||
                 (cmdOp == OP_CVT_BF16_W) || (cmdOp == OP_CVT_BF16_N);
  wire isMoveOp = (cmdOp == OP_MERGE) || (cmdOp == OP_MOVE_BITS);
  wire isMiscOp = !isFmaOp && !isDivOp && !isCvtOp && !isMoveOp;

  wire isFma16  = (ZVFH != 0) && isFmaOp && (cmdSew == 2'd1) && !cmdWidening;
  wire isFma32  = isFmaOp && (cmdSew == 2'd2) && !cmdWidening;
  wire isFma32W = (ZVFH != 0 || ZVFBFWMA != 0) && isFmaOp && (cmdSew == 2'd1) && cmdWidening;
  wire isFma64  = isFmaOp && ((cmdSew == 2'd3) || (cmdSew == 2'd2 && cmdWidening));
  wire isDiv16  = (ZVFH != 0) && isDivOp && (cmdSew == 2'd1);
  wire isDiv32  = isDivOp && (cmdSew == 2'd2);
  wire isDiv64  = isDivOp && (cmdSew == 2'd3);

  // FSM state
  localparam [3:0] ST_IDLE    = 4'd0;
  localparam [3:0] ST_FMA32   = 4'd1;
  localparam [3:0] ST_FMA64   = 4'd2;
  localparam [3:0] ST_FMAW0   = 4'd3;
  localparam [3:0] ST_FMAW1   = 4'd4;
  localparam [3:0] ST_DIV32   = 4'd5;
  localparam [3:0] ST_DIV64   = 4'd6;
  localparam [3:0] ST_ENCODE  = 4'd7;
  localparam [3:0] ST_ISSUE   = 4'd8;
  localparam [3:0] ST_CVT     = 4'd9;
  localparam [3:0] ST_EST     = 4'd10;
  localparam [3:0] ST_FMA16   = 4'd11;
  localparam [3:0] ST_FMA32W0 = 4'd12;
  localparam [3:0] ST_FMA32W1 = 4'd13;
  localparam [3:0] ST_DIV16   = 4'd14;

  reg [3:0]  st;
  reg [3:0] cvtValid;
  always @(posedge clock) cvtValid <= reset || flush ? 0 : {cvtValid[2:0], st == ST_ENCODE && isCvtOp};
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

  // Issue both widening beats from the held request on successive clocks.
  reg widenFeed1;
  reg widen32Feed1;
  reg [4:0] widenPreFlags0, widenPreFlags1;
  reg [4:0] widen32PreFl0, widen32PreFl1, widen32PreFl2, widen32PreFl3;

  // Dividers finish on fixed cycles; latch per-lane results cleanly.
  reg        div32Done0, div32Done1;
  reg [31:0] div32Val0, div32Val1;
  reg [4:0]  div32Flg0, div32Flg1;
  reg [3:0]  div16Done;
  reg [15:0] div16Val [0:3];
  reg [4:0]  div16Flg [0:3];

  // Divider ready wires
  wire div16Ready, div32Ready0, div32Ready1, div64Ready;
  wire accept = req_valid && req_ready && !flush;

  wire sewStreamOk = req_bits_sew[1] || (ZVFH != 0 && req_bits_sew == 2'd1);
  wire streamRequest = !req_bits_widening && sewStreamOk &&
                       (req_bits_op <= OP_MUL || (req_bits_op >= OP_MACC && req_bits_op <= OP_NMSUB));
  wire streamAccept = accept && streamRequest;
  reg [6:0] streamValid;
  wire streamOut = streamValid[6];
  wire advance = !streamOut || resp_ready;
  always @(posedge clock) begin
    if (reset || flush) streamValid <= 0;
    else if (advance) streamValid <= {streamValid[5:0], streamAccept};
  end

  wire [3:0] streamTag;
  wire [7:0] streamMask, streamMaskHi;
  wire [3:0] streamActive;
  wire [1:0] streamSew;
  DitDahA1FpDelay #(26, 7) responseControl(clock, advance,
    {req_bits_tag, req_bits_byteMask, req_bits_byteMaskHi, req_bits_elemActive[3:0], req_bits_sew[1:0]},
    {streamTag, streamMask, streamMaskHi, streamActive, streamSew});

  always @(posedge clock) begin
    if (accept && !streamRequest) begin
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
  wire [15:0] misc16Res [0:3];
  wire [3:0]  misc16Cmp;
  wire [4:0]  misc16Flg [0:3];
  genvar i;
  generate
    if (ZVFH != 0) begin : gen_misc16
      for (i = 0; i < 4; i = i + 1) begin : m16
        DitDahA1VectorElemMisc #(16) misc16_u(
          clock, cmdOp, cmdVs2[16*i +: 16], cmdVs1[16*i +: 16], cmdFrm,
          misc16Res[i], misc16Cmp[i], misc16Flg[i]
        );
      end
    end else begin : gen_no_misc16
      for (i = 0; i < 4; i = i + 1) begin : m16z
        assign misc16Res[i] = 16'b0;
        assign misc16Cmp[i] = 1'b0;
        assign misc16Flg[i] = 5'b0;
      end
    end
  endgenerate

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
  DitDahA1VectorCvt #(ZVFHMIN, ZVFH, ZVFBFMIN) cvtUnit(
    clock, cmdOp, cmdSew, cmdFrm,
    cmdWidening, cmdNarrowing,
    isCvtOp ? cmdVs2 : 64'b0, isCvtOp ? cmdVs2Hi : 64'b0, curElemActive, curByteMask,
    cvtResLo, cvtResHi, cvtFlags
  );

  // Merge / MoveBits (strictly constant-latency bit selection, zero data-dependent branching)
  wire [63:0] merge16 = {
    (cmdMasked && !cmdMask[3]) ? cmdVs2[63:48] : cmdVs1[63:48],
    (cmdMasked && !cmdMask[2]) ? cmdVs2[47:32] : cmdVs1[47:32],
    (cmdMasked && !cmdMask[1]) ? cmdVs2[31:16] : cmdVs1[31:16],
    (cmdMasked && !cmdMask[0]) ? cmdVs2[15:0]  : cmdVs1[15:0]
  };
  wire [63:0] merge32 = {
    (cmdMasked && !cmdMask[1]) ? cmdVs2[63:32] : cmdVs1[63:32],
    (cmdMasked && !cmdMask[0]) ? cmdVs2[31:0]  : cmdVs1[31:0]
  };
  wire [63:0] merge64 = (cmdMasked && !cmdMask[0]) ? cmdVs2 : cmdVs1;
  wire [63:0] moveRes = (cmdOp == OP_MOVE_BITS) ? cmdVs1 :
                        (cmdSew == 2'd1) ? merge16 :
                        (cmdSew == 2'd2) ? merge32 : merge64;

  // FP16 / BF16 / FP32 / FP64 Recoding & Widening Pre-Conversion
  wire useReqEnc = streamAccept;
  wire encodeHeld = advance && st == ST_ENCODE && (isFmaOp || isDivOp);
  wire [1:0] encSew = useReqEnc ? req_bits_sew : cmdSew;
  wire enc16 = (streamAccept || encodeHeld) && encSew == 2'd1;
  wire enc32 = ((streamAccept || encodeHeld) && encSew == 2'd2) ||
               (encodeHeld && cmdWidening && cmdSew == 2'd1);
  wire enc64 = ((streamAccept || encodeHeld) && encSew == 2'd3) ||
               (encodeHeld && cmdWidening && cmdSew == 2'd2);
  wire [63:0] encVs1Src = useReqEnc ? req_bits_vs1 : cmdVs1;
  wire [63:0] encVs2Src = useReqEnc ? req_bits_vs2 : cmdVs2;
  wire [63:0] encVdSrc  = useReqEnc ? req_bits_vd  : cmdVd;

  wire [16:0] vs1Rec16 [0:3];
  wire [16:0] vs2Rec16 [0:3];
  wire [16:0] vdRec16  [0:3];
  wire [16:0] oneRec16;
  wire [32:0] vs1Widen32 [0:3];
  wire [32:0] vs2Widen32 [0:3];
  wire [4:0]  vs1Widen32Fl [0:3];
  wire [4:0]  vs2Widen32Fl [0:3];
  generate
    if (ZVFH != 0) begin : gen_enc16
      fNToRecFN #(5, 11) encOne16(ONE16, oneRec16);
      for (i = 0; i < 4; i = i + 1) begin : e16
        DitDahA1FpEncode #(5, 11) eVs1(clock, enc16, encVs1Src[16*i +: 16], vs1Rec16[i]);
        DitDahA1FpEncode #(5, 11) eVs2(clock, enc16, encVs2Src[16*i +: 16], vs2Rec16[i]);
        DitDahA1FpEncode #(5, 11) eVd (clock, enc16, encVdSrc [16*i +: 16], vdRec16[i]);
        recFNToRecFN #(5, 11, 8, 24) wVs1(1'b1, vs1Rec16[i], cmdFrm, vs1Widen32[i], vs1Widen32Fl[i]);
        recFNToRecFN #(5, 11, 8, 24) wVs2(1'b1, vs2Rec16[i], cmdFrm, vs2Widen32[i], vs2Widen32Fl[i]);
      end
    end else begin : gen_no_enc16
      assign oneRec16 = 17'b0;
      for (i = 0; i < 4; i = i + 1) begin : e16z
        assign vs1Rec16[i] = 17'b0; assign vs2Rec16[i] = 17'b0; assign vdRec16[i] = 17'b0;
        assign vs1Widen32[i] = 33'b0; assign vs2Widen32[i] = 33'b0;
        assign vs1Widen32Fl[i] = 5'b0; assign vs2Widen32Fl[i] = 5'b0;
      end
    end
  endgenerate

  wire [32:0] vs1BfRec32 [0:3];
  wire [32:0] vs2BfRec32 [0:3];
  generate
    if (ZVFBFWMA != 0) begin : gen_enc_bf16
      for (i = 0; i < 4; i = i + 1) begin : ebf
        DitDahA1Bf16ToRec32 eBf1(clock, enc16, encVs1Src[16*i +: 16], vs1BfRec32[i]);
        DitDahA1Bf16ToRec32 eBf2(clock, enc16, encVs2Src[16*i +: 16], vs2BfRec32[i]);
      end
    end else begin : gen_no_enc_bf16
      for (i = 0; i < 4; i = i + 1) begin : ebfz
        assign vs1BfRec32[i] = 33'b0;
        assign vs2BfRec32[i] = 33'b0;
      end
    end
  endgenerate

  wire [32:0] vs1Rec32 [0:1];
  wire [32:0] vs2Rec32 [0:1];
  wire [32:0] vs2HiRec32 [0:1];
  wire [32:0] vdRec32  [0:1];
  wire [32:0] oneRec32;
  fNToRecFN #(8, 24) encOne32(ONE32, oneRec32);

  wire [64:0] vs1Widen64 [0:1];
  wire [64:0] vs2Widen64 [0:1];
  wire [4:0]  vs1WidenFl [0:1];
  wire [4:0]  vs2WidenFl [0:1];

  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_enc32
      DitDahA1FpEncode #(8, 24) eVs1(clock, enc32, encVs1Src[32*i +: 32], vs1Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVs2(clock, enc32, encVs2Src[32*i +: 32], vs2Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVd(clock, enc32, encVdSrc [32*i +: 32], vdRec32[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs1(1'b1, vs1Rec32[i], cmdFrm, vs1Widen64[i], vs1WidenFl[i]);
      recFNToRecFN #(8, 24, 11, 53) wVs2(1'b1, vs2Rec32[i], cmdFrm, vs2Widen64[i], vs2WidenFl[i]);
      if (ZVFH != 0 || ZVFBFWMA != 0) begin : gen_enc32_hi
        DitDahA1FpEncode #(8, 24) eVs2H(clock, enc32, cmdVs2Hi[32*i +: 32], vs2HiRec32[i]);
      end else begin : gen_no_enc32_hi
        assign vs2HiRec32[i] = 33'b0;
      end
    end
  endgenerate

  // FP64 Recoding (uniform 7-cycle stream with 3x3 6-bit-chunk encoder)
  wire [64:0] vs1Rec64, vs2Rec64, vs2HiRec64, vdRec64, oneRec64;
  fNToRecFN #(11, 53) encOne64  (ONE64,          oneRec64);
  DitDahA1FpEncode #(11, 53) encVs1_64(clock, enc64, encVs1Src, vs1Rec64);
  DitDahA1FpEncode #(11, 53) encVs2_64(clock, enc64, encVs2Src, vs2Rec64);
  DitDahA1FpEncode #(11, 53) encVs2H_64(clock, enc64, cmdVs2Hi, vs2HiRec64);
  DitDahA1FpEncode #(11, 53) encVd_64(clock, enc64, encVdSrc,   vdRec64);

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
  reg encodedWide;
  reg [1:0] encodedSew;
  always @(posedge clock) if (streamAccept || encodeHeld) begin
    {encodedOp, encodedFrm, encodedWide, encodedSew} <= useReqEnc ?
      {req_bits_op, req_bits_frm, req_bits_widening, req_bits_sew} :
      {cmdOp, cmdFrm, cmdWidening, cmdSew};
  end
  wire [1:0] fmaOpCode = decodeFmaOp(encodedOp);

  // Quad FP16 FMA Pipelines (parallel single-width FP16 when ZVFH != 0)
  wire        fma16OutValid [0:3];
  wire [16:0] fma16OutRec   [0:3];
  wire [15:0] fma16OutFn    [0:3];
  wire [4:0]  fma16OutFl    [0:3];
  generate
    if (ZVFH != 0) begin : gen_fma16
      for (i = 0; i < 4; i = i + 1) begin : lane16
        wire [16:0] mulZero16 = {vs2Rec16[i][16] ^ vs1Rec16[i][16], 16'b0};
        wire is16AddSub  = (encodedOp == OP_ADD) || (encodedOp == OP_SUB);
        wire is16RSub    = (encodedOp == OP_RSUB);
        wire is16Mul     = (encodedOp == OP_MUL);
        wire is16MaccGrp = (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);
        wire [16:0] f16A = is16RSub ? vs1Rec16[i] :
                           (is16AddSub || is16Mul) ? vs2Rec16[i] : vs1Rec16[i];
        wire [16:0] f16B = (is16AddSub || is16RSub) ? oneRec16 :
                           is16Mul ? vs1Rec16[i] :
                           is16MaccGrp ? vs2Rec16[i] : vdRec16[i];
        wire [16:0] f16C = is16AddSub ? vs1Rec16[i] :
                           is16RSub ? vs2Rec16[i] :
                           is16Mul ? mulZero16 :
                           is16MaccGrp ? vdRec16[i] : vs2Rec16[i];
        DitDahA1VectorFmaPipe #(5, 11) pipe16(
          clock, advance, reset || flush, (streamValid[0] && encodedSew == 2'd1) || (issue && isFma16), fmaOpCode,
          f16A, f16B, f16C, encodedFrm,
          fma16OutValid[i], fma16OutRec[i], fma16OutFl[i]
        );
        recFNToFN #(5, 11) decFma16(fma16OutRec[i], fma16OutFn[i]);
      end
    end else begin : gen_no_fma16
      for (i = 0; i < 4; i = i + 1) begin : lane16z
        assign fma16OutValid[i] = 1'b0;
        assign fma16OutRec[i] = 17'b0;
        assign fma16OutFn[i] = 16'b0;
        assign fma16OutFl[i] = 5'b0;
      end
    end
  endgenerate

  // Widening controls shared by FP16->FP32, BF16->FP32, and FP32->FP64
  wire isWAddSub  = encodedWide && ((encodedOp == OP_ADD) || (encodedOp == OP_SUB));
  wire isWWAddSub = encodedWide && ((encodedOp == OP_ADDW) || (encodedOp == OP_SUBW));
  wire isWMul     = encodedWide && (encodedOp == OP_MUL);
  wire isWMacc    = encodedWide && (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);
  wire isBf16W    = (ZVFBFWMA != 0) && (encodedOp == OP_WMACC_BF16);

  // Dual FP32 FMA Pipelines (parallel single-width FP32 + 2-beat widening FP16/BF16->FP32)
  wire [32:0] w32A [0:3];
  wire [32:0] w32B [0:3];
  wire [32:0] w32C [0:3];
  wire [4:0]  preFl32 [0:3];
  generate
    for (i = 0; i < 4; i = i + 1) begin : gen_w32_in
      wire [32:0] vd32Src;
      wire [32:0] vs232Src;
      if (i < 2) begin : gen_w32_lo
        assign vd32Src  = vdRec32[i];
        assign vs232Src = vs2Rec32[i];
      end else begin : gen_w32_hi
        assign vd32Src  = vs2HiRec32[i - 2];
        assign vs232Src = vs2HiRec32[i - 2];
      end
      wire [32:0] mulZero32W = {vs2Rec16[i][16] ^ vs1Rec16[i][16], 32'b0};
      assign w32A[i] = isBf16W ? vs1BfRec32[i] :
                       (isWWAddSub ? vs232Src : (isWMacc ? vs1Widen32[i] : vs2Widen32[i]));
      assign w32B[i] = isBf16W ? vs2BfRec32[i] :
                       ((isWAddSub || isWWAddSub) ? oneRec32 : (isWMacc ? vs2Widen32[i] : vs1Widen32[i]));
      assign w32C[i] = isBf16W ? vd32Src :
                       ((isWAddSub || isWWAddSub) ? vs1Widen32[i] : (isWMul ? mulZero32W : vd32Src));
      assign preFl32[i] = isBf16W ? 5'b0 :
                          (isWWAddSub ? vs1Widen32Fl[i] : (vs1Widen32Fl[i] | vs2Widen32Fl[i]));
    end
  endgenerate

  wire [32:0] fma32A [0:1];
  wire [32:0] fma32B [0:1];
  wire [32:0] fma32C [0:1];
  wire        fma32OutValid [0:1];
  wire [32:0] fma32OutRec   [0:1];
  wire [31:0] fma32OutFn    [0:1];
  wire [4:0]  fma32OutFl    [0:1];

  wire fma32InValid = (streamValid[0] && encodedSew == 2'd2) || (issue && (isFma32 || isFma32W)) || widen32Feed1;
  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_fma32
      wire mulSign = vs2Rec32[i][32] ^ vs1Rec32[i][32];
      wire [32:0] mulZeroRec = {mulSign, 32'b0};
      wire isAddSub = (encodedOp == OP_ADD) || (encodedOp == OP_SUB);
      wire isRSub   = (encodedOp == OP_RSUB);
      wire isMul    = (encodedOp == OP_MUL);
      wire isMaccGrp = (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);

      wire [32:0] s32A = isRSub ? vs1Rec32[i] :
                         (isAddSub || isMul) ? vs2Rec32[i] : vs1Rec32[i];
      wire [32:0] s32B = (isAddSub || isRSub) ? oneRec32 :
                         isMul ? vs1Rec32[i] :
                         isMaccGrp ? vs2Rec32[i] : vdRec32[i];
      wire [32:0] s32C = isAddSub ? vs1Rec32[i] :
                         isRSub ? vs2Rec32[i] :
                         isMul ? mulZeroRec :
                         isMaccGrp ? vdRec32[i] : vs2Rec32[i];

      assign fma32A[i] = ((ZVFH != 0 || ZVFBFWMA != 0) && encodedWide) ?
                         (widen32Feed1 ? w32A[i + 2] : w32A[i]) : s32A;
      assign fma32B[i] = ((ZVFH != 0 || ZVFBFWMA != 0) && encodedWide) ?
                         (widen32Feed1 ? w32B[i + 2] : w32B[i]) : s32B;
      assign fma32C[i] = ((ZVFH != 0 || ZVFBFWMA != 0) && encodedWide) ?
                         (widen32Feed1 ? w32C[i + 2] : w32C[i]) : s32C;

      DitDahA1VectorFmaPipe #(8, 24) pipe32(
        clock, advance, reset || flush, fma32InValid, fmaOpCode,
        fma32A[i], fma32B[i], fma32C[i], encodedFrm,
        fma32OutValid[i], fma32OutRec[i], fma32OutFl[i]
      );
      recFNToFN #(8, 24) decFma32(fma32OutRec[i], fma32OutFn[i]);
    end
  endgenerate

  // Single FP64 FMA Pipeline (single-width FP64 + 2-beat widening FP32->FP64)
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

  wire        fma64InValid = (streamValid[0] && encodedSew == 2'd3) || (issue && isFma64) || widenFeed1;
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

  // Quad FP16 + Dual FP32 + Single FP64 Constant-Time Div/Sqrt Units
  wire isSqrt = (cmdOp == OP_SQRT);
  wire isRDiv = (cmdOp == OP_RDIV);

  reg launchDiv16, launchDiv32, launchDiv64, divSqrt;
  reg [2:0] divMode;
  always @(posedge clock) begin
    launchDiv16 <= !reset && issue && isDiv16;
    launchDiv32 <= !reset && issue && isDiv32;
    launchDiv64 <= !reset && issue && isDiv64;
    {divSqrt, divMode} <= {isSqrt, cmdFrm};
  end

  wire [3:0]  div16OutValid;
  wire [15:0] div16OutFn    [0:3];
  wire [4:0]  div16OutFl    [0:3];
  wire [3:0]  div16RdyArr;
  generate
    if (ZVFH != 0) begin : gen_div16
      for (i = 0; i < 4; i = i + 1) begin : d16
        reg [16:0] a, b;
        always @(posedge clock) begin
          a <= isRDiv ? vs1Rec16[i] : vs2Rec16[i];
          b <= isRDiv ? vs2Rec16[i] : vs1Rec16[i];
        end
        DitDahA1FpDivSqrt #(5, 11) divU16(clock, reset, flush || flushedDiv,
          launchDiv16, divSqrt, a, b, divMode,
          div16RdyArr[i], div16OutValid[i], div16OutFn[i], div16OutFl[i]);
      end
      assign div16Ready = &div16RdyArr;
    end else begin : gen_no_div16
      assign div16OutValid = 4'b0;
      assign div16RdyArr = 4'hf;
      assign div16Ready = 1'b1;
      for (i = 0; i < 4; i = i + 1) begin : d16z
        assign div16OutFn[i] = 16'b0;
        assign div16OutFl[i] = 5'b0;
      end
    end
  endgenerate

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
                     div16Ready && div32Ready0 && div32Ready1 && div64Ready;
  wire [4:0] streamFlags16 = (ZVFH != 0) ? (
    (streamActive[0] ? fma16OutFl[0] : 5'b0) |
    (streamActive[1] ? fma16OutFl[1] : 5'b0) |
    (streamActive[2] ? fma16OutFl[2] : 5'b0) |
    (streamActive[3] ? fma16OutFl[3] : 5'b0)) : 5'b0;
  wire [4:0] streamFlags = (streamSew == 2'd3) ? (streamActive[0] ? fma64OutFl : 5'b0) :
                           (streamSew == 2'd2) ? ((streamActive[0] ? fma32OutFl[0] : 5'b0) |
                                                  (streamActive[1] ? fma32OutFl[1] : 5'b0)) :
                           streamFlags16;
  wire [63:0] streamRes = (streamSew == 2'd3) ? fma64OutFn :
                          (streamSew == 2'd2) ? {fma32OutFn[1], fma32OutFn[0]} :
                          {fma16OutFn[3], fma16OutFn[2], fma16OutFn[1], fma16OutFn[0]};
  assign resp_valid           = (streamOut || respValidReg) && !flush;
  assign resp_bits_tag        = streamOut ? streamTag : curTag;
  assign resp_bits_result     = streamOut ? streamRes : outResLo;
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

  wire [3:0] nextDiv16Done = div16Done | div16OutValid;
  wire [15:0] nextDiv16Val0 = div16OutValid[0] ? div16OutFn[0] : div16Val[0];
  wire [15:0] nextDiv16Val1 = div16OutValid[1] ? div16OutFn[1] : div16Val[1];
  wire [15:0] nextDiv16Val2 = div16OutValid[2] ? div16OutFn[2] : div16Val[2];
  wire [15:0] nextDiv16Val3 = div16OutValid[3] ? div16OutFn[3] : div16Val[3];
  wire [4:0]  nextDiv16Flg0 = div16OutValid[0] ? div16OutFl[0] : div16Flg[0];
  wire [4:0]  nextDiv16Flg1 = div16OutValid[1] ? div16OutFl[1] : div16Flg[1];
  wire [4:0]  nextDiv16Flg2 = div16OutValid[2] ? div16OutFl[2] : div16Flg[2];
  wire [4:0]  nextDiv16Flg3 = div16OutValid[3] ? div16OutFl[3] : div16Flg[3];

  always @(posedge clock) begin
    if (reset) begin
      st             <= ST_IDLE;
      respValidReg   <= 1'b0;
      flushedDiv     <= 1'b0;
      widenFeed1     <= 1'b0;
      widen32Feed1   <= 1'b0;
      div32Done0     <= 1'b0;
      div32Done1     <= 1'b0;
      div16Done      <= 4'b0;
      outResLo       <= 64'b0;
      outResHi       <= 64'b0;
      outMaskRes     <= 4'b0;
      outFflags      <= 5'b0;
      widenPreFlags0 <= 5'b0;
      widenPreFlags1 <= 5'b0;
      widen32PreFl0  <= 5'b0;
      widen32PreFl1  <= 5'b0;
      widen32PreFl2  <= 5'b0;
      widen32PreFl3  <= 5'b0;
      div32Val0      <= 32'b0;
      div32Val1      <= 32'b0;
      div32Flg0      <= 5'b0;
      div32Flg1      <= 5'b0;
      div16Val[0]    <= 16'b0; div16Val[1] <= 16'b0; div16Val[2] <= 16'b0; div16Val[3] <= 16'b0;
      div16Flg[0]    <= 5'b0;  div16Flg[1] <= 5'b0;  div16Flg[2] <= 5'b0;  div16Flg[3] <= 5'b0;
    end else begin
      widenFeed1   <= 1'b0;
      widen32Feed1 <= 1'b0;

      if (respValidReg && resp_ready) begin
        respValidReg <= 1'b0;
      end

      if (flushedDiv) begin
        if (div16Ready && div32Ready0 && div32Ready1 && div64Ready) begin
          flushedDiv <= 1'b0;
        end
      end

      if (flush) begin
        respValidReg <= 1'b0;
        widenFeed1   <= 1'b0;
        widen32Feed1 <= 1'b0;
        div32Done0   <= 1'b0;
        div32Done1   <= 1'b0;
        div16Done    <= 4'b0;
        if ((st == ST_DIV16) || (st == ST_DIV32) || (st == ST_DIV64)) begin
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
              if (ZVFH != 0 && cmdSew == 2'd1) begin
                outResLo   <= {misc16Res[3], misc16Res[2], misc16Res[1], misc16Res[0]};
                outResHi   <= 64'b0;
                outMaskRes <= misc16Cmp;
                outFflags  <= (curElemActive[0] ? misc16Flg[0] : 5'b0) |
                              (curElemActive[1] ? misc16Flg[1] : 5'b0) |
                              (curElemActive[2] ? misc16Flg[2] : 5'b0) |
                              (curElemActive[3] ? misc16Flg[3] : 5'b0);
              end else if (cmdSew == 2'd2) begin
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
            end else if (isFma16) begin
              st <= ST_FMA16;
            end else if (isFma32) begin
              st <= ST_FMA32;
            end else if (isFma32W) begin
              widen32Feed1  <= 1'b1;
              widen32PreFl0 <= preFl32[0];
              widen32PreFl1 <= preFl32[1];
              widen32PreFl2 <= preFl32[2];
              widen32PreFl3 <= preFl32[3];
              st <= ST_FMA32W0;
            end else if (isFma64) begin
              if (cmdWidening) begin
                widenFeed1     <= 1'b1;
                widenPreFlags0 <= preFl0;
                widenPreFlags1 <= preFl1;
                st <= ST_FMAW0;
              end else begin
                st <= ST_FMA64;
              end
            end else if (isDiv16) begin
              div16Done <= 4'b0;
              st <= ST_DIV16;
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

          ST_FMA16: begin
            if (fma16OutValid[0]) begin
              outResLo     <= {fma16OutFn[3], fma16OutFn[2], fma16OutFn[1], fma16OutFn[0]};
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= (curElemActive[0] ? fma16OutFl[0] : 5'b0) |
                              (curElemActive[1] ? fma16OutFl[1] : 5'b0) |
                              (curElemActive[2] ? fma16OutFl[2] : 5'b0) |
                              (curElemActive[3] ? fma16OutFl[3] : 5'b0);
              respValidReg <= 1'b1;
              st           <= ST_IDLE;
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

          ST_FMA32W0: begin
            if (fma32OutValid[0]) begin
              outResLo  <= {fma32OutFn[1], fma32OutFn[0]};
              outFflags <= (curElemActive[0] ? (widen32PreFl0 | fma32OutFl[0]) : 5'b0) |
                           (curElemActive[1] ? (widen32PreFl1 | fma32OutFl[1]) : 5'b0);
              st        <= ST_FMA32W1;
            end
          end

          ST_FMA32W1: begin
            if (fma32OutValid[0]) begin
              outResHi     <= {fma32OutFn[1], fma32OutFn[0]};
              outMaskRes   <= 4'b0;
              outFflags    <= outFflags |
                              (curElemActive[2] ? (widen32PreFl2 | fma32OutFl[0]) : 5'b0) |
                              (curElemActive[3] ? (widen32PreFl3 | fma32OutFl[1]) : 5'b0);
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

          ST_DIV16: begin
            if (div16OutValid[0]) begin div16Done[0] <= 1'b1; div16Val[0] <= div16OutFn[0]; div16Flg[0] <= div16OutFl[0]; end
            if (div16OutValid[1]) begin div16Done[1] <= 1'b1; div16Val[1] <= div16OutFn[1]; div16Flg[1] <= div16OutFl[1]; end
            if (div16OutValid[2]) begin div16Done[2] <= 1'b1; div16Val[2] <= div16OutFn[2]; div16Flg[2] <= div16OutFl[2]; end
            if (div16OutValid[3]) begin div16Done[3] <= 1'b1; div16Val[3] <= div16OutFn[3]; div16Flg[3] <= div16OutFl[3]; end
            if (&nextDiv16Done) begin
              outResLo     <= {nextDiv16Val3, nextDiv16Val2, nextDiv16Val1, nextDiv16Val0};
              outResHi     <= 64'b0;
              outMaskRes   <= 4'b0;
              outFflags    <= (curElemActive[0] ? nextDiv16Flg0 : 5'b0) |
                              (curElemActive[1] ? nextDiv16Flg1 : 5'b0) |
                              (curElemActive[2] ? nextDiv16Flg2 : 5'b0) |
                              (curElemActive[3] ? nextDiv16Flg3 : 5'b0);
              respValidReg <= 1'b1;
              div16Done    <= 4'b0;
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

// Streaming-only single-width FP16/FP32/FP64 FMA lane for dual-FMA configurations.
module DitDahA1VectorFmaOnly #(
  parameter ZVFHMIN = 1,
  parameter ZVFH = 0,
  parameter ZVFBFMIN = 0,
  parameter ZVFBFWMA = 0
) (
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
  localparam [5:0] OP_ADD   = 6'd0;
  localparam [5:0] OP_SUB   = 6'd1;
  localparam [5:0] OP_RSUB  = 6'd2;
  localparam [5:0] OP_MUL   = 6'd3;
  localparam [5:0] OP_MACC  = 6'd9;
  localparam [5:0] OP_NMACC = 6'd10;
  localparam [5:0] OP_MSAC  = 6'd11;
  localparam [5:0] OP_NMSAC = 6'd12;
  localparam [5:0] OP_NMADD = 6'd14;
  localparam [5:0] OP_MSUB  = 6'd15;
  localparam [5:0] OP_NMSUB = 6'd16;
  localparam [15:0] ONE16   = 16'h3c00;
  localparam [31:0] ONE32   = 32'h3f800000;
  localparam [63:0] ONE64   = 64'h3ff0000000000000;

  reg [6:0] streamValid;
  wire streamOut = streamValid[6];
  wire advance = !streamOut || resp_ready;
  assign req_ready = advance;
  wire accept = req_valid && req_ready && !flush;
  wire enc16 = accept && req_bits_sew == 2'd1;
  wire enc32 = accept && req_bits_sew == 2'd2;
  wire enc64 = accept && req_bits_sew == 2'd3;
  always @(posedge clock) begin
    if (reset || flush) streamValid <= 0;
    else if (advance) streamValid <= {streamValid[5:0], accept};
  end

  wire [3:0] streamTag;
  wire [7:0] streamMask, streamMaskHi;
  wire [3:0] streamActive;
  wire [1:0] streamSew;
  DitDahA1FpDelay #(26, 7) responseControl(clock, advance,
    {req_bits_tag, req_bits_byteMask, req_bits_byteMaskHi, req_bits_elemActive[3:0], req_bits_sew[1:0]},
    {streamTag, streamMask, streamMaskHi, streamActive, streamSew});

  genvar i;
  wire [16:0] vs1Rec16 [0:3], vs2Rec16 [0:3], vdRec16 [0:3], oneRec16;
  generate
    if (ZVFH != 0) begin : gen_enc16
      fNToRecFN #(5, 11) encOne16(ONE16, oneRec16);
      for (i = 0; i < 4; i = i + 1) begin : e16
        DitDahA1FpEncode #(5, 11) eVs1(clock, enc16, req_bits_vs1[16*i +: 16], vs1Rec16[i]);
        DitDahA1FpEncode #(5, 11) eVs2(clock, enc16, req_bits_vs2[16*i +: 16], vs2Rec16[i]);
        DitDahA1FpEncode #(5, 11) eVd (clock, enc16, req_bits_vd [16*i +: 16], vdRec16[i]);
      end
    end else begin : gen_no_enc16
      assign oneRec16 = 17'b0;
      for (i = 0; i < 4; i = i + 1) begin : e16z
        assign vs1Rec16[i] = 17'b0; assign vs2Rec16[i] = 17'b0; assign vdRec16[i] = 17'b0;
      end
    end
  endgenerate

  wire [32:0] vs1Rec32 [0:1], vs2Rec32 [0:1], vdRec32 [0:1], oneRec32;
  fNToRecFN #(8, 24) encOne32(ONE32, oneRec32);
  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_enc32
      DitDahA1FpEncode #(8, 24) eVs1(clock, enc32, req_bits_vs1[32*i +: 32], vs1Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVs2(clock, enc32, req_bits_vs2[32*i +: 32], vs2Rec32[i]);
      DitDahA1FpEncode #(8, 24) eVd(clock, enc32, req_bits_vd [32*i +: 32], vdRec32[i]);
    end
  endgenerate

  wire [64:0] vs1Rec64, vs2Rec64, vdRec64, oneRec64;
  fNToRecFN #(11, 53) encOne64(ONE64, oneRec64);
  DitDahA1FpEncode #(11, 53) encVs1_64(clock, enc64, req_bits_vs1, vs1Rec64);
  DitDahA1FpEncode #(11, 53) encVs2_64(clock, enc64, req_bits_vs2, vs2Rec64);
  DitDahA1FpEncode #(11, 53) encVd_64(clock, enc64, req_bits_vd,  vdRec64);

  function automatic [1:0] decodeFmaOp(input [5:0] op);
    begin
      case (op)
        OP_SUB, OP_RSUB, OP_MSAC, OP_MSUB: decodeFmaOp = 2'b01;
        OP_NMSAC, OP_NMSUB:                decodeFmaOp = 2'b10;
        OP_NMACC, OP_NMADD:                decodeFmaOp = 2'b11;
        default:                           decodeFmaOp = 2'b00;
      endcase
    end
  endfunction

  reg [5:0] encodedOp;
  reg [2:0] encodedFrm;
  reg [1:0] encodedSew;
  always @(posedge clock) if (accept) begin
    {encodedOp, encodedFrm, encodedSew} <= {req_bits_op, req_bits_frm, req_bits_sew};
  end
  wire [1:0] fmaOpCode = decodeFmaOp(encodedOp);
  wire isAddSub  = (encodedOp == OP_ADD) || (encodedOp == OP_SUB);
  wire isRSub    = (encodedOp == OP_RSUB);
  wire isMul     = (encodedOp == OP_MUL);
  wire isMaccGrp = (encodedOp >= OP_MACC) && (encodedOp <= OP_NMSAC);

  wire [16:0] fma16OutRec [0:3];
  wire [15:0] fma16OutFn  [0:3];
  wire [4:0]  fma16OutFl  [0:3];
  wire        fma16OutValid [0:3];
  generate
    if (ZVFH != 0) begin : gen_fma16
      for (i = 0; i < 4; i = i + 1) begin : lane16
        wire [16:0] mulZero16 = {vs2Rec16[i][16] ^ vs1Rec16[i][16], 16'b0};
        wire [16:0] f16A = isRSub ? vs1Rec16[i] : (isAddSub || isMul) ? vs2Rec16[i] : vs1Rec16[i];
        wire [16:0] f16B = (isAddSub || isRSub) ? oneRec16 : isMul ? vs1Rec16[i] : isMaccGrp ? vs2Rec16[i] : vdRec16[i];
        wire [16:0] f16C = isAddSub ? vs1Rec16[i] : isRSub ? vs2Rec16[i] : isMul ? mulZero16 : isMaccGrp ? vdRec16[i] : vs2Rec16[i];
        DitDahA1VectorFmaPipe #(5, 11) pipe16(
          clock, advance, reset || flush, streamValid[0] && encodedSew == 2'd1, fmaOpCode,
          f16A, f16B, f16C, encodedFrm, fma16OutValid[i], fma16OutRec[i], fma16OutFl[i]
        );
        recFNToFN #(5, 11) decFma16(fma16OutRec[i], fma16OutFn[i]);
      end
    end else begin : gen_no_fma16
      for (i = 0; i < 4; i = i + 1) begin : lane16z
        assign fma16OutRec[i] = 17'b0; assign fma16OutFn[i] = 16'b0;
        assign fma16OutFl[i] = 5'b0;   assign fma16OutValid[i] = 1'b0;
      end
    end
  endgenerate

  wire [32:0] fma32OutRec [0:1];
  wire [31:0] fma32OutFn  [0:1];
  wire [4:0]  fma32OutFl  [0:1];
  wire        fma32OutValid [0:1];
  generate
    for (i = 0; i < 2; i = i + 1) begin : gen_fma32
      wire [32:0] mulZeroRec = {vs2Rec32[i][32] ^ vs1Rec32[i][32], 32'b0};
      wire [32:0] fA = isRSub ? vs1Rec32[i] : (isAddSub || isMul) ? vs2Rec32[i] : vs1Rec32[i];
      wire [32:0] fB = (isAddSub || isRSub) ? oneRec32 : isMul ? vs1Rec32[i] : isMaccGrp ? vs2Rec32[i] : vdRec32[i];
      wire [32:0] fC = isAddSub ? vs1Rec32[i] : isRSub ? vs2Rec32[i] : isMul ? mulZeroRec : isMaccGrp ? vdRec32[i] : vs2Rec32[i];
      DitDahA1VectorFmaPipe #(8, 24) pipe32(
        clock, advance, reset || flush, streamValid[0] && encodedSew == 2'd2, fmaOpCode,
        fA, fB, fC, encodedFrm, fma32OutValid[i], fma32OutRec[i], fma32OutFl[i]
      );
      recFNToFN #(8, 24) decFma32(fma32OutRec[i], fma32OutFn[i]);
    end
  endgenerate

  wire [64:0] mulZero64 = {vs2Rec64[64] ^ vs1Rec64[64], 64'b0};
  wire [64:0] f64A = isRSub ? vs1Rec64 : (isAddSub || isMul) ? vs2Rec64 : vs1Rec64;
  wire [64:0] f64B = (isAddSub || isRSub) ? oneRec64 : isMul ? vs1Rec64 : isMaccGrp ? vs2Rec64 : vdRec64;
  wire [64:0] f64C = isAddSub ? vs1Rec64 : isRSub ? vs2Rec64 : isMul ? mulZero64 : isMaccGrp ? vdRec64 : vs2Rec64;
  wire        fma64OutValid;
  wire [64:0] fma64OutRec;
  wire [63:0] fma64OutFn;
  wire [4:0]  fma64OutFl;
  DitDahA1VectorFmaPipe #(11, 53) pipe64(
    clock, advance, reset || flush, streamValid[0] && encodedSew == 2'd3, fmaOpCode,
    f64A, f64B, f64C, encodedFrm, fma64OutValid, fma64OutRec, fma64OutFl
  );
  recFNToFN #(11, 53) decFma64(fma64OutRec, fma64OutFn);

  wire [4:0] streamFlags16 = (ZVFH != 0) ? (
    (streamActive[0] ? fma16OutFl[0] : 5'b0) |
    (streamActive[1] ? fma16OutFl[1] : 5'b0) |
    (streamActive[2] ? fma16OutFl[2] : 5'b0) |
    (streamActive[3] ? fma16OutFl[3] : 5'b0)) : 5'b0;
  wire [4:0] streamFlags = (streamSew == 2'd3) ? (streamActive[0] ? fma64OutFl : 5'b0) :
                           (streamSew == 2'd2) ? ((streamActive[0] ? fma32OutFl[0] : 5'b0) |
                                                  (streamActive[1] ? fma32OutFl[1] : 5'b0)) :
                           streamFlags16;
  wire [63:0] streamRes = (streamSew == 2'd3) ? fma64OutFn :
                          (streamSew == 2'd2) ? {fma32OutFn[1], fma32OutFn[0]} :
                          {fma16OutFn[3], fma16OutFn[2], fma16OutFn[1], fma16OutFn[0]};
  assign resp_valid           = streamOut && !flush;
  assign resp_bits_tag        = streamTag;
  assign resp_bits_result     = streamRes;
  assign resp_bits_resultHi   = 64'b0;
  assign resp_bits_maskResult = 4'b0;
  assign resp_bits_byteMask   = streamMask;
  assign resp_bits_byteMaskHi = streamMaskHi;
  assign resp_bits_fflags     = streamFlags;
endmodule
