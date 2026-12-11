// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module DitDahA1FloatFormat #(parameter W=32, FLEN=64, ZFA=0, ZFHMIN=0)(
  input clock, reset, divideValid,
  input [31:0] instruction,
  input [63:0] a,b,c,
  input [2:0] roundingMode,
  output [63:0] result, divideResult,
  output [4:0] flags, divideFlags,
  output divideReady, divideDone,
  input arithmeticValid,
  output arithmeticDone,
  output [W-1:0] arithmeticResult,
  output [4:0] arithmeticFlags,
  input conversionValid,
  output conversionDone,
  output [63:0] conversionResult,
  output [4:0] conversionFlags
);
  localparam E=W==32?8:11, S=W-E;
  localparam [W-1:0] NAN=({W{1'b1}} >> 1) ^ ((1 << (S-2))-1);
  localparam [W-1:0] ONE=((1 << (E-1))-1) << (S-1);
  wire [W-1:0] av=W==32 && FLEN==64 && a[63:32]!=32'hffffffff ? NAN : a[W-1:0];
  wire [W-1:0] bv=W==32 && FLEN==64 && b[63:32]!=32'hffffffff ? NAN : b[W-1:0];
  wire [W-1:0] cv=W==32 && FLEN==64 && c[63:32]!=32'hffffffff ? NAN : c[W-1:0];
  wire [4:0] operation=instruction[31:27];
  wire fused=instruction[6:0]!=7'h53;
  wire add=operation<=1 && !fused, multiply=operation==2 && !fused;
  wire [W-1:0] mb=add?ONE:bv;
  wire [W-1:0] mc=add?bv:multiply?{av[W-1]^bv[W-1],{(W-1){1'b0}}}:cv;
  wire [W:0] ar,br,mbr,mcr,fma,quotient,integerFloat;
  wire [W-1:0] fmaRaw,divideRaw,divideDecoded,integerFloatRaw;
  wire [4:0] fmaFlags,integerFloatFlags,compareFlags;
  wire [1:0] fmaOperation=fused?instruction[3:2]:add?{1'b0,operation[0]}:2'b0;
  fNToRecFN #(E,S) encodeA(av,ar),encodeB(bv,br),encodeMb(mb,mbr),encodeMc(mc,mcr);
  DitDahA1FmaPipeline #(E,S) arithmetic(clock,reset,arithmeticValid,fmaOperation,ar,mbr,mcr,
    roundingMode,arithmeticDone,fma,fmaFlags);
  divSqrtRecFN_small #(E,S,0) division(~reset,clock,1'b1,divideReady,divideValid,operation==11,ar,br,roundingMode,divideDone,,quotient,divideFlags);
  recFNToFN #(E,S) decodeFma(fma,fmaRaw),decodeDivide(quotient,divideDecoded),decodeInteger(integerFloat,integerFloatRaw);
  // Recoded special values permit unspecified low exponent bits.
  assign divideRaw=quotient[W-1:W-3]==0?{quotient[W],{(W-1){1'b0}}}:
    quotient[W-1:W-3]==6?{quotient[W],{E{1'b1}},{(S-1){1'b0}}}:
    quotient[W-1:W-3]==7?NAN:divideDecoded;
  wire [63:0] integerInput=instruction[21]?a:instruction[20]?{32'b0,a[31:0]}:{{32{a[31]}},a[31:0]};
  wire intIsZero, intSign;
  wire signed [8:0] intSExp;
  wire [64:0] intSig;
  iNToRawFN #(64) fromIntegerRaw(!instruction[20],integerInput,intIsZero,intSign,intSExp,intSig);

  reg convValid;
  reg [4:0] convOp;
  reg [6:0] convInsn;
  reg [2:0] convRm;
  reg [W:0] convAr;
  reg [W-1:0] convAv;
  reg convIntZero, convIntSign;
  reg signed [8:0] convIntSExp;
  reg [64:0] convIntSig;
  always @(posedge clock) begin
    if(reset) convValid<=0;
    else begin
      convValid<=conversionValid;
      if(conversionValid) begin
        convOp<=operation;
        convInsn<=instruction[26:20];
        convRm<=roundingMode;
        convAr<=ar;
        convAv<=av;
        convIntZero<=intIsZero;
        convIntSign<=intSign;
        convIntSExp<=intSExp;
        convIntSig<=intSig;
      end
    end
  end

  wire roundInteger=ZFA && convOp==8 && convInsn[4:1]==2 && !convInsn[6];
  wire modularInteger=ZFA && W==64 && convOp==24 && convInsn[4:0]==8;
  wire [2:0] integerRounding=modularInteger?3'd1:convRm;
  roundAnyRawFNToRecFN #(7,64,E,S,5) roundIntegerResult(
    1'b1,1'b0,1'b0,1'b0,1'b0,convIntZero,convIntSign,convIntSExp,convIntSig,convRm,integerFloat,integerFloatFlags);
  wire [31:0] wordInteger;
  wire [63:0] longInteger;
  wire [2:0] wordFlags,longFlags;
  recFNToIN #(E,S,32) toWord(1'b1,convAr,integerRounding,!convInsn[0],wordInteger,wordFlags);
  recFNToIN #(E,S,64) toLong(1'b1,convAr,convRm,roundInteger||!convInsn[0],longInteger,longFlags);
  wire less,equal,greater,unordered;
  compareRecFN #(E,S) compare(ar,br,operation==20 && instruction[14:12]!=2 && !(ZFA && instruction[14]),less,equal,greater,unordered,compareFlags);
  wire [W-1:0] convertedRaw;
  wire [4:0] convFormatFlags;
  generate if(FLEN==64) begin
    localparam OW=W==32?64:32, OE=OW==32?8:11, OS=OW-OE;
    wire [OW-1:0] other=W==64 && a[63:32]!=32'hffffffff ? 32'h7fc00000 : a[OW-1:0];
    wire [OW:0] recoded;
    reg [OW:0] convRecoded;
    wire [W:0] converted;
    fNToRecFN #(OE,OS) encodeOther(other,recoded);
    always @(posedge clock) if(conversionValid) convRecoded<=recoded;
    recFNToRecFN #(OE,OS,E,S) convert(1'b1,convRecoded,convRm,converted,convFormatFlags);
    recFNToFN #(E,S) decodeConverted(converted,convertedRaw);
  end else begin
    assign convertedRaw=0;
    assign convFormatFlags=0;
  end endgenerate
  wire [W-1:0] roundedRaw,halfWidened;
  wire [15:0] halfNarrowed;
  wire [4:0] halfWidenFlags,halfNarrowFlags;
  generate if(ZFA) begin
    wire [W:0] roundedRecoded;
    iNToRecFN #(64,E,S) roundedInteger(1'b1,1'b1,longInteger,convRm,roundedRecoded,);
    recFNToFN #(E,S) decodeRounded(roundedRecoded,roundedRaw);
  end else assign roundedRaw=0;
  if(ZFHMIN) begin
    wire [15:0] halfOperand=(FLEN==64 ? a[63:16]!=48'hffffffffffff : a[31:16]!=16'hffff)?16'h7e00:a[15:0];
    wire [16:0] halfRecoded,narrowRecoded;
    reg [16:0] convHalfRecoded;
    wire [W:0] wideRecoded;
    fNToRecFN #(5,11) encodeHalf(halfOperand,halfRecoded);
    always @(posedge clock) if(conversionValid) convHalfRecoded<=halfRecoded;
    recFNToRecFN #(5,11,E,S) widenHalf(1'b1,convHalfRecoded,convRm,wideRecoded,halfWidenFlags);
    recFNToFN #(E,S) decodeWidened(wideRecoded,halfWidened);
    recFNToRecFN #(E,S,5,11) narrowHalf(1'b1,convAr,convRm,narrowRecoded,halfNarrowFlags);
    recFNToFN #(5,11) decodeNarrowed(narrowRecoded,halfNarrowed);
  end else begin
    assign halfWidened=0; assign halfNarrowed=0; assign halfWidenFlags=0; assign halfNarrowFlags=0;
  end endgenerate
  function automatic [W-1:0] immediateValue(input [4:0] index);
    integer exponent;
    reg [1:0] fraction;
    begin
      exponent=(1<<(E-1))-1; fraction=0;
      case(index)
        1: exponent=1;
        2: exponent=exponent-16; 3: exponent=exponent-15;
        4: exponent=exponent-8; 5: exponent=exponent-7;
        6: exponent=exponent-4; 7: exponent=exponent-3;
        8,9,10,11,12,13,14,15,16,17,18,19,20,21,22: begin exponent=exponent-2+(({27'b0,index}-8)>>2); fraction=index[1:0]; end
        23: exponent=exponent+2; 24: exponent=exponent+3; 25: exponent=exponent+4;
        26: exponent=exponent+7; 27: exponent=exponent+8;
        28: exponent=exponent+15; 29: exponent=exponent+16;
        30,31: begin exponent=(1<<E)-1; fraction=index==31?2:0; end
      endcase
      immediateValue=0;
      immediateValue[W-1]=index==0;
      immediateValue[W-2:S-1]=exponent[E-1:0];
      immediateValue[S-2 -: 2]=fraction;
    end
  endfunction
  function automatic [15:0] halfImmediateValue(input [4:0] index);
    case(index)
      5'd0:  halfImmediateValue = 16'hbc00;
      5'd1:  halfImmediateValue = 16'h0400;
      5'd2:  halfImmediateValue = 16'h0100;
      5'd3:  halfImmediateValue = 16'h0200;
      5'd4:  halfImmediateValue = 16'h1c00;
      5'd5:  halfImmediateValue = 16'h2000;
      5'd6:  halfImmediateValue = 16'h2c00;
      5'd7:  halfImmediateValue = 16'h3000;
      5'd8:  halfImmediateValue = 16'h3400;
      5'd9:  halfImmediateValue = 16'h3500;
      5'd10: halfImmediateValue = 16'h3600;
      5'd11: halfImmediateValue = 16'h3700;
      5'd12: halfImmediateValue = 16'h3800;
      5'd13: halfImmediateValue = 16'h3900;
      5'd14: halfImmediateValue = 16'h3a00;
      5'd15: halfImmediateValue = 16'h3b00;
      5'd16: halfImmediateValue = 16'h3c00;
      5'd17: halfImmediateValue = 16'h3d00;
      5'd18: halfImmediateValue = 16'h3e00;
      5'd19: halfImmediateValue = 16'h3f00;
      5'd20: halfImmediateValue = 16'h4000;
      5'd21: halfImmediateValue = 16'h4100;
      5'd22: halfImmediateValue = 16'h4200;
      5'd23: halfImmediateValue = 16'h4400;
      5'd24: halfImmediateValue = 16'h4800;
      5'd25: halfImmediateValue = 16'h4c00;
      5'd26: halfImmediateValue = 16'h5800;
      5'd27: halfImmediateValue = 16'h5c00;
      5'd28: halfImmediateValue = 16'h7800;
      5'd29: halfImmediateValue = 16'h7c00;
      5'd30: halfImmediateValue = 16'h7c00;
      5'd31: halfImmediateValue = 16'h7e00;
    endcase
  endfunction
  localparam BIAS=(1<<(E-1))-1;
  wire convNanA=&convAv[W-2:S-1] && |convAv[S-2:0];
  wire convExpOnes=&convAv[W-2:S-1];
  wire integralMagnitude=convAv[W-2:S-1]>=BIAS+S-1;
  wire signed [E:0] exponent=$signed({1'b0,convAv[W-2:S-1]})-BIAS;
  wire [63:0] significand={{(64-S){1'b0}},1'b1,convAv[S-2:0]};
  wire [63:0] modularMagnitude=exponent<0 || exponent>=S-1+32 ? 0 :
    exponent>=S-1 ? significand<<(exponent-(S-1)) : significand>>((S-1)-exponent);
  wire [31:0] modularWord=convAv[W-1]?-modularMagnitude[31:0]:modularMagnitude[31:0];
  wire nanA=&av[W-2:S-1] && |av[S-2:0], nanB=&bv[W-2:S-1] && |bv[S-2:0];
  wire zeroA=av[W-2:0]==0, zeroB=bv[W-2:0]==0;
  wire [W-1:0] minimum=nanA?(nanB?NAN:bv):nanB?av:zeroA&&zeroB?{av[W-1]|bv[W-1],{(W-1){1'b0}}}:less?av:bv;
  wire [W-1:0] maximum=nanA?(nanB?NAN:bv):nanB?av:zeroA&&zeroB?{av[W-1]&bv[W-1],{(W-1){1'b0}}}:greater?av:bv;
  wire [W-1:0] injected={instruction[13]?av[W-1]^bv[W-1]:instruction[12]?~bv[W-1]:bv[W-1],av[W-2:0]};
  wire expZero=av[W-2:S-1]==0, expOnes=&av[W-2:S-1], fractionZero=av[S-2:0]==0;
  wire [9:0] classification={expOnes&&!fractionZero&&av[S-2],expOnes&&!fractionZero&&!av[S-2],
    !av[W-1]&&expOnes&&fractionZero,!av[W-1]&&!expZero&&!expOnes,!av[W-1]&&expZero&&!fractionZero,!av[W-1]&&zeroA,
    av[W-1]&&zeroA,av[W-1]&&expZero&&!fractionZero,av[W-1]&&!expZero&&!expOnes,av[W-1]&&expOnes&&fractionZero};
  reg [W-1:0] floating;
  reg [63:0] selected;
  reg [4:0] exceptions;
  always @* begin
    floating=0; selected=0; exceptions=0;
    if(!fused) case(operation)
      4: begin floating=injected; exceptions=0; end
      5: begin floating=ZFA && instruction[13] && (nanA||nanB)?NAN:instruction[12]?maximum:minimum; exceptions=compareFlags; end
      20: begin selected=instruction[14:12]==2?equal:instruction[12]?less:less||equal; exceptions=compareFlags; end
      28: begin selected=instruction[12]?{54'b0,classification}:ZFHMIN&&instruction[26:25]==2?{{48{a[15]}},a[15:0]}:W==32?{{32{a[31]}},a[31:0]}:a; exceptions=0; end
      30: begin floating=ZFA&&instruction[24:20]==1?(ZFHMIN&&instruction[26:25]==2?{{(W-16){1'b1}},halfImmediateValue(instruction[19:15])}:immediateValue(instruction[19:15])):ZFHMIN&&instruction[26:25]==2?{{(W-16){1'b1}},a[15:0]}:a[W-1:0]; exceptions=0; end
      default: begin end
    endcase
    if(fused || !(operation==20 || operation==28))
      selected=W==32 && FLEN==64?{32'hffffffff,floating}:floating;
  end
  reg [W-1:0] convFloating;
  reg [63:0] convSelected;
  reg [4:0] convExceptions;
  wire [2:0] integerFlags=convInsn[1]?longFlags:wordFlags;
  always @* begin
    convFloating=0; convSelected=0; convExceptions=0;
    case(convOp)
      8: begin
        convFloating=convertedRaw; convExceptions=convFormatFlags;
        if(ZFHMIN && convInsn[6:5]==2) begin convFloating={{(W-16){1'b1}},halfNarrowed}; convExceptions=halfNarrowFlags; end
        else if(ZFHMIN && convInsn[4:0]==2) begin convFloating=halfWidened; convExceptions=halfWidenFlags; end
        else if(roundInteger) begin
          convFloating=convNanA?NAN:integralMagnitude?convAv:roundedRaw[W-2:0]==0?{convAv[W-1],{(W-1){1'b0}}}:roundedRaw;
          convExceptions={convNanA&&!convAv[S-2],3'b0,convInsn[0]&&!integralMagnitude&&longFlags[0]};
        end
      end
      24: begin
        convSelected=convInsn[1]?longInteger:{{32{wordInteger[31]}},wordInteger};
        if(modularInteger) convSelected=convExpOnes?0:{{32{modularWord[31]}},modularWord};
        convExceptions={|integerFlags[2:1],3'b0,integerFlags[0]&&!(|integerFlags[2:1])};
      end
      26: begin convFloating=integerFloatRaw; convExceptions=integerFloatFlags; end
      default: begin end
    endcase
    if(convOp!=24)
      convSelected=W==32 && FLEN==64?{32'hffffffff,convFloating}:convFloating;
  end
  assign result=selected;
  assign flags=exceptions;
  assign divideResult=W==32 && FLEN==64?{32'hffffffff,divideRaw}:divideRaw;
  assign arithmeticResult=fmaRaw;
  assign arithmeticFlags=fmaFlags;
  assign conversionDone=convValid;
  assign conversionResult=convSelected;
  assign conversionFlags=convExceptions;
endmodule

module DitDahA1FmaPipeline #(parameter E=11, S=53)(
  input clock, reset, inValid,
  input [1:0] operation,
  input [E+S:0] a, b, c,
  input [2:0] roundingMode,
  output outValid,
  output [E+S:0] result,
  output [4:0] flags
);
  localparam DISTANCE=$clog2(S+1), METADATA=6+(E+2)+DISTANCE+(S+2)+3;
  wire [S-1:0] left, right;
  wire [2*S-1:0] lowAddend;
  wire [5:0] state;
  wire signed [E+1:0] exponent;
  wire [DISTANCE-1:0] distance;
  wire [S+1:0] highAddend;
  mulAddRecFNToRaw_preMul #(E,S) align(1'b1,operation,a,b,c,roundingMode,
    left,right,lowAddend,state,exponent,distance,highAddend);

  reg alignedValid;
  reg [S-1:0] heldLeft, heldRight;
  reg [2*S-1:0] heldAddend;
  reg [METADATA-1:0] alignedMetadata;
  wire [2*S:0] multiplySum=heldLeft*heldRight+heldAddend;
  wire [2*S:0] sum;
  wire [METADATA-1:0] summedMetadata;
  always @(posedge clock) begin
    if(reset) alignedValid<=0;
    else begin
      alignedValid<=inValid;
      if(inValid) begin
        {heldLeft,heldRight,heldAddend}<={left,right,lowAddend};
        alignedMetadata<={state,exponent,distance,highAddend,roundingMode};
      end
    end
  end

  wire outValid_preRound;
  reg summedValid;
  reg [2*S:0] heldSum;
  reg [METADATA-1:0] heldMetadata;
  always @(posedge clock) begin
    if(reset) summedValid<=0;
    else begin
      summedValid<=alignedValid;
      if(alignedValid) begin
        heldSum<=multiplySum;
        heldMetadata<=alignedMetadata;
      end
    end
  end
  assign {outValid_preRound,sum,summedMetadata}={summedValid,heldSum,heldMetadata};

  wire [5:0] summedState;
  wire signed [E+1:0] summedExponent, rawExponent;
  wire [DISTANCE-1:0] summedDistance;
  wire [S+1:0] summedHighAddend;
  wire [2:0] summedRounding;
  wire invalid, nan, infinity, zero, sign;
  wire [S+2:0] significand;
  assign {summedState,summedExponent,summedDistance,summedHighAddend,summedRounding}=summedMetadata;
  mulAddRecFNToRaw_postMul #(E,S) normalize(summedState,summedExponent,summedDistance,
    summedHighAddend,sum,summedRounding,invalid,nan,infinity,zero,sign,rawExponent,significand);
  reg normValid, normInvalid, normNan, normInf, normZero, normSign;
  reg signed [E+1:0] normExponent;
  reg [S+2:0] normSignificand;
  reg [2:0] normRounding;
  always @(posedge clock) begin
    if (reset) normValid <= 0;
    else begin
      normValid <= outValid_preRound;
      if (outValid_preRound) begin
        normInvalid <= invalid;
        normNan <= nan;
        normInf <= infinity;
        normZero <= zero;
        normSign <= sign;
        normExponent <= rawExponent;
        normSignificand <= significand;
        normRounding <= summedRounding;
      end
    end
  end
  assign outValid = normValid;
  roundRawFNToRecFN #(E,S,0) roundResult(1'b1,normInvalid,1'b0,normNan,normInf,normZero,normSign,
    normExponent,normSignificand,normRounding,result,flags);
endmodule

module DitDahA1Fpu #(parameter FLEN=64, ZFA=0, ZFHMIN=0)(
  input clock, reset, input_valid,
  output input_ready,
  input [31:0] input_bits_instruction,
  input [63:0] input_bits_a,input_bits_b,input_bits_c,
  input [2:0] input_bits_roundingMode,
  output output_valid,
  input output_ready,
  output [63:0] output_bits_value,
  output [4:0] output_bits_flags
);
  reg busy,valid;
  reg arithmeticPending,conversionPending;
  reg [63:0] value;
  reg [4:0] flags;
  wire doublePrecision=input_bits_instruction[26:25]==1 || (ZFHMIN && input_bits_instruction[26:25]==2 && input_bits_instruction[31:27]==8 && input_bits_instruction[24:20]==1);
  wire division=input_bits_instruction[6:0]==7'h53 && (input_bits_instruction[31:27]==3 || input_bits_instruction[31:27]==11);
  wire multiplyAdd=input_bits_instruction[6:0]!=7'h53 || input_bits_instruction[31:27]<=2;
  wire conversion=input_bits_instruction[6:0]==7'h53 && (input_bits_instruction[31:27]==8 || input_bits_instruction[31:27]==24 || input_bits_instruction[31:27]==26);
  wire singleArithmetic=multiplyAdd && input_bits_instruction[26:25]==0;
  wire doubleArithmetic=FLEN==64 && multiplyAdd && input_bits_instruction[26:25]==1;
  wire arithmetic=singleArithmetic || doubleArithmetic;
  wire singleConversion=conversion && !doublePrecision;
  wire doubleConversion=FLEN==64 && conversion && doublePrecision;
  wire singleArithmeticDone,doubleArithmeticDone;
  wire [31:0] singleArithmeticResult;
  wire [63:0] doubleArithmeticResult;
  wire [4:0] singleArithmeticFlags,doubleArithmeticFlags;
  wire singleConversionDone,doubleConversionDone;
  wire [63:0] singleConversionResult,doubleConversionResult;
  wire [4:0] singleConversionFlags,doubleConversionFlags;
  wire [63:0] singleResult,doubleResult,singleDivide,doubleDivide;
  wire [4:0] singleFlags,doubleFlags,singleDivideFlags,doubleDivideFlags;
  wire singleReady,doubleReady,singleDone,doubleDone;
  wire accept=input_valid&&input_ready;
  DitDahA1FloatFormat #(32,FLEN,ZFA,ZFHMIN) singleUnit(clock,reset,accept&&division&&!doublePrecision,input_bits_instruction,input_bits_a,input_bits_b,input_bits_c,input_bits_roundingMode,
    singleResult,singleDivide,singleFlags,singleDivideFlags,singleReady,singleDone,
    accept&&singleArithmetic,singleArithmeticDone,singleArithmeticResult,singleArithmeticFlags,
    accept&&singleConversion,singleConversionDone,singleConversionResult,singleConversionFlags);
  generate if(FLEN==64) begin
    DitDahA1FloatFormat #(64,FLEN,ZFA,ZFHMIN) doubleUnit(clock,reset,accept&&division&&doublePrecision,input_bits_instruction,input_bits_a,input_bits_b,input_bits_c,input_bits_roundingMode,
      doubleResult,doubleDivide,doubleFlags,doubleDivideFlags,doubleReady,doubleDone,
      accept&&doubleArithmetic,doubleArithmeticDone,doubleArithmeticResult,doubleArithmeticFlags,
      accept&&doubleConversion,doubleConversionDone,doubleConversionResult,doubleConversionFlags);
  end else begin
    assign doubleResult=0; assign doubleDivide=0; assign doubleFlags=0; assign doubleDivideFlags=0; assign doubleReady=0; assign doubleDone=0;
    assign doubleArithmeticDone=0;
    assign doubleArithmeticResult=0;
    assign doubleArithmeticFlags=0;
    assign doubleConversionDone=0;
    assign doubleConversionResult=0;
    assign doubleConversionFlags=0;
  end endgenerate
  assign input_ready=!busy&&!valid&&(!division||(doublePrecision?doubleReady:singleReady));
  assign output_valid=valid;
  assign output_bits_value=value;
  assign output_bits_flags=flags;
  always @(posedge clock) begin
    if(reset) begin busy<=0;valid<=0;arithmeticPending<=0;conversionPending<=0;end
    else begin
      if(valid&&output_ready)valid<=0;
      if(accept) begin
        if(division||arithmetic||conversion) begin busy<=1;arithmeticPending<=arithmetic;conversionPending<=conversion;end
        else begin valid<=1;value<=doublePrecision?doubleResult:singleResult;flags<=doublePrecision?doubleFlags:singleFlags;end
      end
      if(busy&&arithmeticPending&&(singleArithmeticDone||doubleArithmeticDone)) begin
        busy<=0;valid<=1;arithmeticPending<=0;
        value<=doubleArithmeticDone?doubleArithmeticResult:{FLEN==64?32'hffffffff:32'h0,singleArithmeticResult};
        flags<=doubleArithmeticDone?doubleArithmeticFlags:singleArithmeticFlags;
      end
      if(busy&&conversionPending&&(singleConversionDone||doubleConversionDone)) begin
        busy<=0;valid<=1;conversionPending<=0;
        value<=doubleConversionDone?doubleConversionResult:singleConversionResult;
        flags<=doubleConversionDone?doubleConversionFlags:singleConversionFlags;
      end
      if(busy&&!arithmeticPending&&!conversionPending&&(singleDone||doubleDone)) begin
        busy<=0;valid<=1;value<=doubleDone?doubleDivide:singleDivide;flags<=doubleDone?doubleDivideFlags:singleDivideFlags;
      end
    end
  end
endmodule
