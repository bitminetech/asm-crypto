import Models.X25519MulStandardImage
import Proofs.X25519Add.ARM64Arithmetic

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.Poly1305.ARM64 (mul mulHigh adc)

def loads : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0),
   .ldp .W64 false .x5 .x6 (.Offset .x0 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 0),
   .ldp .W64 false .x9 .x10 (.Offset .x1 16)]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x2 0), .stp .W64 .x5 .x6 (.Offset .x2 16)]


def mov (d a : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR d .xzr a .LSL 0

def movz (d : Arm64.Reg) (v : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ d v 0

def adds (d a b : Arm64.Reg) : Arm64.Instr := .addSubShift .W64 .ADDS d a b .LSL 0

def adcs (d a b : Arm64.Reg) : Arm64.Instr := .addSubCarry .W64 .ADDS d a b

def entry : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 64#12 false] ++ loads ++ [movz .x11 0, movz .x12 0, movz .x13 0]

def multiplyAccumulate (a b : Arm64.Reg) : List Arm64.Instr :=
  [mul .x14 a b, mulHigh .x15 a b, adds .x11 .x11 .x14, adcs .x12 .x12 .x15, adc .x13 .x13 .xzr]

def emitColumn (off : BitVec 64) : List Arm64.Instr :=
  [.str .X64 .x11 (.Offset .sp off), mov .x11 .x12, mov .x12 .x13, movz .x13 0]

def column (off : BitVec 64) (products : List (Arm64.Reg × Arm64.Reg)) : List Arm64.Instr :=
  products.flatMap (fun (a, b) => multiplyAccumulate a b) ++ emitColumn off

def product : List Arm64.Instr :=
  column 0 [(.x3, .x7)] ++ column 8 [(.x3, .x8), (.x4, .x7)] ++
    column 16 [(.x3, .x9), (.x4, .x8), (.x5, .x7)] ++
    column 24 [(.x3, .x10), (.x4, .x9), (.x5, .x8), (.x6, .x7)] ++
    column 32 [(.x4, .x10), (.x5, .x9), (.x6, .x8)] ++
    column 40 [(.x5, .x10), (.x6, .x9)] ++
    multiplyAccumulate .x6 .x10 ++ [.stp .W64 .x11 .x12 (.Offset .sp 48)]

def readProduct : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .sp 0),
   .ldp .W64 false .x5 .x6 (.Offset .sp 16),
   .ldp .W64 false .x7 .x8 (.Offset .sp 32),
   .ldp .W64 false .x9 .x10 (.Offset .sp 48)]

def multiplyHighBy38 : List Arm64.Instr :=
  [movz .x17 38, mul .x11 .x7 .x17, mulHigh .x7 .x7 .x17,
   mul .x12 .x8 .x17, mulHigh .x8 .x8 .x17, mul .x13 .x9 .x17, mulHigh .x9 .x9 .x17,
   mul .x14 .x10 .x17, mulHigh .x10 .x10 .x17]

def addLowProducts : List Arm64.Instr :=
  [adds .x3 .x3 .x11, adcs .x4 .x4 .x12, adcs .x5 .x5 .x13, adcs .x6 .x6 .x14, adc .x10 .x10 .xzr]

def addHighProducts : List Arm64.Instr :=
  [adds .x4 .x4 .x7, adcs .x5 .x5 .x8, adcs .x6 .x6 .x9, adc .x10 .x10 .xzr]

def foldTop : List Arm64.Instr :=
  [mul .x10 .x10 .x17, adds .x3 .x3 .x10, adcs .x4 .x4 .xzr, adcs .x5 .x5 .xzr, adcs .x6 .x6 .xzr]

def foldLast : List Arm64.Instr :=
  [.condSelect .W64 .CSINC .x10 .xzr .xzr .CC, mul .x10 .x10 .x17,
    .addSubShift .W64 .ADD .x3 .x3 .x10 .LSL 0]

def exit : List Arm64.Instr :=
  stores ++ [.addSubImm .W64 .ADD .sp .sp 64#12 false, movz .x0 0, .ret .lr]

def program : List Arm64.Instr :=
  entry ++ product ++ readProduct ++ multiplyHighBy38 ++ addLowProducts ++ addHighProducts ++ foldTop ++ foldLast ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact_program : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by decide +kernel

end Crypto.X25519.Mul.Standard.ARM64
