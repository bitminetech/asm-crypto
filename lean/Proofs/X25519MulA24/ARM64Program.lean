import Models.X25519MulA24Image
import Proofs.X25519Add.ARM64Arithmetic

namespace Crypto.X25519.MulA24.ARM64

open Crypto.Poly1305.ARM64 (mul mulHigh adc)

def loads : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0), .ldp .W64 false .x5 .x6 (.Offset .x0 16)]

def products : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x17 0xDB41#16 0, .moveWide .W64 .MOVK .x17 1#16 16,
   mul .x11 .x3 .x17, mulHigh .x12 .x3 .x17, mul .x13 .x4 .x17, mulHigh .x14 .x4 .x17,
   mul .x15 .x5 .x17, mulHigh .x16 .x5 .x17, mul .x9 .x6 .x17, mulHigh .x7 .x6 .x17]

def columns : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x3 .xzr .x11 .LSL 0,
   .addSubShift .W64 .ADDS .x4 .x13 .x12 .LSL 0,
   .addSubCarry .W64 .ADDS .x5 .x15 .x14,
   .addSubCarry .W64 .ADDS .x6 .x9 .x16,
   adc .x7 .x7 .xzr]

def firstFold : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x17 38#16 0, mul .x7 .x7 .x17,
   .addSubShift .W64 .ADDS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .xzr,
   .addSubCarry .W64 .ADDS .x5 .x5 .xzr,
   .addSubCarry .W64 .ADDS .x6 .x6 .xzr]

def lastFold : List Arm64.Instr :=
  [.condSelect .W64 .CSINC .x7 .xzr .xzr .CC, mul .x7 .x7 .x17,
   .addSubShift .W64 .ADD .x3 .x3 .x7 .LSL 0]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x1 0), .stp .W64 .x5 .x6 (.Offset .x1 16)]

def returnCode : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def program : List Arm64.Instr := loads ++ products ++ columns ++ firstFold ++ lastFold ++ stores ++ returnCode

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.X25519.MulA24.ARM64
