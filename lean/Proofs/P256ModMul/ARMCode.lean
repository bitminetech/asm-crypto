import Models.P256ModMulImage
import Proofs.KzgFrMul.ARMCode

namespace Crypto.P256.ModMul.ARM64

open Crypto.Poly1305.ARM64 (adc adds mul mulHigh)
open Crypto.Kzg.FrMul.ARM64 (adcs sbcs clear load)

def entry : List Arm64.Instr :=
  [.ldp .W64 false .x4 .x5 (.Offset .x1 0), .ldp .W64 false .x6 .x7 (.Offset .x1 16),
   clear .x8, clear .x9, clear .x10, clear .x11, clear .x12, clear .x13]

def addLowProducts (offset : BitVec 64) : List Arm64.Instr :=
  [load .x14 .x2 offset,
   mul .x16 .x4 .x14, adds .x8 .x8 .x16,
   mul .x16 .x5 .x14, adcs .x9 .x9 .x16,
   mul .x16 .x6 .x14, adcs .x10 .x10 .x16,
   mul .x16 .x7 .x14, adcs .x11 .x11 .x16,
   adcs .x12 .x12 .xzr, adc .x13 .xzr .xzr]

def addHighProducts : List Arm64.Instr :=
  [mulHigh .x16 .x4 .x14, adds .x9 .x9 .x16,
   mulHigh .x16 .x5 .x14, adcs .x10 .x10 .x16,
   mulHigh .x16 .x6 .x14, adcs .x11 .x11 .x16,
   mulHigh .x16 .x7 .x14, adcs .x12 .x12 .x16, adc .x13 .x13 .xzr]

def factor : List Arm64.Instr := [load .x15 .x3 32, mul .x15 .x8 .x15]

def addLowCorrection : List Arm64.Instr :=
  [load .x17 .x3 0, mul .x16 .x15 .x17, adds .xzr .x8 .x16,
   load .x17 .x3 8, mul .x16 .x15 .x17, adcs .x8 .x9 .x16,
   load .x17 .x3 16, mul .x16 .x15 .x17, adcs .x9 .x10 .x16,
   load .x17 .x3 24, mul .x16 .x15 .x17, adcs .x10 .x11 .x16,
   adcs .x11 .x12 .xzr, adc .x12 .x13 .xzr]

def addHighCorrection : List Arm64.Instr :=
  [load .x17 .x3 0, mulHigh .x16 .x15 .x17, adds .x8 .x8 .x16,
   load .x17 .x3 8, mulHigh .x16 .x15 .x17, adcs .x9 .x9 .x16,
   load .x17 .x3 16, mulHigh .x16 .x15 .x17, adcs .x10 .x10 .x16,
   load .x17 .x3 24, mulHigh .x16 .x15 .x17, adcs .x11 .x11 .x16, adc .x12 .x12 .xzr]

def round (offset : BitVec 64) : List Arm64.Instr :=
  addLowProducts offset ++ addHighProducts ++ factor ++ addLowCorrection ++ addHighCorrection

def exit : List Arm64.Instr :=
  [.ldp .W64 false .x4 .x5 (.Offset .x3 0), .ldp .W64 false .x6 .x7 (.Offset .x3 16),
   .addSubShift .W64 .SUBS .x4 .x8 .x4 .LSL 0,
   sbcs .x5 .x9 .x5, sbcs .x6 .x10 .x6, sbcs .x7 .x11 .x7, sbcs .xzr .x12 .xzr,
   .condSelect .W64 .CSEL .x8 .x4 .x8 .CS,
   .condSelect .W64 .CSEL .x9 .x5 .x9 .CS,
   .condSelect .W64 .CSEL .x10 .x6 .x10 .CS,
   .condSelect .W64 .CSEL .x11 .x7 .x11 .CS,
   .stp .W64 .x8 .x9 (.Offset .x0 0), .stp .W64 .x10 .x11 (.Offset .x0 16), .ret .lr]

def code : List Arm64.Instr := entry ++ round 0 ++ round 8 ++ round 16 ++ round 24 ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.P256.ModMul.ARM64
