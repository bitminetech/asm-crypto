import Models.BlsFpMulImage
import Proofs.KzgFrMul.ARMCode
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305.ARM64 (subImm addImm adc adds mul mulHigh)
open Crypto.Kzg.FrMul.ARM64 (adcs sbcs clear load)

def enterFrame : List Arm64.Instr :=
  [subImm .sp .sp 32,
   .stp .W64 .x19 .x20 (.Offset .sp 0), .stp .W64 .x21 .x22 (.Offset .sp 16)]

def leaveFrame : List Arm64.Instr :=
  [.ldp .W64 false .x21 .x22 (.Offset .sp 16), .ldp .W64 false .x19 .x20 (.Offset .sp 0),
   addImm .sp .sp 32, .ret .lr]

def entryBody : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x1 0), .ldp .W64 false .x5 .x6 (.Offset .x1 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 32), .adr false .x20 (BitVec.ofNat 64 (arm64ModulusOffset - 24)),
   clear .x9, clear .x10, clear .x11, clear .x12, clear .x13, clear .x14, clear .x15]

def entry : List Arm64.Instr := enterFrame ++ entryBody

def addLowProducts (offset : BitVec 64) : List Arm64.Instr :=
  [load .x1 .x2 offset,
   mul .x19 .x3 .x1, adds .x9 .x9 .x19,
   mul .x19 .x4 .x1, adcs .x10 .x10 .x19,
   mul .x19 .x5 .x1, adcs .x11 .x11 .x19,
   mul .x19 .x6 .x1, adcs .x12 .x12 .x19,
   mul .x19 .x7 .x1, adcs .x13 .x13 .x19,
   mul .x19 .x8 .x1, adcs .x14 .x14 .x19,
   adcs .x15 .x15 .xzr, adc .x16 .xzr .xzr]

def addHighProducts : List Arm64.Instr :=
  [mulHigh .x19 .x3 .x1, adds .x10 .x10 .x19,
   mulHigh .x19 .x4 .x1, adcs .x11 .x11 .x19,
   mulHigh .x19 .x5 .x1, adcs .x12 .x12 .x19,
   mulHigh .x19 .x6 .x1, adcs .x13 .x13 .x19,
   mulHigh .x19 .x7 .x1, adcs .x14 .x14 .x19,
   mulHigh .x19 .x8 .x1, adcs .x15 .x15 .x19,
   adc .x16 .x16 .xzr]

def factor : List Arm64.Instr := [load .x17 .x20 48, mul .x17 .x9 .x17]

def addLowCorrection : List Arm64.Instr :=
  [load .x21 .x20 0, mul .x19 .x17 .x21, adds .xzr .x9 .x19,
   load .x21 .x20 8, mul .x19 .x17 .x21, adcs .x9 .x10 .x19,
   load .x21 .x20 16, mul .x19 .x17 .x21, adcs .x10 .x11 .x19,
   load .x21 .x20 24, mul .x19 .x17 .x21, adcs .x11 .x12 .x19,
   load .x21 .x20 32, mul .x19 .x17 .x21, adcs .x12 .x13 .x19,
   load .x21 .x20 40, mul .x19 .x17 .x21, adcs .x13 .x14 .x19,
   adcs .x14 .x15 .xzr, adc .x15 .x16 .xzr]

def addHighCorrection : List Arm64.Instr :=
  [load .x21 .x20 0, mulHigh .x19 .x17 .x21, adds .x9 .x9 .x19,
   load .x21 .x20 8, mulHigh .x19 .x17 .x21, adcs .x10 .x10 .x19,
   load .x21 .x20 16, mulHigh .x19 .x17 .x21, adcs .x11 .x11 .x19,
   load .x21 .x20 24, mulHigh .x19 .x17 .x21, adcs .x12 .x12 .x19,
   load .x21 .x20 32, mulHigh .x19 .x17 .x21, adcs .x13 .x13 .x19,
   load .x21 .x20 40, mulHigh .x19 .x17 .x21, adcs .x14 .x14 .x19,
   adc .x15 .x15 .xzr]

def round (offset : BitVec 64) : List Arm64.Instr :=
  addLowProducts offset ++ addHighProducts ++ factor ++ addLowCorrection ++ addHighCorrection

def exit : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x20 0), .ldp .W64 false .x5 .x6 (.Offset .x20 16),
   .ldp .W64 false .x7 .x8 (.Offset .x20 32), .addSubShift .W64 .SUBS .x3 .x9 .x3 .LSL 0,
   sbcs .x4 .x10 .x4, sbcs .x5 .x11 .x5, sbcs .x6 .x12 .x6, sbcs .x7 .x13 .x7, sbcs .x8 .x14 .x8,
   sbcs .xzr .x15 .xzr, .condSelect .W64 .CSEL .x9 .x3 .x9 .CS,
   .condSelect .W64 .CSEL .x10 .x4 .x10 .CS, .condSelect .W64 .CSEL .x11 .x5 .x11 .CS,
   .condSelect .W64 .CSEL .x12 .x6 .x12 .CS, .condSelect .W64 .CSEL .x13 .x7 .x13 .CS,
   .condSelect .W64 .CSEL .x14 .x8 .x14 .CS, .stp .W64 .x9 .x10 (.Offset .x0 0),
   .stp .W64 .x11 .x12 (.Offset .x0 16), .stp .W64 .x13 .x14 (.Offset .x0 32)] ++ leaveFrame

def code : List Arm64.Instr := entry ++ round 0 ++ round 8 ++ round 16 ++ round 24 ++ round 32 ++ round 40 ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFpMul.ARM64
