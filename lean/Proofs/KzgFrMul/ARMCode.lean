import Models.KzgFrMulImage
import Proofs.Keccak256.ARM64Code
import Proofs.Poly1305.ARM64BlockMultiply

namespace Crypto.Kzg.FrMul.ARM64

open Crypto.Poly1305.ARM64 (adc adds mul mulHigh)

def adcs (dst a b : Arm64.Reg) : Arm64.Instr := .addSubCarry .W64 .ADDS dst a b
def sbcs (dst a b : Arm64.Reg) : Arm64.Instr := .addSubCarry .W64 .SUBS dst a b
def clear (dst : Arm64.Reg) : Arm64.Instr := .moveWide .W64 .MOVZ dst 0 0
def load (dst base : Arm64.Reg) (offset : BitVec 64) : Arm64.Instr :=
  .ldr .W64 .X64 false dst (.Offset base offset)

def entry : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0), .ldp .W64 false .x5 .x6 (.Offset .x0 16),
   .adr false .x14 (BitVec.ofNat 64 (arm64ModulusOffset - 8)),
   clear .x7, clear .x8, clear .x9, clear .x10, clear .x11]

def addLowProducts (offset : BitVec 64) : List Arm64.Instr :=
  [load .x0 .x1 offset,
   mul .x13 .x3 .x0, adds .x7 .x7 .x13,
   mul .x13 .x4 .x0, adcs .x8 .x8 .x13,
   mul .x13 .x5 .x0, adcs .x9 .x9 .x13,
   mul .x13 .x6 .x0, adcs .x10 .x10 .x13,
   adcs .x11 .x11 .xzr, adc .x12 .xzr .xzr]

def addHighProducts : List Arm64.Instr :=
  [mulHigh .x13 .x3 .x0, adds .x8 .x8 .x13,
   mulHigh .x13 .x4 .x0, adcs .x9 .x9 .x13,
   mulHigh .x13 .x5 .x0, adcs .x10 .x10 .x13,
   mulHigh .x13 .x6 .x0, adcs .x11 .x11 .x13, adc .x12 .x12 .xzr]

def factor : List Arm64.Instr := [load .x15 .x14 32, mul .x15 .x7 .x15]

def addLowCorrection : List Arm64.Instr :=
  [load .x16 .x14 0, mul .x13 .x15 .x16, adds .xzr .x7 .x13,
   load .x16 .x14 8, mul .x13 .x15 .x16, adcs .x7 .x8 .x13,
   load .x16 .x14 16, mul .x13 .x15 .x16, adcs .x8 .x9 .x13,
   load .x16 .x14 24, mul .x13 .x15 .x16, adcs .x9 .x10 .x13,
   adcs .x10 .x11 .xzr, adc .x11 .x12 .xzr]

def addHighCorrection : List Arm64.Instr :=
  [load .x16 .x14 0, mulHigh .x13 .x15 .x16, adds .x7 .x7 .x13,
   load .x16 .x14 8, mulHigh .x13 .x15 .x16, adcs .x8 .x8 .x13,
   load .x16 .x14 16, mulHigh .x13 .x15 .x16, adcs .x9 .x9 .x13,
   load .x16 .x14 24, mulHigh .x13 .x15 .x16, adcs .x10 .x10 .x13, adc .x11 .x11 .xzr]

def round (offset : BitVec 64) : List Arm64.Instr :=
  addLowProducts offset ++ addHighProducts ++ factor ++ addLowCorrection ++ addHighCorrection

def exit : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x14 0), .ldp .W64 false .x5 .x6 (.Offset .x14 16),
   .addSubShift .W64 .SUBS .x3 .x7 .x3 .LSL 0,
   sbcs .x4 .x8 .x4, sbcs .x5 .x9 .x5, sbcs .x6 .x10 .x6, sbcs .xzr .x11 .xzr,
   .condSelect .W64 .CSEL .x7 .x3 .x7 .CS,
   .condSelect .W64 .CSEL .x8 .x4 .x8 .CS,
   .condSelect .W64 .CSEL .x9 .x5 .x9 .CS,
   .condSelect .W64 .CSEL .x10 .x6 .x10 .CS,
   .stp .W64 .x7 .x8 (.Offset .x2 0), .stp .W64 .x9 .x10 (.Offset .x2 16), clear .x0, .ret .lr]

def code : List Arm64.Instr := entry ++ round 0 ++ round 8 ++ round 16 ++ round 24 ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.Kzg.FrMul.ARM64
