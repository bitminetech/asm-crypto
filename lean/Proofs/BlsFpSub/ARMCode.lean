import Models.BlsFpSubImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsFpSub.ARM64

def inputs : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x1 0),
   .ldp .W64 false .x5 .x6 (.Offset .x1 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 32),
   .ldp .W64 false .x9 .x10 (.Offset .x2 0),
   .ldp .W64 false .x11 .x12 (.Offset .x2 16),
   .ldp .W64 false .x13 .x14 (.Offset .x2 32)]

def differences : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x3 .x3 .x9 .LSL 0,
   .addSubCarry .W64 .SUBS .x4 .x4 .x10,
   .addSubCarry .W64 .SUBS .x5 .x5 .x11,
   .addSubCarry .W64 .SUBS .x6 .x6 .x12,
   .addSubCarry .W64 .SUBS .x7 .x7 .x13,
   .addSubCarry .W64 .SUBS .x8 .x8 .x14,
   .addSubCarry .W64 .SUB .x15 .xzr .xzr]

def locate : List Arm64.Instr := [.adr false .x16 (BitVec.ofNat 64 (arm64ModulusOffset - 52))]

def constants : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x16 0),
   .ldp .W64 false .x11 .x12 (.Offset .x16 16),
   .ldp .W64 false .x13 .x14 (.Offset .x16 32)]

def mask : List Arm64.Instr :=
  [.logicalShift .W64 .AND .x9 .x9 .x15 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 .x15 .LSL 0,
   .logicalShift .W64 .AND .x11 .x11 .x15 .LSL 0,
   .logicalShift .W64 .AND .x12 .x12 .x15 .LSL 0,
   .logicalShift .W64 .AND .x13 .x13 .x15 .LSL 0,
   .logicalShift .W64 .AND .x14 .x14 .x15 .LSL 0]

def correction : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x3 .x3 .x9 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .x10,
   .addSubCarry .W64 .ADDS .x5 .x5 .x11,
   .addSubCarry .W64 .ADDS .x6 .x6 .x12,
   .addSubCarry .W64 .ADDS .x7 .x7 .x13,
   .addSubCarry .W64 .ADD .x8 .x8 .x14]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x0 0),
   .stp .W64 .x5 .x6 (.Offset .x0 16),
   .stp .W64 .x7 .x8 (.Offset .x0 32),
   .ret .lr]

def code : List Arm64.Instr := inputs ++ differences ++ locate ++ constants ++ mask ++ correction ++ stores

set_option maxRecDepth 8192 in
theorem decoded_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFpSub.ARM64
