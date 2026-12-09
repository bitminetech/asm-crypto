import Models.BlsFpNegStandardImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsFpNeg.ARM64.Standard

open Arm64 (Instr)
def arm64ModulusOffset := Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset - 12
def arm64Instructions := (Crypto.BlsFpNeg.StandardImage.arm64Instructions.drop 3).take 29 ++
  [Crypto.BlsFpNeg.StandardImage.arm64Instructions.getLast!]

def loads : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x1 0),
   .ldp .W64 false .x5 .x6 (.Offset .x1 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 32)]

def testZero : List Instr :=
  [.logicalShift .W64 .ORR .x15 .x3 .x4 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x5 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x6 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x7 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x8 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x15 0 false,
   .condSelect .W64 .CSINV .x15 .xzr .xzr .EQ]

def locate : List Instr :=
  [.adr false .x16 (BitVec.ofNat 64 (arm64ModulusOffset - 40))]

def loadConstants : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x16 0),
   .ldp .W64 false .x11 .x12 (.Offset .x16 16),
   .ldp .W64 false .x13 .x14 (.Offset .x16 32)]

def difference : List Instr :=
  [.addSubShift .W64 .SUBS .x9 .x9 .x3 .LSL 0,
   .addSubCarry .W64 .SUBS .x10 .x10 .x4,
   .addSubCarry .W64 .SUBS .x11 .x11 .x5,
   .addSubCarry .W64 .SUBS .x12 .x12 .x6,
   .addSubCarry .W64 .SUBS .x13 .x13 .x7,
   .addSubCarry .W64 .SUB .x14 .x14 .x8]

def mask : List Instr :=
  [.logicalShift .W64 .AND .x9 .x9 .x15 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 .x15 .LSL 0,
   .logicalShift .W64 .AND .x11 .x11 .x15 .LSL 0,
   .logicalShift .W64 .AND .x12 .x12 .x15 .LSL 0,
   .logicalShift .W64 .AND .x13 .x13 .x15 .LSL 0,
   .logicalShift .W64 .AND .x14 .x14 .x15 .LSL 0]

def stores : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x0 0),
   .stp .W64 .x11 .x12 (.Offset .x0 16),
   .stp .W64 .x13 .x14 (.Offset .x0 32)]

def program : List Instr :=
  loads ++ testZero ++ locate ++ loadConstants ++ difference ++ mask ++ stores ++ [.ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpNeg.ARM64.Standard
