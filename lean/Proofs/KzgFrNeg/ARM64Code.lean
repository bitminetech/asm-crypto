import Models.KzgFrNegImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.KzgFrNeg.ARM64

open Arm64 (Instr)

def loads : List Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0),
   .ldp .W64 false .x5 .x6 (.Offset .x0 16)]

def testZero : List Instr :=
  [.logicalShift .W64 .ORR .x11 .x3 .x4 .LSL 0,
   .logicalShift .W64 .ORR .x11 .x11 .x5 .LSL 0,
   .logicalShift .W64 .ORR .x11 .x11 .x6 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x11 0 false,
   .condSelect .W64 .CSINV .x11 .xzr .xzr .EQ]

def locate : List Instr :=
  [.adr false .x12 (BitVec.ofNat 64 (arm64ModulusOffset - 28))]

def loadConstants : List Instr :=
  [.ldp .W64 false .x7 .x8 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x12 16)]

def difference : List Instr :=
  [.addSubShift .W64 .SUBS .x7 .x7 .x3 .LSL 0,
   .addSubCarry .W64 .SUBS .x8 .x8 .x4,
   .addSubCarry .W64 .SUBS .x9 .x9 .x5,
   .addSubCarry .W64 .SUB .x10 .x10 .x6]

def mask : List Instr :=
  [.logicalShift .W64 .AND .x7 .x7 .x11 .LSL 0,
   .logicalShift .W64 .AND .x8 .x8 .x11 .LSL 0,
   .logicalShift .W64 .AND .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .AND .x10 .x10 .x11 .LSL 0]

def stores : List Instr :=
  [.stp .W64 .x7 .x8 (.Offset .x1 0),
   .stp .W64 .x9 .x10 (.Offset .x1 16)]

def clearStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

def program : List Instr :=
  loads ++ testZero ++ locate ++ loadConstants ++ difference ++ mask ++ stores ++ [clearStatus, .ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.KzgFrNeg.ARM64
