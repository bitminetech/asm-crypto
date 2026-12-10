import Models.Ed25519FreezeImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.Ed25519.Freeze.ARM64

open Arm64 (Instr Reg)

def loads : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x0 0),
   .ldp .W64 false .x11 .x12 (.Offset .x0 16),
   .moveWide .W64 .MOVZ .x14 19#16 0]

def fold : List Instr :=
  [.bitfield .W64 .UBFM .x13 .x12 63 63,
   .logicalImm .W64 .AND .x12 .x12 0x7fffffffffffffff#64,
   .dataProc3 .W64 .MADD .x13 .x13 .x14 .xzr,
   .addSubShift .W64 .ADDS .x9 .x9 .x13 .LSL 0,
   .addSubCarry .W64 .ADDS .x10 .x10 .xzr,
   .addSubCarry .W64 .ADDS .x11 .x11 .xzr,
   .addSubCarry .W64 .ADD .x12 .x12 .xzr]

def addOffset : List Instr :=
  [.addSubImm .W64 .ADDS .x13 .x9 19 false,
   .addSubCarry .W64 .ADDS .x15 .x10 .xzr,
   .addSubCarry .W64 .ADDS .x16 .x11 .xzr,
   .addSubCarry .W64 .ADD .x17 .x12 .xzr]

def select : List Instr :=
  [.logicalImm .W64 .ANDS .xzr .x17 0x8000000000000000#64,
   .logicalImm .W64 .AND .x17 .x17 0x7fffffffffffffff#64,
   .condSelect .W64 .CSEL .x9 .x13 .x9 .NE,
   .condSelect .W64 .CSEL .x10 .x15 .x10 .NE,
   .condSelect .W64 .CSEL .x11 .x16 .x11 .NE,
   .condSelect .W64 .CSEL .x12 .x17 .x12 .NE]

def stores : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .x1 0),
   .stp .W64 .x11 .x12 (.Offset .x1 16)]

def program : List Instr := loads ++ fold ++ fold ++ addOffset ++ select ++ stores ++ [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Ed25519.Freeze.ARM64
