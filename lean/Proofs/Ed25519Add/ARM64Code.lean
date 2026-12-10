import Models.Ed25519AddImage
import Proofs.X25519Add.ARM64Arithmetic

namespace Crypto.Ed25519.Add.ARM64

open Crypto.X25519.Add.ARM64 (sum finalFold)

def loads : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 0),
   .ldp .W64 false .x5 .x6 (.Offset .x0 16),
   .ldp .W64 false .x7 .x8 (.Offset .x1 0),
   .ldp .W64 false .x9 .x10 (.Offset .x1 16)]

def fold : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x12 38#16 0,
   .condSelect .W64 .CSEL .x11 .x12 .xzr .CS,
   .addSubShift .W64 .ADDS .x3 .x3 .x11 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .xzr,
   .addSubCarry .W64 .ADDS .x5 .x5 .xzr,
   .addSubCarry .W64 .ADDS .x6 .x6 .xzr]

def stores : List Arm64.Instr :=
  [.stp .W64 .x3 .x4 (.Offset .x2 0), .stp .W64 .x5 .x6 (.Offset .x2 16)]

def program : List Arm64.Instr := loads ++ sum ++ fold ++ finalFold ++ stores ++
  [.moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]

set_option maxRecDepth 8192 in
theorem exact_program :
    instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Ed25519.Add.ARM64
