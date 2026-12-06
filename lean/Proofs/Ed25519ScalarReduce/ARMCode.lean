import Models.Ed25519ScalarReduceImage
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm subImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage ScalarReduceImage.ARM64.instructions

def copyBlock (offset : BitVec 12) : List Arm64.Instr :=
  [addImm .x13 .x0 offset, addImm .x14 .x15 offset,
   .ldp .W64 false .x9 .x10 (.Offset .x13 0#64),
   .ldp .W64 false .x11 .x12 (.Offset .x13 16#64),
   .stp .W64 .x9 .x10 (.Offset .x14 0#64),
   .stp .W64 .x11 .x12 (.Offset .x14 16#64)]

def armModulusDelta : BitVec 64 := 4872

def setup : List Arm64.Instr :=
  saveCode 96#64 ++
    [subImm .sp .sp 128, move .x19 .x1, .adr false .x20 (armModulusDelta - 36), addImm .x15 .sp 0] ++
    copyBlock 0 ++ copyBlock 32

def mulLowerArgs : List Arm64.Instr :=
  [addImm .x0 .sp 0, addImm .x1 .x20 72, move .x2 .x20, addImm .x3 .sp 64]

def mulUpperArgs : List Arm64.Instr :=
  [addImm .x0 .sp 32, addImm .x1 .x20 104, move .x2 .x20, addImm .x3 .sp 96]

def addArgs : List Arm64.Instr :=
  [addImm .x0 .sp 0, addImm .x1 .sp 64, addImm .x2 .sp 96, move .x3 .x20]

def finalArgs : List Arm64.Instr :=
  [addImm .x15 .sp 0, addImm .x13 .x15 32, .moveWide .W64 .MOVZ .x9 1#16 0,
   .stp .W64 .x9 .xzr (.Offset .x13 0#64), .stp .W64 .xzr .xzr (.Offset .x13 16#64),
   addImm .x0 .sp 0, addImm .x1 .sp 32, move .x2 .x20, move .x3 .x19]

def release : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 128] ++ restoreCode 96#64

def mulDelta : BitVec 64 := 240
def addDelta : BitVec 64 := 1136

def code : List Arm64.Instr :=
  setup ++ mulLowerArgs ++ [.bl (mulDelta - 108)] ++
    mulUpperArgs ++ [.bl (mulDelta - 128)] ++
    addArgs ++ [.bl (addDelta - 148)] ++
    finalArgs ++ [.bl (mulDelta - 188)] ++ release

theorem exact_code :
    ScalarReduceImage.ARM64.instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem sites :
    checkStraightLine program 0 (setup ++ mulLowerArgs) = true ∧
      decodeAt program 108 = some (.bl (mulDelta - 108)) ∧
      checkStraightLine program 112 mulUpperArgs = true ∧
      decodeAt program 128 = some (.bl (mulDelta - 128)) ∧
      checkStraightLine program 132 addArgs = true ∧
      decodeAt program 148 = some (.bl (addDelta - 148)) ∧
      checkStraightLine program 152 finalArgs = true ∧
      decodeAt program 188 = some (.bl (mulDelta - 188)) ∧
      checkStraightLine program 192 release = true := by
  decide +kernel

end Crypto.Ed25519.ScalarReduce.ARM64
