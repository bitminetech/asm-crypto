import Models.BlsFp2MulFpStandardImage
import Proofs.BlsFpMul.ARMStandardAmbient
import Proofs.BlsFp12Conjugate.ARMLinked

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine decodeAt)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def enter : List Arm64.Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48#64)),
   addImm .x29 .sp 0#12,
   .stp .W64 .x19 .x20 (.Offset .sp 16#64),
   .stp .W64 .x21 .x22 (.Offset .sp 32#64),
   move .x19 .x0, move .x20 .x1, move .x21 .x2]

def upperArgs : List Arm64.Instr :=
  [addImm .x0 .x19 48#12, addImm .x1 .x20 0#12, addImm .x2 .x21 48#12]

def leave : List Arm64.Instr :=
  [.ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48#64),
   .ret .lr]

def branch (off : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (Image.arm64MulDelta - off))

def code : List Arm64.Instr :=
  enter ++ [branch 28] ++ upperArgs ++ [branch 44] ++ leave

def wrapper := routineImage Image.arm64Instructions

def scalarBase (base : Word) : Word := base + BitVec.ofInt 64 Image.arm64MulDelta

def scalar (base : Word) : Arm64.Program := Crypto.BlsFpMul.ARM64.StandardPublic.program (scalarBase base)

theorem exact_code : Image.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem checked_fragments :
    checkStraightLine wrapper 0 enter = true ∧
    decodeAt wrapper 28 = some (branch 28) ∧
    checkStraightLine wrapper 32 upperArgs = true ∧
    decodeAt wrapper 44 = some (branch 44) ∧
    checkStraightLine wrapper 48 leave = true := by
  decide +kernel

end Crypto.BlsFp2MulFpStandard.ARM64
