import Models.BlsFp2MulNrStandardImage
import Proofs.BlsFpSub.ARMStandardAmbient
import Proofs.BlsFpAdd.ARMStandardAmbient
import Proofs.BlsFp12Conjugate.ARMLinked

namespace Crypto.BlsFp2MulNrStandard.ARM64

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
   move .x19 .x0, move .x21 .x1, addImm .x20 .x0 48#12, move .x1 .x20, move .x2 .x21]

def upperArgs : List Arm64.Instr :=
  [addImm .x0 .x19 0#12, addImm .x1 .x20 0#12, addImm .x2 .x21 48#12]

def leave : List Arm64.Instr :=
  [.ldp .W64 false .x21 .x22 (.Offset .sp 32#64),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48#64),
   .ret .lr]

def scalarDelta (hi : Bool) := if hi then Image.arm64AddDelta else Image.arm64SubDelta

def branch (hi : Bool) (off : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (scalarDelta hi - off))

def code : List Arm64.Instr :=
  enter ++ [branch false 36] ++ upperArgs ++ [branch true 52] ++ leave

def wrapper := routineImage Image.arm64Instructions

def scalarBase (base : Word) (hi : Bool) : Word := base + BitVec.ofInt 64 (scalarDelta hi)

def scalar (base : Word) (hi : Bool) : Arm64.Program :=
  if hi then Crypto.BlsFpAdd.ARM64.Standard.program (scalarBase base true)
  else Crypto.BlsFpSub.ARM64.Standard.program (scalarBase base false)

theorem exact_code : Image.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem checked_fragments :
    checkStraightLine wrapper 0 enter = true ∧
    decodeAt wrapper 36 = some (branch false 36) ∧
    checkStraightLine wrapper 40 upperArgs = true ∧
    decodeAt wrapper 52 = some (branch true 52) ∧
    checkStraightLine wrapper 56 leave = true := by
  decide +kernel

end Crypto.BlsFp2MulNrStandard.ARM64
