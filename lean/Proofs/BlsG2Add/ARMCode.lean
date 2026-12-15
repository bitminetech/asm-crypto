import Models.BlsG2AddImage
import Proofs.BlsG2Add.Plan
import Proofs.BlsG2Double.ARMCode

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add.ARM64

open Crypto.BlsG2Double (Callee)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage arm64Instructions

def capture : List Arm64.Instr :=
  saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 1056#12 false, move .x19 .x0, move .x20 .x1, move .x21 .x2]

def address (reg : Arm64.Reg) : Operand → Arm64.Instr
  | .first i => addImm reg .x19 (BitVec.ofNat 12 (96*i.val))
  | .second i => addImm reg .x20 (BitVec.ofNat 12 (96*i.val))
  | .temporary i => addImm reg .sp (BitVec.ofNat 12 (96*i.val))

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left] ++
    if stage.callee = .square then [address .x1 (.temporary stage.output)]
    else [address .x1 stage.right, address .x2 (.temporary stage.output)]

def delta : Callee → Int
  | .add => arm64AddDelta
  | .sub => arm64SubDelta
  | .square => arm64SquareDelta
  | .mul => arm64MulDelta

def call (stage : Stage) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (delta stage.callee - offset))

def sites : List (Stage × Nat) := List.zip (projections ++ generic) arm64Calls

theorem stage_sites : sites.all
    (fun (stage, offset) =>
      checkStraightLine program (offset - 4 * (arguments stage).length) (arguments stage) &&
      decide (decodeAt program offset = some (call stage offset))) = true := by decide +kernel

theorem entry_and_double :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 816 [address .x0 (.first 0),address .x1 (.temporary 0)] = true ∧
    decodeAt program 824 = some (.bl (BitVec.ofInt 64 (arm64DoubleDelta - 824))) := by decide +kernel

end Crypto.BlsG2Add.ARM64
