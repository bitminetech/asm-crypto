import Models.BlsG1AddStandardImage
import Proofs.BlsG1Add.StandardPlan
import Proofs.BlsG1Add.ARMCode

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.ARM64 (capture address selectorResultCopy release)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left, address .x1 stage.right, address .x2 (.temporary stage.output)]

def delta : Operation → Int
  | .add => StandardImage.arm64AddDelta
  | .sub => StandardImage.arm64SubDelta
  | .mul => StandardImage.arm64MulDelta

def call (target : Int) (offset : Nat) : Arm64.Instr := .bl (BitVec.ofInt 64 (target - offset))

def operations : List Arm64.Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call (delta stage.operation) offset])
    Standard.stages StandardImage.arm64Calls).flatten

def doubleArgs : List Arm64.Instr := [move .x0 .x19, addImm .x1 .sp 288#12]
def selectArgs : List Arm64.Instr := [move .x0 .x19, move .x1 .x20, addImm .x2 .sp 0#12]
def code : List Arm64.Instr :=
  capture ++ operations ++ doubleArgs ++ [call StandardImage.arm64DoubleDelta (StandardImage.arm64Calls[29]!)] ++
    selectArgs ++ [call StandardImage.arm64SelectDelta (StandardImage.arm64Calls[30]!)] ++ selectorResultCopy ++ release

theorem exact_code : StandardImage.arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel


def program := Crypto.Poly1305.ARM64.routineImage StandardImage.arm64Instructions

theorem field_sites :
    (List.zip Standard.stages StandardImage.arm64Calls).all
      (fun (stage, offset) => Crypto.Poly1305.ARM64.checkStraightLine program (offset - 12) (arguments stage) &&
        decide (Crypto.Poly1305.ARM64.decodeAt program offset = some (call (delta stage.operation) offset))) = true := by
  decide +kernel

theorem local_sites :
    Crypto.Poly1305.ARM64.checkStraightLine program 0 capture = true ∧
    Crypto.Poly1305.ARM64.checkStraightLine program 508 doubleArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt program 516 = some (call StandardImage.arm64DoubleDelta 516) ∧
    Crypto.Poly1305.ARM64.checkStraightLine program 520 selectArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt program 532 = some (call StandardImage.arm64SelectDelta 532) ∧
    Crypto.Poly1305.ARM64.checkStraightLine program 536 selectorResultCopy = true ∧
    Crypto.Poly1305.ARM64.checkStraightLine program 616 release = true := by
  decide +kernel

end Crypto.BlsG1Add.Standard.ARM64
