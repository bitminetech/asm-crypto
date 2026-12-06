import Models.BlsG1AddImage
import Proofs.BlsG1Add.Plan
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.ARM64

open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage arm64Instructions

def selectProgram := routineImage arm64SelectInstructions

def capture : List Arm64.Instr :=
  saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 720#12 false,
    move .x19 .x0, move .x20 .x1, move .x21 .x2]

def address (reg : Arm64.Reg) : Operand → Arm64.Instr
  | .first i => addImm reg .x19 (BitVec.ofNat 12 (48 * i.val))
  | .second i => addImm reg .x20 (BitVec.ofNat 12 (48 * i.val))
  | .temporary i => addImm reg .sp (BitVec.ofNat 12 (48 * i.val))

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 (.temporary stage.output), address .x1 stage.left, address .x2 stage.right]

def delta : Operation → Int
  | .add => arm64AddDelta
  | .sub => arm64SubDelta
  | .mul => arm64MulDelta

def call (stage : Stage) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (delta stage.operation - offset))

def operations : List Arm64.Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages arm64Calls).flatten

def doubleArgs : List Arm64.Instr :=
  [addImm .x0 .sp 288#12, move .x1 .x19]

def doubleCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64DoubleDelta - 516))

def selectArgs : List Arm64.Instr :=
  [move .x0 .x19, move .x1 .x20, addImm .x2 .sp 0#12]

def selectCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64SelectDelta - 532))

def selectorResultWord : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

def selectorResultCopy : List Arm64.Instr :=
  [addImm .x11 .sp 576#12, addImm .x12 .x21 0#12] ++ (List.replicate 9 selectorResultWord).flatten

def release : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 720#12] ++ restoreCode 96#64

def wrapper : List Arm64.Instr :=
  capture ++ operations ++ doubleArgs ++ [doubleCall] ++ selectArgs ++ [selectCall] ++ selectorResultCopy ++ release

theorem exact_wrapper :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some wrapper := by
  decide +kernel

theorem field_sites :
    (List.zip stages arm64Calls).all
      (fun (stage, offset) => checkStraightLine program (offset - 12) (arguments stage) &&
        decide (decodeAt program offset = some (call stage offset))) = true := by
  decide +kernel

theorem local_sites :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 508 doubleArgs = true ∧
    decodeAt program 516 = some doubleCall ∧
    checkStraightLine program 520 selectArgs = true ∧
    decodeAt program 532 = some selectCall ∧
    checkStraightLine program 536 selectorResultCopy = true ∧
    checkStraightLine program 616 release = true := by
  decide +kernel

end Crypto.BlsG1Add.ARM64
