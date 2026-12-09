import Models.BlsG1DoubleStandardImage
import Proofs.BlsG1Double.StandardPlan
import Proofs.BlsG1Double.ARMCode

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.BlsG1Double.StandardImage
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)


def program := routineImage Crypto.BlsG1Double.StandardImage.arm64Instructions

def capture : List Arm64.Instr :=
  saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 480#12 false, move .x19 .x1, move .x20 .x0]

def address (reg : Arm64.Reg) : Operand → Arm64.Instr
  | .input i => addImm reg .x20 (BitVec.ofNat 12 (48 * i.val))
  | .temporary i => addImm reg .sp (BitVec.ofNat 12 (48 * i.val))

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left, address .x1 stage.right, address .x2 (.temporary stage.output)]

def delta : Crypto.BlsG1Double.Operation → Int
  | .add => Crypto.BlsG1Double.StandardImage.arm64AddDelta
  | .sub => Crypto.BlsG1Double.StandardImage.arm64SubDelta
  | .mul => Crypto.BlsG1Double.StandardImage.arm64MulDelta

def call (stage : Stage) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (delta stage.operation - offset))

def operations : List Arm64.Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages Crypto.BlsG1Double.StandardImage.arm64Calls).flatten

def release : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 480] ++ restoreCode 96#64

def code : List Arm64.Instr := capture ++ operations ++ Crypto.BlsG1Double.ARM64.zeroTest ++ Crypto.BlsG1Double.ARM64.selectArgs ++ Crypto.BlsG1Double.ARM64.select ++ release

theorem exact_code :
    (Crypto.BlsG1Double.StandardImage.arm64Instructions.take code.length).mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem stage_sites :
    (List.zip stages Crypto.BlsG1Double.StandardImage.arm64Calls).all
      (fun (stage, offset) => checkStraightLine program (offset - 12) (arguments stage) &&
        decide (decodeAt program offset = some (call stage offset))) = true := by
  decide +kernel

theorem scalar_fragments :
    checkStraightLine program 0 capture = true ∧
      checkStraightLine program 376 Crypto.BlsG1Double.ARM64.zeroTest = true ∧
      checkStraightLine program 424 Crypto.BlsG1Double.ARM64.selectArgs = true ∧
      checkStraightLine program 436 Crypto.BlsG1Double.ARM64.select = true ∧
      checkStraightLine program 616 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms stage_sites

end Crypto.BlsG1Double.Standard.ARM64
