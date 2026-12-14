import Models.BlsG2DoubleImage
import Proofs.BlsG2Double.Plan
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG2Double.ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage arm64Instructions

def capture : List Arm64.Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-32#64)),
   addImm .x29 .sp 0, .stp .W64 .x19 .x20 (.Offset .sp 16#64),
   .addSubImm .W64 .SUB .sp .sp 480#12 false, move .x19 .x1, move .x20 .x0]

def address (reg : Arm64.Reg) : Operand → Arm64.Instr
  | .input i => addImm reg .x20 (BitVec.ofNat 12 (96 * i.val))
  | .temporary i => addImm reg .sp (BitVec.ofNat 12 (96 * i.val))

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 stage.left] ++
    if callee stage = .square then [address .x1 (.temporary stage.output)]
    else [address .x1 stage.right, address .x2 (.temporary stage.output)]

def Callee.delta : Callee → Int
  | .add => arm64AddDelta
  | .sub => arm64SubDelta
  | .square => arm64SquareDelta
  | .mul => arm64MulDelta

def call (stage : Stage) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofInt 64 (Callee.delta (callee stage) - offset))

def operations : List Arm64.Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages arm64Calls).flatten

def testPair : List Arm64.Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16#64),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0]

def zeroTest : List Arm64.Instr :=
  [addImm .x12 .x20 192, .moveWide .W64 .MOVZ .x9 0#16 0] ++
  (List.replicate 6 testPair).flatten ++ [.addSubImm .W64 .SUBS .xzr .x9 0#12 false]

def selectArgs : List Arm64.Instr :=
  [addImm .x11 .sp 96, move .x12 .x19, move .x13 .x20, .moveWide .W64 .MOVZ .x14 18#16 0]

def selectPair : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16#64),
   .ldp .W64 false .x15 .x16 (.PostIndex .x11 16#64),
   .condSelect .W64 .CSEL .x9 .x9 .x15 .EQ,
   .condSelect .W64 .CSEL .x10 .x10 .x16 .EQ,
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64),
   .addSubImm .W64 .SUB .x14 .x14 1#12 false]

def selectBack : Arm64.Instr := .cbz .W64 true .x14 (18446744073709551592#64)

def release : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 480,
   .ldp .W64 false .x19 .x20 (.Offset .sp 16#64),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 32#64), .ret .lr]

def code : List Arm64.Instr :=
  capture ++ operations ++ zeroTest ++ selectArgs ++ selectPair ++ [selectBack] ++ release

theorem exact_code :
    (arm64Instructions.take code.length).mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem stage_sites :
    (List.zip stages arm64Calls).all
      (fun (stage, offset) =>
        checkStraightLine program (offset - 4 * (arguments stage).length) (arguments stage) &&
        decide (decodeAt program offset = some (call stage offset))) = true := by
  decide +kernel

theorem scalar_fragments :
    checkStraightLine program 0 capture = true ∧
      checkStraightLine program 340 zeroTest = true ∧
      checkStraightLine program 424 selectArgs = true ∧
      checkStraightLine program 440 selectPair = true ∧
      decodeAt program 464 = some selectBack ∧
      checkStraightLine program 468 release = true := by
  decide +kernel

end Crypto.BlsG2Double.ARM64
