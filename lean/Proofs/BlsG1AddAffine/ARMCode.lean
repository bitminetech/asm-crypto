import Models.BlsG1AddAffineImage
import Proofs.BlsG1AddAffine.Plan
import Proofs.BlsG1Double.ARMCode
import Proofs.ARM64.LinkedExecution

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (Instr Reg)
open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage arm64Instructions

def capture : List Instr :=
  saveCode 96 ++ [.addSubImm .W64 .SUB .sp .sp 624 false,
    move .x19 .x2, move .x20 .x0, move .x21 .x1]

def address (reg : Reg) : Operand → Instr
  | .first i => addImm reg .x20 (BitVec.ofNat 12 (48 * i.val))
  | .second i => addImm reg .x21 (BitVec.ofNat 12 (48 * i.val))
  | .temporary i => addImm reg .sp (BitVec.ofNat 12 (48 * i.val))

def arguments (stage : Stage) : List Instr :=
  [address .x0 (.temporary stage.output), address .x1 stage.left, address .x2 stage.right]

def delta : Operation → Int
  | .add => arm64AddDelta
  | .sub => arm64SubDelta
  | .mul => arm64MulDelta

def fieldCall (stage : Stage) (offset : Nat) : Instr :=
  .bl (BitVec.ofInt 64 (delta stage.operation - offset))

def projectionSites : List (Stage × Nat) := List.zip projectionStages (arm64Calls.take 4)
def genericSites : List (Stage × Nat) := List.zip genericStages (arm64Calls.drop 5)

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], offset, finish => offset == finish
  | (stage, site) :: rest, offset, finish =>
    (site == offset + 12) && decide (site < 2^64) &&
      checkStraightLine program offset (arguments stage) &&
      decide (decodeAt program site = some (fieldCall stage site)) &&
      checkedSites rest (site + 4) finish

def scanZero : List Instr :=
  [addImm .x12 .x20 96, .moveWide .W64 .MOVZ .x9 0 0] ++
    (List.replicate 3 Crypto.BlsG1Double.ARM64.testPair).flatten ++
    [.addSubImm .W64 .SUBS .xzr .x9 0 false]

def comparePair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
   .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
   .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,
   .logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]

def compareSetup (left right : BitVec 12) : List Instr :=
  [addImm .x13 .x20 left, addImm .x14 .sp right, .moveWide .W64 .MOVZ .x15 0 0]

def compareBody (left right : BitVec 12) : List Instr :=
  compareSetup left right ++ (List.replicate 3 comparePair).flatten

def compareField (left right : BitVec 12) : List Instr :=
  compareBody left right ++ [.addSubImm .W64 .SUBS .xzr .x15 0 false]

def doubleArgs : List Instr := [move .x0 .x19, move .x1 .x20]
def doubleCall : Instr := .bl (BitVec.ofInt 64 (arm64DoubleDelta - 448))

def emitPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyArguments (source : Reg) (offset : BitVec 12) : List Instr :=
  [addImm .x11 source offset, addImm .x12 .x19 0]

def copyResult (source : Reg) (offset : BitVec 12) (count : Nat) : List Instr :=
  copyArguments source offset ++ (List.replicate count emitPair).flatten

def oneArguments (pc : Nat) (offset : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64MontgomeryOneDelta - 56 - pc)),
   addImm .x11 .x11 56, addImm .x12 .x19 offset]

def writeOne (pc : Nat) (offset : BitVec 12) : List Instr :=
  oneArguments pc offset ++ (List.replicate 3 emitPair).flatten

def zeroZ : List Instr :=
  addImm .x12 .x19 96 :: List.replicate 3 (.stp .W64 .xzr .xzr (.PostIndex .x12 16))

def release : List Instr :=
  [.moveWide .W64 .MOVZ .x0 0 0, addImm .sp .sp 624] ++ restoreCode 96

theorem exact_sites :
    checkedSites projectionSites 192 256 = true ∧
    projectionSites.map Prod.fst = projectionStages ∧
    checkedSites genericSites 548 884 = true ∧
    genericSites.map Prod.fst = genericStages := by decide +kernel

theorem local_sites :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 44 (scanZero ++ [.bCond .NE 100]) = true ∧
    checkStraightLine program 96 (copyResult .x21 0 6 ++ writeOne 152 96 ++ [.b 776]) = true ∧
    checkStraightLine program 256 (compareField 0 48 ++ [.bCond .NE 204]) = true ∧
    checkStraightLine program 348 (compareField 48 96 ++ [.bCond .NE 20]) = true ∧
    checkStraightLine program 440 doubleArgs = true ∧
    decodeAt program 448 = some doubleCall ∧
    checkStraightLine program 452 [.b 512] = true ∧
    checkStraightLine program 456 (writeOne 456 0 ++ writeOne 492 48 ++ zeroZ ++ [.b 420]) = true ∧
    checkStraightLine program 884 (copyResult .sp 480 9) = true ∧
    checkStraightLine program 964 release = true := by decide +kernel

end Crypto.BlsG1AddAffine.ARM64
