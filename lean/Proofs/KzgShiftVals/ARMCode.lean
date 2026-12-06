import Models.KzgShiftValsImage
import Proofs.ARM64.LinkedExecution
import Proofs.HMACSHA256.ARM64Return
import Proofs.Keccak256.ARM64Code

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def multiplyBase (base : Word) : Word := base + BitVec.ofInt 64 arm64MultiplyDelta

def move (destination source : Reg) : Instr :=
  .logicalShift .W64 .ORR destination .xzr source .LSL 0

def enter : List Instr :=
  saveCode 96 ++ [.addSubImm .W64 .SUB .sp .sp 32 false, move .x19 .x0, move .x20 .x1, move .x21 .x2]

def seedPower : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneOffset - 40 - 0x2c)),
   .addSubImm .W64 .ADD .x11 .x11 40 false, .addSubImm .W64 .ADD .x12 .sp 0 false,
   .ldp .W64 false .x9 .x10 (.Offset .x11 0), .stp .W64 .x9 .x10 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x11 16), .stp .W64 .x9 .x10 (.Offset .x12 16),
   .moveWide .W64 .MOVZ .x22 0 0]

def testIndex : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x22 .x20 .LSL 0, .bCond .CS 44]

def valueOperands : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x22 .LSL 5, move .x1 .x0,
   .addSubImm .W64 .ADD .x2 .sp 0 false]

def powerOperands : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 0 false,
   .addSubImm .W64 .ADD .x2 .x21 0 false]

def valueCall : Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - arm64ValueCall))

def powerCall : Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - arm64PowerCall))

def nextIndex : List Instr :=
  [.addSubImm .W64 .ADD .x22 .x22 1 false, .b (-44#64)]

def leave : List Instr :=
  [.addSubImm .W64 .ADD .sp .sp 32 false] ++ restoreCode 96

def code : List Instr :=
  enter ++ seedPower ++ testIndex ++ valueOperands ++ [valueCall] ++
    powerOperands ++ [powerCall] ++ nextIndex ++ leave

def image := routineImage arm64Instructions

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments_checked :
    checkStraightLine image 0 enter = true ∧
    checkStraightLine image 44 seedPower = true ∧
    checkStraightLine image 76 testIndex = true ∧
    checkStraightLine image 84 valueOperands = true ∧
    decodeAt image arm64ValueCall = some valueCall ∧
    checkStraightLine image 100 powerOperands = true ∧
    decodeAt image arm64PowerCall = some powerCall ∧
    checkStraightLine image 116 nextIndex = true ∧
    checkStraightLine image 124 leave = true := by
  decide +kernel

end Crypto.Kzg.ShiftVals.ARM64
