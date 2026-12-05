import Models.KzgRootsOfUnityImage
import Proofs.KzgFrPow.ARMEqual
import Proofs.KzgFrFromU64.ARMPath
import Proofs.KzgBitReversal.ARM64Effects

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def fromU64Base (base : Word) := base + BitVec.ofInt 64 arm64FromU64Delta
def powerBase (base : Word) := base + BitVec.ofInt 64 arm64PowerDelta
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MultiplyDelta

def fromU64Call : Instr := .bl (BitVec.ofInt 64 (arm64FromU64Delta - arm64FromU64Call))
def powerCall : Instr := .bl (BitVec.ofInt 64 (arm64PowerDelta - arm64PowerCall))
def multiplyCall : Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyCall))

def enterCode : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 64 false, mov .x19 .x0, mov .x20 .x1]

def orderCode : List Instr :=
  [.dataProc1 .W64 .CLZ .x9 .x20, movz .x10 63,
   .addSubShift .W64 .SUB .x9 .x10 .x9 .LSL 0,
   .addSubShift .W64 .SUB .x10 .xzr .x9 .LSL 0]

def exponentLoad : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64ExponentOffset - 0x38)),
   .ldp .W64 false .x12 .x13 (.Offset .x11 0),
   .ldp .W64 false .x14 .x15 (.Offset .x11 16)]

def crossShift (low high : Reg) : List Instr :=
  [.dataProc2 .W64 .LSRV low low .x9, .dataProc2 .W64 .LSLV .x16 high .x10,
   .logicalShift .W64 .ORR low low .x16 .LSL 0]

def exponentShift : List Instr :=
  crossShift .x12 .x13 ++ crossShift .x13 .x14 ++ crossShift .x14 .x15 ++
    [.dataProc2 .W64 .LSRV .x15 .x15 .x9]

def writeExponent : List Instr :=
  [.stp .W64 .x12 .x13 (.Offset .sp 0), .stp .W64 .x14 .x15 (.Offset .sp 16)]

def prepareGenerator : List Instr := [.addSubImm .W64 .ADD .x0 .sp 32 false, movz .x1 7]

def preparePower : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 32 false, .addSubImm .W64 .ADD .x1 .sp 32 false,
   .addSubImm .W64 .ADD .x2 .sp 0 false]

def setFirst : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneOffset - 40 - 0x90)),
   .addSubImm .W64 .ADD .x11 .x11 40 false, .addSubImm .W64 .ADD .x12 .x19 0 false,
   .ldp .W64 false .x9 .x10 (.Offset .x11 0), .stp .W64 .x9 .x10 (.Offset .x12 0),
   .ldp .W64 false .x9 .x10 (.Offset .x11 16), .stp .W64 .x9 .x10 (.Offset .x12 16),
   movz .x21 1]

def compareIndex : Instr := .addSubShift .W64 .SUBS .xzr .x21 .x20 .LSL 0
def branchFinished : Instr := .bCond .CS 28
def loopArguments : List Instr :=
  [.addSubShift .W64 .ADD .x0 .x19 .x21 .LSL 5,
   .addSubImm .W64 .SUB .x1 .x0 32 false,
   .addSubImm .W64 .ADD .x2 .sp 32 false]

def advanceIndex : Instr := .addSubImm .W64 .ADD .x21 .x21 1 false
def loopJump : Instr := .b (-28#64)
def finishCode : List Instr := [.addSubImm .W64 .ADD .sp .sp 64 false] ++ restoreCode 96

def instructions : List Instr :=
  enterCode ++ orderCode ++ exponentLoad ++ exponentShift ++ writeExponent ++ prepareGenerator ++ [fromU64Call] ++
    preparePower ++ [powerCall] ++ setFirst ++ [compareIndex, branchFinished] ++ loopArguments ++ [multiplyCall] ++
    [advanceIndex, loopJump] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

theorem fragment_starts :
    checkStraightLine image 0 enterCode = true ∧
    checkStraightLine image 0x38 exponentLoad = true ∧
    checkStraightLine image 0x6c (writeExponent ++ prepareGenerator) = true ∧
    decodeAt image arm64FromU64Call = some fromU64Call ∧
    checkStraightLine image 0x80 preparePower = true ∧
    decodeAt image arm64PowerCall = some powerCall ∧
    checkStraightLine image 0x90 setFirst = true ∧
    checkStraightLine image 0xb0 [compareIndex, branchFinished] = true ∧
    checkStraightLine image 0xb8 loopArguments = true ∧
    decodeAt image arm64MultiplyCall = some multiplyCall ∧
    checkStraightLine image 0xd0 finishCode = true := by
  decide +kernel

end Crypto.Kzg.RootsOfUnity.ARM64
