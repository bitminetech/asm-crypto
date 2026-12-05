import Models.BlsFp12CyclotomicPowImage
import Proofs.BlsFp12CyclotomicSquare.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def program := routineImage arm64Instructions

def squareCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64SquareDelta - arm64SquareOffset))
def multiplyCall : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyOffset))

set_option maxRecDepth 16000 in
theorem wrapper_decodes :
    (arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).isSome = true := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem call_sites :
    decodeAt program arm64SquareOffset = some squareCall ∧
    decodeAt program arm64MultiplyOffset = some multiplyCall := by
  decide +kernel

def capture : List Arm64.Instr :=
  saveCode 96#64 ++ [move .x19 .x0, move .x20 .x1,
    .ldr .W64 .X64 false .x21 (.Offset .x2 0#64)]

def positive : Arm64.Instr := .cbz .W64 true .x21 204#64

def zeroSource : List Arm64.Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - arm64OneOffset - 56)),
    addImm .x11 .x11 56, addImm .x12 .x19 0]

def pairCopy : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
    .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

def initZero : List Arm64.Instr :=
  zeroSource ++ (List.replicate 3 pairCopy).flatten ++
    [addImm .x12 .x19 48] ++
    List.replicate 33 (.stp .W64 .xzr .xzr (.PostIndex .x12 16#64))

def initPositive : List Arm64.Instr :=
  [addImm .x11 .x20 0, addImm .x12 .x19 0] ++ (List.replicate 36 pairCopy).flatten

def scanInit : List Arm64.Instr :=
  [.dataProc1 .W64 .CLZ .x22 .x21, .moveWide .W64 .MOVZ .x9 62#16 0,
    .addSubShift .W64 .SUBS .x22 .x9 .x22 .LSL 0]

def squareArgs : List Arm64.Instr := [addImm .x0 .x19 0, addImm .x1 .x19 0]

def testBit : Arm64.Instr := .dataProc2 .W64 .LSRV .x9 .x21 .x22

def multiplyArgs : List Arm64.Instr := squareArgs ++ [addImm .x2 .x20 0]

def decrement : Arm64.Instr := .addSubImm .W64 .SUBS .x22 .x22 1#12 false

set_option maxRecDepth 16000 in
theorem straight_line_fragments :
    checkStraightLine program 0 capture = true ∧
    checkStraightLine program 44 initZero = true ∧
    checkStraightLine program 216 (restoreCode 96#64) = true ∧
    checkStraightLine program 244 initPositive = true ∧
    checkStraightLine program 540 scanInit = true ∧
    checkStraightLine program 556 squareArgs = true ∧
    checkStraightLine program 576 multiplyArgs = true ∧
    checkStraightLine program 592 [decrement] = true ∧
    checkStraightLine program 600 (restoreCode 96#64) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem branch_sites :
    decodeAt program 40 = some positive ∧
    decodeAt program 552 = some (.bCond .LT 48#64) ∧
    decodeAt program 568 = some testBit ∧
    decodeAt program 572 = some (.tbz .W32 false .x9 0 20#64) ∧
    decodeAt program 596 = some (.bCond .GE (-40#64)) := by
  decide +kernel

end Crypto.BlsFp12CyclotomicPow.ARM64
