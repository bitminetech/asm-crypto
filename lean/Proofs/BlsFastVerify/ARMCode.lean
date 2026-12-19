import Proofs.BlsFastVerify.ARMImage
import Proofs.BlsFp12CyclotomicPow.ARMCode

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

namespace Crypto.BlsFastVerify.ARM64

open Crypto.BlsFastVerify.Image
open Crypto.Poly1305.ARM64 (addImm subImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Arm64 (Instr Reg)

def program := routineImage arm64Instructions

def enter := saveCode 96#64 ++ [subImm .sp .sp 192]
def capture : List Instr :=
  [move .x19 .x0,move .x20 .x1,move .x21 .x2,move .x22 .x3,move .x23 .x4]
def clear : List Instr := [.str .X64 .xzr (.Offset .x23 0)]

def aggregateArgs : List Instr := [addImm .x24 .sp 0,move .x0 .x19,addImm .x1 .x24 0]
def gate : List Instr := [.cbz .W64 true .x0 40]
def compressArgs : List Instr := [addImm .x0 .x24 0,addImm .x1 .x24 144]
def coreArgs : List Instr :=
  [addImm .x0 .x24 144,move .x1 .x20,move .x2 .x21,move .x3 .x22,move .x4 .x23]
def release := [addImm .sp .sp 192] ++ restoreCode 96#64
def call (site delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta-site))

def code := enter ++ capture ++ clear ++ aggregateArgs ++ [call 68 arm64AggregateDelta] ++ gate ++
  compressArgs ++ [call 84 arm64CompressDelta] ++ coreArgs ++ [call 108 arm64CoreDelta] ++ release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments :
    checkStraightLine program 0 enter = true ∧
    checkStraightLine program 32 capture = true ∧
    checkStraightLine program 52 clear = true ∧
    checkStraightLine program 56 aggregateArgs = true ∧
    checkStraightLine program 72 gate = true ∧
    checkStraightLine program 76 compressArgs = true ∧
    checkStraightLine program 88 coreArgs = true ∧
    checkStraightLine program 112 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsFastVerify.ARM64
