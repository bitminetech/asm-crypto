import Proofs.BlsCoreVerify.ARMImage
import Proofs.BlsFp12CyclotomicPow.ARMCode

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

namespace Crypto.BlsCoreVerify.ARM64

open Crypto.BlsCoreVerify.Image
open Crypto.Poly1305.ARM64 (addImm subImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy)
open Arm64 (Instr Reg)

def program := routineImage arm64Instructions

def enter := saveCode 96#64 ++ [subImm .sp .sp 16]
def capture : List Instr :=
  [move .x19 .x0,move .x20 .x1,move .x21 .x2,move .x22 .x3,move .x23 .x4]
def clear : List Instr := [.str .X64 .xzr (.Offset .x23 0)]
def parseArgs : List Instr := [move .x0 .x21,addImm .x1 .x22 152]
def groupArgs : List Instr := [addImm .x0 .x22 152,addImm .x1 .sp 0]
def readTest : List Instr := [.ldr .W64 .X64 false .x9 (.Offset .sp 0)]
def validateArgs : List Instr := [move .x0 .x19,addImm .x1 .x22 584]
def negArgs : List Instr := [addImm .x0 .x22 584,addImm .x1 .x22 440]
def hashArgs : List Instr :=
  [move .x0 .x20,.adr false .x1 (BitVec.ofInt 64 (arm64DstDelta-124)),
    addImm .x2 .x22 880,addImm .x3 .x22 584]
def startGenerator : List Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64GeneratorDelta-144)),
   addImm .x11 .x9 0,addImm .x12 .x22 8]
def copyGenerator := (List.replicate 6 pairCopy).flatten
def startOne : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-204-56)),
   addImm .x11 .x11 56,addImm .x12 .x22 104]
def copyOne := (List.replicate 3 pairCopy).flatten
def pairArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x9 2 0,.str .X64 .x9 (.Offset .x22 0),
    move .x0 .x22,addImm .x1 .x22 880,move .x2 .x23]
def release := [addImm .sp .sp 16] ++ restoreCode 96#64
def call (site delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta-site))

def code := enter ++ capture ++ clear ++ parseArgs ++
  [call 64 arm64UncompressDelta,.cbz .W64 true .x0 196] ++
  groupArgs ++ [call 80 arm64SubgroupDelta] ++ readTest ++ [.cbz .W64 false .x9 176] ++
  validateArgs ++ [call 100 arm64ValidateDelta,.cbz .W64 true .x0 160] ++ negArgs ++ [call 116 arm64NegDelta] ++ hashArgs ++
  [call 136 arm64HashDelta,.cbz .W64 true .x0 124] ++ startGenerator ++ copyGenerator ++
  startOne ++ copyOne ++ pairArgs ++ [call 260 arm64PairingDelta] ++ release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem fragments :
    checkStraightLine program 0 enter = true ∧
    checkStraightLine program 32 capture = true ∧
    checkStraightLine program 52 clear = true ∧
    checkStraightLine program 56 parseArgs = true ∧
    checkStraightLine program 72 groupArgs = true ∧
    checkStraightLine program 84 readTest = true ∧
    checkStraightLine program 92 validateArgs = true ∧
    checkStraightLine program 108 negArgs = true ∧
    checkStraightLine program 120 hashArgs = true ∧
    checkStraightLine program 144 startGenerator = true ∧
    checkStraightLine program 156 copyGenerator = true ∧
    checkStraightLine program 204 startOne = true ∧
    checkStraightLine program 216 copyOne = true ∧
    checkStraightLine program 240 pairArgs = true ∧
    checkStraightLine program 264 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsCoreVerify.ARM64
