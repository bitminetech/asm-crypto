import Proofs.KzgVerifyImpl.ARMImage
import Proofs.BlsFp12CyclotomicPow.ARMCode

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.VerifyImpl.ARM64

open Crypto.KzgVerifyImpl.Image
open Crypto.Poly1305.ARM64 (addImm subImm checkStraightLine decodeAt routineImage)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy)
open Arm64 (Instr Reg)

def program := routineImage arm64Instructions


def enter := saveCode 96#64
def capture : List Instr := [move .x19 .x0,move .x20 .x1,move .x21 .x2,addImm .x22 .x20 384]
def negY := [addImm .x0 .x20 320,addImm .x1 .x20 1256]
def canonY := [addImm .x0 .x20 1256,addImm .x1 .x20 352]
def startGenerator : List Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64GeneratorDelta-68)),addImm .x11 .x9 0,addImm .x12 .x22 8]
def copyGenerator := (List.replicate 6 pairCopy).flatten
def startOne (site : Int) (off : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-site-56)),addImm .x11 .x11 56,addImm .x12 .x22 off]
def copyOne := (List.replicate 3 pairCopy).flatten
def genP := startGenerator ++ copyGenerator ++ startOne 128 104 ++ copyOne
def mulP := [addImm .x0 .x22 8,addImm .x1 .x20 352,addImm .x2 .x20 1256]
def addP := [addImm .x0 .x20 0,addImm .x1 .x20 1256,addImm .x2 .x22 8]
def startTwist (site : Int) (off : BitVec 12) : List Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64TwistDelta-site)),addImm .x11 .x9 0,addImm .x12 .x22 off]
def copyTwist := (List.replicate 12 pairCopy).flatten
def zeros (off : BitVec 12) : List Instr :=
  addImm .x12 .x22 off :: List.replicate 3 (.stp .W64 .xzr .xzr (.PostIndex .x12 16))
def genH := startTwist 196 152 ++ copyTwist ++ startOne 304 344 ++ copyOne ++ zeros 392
def negH : List Instr :=
  [.adr false .x0 (BitVec.ofInt 64 (arm64TwistDelta+96-356)),addImm .x1 .x22 248]
def startKey := [addImm .x11 .x20 144,addImm .x12 .x22 440]
def copyKey := (List.replicate 9 pairCopy).flatten
def negZ := [addImm .x0 .x20 288,addImm .x1 .x20 1256]
def canonZ := canonY
def genQ := startTwist 472 584 ++ copyTwist ++ startOne 580 776 ++ copyOne ++ zeros 824
def mulQ := [addImm .x0 .x22 584,addImm .x1 .x20 352,addImm .x2 .x20 1256]
def addQ := [addImm .x0 .x19 0,addImm .x1 .x20 1256,addImm .x2 .x22 584]
def count : List Instr := [.moveWide .W64 .MOVZ .x9 2 0,.str .X64 .x9 (.Offset .x22 0)]
def pairing := [move .x0 .x22,addImm .x1 .x20 1256,move .x2 .x21]
def release := restoreCode 96#64
def call (site delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta-site))

def code :=
  enter ++
  capture ++
  negY ++ [call 52 arm64NegDelta] ++
  canonY ++ [call 64 arm64CanonicalDelta] ++
  genP ++
  mulP ++ [call 176 arm64G1MulDelta] ++
  addP ++ [call 192 arm64G1AddDelta] ++
  genH ++
  negH ++ [call 364 arm64Fp2NegDelta] ++
  startKey ++
  copyKey ++
  negZ ++ [call 456 arm64NegDelta] ++
  canonZ ++ [call 468 arm64CanonicalDelta] ++
  genQ ++
  mulQ ++ [call 644 arm64G2MulDelta] ++
  addQ ++ [call 660 arm64G2AddDelta] ++
  count ++
  pairing ++ [call 684 arm64PairingDelta] ++
  release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

theorem fragments :
    checkStraightLine program 0 enter = true ∧
    checkStraightLine program 28 capture = true ∧
    checkStraightLine program 44 negY = true ∧
    checkStraightLine program 56 canonY = true ∧
    checkStraightLine program 68 genP = true ∧
    checkStraightLine program 164 mulP = true ∧
    checkStraightLine program 180 addP = true ∧
    checkStraightLine program 196 genH = true ∧
    checkStraightLine program 356 negH = true ∧
    checkStraightLine program 368 startKey = true ∧
    checkStraightLine program 376 copyKey = true ∧
    checkStraightLine program 448 negZ = true ∧
    checkStraightLine program 460 canonZ = true ∧
    checkStraightLine program 472 genQ = true ∧
    checkStraightLine program 632 mulQ = true ∧
    checkStraightLine program 648 addQ = true ∧
    checkStraightLine program 664 count = true ∧
    checkStraightLine program 672 pairing = true ∧
    checkStraightLine program 688 release = true := by decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.Kzg.VerifyImpl.ARM64
