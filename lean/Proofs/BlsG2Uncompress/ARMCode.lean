import Models.BlsG2UncompressImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)

private def code : List Instr := arm64Instructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3200000 in
theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by
  decide +kernel

def slice (start stop : Nat) : List Instr :=
  (code.drop (start / 4)).take ((stop - start) / 4)

def saveArguments := slice 0 0x28
def readHeader := slice 0x28 0x2c
def testCompressed := slice 0x2c 0x30
def testInfinity := slice 0x30 0x34
def compareInfinityHeader := slice 0x34 0x3c
def scanInfinityTail := slice 0x3c 0xac
def testInfinityTail := slice 0xac 0xb0
def writeInfinity := slice 0xb0 0x134
def prepareHigh := slice 0x134 0x180
def testHigh := slice 0x184 0x188
def prepareLow := slice 0x188 0x190
def testLow := slice 0x194 0x198
def prepareSquare := slice 0x198 0x1a0
def prepareCube := slice 0x1a4 0x1b0
def prepareAdd := slice 0x1b4 0x1c4
def prepareSqrt := slice 0x1c8 0x1d0
def testSqrt := slice 0x1d4 0x1d8
def prepareSign := slice 0x1d8 0x1e0
def writePoint := slice 0x1e4 0x2b0
def compareSign := slice 0x2b0 0x2c0
def prepareNeg := slice 0x2c0 0x2c8
def returnSuccess := slice 0x2cc 0x2f0
def returnFailure := slice 0x2f0 0x314

private def isCall : Instr → Bool
  | .bl _ => true
  | _ => false

private def indexedCalls : List (Nat × Instr) :=
  code.zipIdx.filterMap fun (inst, index) => if isCall inst then some (4 * index, inst) else none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3200000 in
theorem linked_calls : indexedCalls =
    [(0x180, .bl (BitVec.ofInt 64 (arm64FromBytesDelta - 0x180))),
     (0x190, .bl (BitVec.ofInt 64 (arm64FromBytesDelta - 0x190))),
     (0x1a0, .bl (BitVec.ofInt 64 (arm64SquareDelta - 0x1a0))),
     (0x1b0, .bl (BitVec.ofInt 64 (arm64MulDelta - 0x1b0))),
     (0x1c4, .bl (BitVec.ofInt 64 (arm64AddDelta - 0x1c4))),
     (0x1d0, .bl (BitVec.ofInt 64 (arm64SqrtDelta - 0x1d0))),
     (0x1e0, .bl (BitVec.ofInt 64 (arm64SignBitDelta - 0x1e0))),
     (0x2c8, .bl (BitVec.ofInt 64 (arm64NegDelta - 0x2c8)))] := by
  decide +kernel

#print axioms exact_code
#print axioms linked_calls
end Crypto.BlsG2Uncompress.ARM64
