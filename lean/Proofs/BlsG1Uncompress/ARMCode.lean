import Models.BlsG1UncompressImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)

private def code : List Instr := arm64Instructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by
  decide +kernel

def slice (start stop : Nat) : List Instr :=
  (code.drop (start / 4)).take ((stop - start) / 4)

def saveArguments := slice 0 0x28
def readHeader := slice 0x28 0x2c
def testCompressed := slice 0x2c 0x30
def testInfinity := slice 0x30 0x34
def compareInfinityHeader := slice 0x34 0x3c
def scanInfinityTail := slice 0x3c 0x74
def testInfinityTail := slice 0x74 0x78
def writeInfinity := slice 0x78 0xd4
def prepareFromBytes := slice 0xd4 0x108
def testFromBytes := slice 0x10c 0x110
def prepareSquare := slice 0x110 0x11c
def prepareCube := slice 0x120 0x12c
def prepareAdd := slice 0x130 0x140
def prepareSqrt := slice 0x144 0x14c
def testSqrt := slice 0x150 0x154
def prepareSign := slice 0x154 0x15c
def compareSign := slice 0x160 0x170
def prepareNeg := slice 0x170 0x198
def writePoint := slice 0x19c 0x210
def returnSuccess := slice 0x210 0x234
def returnFailure := slice 0x234 0x258

private def isCall : Instr → Bool
  | .bl _ => true
  | _ => false

private def indexedCalls : List (Nat × Instr) :=
  code.zipIdx.filterMap fun (inst, index) => if isCall inst then some (4 * index, inst) else none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem linked_calls : indexedCalls =
    [(0x108, .bl (BitVec.ofInt 64 (arm64FromBytesDelta - 0x108))),
     (0x11c, .bl (BitVec.ofInt 64 (arm64MulDelta - 0x11c))),
     (0x12c, .bl (BitVec.ofInt 64 (arm64MulDelta - 0x12c))),
     (0x140, .bl (BitVec.ofInt 64 (arm64AddDelta - 0x140))),
     (0x14c, .bl (BitVec.ofInt 64 (arm64SqrtDelta - 0x14c))),
     (0x15c, .bl (BitVec.ofInt 64 (arm64SignBitDelta - 0x15c))),
     (0x198, .bl (BitVec.ofInt 64 (arm64NegDelta - 0x198)))] := by
  decide +kernel

end Crypto.BlsG1Uncompress.ARM64
