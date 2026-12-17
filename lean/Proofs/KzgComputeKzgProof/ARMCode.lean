import Models.KzgComputeKzgProofImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def decodeBase (base : Word) := base + BitVec.ofInt 64 arm64DecodeDelta
def decodeCall : Instr := .bl (BitVec.ofInt 64 (arm64DecodeDelta - arm64DecodeCall))
def openingBase (base : Word) := base + BitVec.ofInt 64 arm64OpeningDelta
def openingCall : Instr := .bl (BitVec.ofInt 64 (arm64OpeningDelta - arm64OpeningCall))
def encodeBase (base : Word) := base + BitVec.ofInt 64 arm64EncodeDelta
def encodeCall : Instr := .bl (BitVec.ofInt 64 (arm64EncodeDelta - arm64EncodeCall))
def compressBase (base : Word) := base + BitVec.ofInt 64 arm64CompressDelta
def compressCall : Instr := .bl (BitVec.ofInt 64 (arm64CompressDelta - arm64CompressCall))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,mov .x22 .x3,mov .x23 .x4,mov .x24 .x5,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true,
    .ldr .W64 .X64 false .x10 (.Offset .x22 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 132
def prepareParse : List Instr :=
  [.addSubImm .W64 .ADD .x25 .x22 8 false,mov .x2 .x25,mov .x0 .x20,inputPointer .x1 arm64CountDelta 84]
def statusBranch : Instr := .cbz .W64 true .x0 80
def prepareDecode : List Instr :=
  [.addSubImm .W64 .ADD .x26 .x25 32 true,mov .x0 .x21,mov .x1 .x26]
def decodeBranch : Instr := .cbz .W64 true .x0 60
def prepareOpening : List Instr :=
  [mov .x0 .x19,mov .x1 .x25,mov .x2 .x26,.addSubImm .W64 .ADD .x3 .x26 208 false,
    .addSubImm .W64 .ADD .x4 .x26 64 false,.addSubImm .W64 .ADD .x5 .x26 32 false]
def prepareCompress : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x26 64 false,.addSubImm .W64 .ADD .x1 .x23 0 false]
def prepareEncode : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x26 32 false,.addSubImm .W64 .ADD .x1 .x24 0 false]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareDecode ++ [decodeCall, decodeBranch] ++
  prepareOpening ++ [openingCall] ++ prepareCompress ++
  [compressCall] ++ prepareEncode ++ [encodeCall] ++ success ++ finishCode ++ shortCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeKzgProof.ARM64
