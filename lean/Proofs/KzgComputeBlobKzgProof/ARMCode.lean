import Models.KzgComputeBlobKzgProofImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def validateBase (base : Word) := base + BitVec.ofInt 64 arm64ValidateDelta
def validateCall : Instr := .bl (BitVec.ofInt 64 (arm64ValidateDelta - arm64ValidateCall))
def openingBase (base : Word) := base + BitVec.ofInt 64 arm64OpeningDelta
def openingCall : Instr := .bl (BitVec.ofInt 64 (arm64OpeningDelta - arm64OpeningCall))
def hashBase (base : Word) := base + BitVec.ofInt 64 arm64HashDelta
def hashCall : Instr := .bl (BitVec.ofInt 64 (arm64HashDelta - arm64HashCall))
def compressBase (base : Word) := base + BitVec.ofInt 64 arm64CompressDelta
def compressCall : Instr := .bl (BitVec.ofInt 64 (arm64CompressDelta - arm64CompressCall))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,mov .x22 .x3,mov .x23 .x4,
    .moveWide .W64 .MOVZ .x9 32 16,
    .ldr .W64 .X64 false .x10 (.Offset .x22 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 152
def prepareValidate : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x22 8 false,.addSubImm .W64 .ADD .x25 .x24 32 true,
    mov .x0 .x21,.addSubImm .W64 .ADD .x1 .x25 64 false]
def invalidBranch : Instr := .cbz .W64 true .x0 160
def prepareParse : List Instr :=
  [mov .x2 .x24,mov .x0 .x20,inputPointer .x1 arm64CountDelta 96]
def statusBranch : Instr := .cbz .W64 true .x0 80
def prepareHash : List Instr :=
  [mov .x3 .x25,mov .x0 .x20,mov .x1 .x21,.addSubImm .W64 .ADD .x2 .x25 208 false,
   movz .x9 168,.moveWide .W64 .MOVK .x9 2 16,.str .W64 .x9 (.Offset .x2 0)]
def prepareOpening : List Instr :=
  [mov .x0 .x19,mov .x1 .x24,mov .x2 .x25,.addSubImm .W64 .ADD .x3 .x25 208 false,
    .addSubImm .W64 .ADD .x4 .x25 64 false,.addSubImm .W64 .ADD .x5 .x25 32 false]
def prepareCompress : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x25 64 false,.addSubImm .W64 .ADD .x1 .x23 0 false]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def invalidCode := movz .x0 13 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareValidate ++
  [validateCall, invalidBranch] ++ prepareParse ++ [parseCall, statusBranch] ++
  prepareHash ++ [hashCall] ++ prepareOpening ++ [openingCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
