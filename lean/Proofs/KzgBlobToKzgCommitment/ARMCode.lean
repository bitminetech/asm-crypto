import Models.KzgBlobToKzgCommitmentImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def lincombBase (base : Word) := base + BitVec.ofInt 64 arm64LincombDelta
def lincombCall : Instr := .bl (BitVec.ofInt 64 (arm64LincombDelta - arm64LincombCall))
def compressBase (base : Word) := base + BitVec.ofInt 64 arm64CompressDelta
def compressCall : Instr := .bl (BitVec.ofInt 64 (arm64CompressDelta - arm64CompressCall))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,mov .x22 .x3,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true,
    .ldr .W64 .X64 false .x10 (.Offset .x21 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 140
def prepareParse : List Instr :=
  [.addSubImm .W64 .ADD .x23 .x21 8 false,mov .x2 .x23,mov .x0 .x20,inputPointer .x1 arm64CountDelta 76]
def statusBranch : Instr := .cbz .W64 true .x0 88
def allocate : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x23 32 true,mov .x0 .x24,.addSubImm .W64 .ADD .x1 .x19 0 false,
    mov .x2 .x23,movz .x3 4096,.addSubImm .W64 .ADD .x4 .x24 144 false]
def headers : List Instr :=
  [.str .X64 .x3 (.Offset .x4 0),movz .x10 37160,.addSubShift .W64 .ADD .x10 .x10 .x3 .LSL 5,
    .str .X64 .x10 (.Offset .x4 8)]
def arguments : List Instr :=
  [mov .x9 .x0,mov .x0 .x1,mov .x1 .x2,mov .x2 .x4,.addSubImm .W64 .ADD .x3 .x4 8 false,mov .x4 .x9]
def prepareLincomb := allocate ++ headers ++ arguments
def prepareCompress : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x24 0 false,.addSubImm .W64 .ADD .x1 .x22 0 false]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareLincomb ++ [lincombCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.BlobToKzgCommitment.ARM64
