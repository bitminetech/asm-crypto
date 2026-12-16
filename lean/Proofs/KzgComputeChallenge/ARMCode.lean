import Models.KzgComputeChallengeImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def validateBase (base : Word) := base + BitVec.ofInt 64 arm64ValidateDelta
def validateCall : Instr := .bl (BitVec.ofInt 64 (arm64ValidateDelta - arm64ValidateCall))
def hashBase (base : Word) := base + BitVec.ofInt 64 arm64HashDelta
def hashCall : Instr := .bl (BitVec.ofInt 64 (arm64HashDelta - arm64HashCall))
def encodeBase (base : Word) := base + BitVec.ofInt 64 arm64EncodeDelta
def encodeCall : Instr := .bl (BitVec.ofInt 64 (arm64EncodeDelta - arm64EncodeCall))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,mov .x22 .x3,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true,
    .ldr .W64 .X64 false .x10 (.Offset .x21 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 124
def prepareParse : List Instr :=
  [.addSubImm .W64 .ADD .x23 .x21 8 false,mov .x2 .x23,mov .x0 .x19,inputPointer .x1 arm64CountDelta 76]
def statusBranch : Instr := .cbz .W64 true .x0 72
def prepareValidate : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x23 32 true,mov .x0 .x20,mov .x1 .x24]
def pointBranch : Instr := .cbz .W64 true .x0 112
def prepareHash : List Instr :=
  [ .addSubImm .W64 .ADD .x3 .x24 144 false,mov .x0 .x19,mov .x1 .x20,
    .addSubImm .W64 .ADD .x2 .x24 176 false,
    movz .x9 168,.moveWide .W64 .MOVK .x9 2 16,
    .str .W64 .x9 (.Offset .x2 0)]
def prepareEncode : List Instr := [mov .x1 .x22,.addSubImm .W64 .ADD .x0 .x24 144 false]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def invalidCode := movz .x0 13 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareValidate ++ [validateCall, pointBranch] ++
  prepareHash ++ [hashCall] ++ prepareEncode ++ [encodeCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeChallenge.ARM64
