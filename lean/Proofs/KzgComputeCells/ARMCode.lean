import Models.KzgComputeCellsImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def coeffBase (base : Word) := base + BitVec.ofInt 64 arm64CoeffDelta
def coeffCall : Instr := .bl (BitVec.ofInt 64 (arm64CoeffDelta - arm64CoeffCall))
def extendBase (base : Word) := base + BitVec.ofInt 64 arm64ExtendDelta
def extendCall : Instr := .bl (BitVec.ofInt 64 (arm64ExtendDelta - arm64ExtendCall))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true,
    .ldr .W64 .X64 false .x10 (.Offset .x20 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 96
def prepareParse : List Instr :=
  [.addSubImm .W64 .ADD .x22 .x20 8 false,mov .x2 .x22,mov .x0 .x19,inputPointer .x1 arm64CountDelta 72]
def statusBranch : Instr := .cbz .W64 true .x0 44
def prepareCoeff : List Instr :=
  [.addSubImm .W64 .ADD .x23 .x22 32 true,mov .x0 .x22,mov .x1 .x23]
def prepareExtend : List Instr :=
  [mov .x0 .x22,mov .x1 .x23,.addSubImm .W64 .ADD .x2 .x23 64 true,mov .x3 .x21]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareCoeff ++ [coeffCall] ++ prepareExtend ++
  [extendCall] ++ success ++ finishCode ++ shortCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeCells.ARM64
