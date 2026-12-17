import Models.KzgComputeCellsAndKzgProofsImage
import Proofs.KzgExtendedCells.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def parseBase (base : Word) := base + BitVec.ofInt 64 arm64ParseDelta
def parseCall : Instr := .bl (BitVec.ofInt 64 (arm64ParseDelta - arm64ParseCall))
def coeffBase (base : Word) := base + BitVec.ofInt 64 arm64CoeffDelta
def coeffCall : Instr := .bl (BitVec.ofInt 64 (arm64CoeffDelta - arm64CoeffCall))
def fk20Base (base : Word) := base + BitVec.ofInt 64 arm64Fk20Delta
def fk20Call : Instr := .bl (BitVec.ofInt 64 (arm64Fk20Delta - arm64Fk20Call))

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x23 .x4,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true,
    .ldr .W64 .X64 false .x10 (.Offset .x21 0), .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0]
def capacityBranch : Instr := .bCond .CC 96
def prepareParse : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x21 8 false,mov .x2 .x24,mov .x0 .x20,inputPointer .x1 arm64CountDelta 80]
def statusBranch : Instr := .cbz .W64 true .x0 44
def prepareCoeff : List Instr :=
  [mov .x0 .x24,.addSubImm .W64 .ADD .x1 .x24 32 true]
def prepareFk20 : List Instr :=
  [mov .x0 .x19,mov .x1 .x24,.addSubImm .W64 .ADD .x2 .x24 64 true,mov .x3 .x22,mov .x4 .x23]
def success : List Instr := [movz .x0 0]
def finishCode : List Instr := restoreCode 96
def shortCode : List Instr := movz .x0 1 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareCoeff ++ [coeffCall] ++ prepareFk20 ++
  [fk20Call] ++ success ++ finishCode ++ shortCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
