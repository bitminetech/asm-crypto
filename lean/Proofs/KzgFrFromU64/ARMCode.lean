import Models.KzgFrFromU64Image
import Proofs.Keccak256.ARM64Code
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def loadInput : Instr := .ldr .W64 .X64 false .x9 (.Offset .x0 0)
def moveDestination : Instr := .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0
def addressInput : Instr := .addSubImm .W64 .ADD .x0 .sp 0 false
def addressRadix : Instr := .adr false .x1 (BitVec.ofNat 64 (arm64R2Offset - 52))
def zeroStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

def prepareOperands : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 32 false, loadInput,
   .stp .W64 .x9 .xzr (.Offset .sp 0), .stp .W64 .xzr .xzr (.Offset .sp 16),
   moveDestination, addressInput, addressRadix]

def beforeCall : List Instr := saveCode 96 ++ prepareOperands
def call : Instr := .bl (BitVec.ofInt 64 (arm64FrMulDelta - arm64CallOffset))
def afterCall : List Instr := zeroStatus :: .addSubImm .W64 .ADD .sp .sp 32 false :: restoreCode 96
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem call_effect (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 60#64)).setPC
      (base + BitVec.ofInt 64 arm64FrMulDelta) := by
  simp [runDecoded, call, Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.setPC, pc,
    arm64CallOffset, arm64FrMulDelta, BitVec.add_assoc]

end Crypto.Kzg.FrFromU64.ARM64
