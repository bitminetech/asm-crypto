import Models.BlsFpCanonicalStandardImage
import Proofs.Keccak256.ARM64Code
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (Instr)
open Crypto.BlsFpCanonical.Standard
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def placeOne : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 48 false,
   .moveWide .W64 .MOVZ .x9 1 0,
   .stp .W64 .x9 .xzr (.Offset .sp 0),
   .stp .W64 .xzr .xzr (.Offset .sp 16),
   .stp .W64 .xzr .xzr (.Offset .sp 32),
   .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .addSubImm .W64 .ADD .x1 .sp 0 false]

def beforeCall : List Instr := saveCode 96 ++ placeOne
def call : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - arm64CallOffset))
def afterCall : List Instr := .addSubImm .W64 .ADD .sp .sp 48 false :: restoreCode 96
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem call_effect (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 60#64)).setPC
      (base + BitVec.ofInt 64 arm64MulDelta) := by
  simp [runDecoded, call, Arm64.execInstWithSvc, Arm64.State.setPC, pc,
    arm64CallOffset, arm64MulDelta, BitVec.add_assoc]

end Crypto.BlsFpCanonical.ARM64.StandardCall
