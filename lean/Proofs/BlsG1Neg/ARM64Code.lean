import Models.BlsG1NegImage
import Proofs.Keccak256.ARM64Code
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsG1Neg.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

abbrev Word := BitVec 64

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyCoordinate (off : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x11 .x19 off false, .addSubImm .W64 .ADD .x12 .x20 off false] ++
    copyPair ++ copyPair ++ copyPair

def entry : List Instr := saveCode 96#64 ++
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0]

def arguments : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x20 48 false, .addSubImm .W64 .ADD .x1 .x19 48 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64FpNegDelta - arm64CallOffset))

def beforeCall : List Instr := entry ++ copyCoordinate 0 ++ copyCoordinate 96 ++ arguments
def afterCall : List Instr := [.moveWide .W64 .MOVZ .x0 0 0] ++ restoreCode 96#64
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem call_effect (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 112#64)).setPC
      (base + BitVec.ofInt 64 arm64FpNegDelta) := by
  simp [runDecoded, call, Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.setPC, pc,
    arm64CallOffset, arm64FpNegDelta, BitVec.add_assoc]

end Crypto.BlsG1Neg.ARM64
