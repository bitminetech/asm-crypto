import Models.BlsG2NegImage
import Proofs.Keccak256.ARM64Code
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsG2Neg.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

abbrev Word := BitVec 64

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def copyCoordinate (off : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x11 .x20 off false, .addSubImm .W64 .ADD .x12 .x19 off false] ++
    (List.replicate 6 copyPair).flatten

def entry : List Instr := saveCode 96#64 ++
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0]

def arguments : List Instr :=
  [.addSubImm .W64 .ADD .x0 .x19 96 false, .addSubImm .W64 .ADD .x1 .x20 96 false]

def call : Instr := .bl (BitVec.ofInt 64 (arm64Fp2NegDelta - arm64CallOffset))

def beforeCall : List Instr := entry ++ copyCoordinate 0 ++ copyCoordinate 192 ++ arguments
def afterCall : List Instr := restoreCode 96#64
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : beforeCall.length * 4 = arm64CallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

theorem call_effect (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 arm64CallOffset) :
    runDecoded [call] s = (s.writeReg64 .lr (base + BitVec.ofNat 64 (arm64CallOffset + 4))).setPC
      (base + BitVec.ofInt 64 arm64Fp2NegDelta) := by
  simp [runDecoded, call, Arm64.execInstWithSvc, Arm64.State.setPC, pc,
    arm64CallOffset, arm64Fp2NegDelta, BitVec.add_assoc]

end Crypto.BlsG2Neg.ARM64
