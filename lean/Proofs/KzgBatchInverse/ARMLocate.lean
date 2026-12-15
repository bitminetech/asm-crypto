import Proofs.KzgBatchInverse.ARMCapture
import Proofs.ARM64.ImportedArithmetic
namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
open Crypto.ChaCha20.ARM64 (execute)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000


def addresses (dst : Arm64.Reg) : List Instr := [
  .addSubShift .W64 .ADD .x23 .x20 .x22 .LSL 5, .addSubShift .W64 .ADD dst .x19 .x22 .LSL 5]
def retreat : List Instr := [.addSubImm .W64 .SUB .x22 .x22 1 false]
def savePrefix := span 23 4
def testForward := span 27 10
def testBack := span 54 10

theorem locate_bytes : forwardBody = addresses .x9 ++ savePrefix ++ testForward ∧
    lookup = retreat ++ addresses .x24 ++ testBack := by decide +kernel

theorem retreat_effect (s : State) :
    runDecoded retreat s = (s.writeReg64 .x22 (s.readReg64 .x22 - 1#64)).advancePC := by
  have one (w : BitVec 64) : (Arm64.AddWithCarry64 w 18446744073709551614#64 true).1 = w - 1#64 := addWithCarry64_sub w 1#64
  simp (config := {decide := true}) [retreat,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,one]

def located (s : State) (dst : Arm64.Reg) :=
  let offset := s.readReg64 .x22 <<< 5
  ((s.writeReg64 .x23 (s.readReg64 .x20 + offset)).writeReg64 dst
    (s.readReg64 .x19 + offset)).setPC (s.pc + 8#64)

theorem address_effect (s : State) (dst : Arm64.Reg) (ok : dst = .x9 ∨ dst = .x24) :
    runDecoded (addresses dst) s = located s dst := by
  rcases ok with rfl|rfl <;>
    simp (config := {decide := true}) [addresses,located,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,
      Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,addWithCarry64_add,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.ARM64
