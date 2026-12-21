import Proofs.KzgVerifyCellKzgProofBatch.ARMClearOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def tick (s : State) := runDecoded (code .iter) s
def ptr (s : State) := s.readReg64 .x0
def left (s : State) := s.readReg64 .x9

theorem effect (s : State) (grant : s.mem.canWrite (ptr s) 8 = true) :
    Arrays.Keep s (tick s) ∧ (tick s).mem = s.mem.write64 (ptr s) 0 ∧
    ptr (tick s) = ptr s + 8#64 ∧ left (tick s) = left s - 8#64 ∧
    (tick s).pc = if left s - 8#64 = 0#64 then s.pc + 12#64 else s.pc := by
  have sub (x : BitVec 64) : (AddWithCarry64 x 18446744073709551607#64 true).1 = x - 8#64 :=
    addWithCarry64_sub x 8#64
  have zero (x : BitVec 64) :
      (AddWithCarry64 x 18446744073709551607#64 true).2.z = (x - 8#64 == 0#64) :=
    congrArg (fun y => y == 0#64) (sub x)
  simp (config := {decide := true}) [ptr,State.readReg64,RegFile.read] at grant
  simp (config := {decide := true}) [tick,code,runDecoded,execInstWithSvc,execStr,execAddSubImm,
    evalAddSub,sub,zero,ConditionHolds,State.setPState,State.setPC,State.readReg,State.writeReg,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.writeSized,State.readReg64,State.writeReg64,State.advancePC,State.setMem,
    RegFile.write,RegFile.read,Arrays.Keep,ptr,left,grant,BitVec.add_assoc]
  split <;> simp_all

#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
