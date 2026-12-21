import Proofs.KzgVerifyCellKzgProofBatch.ARMResetOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def tick (s : State) := runDecoded (code .iter) s
def ptr (s : State) := s.readReg64 .x9
def left (s : State) := s.readReg64 .x10

def Write (s : State) :=
  s.mem.canWrite (ptr s) 8 = true ∧ s.mem.canWrite (ptr s + 8#64) 8 = true

theorem effect (s : State) (grant : Write s) :
    Arrays.Keep s (tick s) ∧ (tick s).readReg64 .x28 = s.readReg64 .x28 ∧
    (tick s).mem = (s.mem.write64 (ptr s) 0).write64 (ptr s + 8#64) 0 ∧
    ptr (tick s) = ptr s + 16#64 ∧ left (tick s) = left s - 1#64 ∧
    (tick s).pc = if left s - 1#64 = 0#64 then s.pc + 12#64 else s.pc := by
  have sub (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 :=
    addWithCarry64_sub x 1#64
  obtain ⟨lo,hi⟩ := grant
  simp (config := {decide := true}) [ptr,State.readReg64,RegFile.read] at lo hi
  simp (config := {decide := true}) [tick,code,runDecoded,execInstWithSvc,execStp,execAddSubImm,
    evalAddSub,sub,State.setPC,State.readReg,State.writeReg,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.writeSized,State.readReg64,State.writeReg64,State.advancePC,State.setMem,
    RegFile.write,RegFile.read,Arrays.Keep,ptr,left,lo,hi,BitVec.add_assoc]
  split <;> simp_all

#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
