import Proofs.KzgProofImpl.ARMOperations
import Proofs.KzgBatchInverse.Zero
import Proofs.KzgBatchInverse.ARMTest
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.ARM64.Imported
open Arm64
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def denominator (s : State) := s.readReg64 .x22 + 262144#64 + (s.readReg64 .x25 <<< 5)
def denBits (s : State) := Crypto.Kzg.BatchInverse.combined s.mem (denominator s)
def inspected (s : State) := runDecoded probe s

private theorem zero_flag (w : BitVec 64) :
    (AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [AddWithCarry64,same]

theorem inspect_data (s : State) (r : ReadBlock s.mem (denominator s)) :
    let u := inspected s
    u.readReg64 .x19 = s.readReg64 .x19 ∧
    u.readReg64 .x20 = s.readReg64 .x20 ∧
    u.readReg64 .x21 = s.readReg64 .x21 ∧
    u.readReg64 .x22 = s.readReg64 .x22 ∧
    u.readReg64 .x23 = s.readReg64 .x23 ∧
    u.readReg64 .x24 = s.readReg64 .x24 ∧
    u.readReg64 .x25 = s.readReg64 .x25 ∧
    u.readReg64 .x27 = s.readReg64 .x22 + 524288#64 + (s.readReg64 .x25 <<< 5) ∧
    u.mem = s.mem ∧ u.sp = s.sp ∧ u.status = s.status ∧
      u.pc = s.pc + if denBits s = 0#64 then 56#64 else 92#64 := by
  obtain ⟨a,b,c,d⟩ := r
  rw [inspected,probe_bytes]
  simp (config := {decide := true}) [denominator,State.readReg64,RegFile.read,BitVec.add_assoc] at a b c d
  by_cases flag : denBits s = 0#64 <;>
    simp (config := {decide := true}) [-BitVec.or_eq_zero_iff,denBits,Crypto.Kzg.BatchInverse.combined,denominator,State.readReg64,RegFile.read,BitVec.add_assoc] at flag <;>
    simp (config := {decide := true, maxSteps := 500000}) [-BitVec.or_eq_zero_iff,flag,probeOps,denBits,Crypto.Kzg.BatchInverse.combined,denominator,execMoveWide,
    execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,runDecoded,execInstWithSvc,execLdp,checkAddrSPAligned,AddrMode.baseReg,
    checkRegSPAligned,evalAddrMode,Memory.readSized,MemWidth.bytes,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,
    State.setPState,ConditionHolds,zero_flag,BitVec.add_assoc,a,b,c,d]

end Crypto.Kzg.ProofImpl.ARM64
