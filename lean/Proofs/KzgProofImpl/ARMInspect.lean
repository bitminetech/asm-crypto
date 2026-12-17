import Proofs.KzgProofImpl.ARMRead

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.ARM64.Imported
open Arm64
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem zero_flag_trace (w : BitVec 64) :
    (AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [AddWithCarry64,same]

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Address)

def probeEvents (pc sp p : Address) (eq : Bool) : List InstructionObservation :=
  let load := fun x : Address => [DataAccess.mk false x 8,DataAccess.mk false (x+8#64) 8]
  [⟨pc,pc+4#64,sp,sp,[]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,[]⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,[]⟩,
   ⟨pc+16#64,pc+20#64,sp,sp,[]⟩,
   ⟨pc+20#64,pc+24#64,sp,sp,[]⟩,
   ⟨pc+24#64,pc+28#64,sp,sp,load p⟩,
   ⟨pc+28#64,pc+32#64,sp,sp,[]⟩,
   ⟨pc+32#64,pc+36#64,sp,sp,[]⟩,
   ⟨pc+36#64,pc+40#64,sp,sp,load (p+16#64)⟩,
   ⟨pc+40#64,pc+44#64,sp,sp,[]⟩,
   ⟨pc+44#64,pc+48#64,sp,sp,[]⟩,
   ⟨pc+48#64,pc+52#64,sp,sp,[]⟩,
   ⟨pc+52#64,pc + (if eq then 56#64 else 92#64),sp,sp,[]⟩]

theorem inspect_trace (s : State) (r : ReadBlock s.mem (denominator s)) :
    decodedEvents probe s = probeEvents s.pc s.sp (denominator s) (denBits s == 0#64) := by
  obtain ⟨a,b,c,d⟩ := r
  rw [probe_bytes]
  simp (config := {decide := true}) [denominator,State.readReg64,RegFile.read,BitVec.add_assoc] at a b c d
  by_cases flag : denBits s = 0#64 <;>
    simp (config := {decide := true}) [-BitVec.or_eq_zero_iff,denBits,Crypto.Kzg.BatchInverse.combined,denominator,State.readReg64,RegFile.read,BitVec.add_assoc] at flag <;>
    simp (config := {decide := true, maxSteps := 500000}) [-BitVec.or_eq_zero_iff,flag,probeEvents,decodedEvents,instructionObservation,dataAccesses,probeOps,denBits,Crypto.Kzg.BatchInverse.combined,denominator,execMoveWide,
    execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,runDecoded,execInstWithSvc,execLdp,checkAddrSPAligned,AddrMode.baseReg,
    checkRegSPAligned,evalAddrMode,Memory.readSized,MemWidth.bytes,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,
    State.setPState,ConditionHolds,zero_flag_trace,BitVec.add_assoc,a,b,c,d]

end Crypto.Kzg.ProofImpl.ARM64
