import Proofs.KzgVerifyCellKzgProofBatch.ARMClearSetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

theorem setup_trace (s t : State) (a : Read s) (b : Read t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (n : Combination.word s 88 = Combination.word t 88) :
    decodedEvents (code .setup) s = decodedEvents (code .setup) t := by
  obtain ⟨align,count,dest⟩ := a
  obtain ⟨align',count',dest'⟩ := b
  simp [State.spAligned] at align align'
  change s.mem.read64 (s.sp + 88#64) = t.mem.read64 (t.sp + 88#64) at n
  rw [sp] at count dest n
  simp (config := {decide := true}) [decodedEvents,code,instructionObservation,dataAccesses,
    execInstWithSvc,execLdr,execBitfield,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,State.setPC,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Memory.readSized,RegFile.write,RegFile.read,
    State.spAligned,align',count,dest,count',dest',pc,sp,n]
  split <;> simp_all

theorem tick_trace (s t : State)
    (a : s.mem.canWrite (ptr s) 8 = true) (b : t.mem.canWrite (ptr t) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (p : ptr s = ptr t) (n : left s = left t) :
    decodedEvents (code .iter) s = decodedEvents (code .iter) t := by
  rw [p] at a
  simp (config := {decide := true}) [ptr,left,State.readReg64,RegFile.read] at a b p n
  simp (config := {decide := true}) [decodedEvents,code,instructionObservation,dataAccesses,
    execInstWithSvc,execStr,execAddSubImm,evalAddSub,ConditionHolds,State.setPState,State.setPC,
    State.readReg,State.writeReg,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    evalAddrMode,MemWidth.bytes,Memory.writeSized,State.readReg64,State.writeReg64,State.advancePC,
    State.setMem,RegFile.write,RegFile.read,a,b,pc,sp,p,n]
  split <;> simp_all

#print axioms setup_trace
#print axioms tick_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
