import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexScan
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

namespace IndexMark
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s u : State} {b : Buffers} {q : Request} {base : Address}

def events (b : Buffers) (pc sp : Address) : IndexMark q → Trace
  | .test k =>
    [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+(if k < q.n then 8#64 else 28#64),sp,sp,[]⟩]
  | .check i =>
    [⟨pc,pc+4#64,sp,sp,[⟨false,(b.commitmentIndices.item 8 i.val).base,8⟩]⟩,
     ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
     ⟨pc+8#64,pc+(if q.commitmentIndices[i.val].toNat < q.m then 12#64 else 312#64),sp,sp,[]⟩]
  | .back _ => [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+(-20#64),sp,sp,[]⟩]

theorem observes (j : IndexMark q) (a : j.enabled b s)
    (read : ∀ i : Fin q.n, s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    j.block.trace s = events b s.pc (s.sp) j := by
  cases j with
  | test k =>
    change AtHead s b q .index k at a
    have dest := a.compare.pc
    change (runDecoded (indexTest ++ indexExit) s).pc =
      s.pc + (if k < q.n then 8#64 else 28#64) at dest
    change decodedEvents (indexTest ++ indexExit) s = _
    rw [indexTest_bytes,indexExit_bytes] at dest ⊢
    rw [events,← dest]
    simp (config := {decide := true}) [indexTestOps,indexExitOps,decodedEvents,
      instructionObservation,runDecoded,dataAccesses,execInstWithSvc,execAddSubShift,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.setPC,State.advancePC,RegFile.read,State.setPState,BitVec.add_assoc]
    split <;> rfl
  | check i =>
    change AtHead s b q .index i.val at a
    have d := a.data
    have jump := index_effect s b q i d.ready.toValid d.payload d.commitmentIndices
      a.position d.m (read i)
    obtain ⟨dest,_,_,stack,_⟩ := jump
    change decodedEvents (readIndex ++ indexBad) s = _
    have ptr := d.commitmentIndices
    have cur : s.readReg64 .x28 = BitVec.ofNat 64 i.val := a.position
    have address := b.commitmentIndices.shifted i.val 3
    have ok := read i
    rw [readIndex_bytes,indexBad_bytes] at dest stack ⊢
    simp only [events,readIndexOps,indexBadOps,List.cons_append,List.nil_append,decodedEvents,
      instructionObservation,runDecoded] at dest stack ⊢
    rw [dest,stack]
    simp (config := {decide := true}) [State.readReg64,RegFile.read] at ptr cur
    simp (config := {decide := true}) [dataAccesses,execInstWithSvc,execLdr,evalAddrMode,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
      State.writeReg,State.readReg64,State.writeReg64,extendVal,RegFile.read,ptr,cur,address,ok,
      State.advancePC,BitVec.add_assoc,execAddSubShift,evalAddSub,shiftVal,shift64,
      State.readReg,State.setPState]
  | back i =>
    have dest : (runDecoded (indexNext ++ indexBack) s).pc = s.pc + (-20#64) := by
      rw [index_advance];rfl
    change decodedEvents (indexNext ++ indexBack) s = _
    rw [indexNext_bytes,indexBack_bytes] at dest ⊢
    rw [events,← dest]
    rfl

#print axioms observes
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
