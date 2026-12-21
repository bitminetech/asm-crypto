import Proofs.KzgVerifyCellKzgProofBatch.ARMExitTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (startCode start_effect listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

def failure (small : Bool) : Part := if small then .short else .mismatch

structure Waiting (c : Context) (s : State) (small : Bool) (t : State) : Prop where
  pc : t.pc = c.base + BitVec.ofNat 64 (offset (failure small))
  stack : t.sp = (Entrance.stack s).body
  mem : t.mem = frameMem s 96
  live : t.status = .Running

variable {c : Context} {s : State} {l : Layout} {v : Input}

theorem Loaded.short (r : Loaded c s) (h : Entry l v s)
    (small : v.capacity < required v.commitments.size) :
    Path c s (front s) (guarded s) ∧ Waiting c s true (guarded s) := by
  obtain ⟨path,pos⟩ := r.guard h
  rw [if_pos small] at pos
  obtain ⟨live,_,sp,mem,_,_,work,_⟩ :=
    start_effect .cell s h.frame.align h.frame.aligned h.frame.write h.frame.list
  have read : (started s).mem.canRead ((started s).readReg64 .x24) 8 = true := by
    unfold started
    rw [mem,work]
    exact h.frame.scratch
  have fr := guard_frame (started s) read
  change frame (guarded s) = frame (started s) at fr
  exact ⟨path,pos,(congrArg Frame.stack fr).trans sp,(congrArg Frame.mem fr).trans mem,
    (congrArg Frame.status fr).trans (live.trans r.live)⟩

theorem Loaded.mismatchPath (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (bad : ¬ Counts.Matches v) :
    Path c s (Entrance.screen s) (compared s).1 ∧ Waiting c s false (compared s).1 := by
  obtain ⟨pos,fr,_⟩ := h.compare space
  rw [if_neg bad,r.pc] at pos
  exact ⟨r.screen h space,pos,congrArg Frame.stack fr,congrArg Frame.mem fr,
    (congrArg Frame.status fr).trans r.live⟩

#print axioms Loaded.short
#print axioms Loaded.mismatchPath
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
