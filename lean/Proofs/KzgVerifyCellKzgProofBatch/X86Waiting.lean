import Proofs.KzgVerifyCellKzgProofBatch.X86ExitTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (startCode start_effect listCount stackMemory)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame)
open X86
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def failure (small : Bool) : Part := if small then .short else .mismatch

structure Waiting (c : Context) (s : Cpu) (small : Bool) (t : Cpu) : Prop where
  pc : t.rip = c.base + BitVec.ofNat 64 (offset (failure small))
  stack : t.regs.get .rsp = (Entrance.stack s).body
  mem : t.mem = stackMemory .cell s
  live : t.ms = none

variable {c : Context} {s : Cpu} {l : Layout} {v : Input}

theorem Loaded.short (r : Loaded c s) (h : Entry l v s)
    (small : v.capacity < required v.commitments.size) :
    Path c s (front s) (guarded s) ∧ Waiting c s true (guarded s) := by
  obtain ⟨path,pos⟩ := r.guard h
  rw [if_pos small] at pos
  obtain ⟨ok,pc,sp,mem,_,_⟩ :=
    start_effect .cell s h.live
  rw [body] at sp
  have fr := guard_frame (started s) ok (by unfold started; rw [pc,BitVec.add_assoc]; exact h.target)
  change frame (guarded s) = frame (started s) at fr
  exact ⟨path,pos,(congrArg Frame.stack fr).trans sp,(congrArg Frame.mem fr).trans mem,
    (congrArg Frame.live fr).trans ok⟩

theorem Loaded.mismatchPath (r : Loaded c s) (h : Entry l v s)
    (space : required v.commitments.size ≤ v.capacity) (bad : ¬ Counts.Matches v) (g : Grants c s) :
    Path c s (Entrance.screen s) (compared s).1 ∧ Waiting c s false (compared s).1 := by
  obtain ⟨pos,fr,_⟩ := h.compare space (by rw [r.pc]; exact c.mismatch)
  rw [if_neg bad,r.pc] at pos
  exact ⟨r.screen h space g,pos,congrArg Frame.stack fr,congrArg Frame.mem fr,
    (congrArg Frame.live fr).trans h.live⟩

#print axioms Loaded.short
#print axioms Loaded.mismatchPath
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
