import Proofs.KzgVerifyCellKzgProofBatch.ARMChild

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Kzg.BatchImages.ARM64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Crypto.BlsMillerLoop (Unchanged)

def Stopped (s t : State) (v : Input) : Prop :=
  let m := frameMem s 96
  reference v = (t.readReg64 .x0,none) ∧
  t.status = s.status ∧ t.sp = s.sp ∧ t.pc = m.read64 (s.sp - 96#64 + 8) ∧
  t.mem = m ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    m.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

def mismatchRun (s : State) :=
  runDecoded (leave .cell) (CountChecks.restore (compared s).1)

variable {l : Layout} {v : Input} {s t : State}

theorem Stopped.unchanged (done : Stopped s t v) (h : Entry l v s) :
    Unchanged s.mem t.mem l.out ∧
    Unchanged s.mem t.mem (l.scratch v) ∧
    ∀ i, Unchanged s.mem t.mem (l.source i) := by
  rw [done.2.2.2.2.1]
  exact h.space.unpublished (saved h.space.room)

attribute [local irreducible] beginChecks CountChecks.restore

theorem Entry.mismatch (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity)
    (bad : ¬ Counts.Matches v) :
    Stopped s (mismatchRun s) v := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) :=
    fr.symm ▸ h.valid
  unfold mismatchRun compared
  generalize beginChecks s = u at pc fr valid ⊢
  have sp : u.sp = (stack s).body := congrArg Frame.stack fr
  have mem : u.mem = frameMem s 96 := congrArg Frame.mem fr
  have fb : frameBase .cell u = s.sp - 96#64 := by
    simp only [frameBase,sp]
    change s.sp - 240#64 + 144#64 = _
    bv_omega
  obtain ⟨_,ref,live,stk,ret,memory,regs⟩ := CountChecks.returned v s.pc _ _ u valid pc space bad
    (by rw [fb,h.frame.aligned]; rfl) (by rw [fb,mem]; exact h.frame.read)
  rw [fb,BitVec.sub_add_cancel] at stk
  rw [fb,mem] at ret regs
  exact ⟨ref,live.trans (congrArg Frame.status fr),stk,ret,memory.trans mem,regs⟩

theorem Entry.route (h : Entry l v s) :
    (v.capacity < required v.commitments.size ∧ Stopped s (shortRun .cell s) v) ∨
    (required v.commitments.size ≤ v.capacity ∧ ¬ Counts.Matches v ∧ Stopped s (mismatchRun s) v) ∨
    Prepared l v s (beforeCall s) := by
  rcases Nat.lt_or_ge v.capacity (required v.commitments.size) with small | space
  · exact .inl ⟨small,(h.short small).2⟩
  by_cases same : Counts.Matches v
  · exact .inr (.inr (h.prepare space same))
  · exact .inr (.inl ⟨space,same,h.mismatch space same⟩)

#print axioms Stopped.unchanged
#print axioms Entry.route
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
